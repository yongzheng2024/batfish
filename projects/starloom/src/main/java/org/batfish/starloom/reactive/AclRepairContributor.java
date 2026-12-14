package org.batfish.starloom.reactive;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableMap;
import java.util.List;
import java.util.Locale;
import java.util.Map;
import javax.annotation.Nonnull;
import javax.annotation.Nullable;
import org.batfish.datamodel.AclLine;
import org.batfish.datamodel.ConcreteInterfaceAddress;
import org.batfish.datamodel.Configuration;
import org.batfish.datamodel.ExprAclLine;
import org.batfish.datamodel.Interface;
import org.batfish.datamodel.Ip;
import org.batfish.datamodel.IpAccessList;
import org.batfish.datamodel.LineAction;
import org.batfish.datamodel.Prefix;
import org.batfish.datamodel.collections.NodeInterfacePair;
import org.batfish.starloom.model.ReactiveMessage.Option;
import org.batfish.starloom.model.ReactiveMessage.ReactiveQuery;
import org.batfish.starloom.model.StarLoomEdit;
import org.batfish.starloom.model.SymbolicConstraint;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintOp;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintValue;
import org.batfish.starloom.model.SymbolicConstraint.RouteField;
import org.batfish.starloom.sim.BatfishSimulationAdapter.ForwardingRow;

/**
 * Pluggable {@code ACL} data-plane slice contributor handling both local outgoing interface ACLs
 * and directly attached remote peer incoming ACLs (including shared-LAN per-peer legs).
 */
public final class AclRepairContributor implements ReactiveRepairContributor {

  @Override
  @Nonnull
  public String getName() {
    return "acl";
  }

  @Override
  public void contributeRequest(
      @Nonnull ReactiveQuery query,
      @Nonnull SymbolicConstraint goal,
      @Nonnull Prefix memberPrefix,
      @Nonnull ReactiveContext ctx,
      @Nonnull ReactiveMessenger messenger,
      @Nonnull Map<String, Option> outOptions) {
    String device = goal.getLhs().getDevice();
    String vrf = goal.getLhs().getVrf();
    RouteField field = goal.getLhs().getField();
    ConstraintOp op = goal.getOp();
    ConstraintValue rhs = goal.getRhs();

    if (field == RouteField.PRESENT && isBooleanTrue(op, rhs)) {
      proposeUnblock(device, vrf, memberPrefix, null, goal, ctx, outOptions);
    } else if (field == RouteField.DATA_PLANE_PERMITTED) {
      if (isBooleanTrue(op, rhs)) {
        proposeUnblock(
            device, vrf, memberPrefix, goal.getLhs().getQualifier(), goal, ctx, outOptions);
      } else if (isBooleanFalse(op, rhs)) {
        proposeBlock(
            device, vrf, memberPrefix, goal.getLhs().getQualifier(), goal, ctx, outOptions);
      }
    }
  }

  private void proposeUnblock(
      String device,
      String vrf,
      Prefix prefix,
      @Nullable String qualifier,
      SymbolicConstraint goal,
      ReactiveContext ctx,
      Map<String, Option> outOptions) {
    for (ForwardingRow row : ctx.getInspector().getAclBlockedRows(vrf, device, prefix)) {
      if (!vrf.equals(row.getVrf())) {
        continue;
      }
      String ifaceName = row.getNextHopInterface();
      if (ifaceName == null) {
        continue;
      }
      if (qualifier != null
          && !qualifier.isEmpty()
          && !qualifier.equals(ifaceName)
          && !rowTargetsPeer(row, qualifier, ctx)) {
        continue;
      }
      String actionLower = row.getAction().toLowerCase(Locale.ROOT);
      if (actionLower.contains("out_acl") || actionLower.contains("outgoing")) {
        proposeUnblockInterfaceAcl(device, ifaceName, "out", goal, ctx, outOptions);
      } else if (actionLower.contains("in_acl") || actionLower.contains("incoming")) {
        NodeInterfacePair remote = resolveRemotePeerInterface(row, ctx);
        if (remote != null) {
          proposeUnblockInterfaceAcl(
              remote.getHostname(), remote.getInterface(), "in", goal, ctx, outOptions);
        }
      }
    }
  }

  private void proposeUnblockInterfaceAcl(
      String owner,
      String ifaceName,
      String direction,
      SymbolicConstraint goal,
      ReactiveContext ctx,
      Map<String, Option> outOptions) {
    Configuration cfg = ctx.getSnapshot().getConfigurations().get(owner);
    if (cfg == null) {
      return;
    }
    Interface iface = cfg.getAllInterfaces().get(ifaceName);
    if (iface == null) {
      return;
    }
    IpAccessList acl =
        "out".equals(direction) ? iface.getOutgoingFilter() : iface.getIncomingFilter();
    if (acl == null) {
      return;
    }
    String aclName = acl.getName();
    String aclObj = ReactiveContext.objectId(owner, "acl", aclName);
    String ifaceObj = ReactiveContext.objectId(owner, "interface", ifaceName);

    List<AclLine> lines = acl.getLines();
    for (int i = 0; i < lines.size(); i++) {
      AclLine line = lines.get(i);
      if (line instanceof ExprAclLine && ((ExprAclLine) line).getAction() == LineAction.DENY) {
        StarLoomEdit flip =
            new StarLoomEdit(
                StarLoomEdit.Kind.FLIP_ACL_LINE,
                owner,
                aclName,
                ImmutableMap.of("index", Integer.toString(i)),
                "flip DENY line " + i + " in ACL " + owner + ":" + aclName);
        ctx.recordOption(
            outOptions,
            new Option(
                ctx.nextTrialId("flip_acl"),
                ImmutableList.of(),
                ImmutableList.of(goal),
                ImmutableList.of(flip),
                ImmutableList.of(aclObj, ifaceObj),
                ImmutableList.of(aclObj),
                ImmutableList.of()));

        StarLoomEdit del =
            new StarLoomEdit(
                StarLoomEdit.Kind.DELETE_ACL_LINE,
                owner,
                aclName,
                ImmutableMap.of("index", Integer.toString(i)),
                "delete DENY line " + i + " in ACL " + owner + ":" + aclName);
        ctx.recordOption(
            outOptions,
            new Option(
                ctx.nextTrialId("del_acl"),
                ImmutableList.of(),
                ImmutableList.of(goal),
                ImmutableList.of(del),
                ImmutableList.of(aclObj, ifaceObj),
                ImmutableList.of(aclObj),
                ImmutableList.of()));
      }
    }

    StarLoomEdit detach =
        new StarLoomEdit(
            StarLoomEdit.Kind.DETACH_INTERFACE_ACL,
            owner,
            ifaceName,
            ImmutableMap.of("direction", direction),
            "detach " + direction + " ACL from " + owner + ":" + ifaceName);
    ctx.recordOption(
        outOptions,
        new Option(
            ctx.nextTrialId("detach_acl"),
            ImmutableList.of(),
            ImmutableList.of(goal),
            ImmutableList.of(detach),
            ImmutableList.of(ifaceObj),
            ImmutableList.of(ifaceObj),
            ImmutableList.of()));
  }

  private void proposeBlock(
      String device,
      String vrf,
      Prefix prefix,
      @Nullable String qualifier,
      SymbolicConstraint goal,
      ReactiveContext ctx,
      Map<String, Option> outOptions) {
    Configuration cfg = ctx.getSnapshot().getConfigurations().get(device);
    if (cfg == null) {
      return;
    }
    for (ForwardingRow row : ctx.getSnapshot().getForwardingRows()) {
      if (!device.equals(row.getNode())
          || !vrf.equals(row.getVrf())
          || !prefix.equals(row.getPrefix())
          || !"forwarded".equalsIgnoreCase(row.getAction())) {
        continue;
      }
      String ifaceName = row.getNextHopInterface();
      if (ifaceName == null) {
        continue;
      }
      if (qualifier != null
          && !qualifier.isEmpty()
          && !qualifier.equals(ifaceName)
          && !rowTargetsPeer(row, qualifier, ctx)) {
        continue;
      }
      Interface iface = cfg.getAllInterfaces().get(ifaceName);
      if (iface == null) {
        continue;
      }
      if (iface.getOutgoingFilter() != null) {
        String aclName = iface.getOutgoingFilter().getName();
        StarLoomEdit denyLine =
            new StarLoomEdit(
                StarLoomEdit.Kind.ADD_ACL_LINE,
                device,
                aclName,
                ImmutableMap.of("index", "0", "action", "DENY", "dstPrefix", prefix.toString()),
                "prepend DENY " + prefix + " to ACL " + device + ":" + aclName);
        String aclObj = ReactiveContext.objectId(device, "acl", aclName);
        ctx.recordOption(
            outOptions,
            new Option(
                ctx.nextTrialId("add_acl_deny"),
                ImmutableList.of(),
                ImmutableList.of(goal),
                ImmutableList.of(denyLine),
                ImmutableList.of(aclObj),
                ImmutableList.of(aclObj),
                ImmutableList.of()));
      } else {
        String newAcl =
            ReactiveContext.uniqueAclName(
                cfg, "SL_BLOCK_" + ReactiveContext.sanitize(prefix.toString()));
        StarLoomEdit create =
            new StarLoomEdit(
                StarLoomEdit.Kind.CREATE_ACL,
                device,
                newAcl,
                ImmutableMap.of(),
                "create ACL " + newAcl + " on " + device);
        StarLoomEdit attach =
            new StarLoomEdit(
                StarLoomEdit.Kind.ATTACH_INTERFACE_ACL,
                device,
                ifaceName,
                ImmutableMap.of("direction", "out", "aclName", newAcl),
                "attach ACL " + newAcl + " out on " + device + ":" + ifaceName);
        StarLoomEdit deny =
            new StarLoomEdit(
                StarLoomEdit.Kind.ADD_ACL_LINE,
                device,
                newAcl,
                ImmutableMap.of("index", "0", "action", "DENY", "dstPrefix", prefix.toString()),
                "deny " + prefix + " in " + newAcl);
        StarLoomEdit permitRest =
            new StarLoomEdit(
                StarLoomEdit.Kind.ADD_ACL_LINE,
                device,
                newAcl,
                ImmutableMap.of("index", "1", "action", "PERMIT"),
                "permit remaining traffic in " + newAcl);
        String ifaceObj = ReactiveContext.objectId(device, "interface", ifaceName);
        ctx.recordOption(
            outOptions,
            new Option(
                ctx.nextTrialId("create_acl_deny"),
                ImmutableList.of(),
                ImmutableList.of(goal),
                ImmutableList.of(create, attach, deny, permitRest),
                ImmutableList.of(ifaceObj),
                ImmutableList.of(ReactiveContext.objectId(device, "acl", newAcl), ifaceObj),
                ImmutableList.of()));
      }
    }
  }

  @Nullable
  private static NodeInterfacePair resolveRemotePeerInterface(
      ForwardingRow row, ReactiveContext ctx) {
    String ifaceName = row.getNextHopInterface();
    if (ifaceName == null) {
      return null;
    }
    NodeInterfacePair src = NodeInterfacePair.of(row.getNode(), ifaceName);
    Ip nhIp = row.getNextHopIp();
    NodeInterfacePair fallback = null;
    for (NodeInterfacePair nbr : ctx.getSnapshot().getLayer3Topology().getNeighbors(src)) {
      if (fallback == null) {
        fallback = nbr;
      }
      if (nhIp != null && !Ip.AUTO.equals(nhIp)) {
        Configuration remoteCfg = ctx.getSnapshot().getConfigurations().get(nbr.getHostname());
        Interface remoteIface =
            remoteCfg == null ? null : remoteCfg.getAllInterfaces().get(nbr.getInterface());
        if (remoteIface != null && interfaceOwnsIp(remoteIface, nhIp)) {
          return nbr;
        }
      }
    }
    return fallback;
  }

  private static boolean rowTargetsPeer(ForwardingRow row, String peer, ReactiveContext ctx) {
    NodeInterfacePair remote = resolveRemotePeerInterface(row, ctx);
    return remote != null && peer.equals(remote.getHostname());
  }

  private static boolean interfaceOwnsIp(Interface iface, Ip ip) {
    for (ConcreteInterfaceAddress addr : iface.getAllConcreteAddresses()) {
      if (ip.equals(addr.getIp())) {
        return true;
      }
    }
    return false;
  }

  private static boolean isBooleanTrue(ConstraintOp op, ConstraintValue rhs) {
    return rhs.getKind() == ConstraintValue.Kind.BOOLEAN
        && ((op == ConstraintOp.EQ && Boolean.TRUE.equals(rhs.getBoolValue()))
            || (op == ConstraintOp.NE && Boolean.FALSE.equals(rhs.getBoolValue())));
  }

  private static boolean isBooleanFalse(ConstraintOp op, ConstraintValue rhs) {
    return rhs.getKind() == ConstraintValue.Kind.BOOLEAN
        && ((op == ConstraintOp.EQ && Boolean.FALSE.equals(rhs.getBoolValue()))
            || (op == ConstraintOp.NE && Boolean.TRUE.equals(rhs.getBoolValue())));
  }
}
