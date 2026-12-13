package org.batfish.starloom.edit;

import static com.google.common.base.Preconditions.checkArgument;

import java.util.ArrayList;
import java.util.Collections;
import java.util.List;
import java.util.Locale;
import java.util.Map;
import java.util.SortedMap;
import javax.annotation.Nonnull;
import javax.annotation.Nullable;
import org.batfish.datamodel.AclLine;
import org.batfish.datamodel.Configuration;
import org.batfish.datamodel.ExprAclLine;
import org.batfish.datamodel.IntegerSpace;
import org.batfish.datamodel.Interface;
import org.batfish.datamodel.IpAccessList;
import org.batfish.datamodel.IpProtocol;
import org.batfish.datamodel.LineAction;
import org.batfish.datamodel.Prefix;
import org.batfish.datamodel.SubRange;
import org.batfish.datamodel.Topology;
import org.batfish.datamodel.acl.AclLineMatchExpr;
import org.batfish.datamodel.acl.AclLineMatchExprs;
import org.batfish.starloom.model.StarLoomEdit;

/**
 * {@link EditApplier} for {@link StarLoomEdit.Domain#ACL}: creating {@link IpAccessList} objects,
 * attaching/detaching incoming and outgoing interface filters, and adding, deleting, or flipping
 * ACL lines.
 */
public final class AclEditApplier implements EditApplier {

  @Override
  @Nonnull
  public StarLoomEdit.Domain getDomain() {
    return StarLoomEdit.Domain.ACL;
  }

  @Override
  public boolean supports(@Nonnull StarLoomEdit.Kind kind) {
    return kind.getDomain() == StarLoomEdit.Domain.ACL;
  }

  @Override
  public void apply(
      @Nonnull SortedMap<String, Configuration> configs,
      @Nonnull Topology layer3Topology,
      @Nonnull StarLoomEdit edit) {
    Configuration config = configs.get(edit.getDevice());
    checkArgument(config != null, "Unknown device: %s", edit.getDevice());
    Map<String, String> p = edit.getParams();

    switch (edit.getKind()) {
      case CREATE_ACL:
        applyCreateAcl(config, edit.getTargetObject());
        break;
      case ATTACH_INTERFACE_ACL:
        applyAttachInterfaceAcl(
            config, edit.getTargetObject(), p.get("direction"), p.get("aclName"));
        break;
      case DETACH_INTERFACE_ACL:
        applyDetachInterfaceAcl(config, edit.getTargetObject(), p.get("direction"));
        break;
      case ADD_ACL_LINE:
        applyAddAclLine(config, edit.getTargetObject(), p);
        break;
      case DELETE_ACL_LINE:
        applyDeleteAclLine(config, edit.getTargetObject(), Integer.parseInt(p.get("index")));
        break;
      case FLIP_ACL_LINE:
        applyFlipAclLine(config, edit.getTargetObject(), Integer.parseInt(p.get("index")));
        break;
      default:
        throw new IllegalArgumentException("Unsupported ACL edit kind: " + edit.getKind());
    }
  }

  private static void applyCreateAcl(Configuration config, String aclName) {
    if (config.getIpAccessLists().containsKey(aclName)) {
      return;
    }
    IpAccessList acl =
        IpAccessList.builder()
            .setName(aclName)
            .setLines(Collections.emptyList())
            .setOwner(config)
            .build();
    config.getIpAccessLists().put(aclName, acl);
  }

  private static void applyAttachInterfaceAcl(
      Configuration config, String ifaceName, String direction, String aclName) {
    Interface iface = config.getAllInterfaces().get(ifaceName);
    checkArgument(iface != null, "Interface %s not found on %s", ifaceName, config.getHostname());
    IpAccessList acl = config.getIpAccessLists().get(aclName);
    checkArgument(acl != null, "ACL %s not found on %s", aclName, config.getHostname());
    String dir = direction.toLowerCase(Locale.ROOT);
    if ("in".equals(dir) || "incoming".equals(dir)) {
      iface.setIncomingFilter(acl);
    } else if ("out".equals(dir) || "outgoing".equals(dir)) {
      iface.setOutgoingFilter(acl);
    } else {
      throw new IllegalArgumentException("Unsupported ACL direction: " + direction);
    }
  }

  private static void applyDetachInterfaceAcl(
      Configuration config, String ifaceName, String direction) {
    Interface iface = config.getAllInterfaces().get(ifaceName);
    checkArgument(iface != null, "Interface %s not found on %s", ifaceName, config.getHostname());
    String dir = direction.toLowerCase(Locale.ROOT);
    if ("in".equals(dir) || "incoming".equals(dir)) {
      iface.setIncomingFilter(null);
    } else if ("out".equals(dir) || "outgoing".equals(dir)) {
      iface.setOutgoingFilter(null);
    } else {
      throw new IllegalArgumentException("Unsupported ACL direction: " + direction);
    }
  }

  private static void applyAddAclLine(Configuration config, String aclName, Map<String, String> p) {
    IpAccessList existing = requireAcl(config, aclName);
    LineAction action = LineAction.valueOf(p.get("action").trim().toUpperCase(Locale.ROOT));
    AclLineMatchExpr match =
        buildMatchExpr(
            p.get("srcPrefix"),
            p.get("dstPrefix"),
            p.get("ipProtocol"),
            p.get("srcPort"),
            p.get("dstPort"));
    String lineName =
        p.getOrDefault("name", "starloom_" + action + "_" + existing.getLines().size());
    ExprAclLine newLine =
        ExprAclLine.builder().setAction(action).setMatchCondition(match).setName(lineName).build();

    List<AclLine> lines = new ArrayList<>(existing.getLines());
    String indexStr = p.get("index");
    if (indexStr != null && !indexStr.trim().isEmpty()) {
      int idx = Integer.parseInt(indexStr.trim());
      checkArgument(
          idx >= 0 && idx <= lines.size(),
          "ACL line insertion index %s out of bounds for %s (size %s)",
          idx,
          aclName,
          lines.size());
      lines.add(idx, newLine);
    } else {
      lines.add(newLine);
    }
    replaceAclAndRebindInterfaces(config, existing, lines);
  }

  private static void applyDeleteAclLine(Configuration config, String aclName, int index) {
    IpAccessList existing = requireAcl(config, aclName);
    List<AclLine> lines = new ArrayList<>(existing.getLines());
    checkArgument(
        index >= 0 && index < lines.size(),
        "ACL line index %s out of bounds for %s (size %s)",
        index,
        aclName,
        lines.size());
    lines.remove(index);
    replaceAclAndRebindInterfaces(config, existing, lines);
  }

  private static void applyFlipAclLine(Configuration config, String aclName, int index) {
    IpAccessList existing = requireAcl(config, aclName);
    List<AclLine> lines = new ArrayList<>(existing.getLines());
    checkArgument(
        index >= 0 && index < lines.size(),
        "ACL line index %s out of bounds for %s (size %s)",
        index,
        aclName,
        lines.size());
    AclLine cur = lines.get(index);
    checkArgument(
        cur instanceof ExprAclLine, "ACL line %s in %s is not an ExprAclLine", index, aclName);
    ExprAclLine exprLine = (ExprAclLine) cur;
    LineAction flipped =
        exprLine.getAction() == LineAction.PERMIT ? LineAction.DENY : LineAction.PERMIT;
    ExprAclLine replacement =
        ExprAclLine.builder()
            .setAction(flipped)
            .setMatchCondition(exprLine.getMatchCondition())
            .setName(exprLine.getName())
            .build();
    lines.set(index, replacement);
    replaceAclAndRebindInterfaces(config, existing, lines);
  }

  private static void replaceAclAndRebindInterfaces(
      Configuration config, IpAccessList oldAcl, List<AclLine> updatedLines) {
    String aclName = oldAcl.getName();
    IpAccessList updated =
        IpAccessList.builder()
            .setName(aclName)
            .setLines(updatedLines)
            .setOwner(config)
            .setSourceName(oldAcl.getSourceName())
            .setSourceType(oldAcl.getSourceType())
            .build();
    config.getIpAccessLists().put(aclName, updated);
    for (Interface iface : config.getAllInterfaces().values()) {
      if (iface.getIncomingFilter() != null
          && aclName.equals(iface.getIncomingFilter().getName())) {
        iface.setIncomingFilter(updated);
      }
      if (iface.getOutgoingFilter() != null
          && aclName.equals(iface.getOutgoingFilter().getName())) {
        iface.setOutgoingFilter(updated);
      }
    }
  }

  /** Builds a Batfish {@link AclLineMatchExpr} from optional L3/L4 filter parameters. */
  public static AclLineMatchExpr buildMatchExpr(
      @Nullable String srcPrefix,
      @Nullable String dstPrefix,
      @Nullable String ipProtocol,
      @Nullable String srcPort,
      @Nullable String dstPort) {
    List<AclLineMatchExpr> parts = new ArrayList<>();
    if (srcPrefix != null && !srcPrefix.trim().isEmpty()) {
      parts.add(AclLineMatchExprs.matchSrc(Prefix.parse(srcPrefix.trim())));
    }
    if (dstPrefix != null && !dstPrefix.trim().isEmpty()) {
      parts.add(AclLineMatchExprs.matchDst(Prefix.parse(dstPrefix.trim())));
    }
    if (ipProtocol != null && !ipProtocol.trim().isEmpty()) {
      parts.add(AclLineMatchExprs.matchIpProtocol(parseIpProtocol(ipProtocol.trim())));
    }
    if (srcPort != null && !srcPort.trim().isEmpty()) {
      parts.add(AclLineMatchExprs.matchSrcPort(parsePortSpace(srcPort.trim())));
    }
    if (dstPort != null && !dstPort.trim().isEmpty()) {
      parts.add(AclLineMatchExprs.matchDstPort(parsePortSpace(dstPort.trim())));
    }
    if (parts.isEmpty()) {
      return AclLineMatchExprs.TRUE;
    }
    return parts.size() == 1 ? parts.get(0) : AclLineMatchExprs.and(parts);
  }

  private static IpProtocol parseIpProtocol(String raw) {
    try {
      return IpProtocol.fromNumber(Integer.parseInt(raw));
    } catch (NumberFormatException ignored) {
      return IpProtocol.valueOf(raw.toUpperCase(Locale.ROOT));
    }
  }

  private static IntegerSpace parsePortSpace(String raw) {
    IntegerSpace.Builder b = IntegerSpace.builder();
    for (String tok : raw.split(",")) {
      String t = tok.trim();
      if (t.isEmpty()) {
        continue;
      }
      int dash = t.indexOf('-');
      if (dash > 0) {
        int low = Integer.parseInt(t.substring(0, dash).trim());
        int high = Integer.parseInt(t.substring(dash + 1).trim());
        b.including(new SubRange(low, high));
      } else {
        int port = Integer.parseInt(t);
        b.including(SubRange.singleton(port));
      }
    }
    return b.build();
  }

  private static IpAccessList requireAcl(Configuration config, String aclName) {
    IpAccessList acl = config.getIpAccessLists().get(aclName);
    checkArgument(acl != null, "ACL %s not found on %s", aclName, config.getHostname());
    return acl;
  }
}
