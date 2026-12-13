package org.batfish.starloom.reactive;

import static java.util.Objects.requireNonNull;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableMap;
import com.google.common.collect.ImmutableSet;
import java.util.ArrayList;
import java.util.Collections;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import javax.annotation.Nonnull;
import javax.annotation.Nullable;
import org.batfish.datamodel.Configuration;
import org.batfish.datamodel.Edge;
import org.batfish.datamodel.Interface;
import org.batfish.datamodel.Prefix;
import org.batfish.datamodel.isis.IsisInterfaceSettings;
import org.batfish.starloom.model.PrefixTarget;
import org.batfish.starloom.model.ReactiveMessage.Option;
import org.batfish.starloom.model.ReactiveMessage.ReactiveQuery;
import org.batfish.starloom.model.StarLoomEdit;
import org.batfish.starloom.model.SymbolicConstraint;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintOp;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintValue;
import org.batfish.starloom.model.SymbolicConstraint.ObservationPoint;
import org.batfish.starloom.model.SymbolicConstraint.RouteField;
import org.batfish.starloom.reactive.ReactiveAnalysisSupport.NumericGoalKind;
import org.batfish.starloom.reactive.ReactiveAnalysisSupport.NumericSolution;
import org.batfish.starloom.reactive.ReactiveAnalysisSupport.PathCandidate;
import org.batfish.starloom.sim.ForwardingGraph;

/**
 * Pluggable IGP ({@code OSPF} and {@code IS-IS}) slice contributor supporting passive-interface
 * reachability recovery, waypoint cost steering, and ECMP metric equalization with minimal symbolic
 * {@code RelativeFieldRef} upstream metric assumptions.
 */
public final class IgpRepairContributor implements ReactiveRepairContributor {

  @Override
  @Nonnull
  public String getName() {
    return "igp";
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
      proposeOspfUnpassive(device, vrf, memberPrefix, goal, ctx, outOptions);
      return;
    }

    ForwardingGraph graph = ctx.getSnapshot().getForwardingGraphs(vrf).get(memberPrefix);
    if (graph == null) {
      return;
    }

    if (field == RouteField.WAYPOINT_ALL_PATHS && isBooleanTrue(op, rhs)) {
      String waypoint = requireNonNull(goal.getLhs().getQualifier(), "waypoint");
      proposeIgpWaypoint(device, vrf, memberPrefix, graph, waypoint, goal, ctx, outOptions);
    } else if (field == RouteField.LOAD_BALANCING_MATCH && isBooleanTrue(op, rhs)) {
      int k = Integer.parseInt(requireNonNull(goal.getLhs().getQualifier(), "k").trim());
      proposeIgpEcmp(device, vrf, memberPrefix, graph, k, goal, ctx, outOptions);
    } else if (field == RouteField.NEXT_HOP_COUNT
        && (op == ConstraintOp.EQ || op == ConstraintOp.GE)
        && rhs.getKind() == ConstraintValue.Kind.LONG) {
      proposeIgpEcmp(
          device, vrf, memberPrefix, graph, rhs.getLongValue().intValue(), goal, ctx, outOptions);
    } else if (field == RouteField.NEXT_HOPS
        && (op == ConstraintOp.EQ
            || op == ConstraintOp.CONTAINS_ALL
            || op == ConstraintOp.CONTAINS)) {
      Set<String> desiredPeers =
          op == ConstraintOp.CONTAINS ? ImmutableSet.of(rhs.getStringValue()) : rhs.getStringSet();
      proposeIgpNextHops(device, vrf, memberPrefix, graph, desiredPeers, goal, ctx, outOptions);
    }
  }

  /** Proposes disabling OSPF passive mode on local or directly adjacent peer links. */
  private void proposeOspfUnpassive(
      String device,
      String vrf,
      Prefix prefix,
      SymbolicConstraint goal,
      ReactiveContext ctx,
      Map<String, Option> outOptions) {
    Configuration devCfg = ctx.getSnapshot().getConfigurations().get(device);
    if (devCfg == null) {
      return;
    }
    for (Edge e : ctx.getSnapshot().getLayer3Topology().getEdges()) {
      if (!device.equals(e.getNode1())) {
        continue;
      }
      Interface local = devCfg.getAllInterfaces(vrf).get(e.getInt1());
      Configuration nbrCfg = ctx.getSnapshot().getConfigurations().get(e.getNode2());
      Interface remote = nbrCfg == null ? null : nbrCfg.getAllInterfaces(vrf).get(e.getInt2());
      if (local == null || remote == null || !local.getActive() || !remote.getActive()) {
        continue;
      }
      boolean localPassive = isOspfPassive(local);
      boolean remotePassive = isOspfPassive(remote);
      if (!localPassive && !remotePassive) {
        continue;
      }
      List<StarLoomEdit> edits = new ArrayList<>();
      Set<String> objs = new LinkedHashSet<>();
      if (localPassive) {
        edits.add(
            new StarLoomEdit(
                StarLoomEdit.Kind.SET_OSPF_PASSIVE,
                device,
                local.getName(),
                ImmutableMap.of("passive", "false"),
                "disable OSPF passive on " + device + ":" + local.getName()));
        objs.add(ReactiveContext.objectId(device, "interface", local.getName()));
      }
      if (remotePassive) {
        edits.add(
            new StarLoomEdit(
                StarLoomEdit.Kind.SET_OSPF_PASSIVE,
                e.getNode2(),
                remote.getName(),
                ImmutableMap.of("passive", "false"),
                "disable OSPF passive on " + e.getNode2() + ":" + remote.getName()));
        objs.add(ReactiveContext.objectId(e.getNode2(), "interface", remote.getName()));
      }
      SymbolicConstraint peerAssume =
          new SymbolicConstraint(
              ObservationPoint.bestRoute(
                  vrf, e.getNode2(), PrefixTarget.of(prefix), RouteField.PRESENT),
              ConstraintOp.EQ,
              ConstraintValue.ofBool(true));
      ctx.recordOption(
          outOptions,
          new Option(
              ctx.nextTrialId("ospf_unpassive"),
              ImmutableList.of(peerAssume),
              ImmutableList.of(goal),
              edits,
              objs,
              objs,
              ImmutableList.of()));
    }
  }

  private void proposeIgpWaypoint(
      String device,
      String vrf,
      Prefix prefix,
      ForwardingGraph graph,
      String waypoint,
      SymbolicConstraint goal,
      ReactiveContext ctx,
      Map<String, Option> outOptions) {
    List<PathCandidate> candidates = new ArrayList<>();
    Map<String, String> ifaceProto = new LinkedHashMap<>();
    Map<String, String> ifacePeer = new LinkedHashMap<>();
    Set<String> wpIfaces = new LinkedHashSet<>();
    collectIgpCandidates(
        device, vrf, prefix, graph, waypoint, ctx, candidates, ifaceProto, ifacePeer, wpIfaces);
    if (candidates.size() < 2 || wpIfaces.isEmpty() || wpIfaces.size() == candidates.size()) {
      return;
    }
    emitIgpSolutions(
        device,
        vrf,
        prefix,
        candidates,
        ifaceProto,
        ifacePeer,
        NumericGoalKind.PREFER_IGP_COST,
        wpIfaces,
        goal,
        ctx,
        outOptions);
  }

  private void proposeIgpEcmp(
      String device,
      String vrf,
      Prefix prefix,
      ForwardingGraph graph,
      int targetK,
      SymbolicConstraint goal,
      ReactiveContext ctx,
      Map<String, Option> outOptions) {
    List<PathCandidate> candidates = new ArrayList<>();
    Map<String, String> ifaceProto = new LinkedHashMap<>();
    Map<String, String> ifacePeer = new LinkedHashMap<>();
    collectIgpCandidates(
        device,
        vrf,
        prefix,
        graph,
        null,
        ctx,
        candidates,
        ifaceProto,
        ifacePeer,
        new LinkedHashSet<>());
    if (candidates.size() < targetK) {
      return;
    }
    List<String> ids = new ArrayList<>();
    for (PathCandidate c : candidates) {
      ids.add(c.getId());
    }
    Collections.sort(ids);
    for (Set<String> subset : ReactiveContext.chooseSubsets(ids, targetK)) {
      emitIgpSolutions(
          device,
          vrf,
          prefix,
          candidates,
          ifaceProto,
          ifacePeer,
          NumericGoalKind.EQUALIZE_IGP_COST,
          subset,
          goal,
          ctx,
          outOptions);
    }
  }

  private void proposeIgpNextHops(
      String device,
      String vrf,
      Prefix prefix,
      ForwardingGraph graph,
      Set<String> desiredPeers,
      SymbolicConstraint goal,
      ReactiveContext ctx,
      Map<String, Option> outOptions) {
    List<PathCandidate> candidates = new ArrayList<>();
    Map<String, String> ifaceProto = new LinkedHashMap<>();
    Map<String, String> ifacePeer = new LinkedHashMap<>();
    collectIgpCandidates(
        device,
        vrf,
        prefix,
        graph,
        null,
        ctx,
        candidates,
        ifaceProto,
        ifacePeer,
        new LinkedHashSet<>());
    Set<String> targetIfaces = new LinkedHashSet<>();
    for (Map.Entry<String, String> e : ifacePeer.entrySet()) {
      if (desiredPeers.contains(e.getValue())) {
        targetIfaces.add(e.getKey());
      }
    }
    if (targetIfaces.isEmpty() || candidates.size() < 2) {
      return;
    }
    NumericGoalKind kind =
        targetIfaces.size() > 1
            ? NumericGoalKind.EQUALIZE_IGP_COST
            : NumericGoalKind.PREFER_IGP_COST;
    emitIgpSolutions(
        device,
        vrf,
        prefix,
        candidates,
        ifaceProto,
        ifacePeer,
        kind,
        targetIfaces,
        goal,
        ctx,
        outOptions);
  }

  private void collectIgpCandidates(
      String device,
      String vrf,
      Prefix prefix,
      ForwardingGraph graph,
      @Nullable String waypoint,
      ReactiveContext ctx,
      List<PathCandidate> candidates,
      Map<String, String> ifaceProto,
      Map<String, String> ifacePeer,
      Set<String> wpIfaces) {
    Configuration cfg = ctx.getSnapshot().getConfigurations().get(device);
    if (cfg == null) {
      return;
    }
    for (Interface iface : cfg.getAllInterfaces(vrf).values()) {
      if (!iface.getActive()) {
        continue;
      }
      String peer = ctx.findSingleL3Peer(device, iface.getName());
      if (peer == null || !graph.getReachableNodes().contains(peer)) {
        continue;
      }
      Long localCost = null;
      String proto = null;
      if (iface.getOspfSettings() != null
          && iface.getOspfSettings().getEnabled()
          && !Boolean.TRUE.equals(iface.getOspfSettings().getPassive())) {
        Integer c = iface.getOspfSettings().getCost();
        localCost = c == null ? 1L : c.longValue();
        proto = "ospf";
      } else if (iface.getIsis() != null) {
        IsisInterfaceSettings isis = iface.getIsis();
        if (isis.getLevel1() != null && isis.getLevel1().getCost() != null) {
          localCost = isis.getLevel1().getCost();
          proto = "isis";
        } else if (isis.getLevel2() != null && isis.getLevel2().getCost() != null) {
          localCost = isis.getLevel2().getCost();
          proto = "isis";
        }
      }
      if (localCost == null) {
        continue;
      }
      long peerMetric = ctx.readPeerRibMetric(peer, vrf, prefix);
      candidates.add(
          new PathCandidate(
              iface.getName(), 0L, 0, 100L, 0L, localCost, peerMetric, false, false, true));
      ifaceProto.put(iface.getName(), proto);
      ifacePeer.put(iface.getName(), peer);
      if (waypoint != null && ctx.peerReachesViaWaypoint(graph, peer, waypoint)) {
        wpIfaces.add(iface.getName());
      }
    }
  }

  private void emitIgpSolutions(
      String device,
      String vrf,
      Prefix prefix,
      List<PathCandidate> candidates,
      Map<String, String> ifaceProto,
      Map<String, String> ifacePeer,
      NumericGoalKind kind,
      Set<String> targetIfaces,
      SymbolicConstraint goal,
      ReactiveContext ctx,
      Map<String, Option> outOptions) {
    List<NumericSolution> sols =
        ReactiveAnalysisSupport.solveNumericPreferences(candidates, kind, targetIfaces, null);
    Map<String, PathCandidate> byId = new LinkedHashMap<>();
    for (PathCandidate c : candidates) {
      byId.put(c.getId(), c);
    }

    for (NumericSolution sol : sols) {
      if (sol.getIgpLocalCosts().isEmpty()) {
        continue;
      }
      List<StarLoomEdit> edits = new ArrayList<>();
      Set<String> objs = new LinkedHashSet<>();
      Map<String, Long> effectiveLocalCost = new LinkedHashMap<>();
      for (PathCandidate c : candidates) {
        long cost = sol.getIgpLocalCosts().getOrDefault(c.getId(), c.getBaseIgpLocalCost());
        effectiveLocalCost.put(c.getId(), cost);
      }

      for (Map.Entry<String, Long> e : sol.getIgpLocalCosts().entrySet()) {
        String ifaceName = e.getKey();
        long newCost = e.getValue();
        String proto = ifaceProto.get(ifaceName);
        if ("ospf".equals(proto)) {
          edits.add(
              new StarLoomEdit(
                  StarLoomEdit.Kind.SET_OSPF_COST,
                  device,
                  ifaceName,
                  ImmutableMap.of("cost", Long.toString(newCost)),
                  "set OSPF cost=" + newCost + " on " + device + ":" + ifaceName));
        } else {
          edits.add(
              new StarLoomEdit(
                  StarLoomEdit.Kind.SET_ISIS_METRIC,
                  device,
                  ifaceName,
                  ImmutableMap.of("level", "both", "metric", Long.toString(newCost)),
                  "set IS-IS metric=" + newCost + " on " + device + ":" + ifaceName));
        }
        objs.add(ReactiveContext.objectId(device, "interface", ifaceName));
      }

      // Build minimal sufficient symbolic assumptions on upstream peers' metrics.
      Set<SymbolicConstraint> assumes =
          buildSymbolicIgpAssumptions(
              vrf, prefix, kind, targetIfaces, byId, ifacePeer, effectiveLocalCost);

      ctx.recordOption(
          outOptions,
          new Option(
              ctx.nextTrialId("igp_cost"),
              assumes,
              ImmutableList.of(goal),
              edits,
              objs,
              objs,
              ImmutableList.of()));
    }
  }

  private static Set<SymbolicConstraint> buildSymbolicIgpAssumptions(
      String vrf,
      Prefix prefix,
      NumericGoalKind kind,
      Set<String> targetIfaces,
      Map<String, PathCandidate> byId,
      Map<String, String> ifacePeer,
      Map<String, Long> effectiveLocalCost) {
    Set<SymbolicConstraint> assumes = new LinkedHashSet<>();
    PrefixTarget pt = PrefixTarget.of(prefix);
    List<String> sortedTargets = new ArrayList<>(targetIfaces);
    Collections.sort(sortedTargets);
    String anchorIface = sortedTargets.get(0);
    String anchorPeer = ifacePeer.get(anchorIface);
    long anchorCost = effectiveLocalCost.get(anchorIface);

    for (String tIface : sortedTargets) {
      String peer = ifacePeer.get(tIface);
      assumes.add(
          new SymbolicConstraint(
              ObservationPoint.bestRoute(vrf, peer, pt, RouteField.PRESENT),
              ConstraintOp.EQ,
              ConstraintValue.ofBool(true)));
      if (kind == NumericGoalKind.EQUALIZE_IGP_COST && !tIface.equals(anchorIface)) {
        // peer.metric + cost(tIface) == anchorPeer.metric + cost(anchorIface)
        long offset = anchorCost - effectiveLocalCost.get(tIface);
        assumes.add(
            new SymbolicConstraint(
                ObservationPoint.bestRoute(vrf, peer, pt, RouteField.METRIC),
                ConstraintOp.EQ,
                ConstraintValue.relativeRef(
                    ObservationPoint.bestRoute(vrf, anchorPeer, pt, RouteField.METRIC), offset)));
      }
    }

    // For every non-target peer, require strictly higher total IGP cost.
    for (String otherIface : byId.keySet()) {
      if (targetIfaces.contains(otherIface)) {
        continue;
      }
      String otherPeer = ifacePeer.get(otherIface);
      long otherCost = effectiveLocalCost.get(otherIface);
      for (String tIface : sortedTargets) {
        String tPeer = ifacePeer.get(tIface);
        long tCost = effectiveLocalCost.get(tIface);
        // tPeer.metric + tCost < otherPeer.metric + otherCost
        long offset = otherCost - tCost;
        assumes.add(
            new SymbolicConstraint(
                ObservationPoint.bestRoute(vrf, tPeer, pt, RouteField.METRIC),
                ConstraintOp.LT,
                ConstraintValue.relativeRef(
                    ObservationPoint.bestRoute(vrf, otherPeer, pt, RouteField.METRIC), offset)));
      }
    }
    return assumes;
  }

  private static boolean isOspfPassive(Interface iface) {
    return iface.getOspfSettings() != null
        && iface.getOspfSettings().getEnabled()
        && Boolean.TRUE.equals(iface.getOspfSettings().getPassive());
  }

  private static boolean isBooleanTrue(ConstraintOp op, ConstraintValue rhs) {
    return rhs.getKind() == ConstraintValue.Kind.BOOLEAN
        && ((op == ConstraintOp.EQ && Boolean.TRUE.equals(rhs.getBoolValue()))
            || (op == ConstraintOp.NE && Boolean.FALSE.equals(rhs.getBoolValue())));
  }
}
