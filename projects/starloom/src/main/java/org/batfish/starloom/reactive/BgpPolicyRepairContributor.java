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
import java.util.Locale;
import java.util.Map;
import java.util.Set;
import java.util.TreeSet;
import javax.annotation.Nonnull;
import javax.annotation.Nullable;
import org.batfish.datamodel.BgpActivePeerConfig;
import org.batfish.datamodel.Bgpv4Route;
import org.batfish.datamodel.Configuration;
import org.batfish.datamodel.Ip;
import org.batfish.datamodel.LineAction;
import org.batfish.datamodel.Prefix;
import org.batfish.datamodel.RouteFilterList;
import org.batfish.datamodel.RoutingProtocol;
import org.batfish.datamodel.bgp.community.StandardCommunity;
import org.batfish.datamodel.routing_policy.RoutingPolicy;
import org.batfish.starloom.edit.PolicyEditApplier;
import org.batfish.starloom.edit.PolicyEditApplier.ClauseView;
import org.batfish.starloom.model.NetworkIntent;
import org.batfish.starloom.model.PrefixTarget;
import org.batfish.starloom.model.ReactiveMessage.MessageScope;
import org.batfish.starloom.model.ReactiveMessage.Option;
import org.batfish.starloom.model.ReactiveMessage.ReactiveQuery;
import org.batfish.starloom.model.ReactiveMessage.ReactiveReply;
import org.batfish.starloom.model.ReactiveMessage.ReplyStatus;
import org.batfish.starloom.model.StarLoomEdit;
import org.batfish.starloom.model.SymbolicConstraint;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintOp;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintValue;
import org.batfish.starloom.model.SymbolicConstraint.ObservationPoint;
import org.batfish.starloom.model.SymbolicConstraint.RouteField;
import org.batfish.starloom.reactive.ReactiveAnalysisSupport.BindingRequirement;
import org.batfish.starloom.reactive.ReactiveAnalysisSupport.NumericGoalKind;
import org.batfish.starloom.reactive.ReactiveAnalysisSupport.NumericSolution;
import org.batfish.starloom.reactive.ReactiveAnalysisSupport.PathCandidate;
import org.batfish.starloom.reactive.ReactiveAnalysisSupport.SharedObjectVerdict;
import org.batfish.starloom.sim.ForwardingGraph;
import org.batfish.starloom.sim.PolicySliceInspector;
import org.batfish.starloom.sim.PolicySliceInspector.CheckedPrefixList;
import org.batfish.starloom.sim.PolicySliceInspector.ClauseTrace;

/**
 * Pluggable {@code BGP} + {@code POLICY} slice contributor operating strictly on SpecLens router
 * slice boundaries ({@code Slice(R) = peers' export policies U R's local config excluding R's
 * export}).
 *
 * <p>Synthesizes minimal, sufficient, parameterized symbolic assumptions ({@code A_R}) using {@code
 * RelativeFieldRef} constraints for ECMP and waypoint route selection, enforces shared-object
 * conflict protection via rebinding/splitting, propagates upstream {@code REQUEST} queries across
 * active peers, and initiates cross-protocol recursive {@code REQUEST}s when an iBGP route's
 * next-hop IP lacks underlay reachability.
 */
public final class BgpPolicyRepairContributor implements ReactiveRepairContributor {

  @Override
  @Nonnull
  public String getName() {
    return "bgp_policy";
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

    if (field == RouteField.PRESENT) {
      if (isBooleanTrue(op, rhs)) {
        proposeReachability(query, device, vrf, memberPrefix, goal, ctx, messenger, outOptions);
      } else if (isBooleanFalse(op, rhs)) {
        proposeBlocking(query, device, vrf, memberPrefix, goal, ctx, messenger, outOptions);
      }
    } else if (field == RouteField.WAYPOINT_ALL_PATHS) {
      String waypoint = requireNonNull(goal.getLhs().getQualifier(), "waypoint");
      if (isBooleanTrue(op, rhs)) {
        proposeWaypoint(
            query, device, vrf, memberPrefix, waypoint, goal, ctx, messenger, outOptions);
      } else if (isBooleanFalse(op, rhs)) {
        proposeBlocking(query, device, vrf, memberPrefix, goal, ctx, messenger, outOptions);
      }
    } else if (field == RouteField.LOAD_BALANCING_MATCH || field == RouteField.NEXT_HOP_COUNT) {
      proposeLoadBalancing(query, device, vrf, memberPrefix, goal, ctx, messenger, outOptions);
    } else if (field == RouteField.NEXT_HOPS) {
      proposeNextHops(query, device, vrf, memberPrefix, goal, ctx, messenger, outOptions);
    } else if (field == RouteField.AS_PATH_LEN
        || field == RouteField.LOCAL_PREF
        || field == RouteField.MED
        || field == RouteField.COMMUNITIES) {
      proposeRouteAttributes(query, device, vrf, memberPrefix, goal, ctx, messenger, outOptions);
    }
  }

  private void proposeReachability(
      ReactiveQuery query,
      String device,
      String vrf,
      Prefix prefix,
      SymbolicConstraint goal,
      ReactiveContext ctx,
      ReactiveMessenger messenger,
      Map<String, Option> outOptions) {
    // 1. Local BGP network origination when device owns a backing connected prefix.
    if (Configuration.DEFAULT_VRF_NAME.equals(vrf)
        && ctx.getInspector().getBackingConnectedPrefixes(device).containsKey(prefix)
        && !ctx.getInspector().hasBgpOrigination(device, prefix)
        && ctx.hasBgpProcess(device, vrf)) {
      StarLoomEdit orig =
          new StarLoomEdit(
              StarLoomEdit.Kind.ADD_BGP_NETWORK,
              device,
              "bgp",
              ImmutableMap.of("prefix", prefix.toString()),
              "originate " + prefix + " in BGP on " + device);
      String bgpObj = ReactiveContext.objectId(device, "bgp", vrf);
      ctx.recordOption(
          outOptions,
          new Option(
              ctx.nextTrialId("orig_local"),
              ImmutableList.of(),
              ImmutableList.of(goal),
              ImmutableList.of(orig),
              ImmutableList.of(bgpObj),
              ImmutableList.of(bgpObj),
              ImmutableList.of()));
    }

    // 2. Cross-protocol check: if an imported iBGP route exists whose next-hop IP is unreachable in
    // device's FIB, dispatch a recursive REQUEST for nextHopIp/32 (IGP/Static underlay recovery).
    proposeCrossProtocolIbgpNextHopRecovery(
        query, device, vrf, prefix, goal, ctx, messenger, outOptions);

    // 3. Active BGP peers: unblock export/import inside Slice(device), originate on peer if peer
    // holds a backing connected route, or dispatch recursive REQUEST upstream.
    Long localAsn = ctx.getInspector().getDeviceAsn(device);
    for (String peer : ctx.getInspector().getActivePeerDevices(device)) {
      Bgpv4Route peerBest = ctx.getInspector().getBgpBest(peer, prefix);
      if (peerBest != null) {
        if (localAsn != null && PolicySliceInspector.containsAsn(peerBest.getAsPath(), localAsn)) {
          continue;
        }
        SymbolicConstraint peerPresent =
            new SymbolicConstraint(
                ObservationPoint.bestRoute(vrf, peer, PrefixTarget.of(prefix), RouteField.PRESENT),
                ConstraintOp.EQ,
                ConstraintValue.ofBool(true));

        ClauseTrace expTrace = ctx.getInspector().getExportTrace(peer, device, prefix);
        if (expTrace != null && !expTrace.accepted) {
          proposeUnblockPolicyEdits(
              peer, device, "out", expTrace, prefix, peerPresent, goal, ctx, outOptions);
        }
        ClauseTrace impTrace = ctx.getInspector().getImportTrace(device, peer, prefix);
        if (impTrace != null && !impTrace.accepted) {
          proposeUnblockPolicyEdits(
              device, peer, "in", impTrace, prefix, peerPresent, goal, ctx, outOptions);
        }
      } else if (Configuration.DEFAULT_VRF_NAME.equals(vrf)
          && ctx.getInspector().getBackingConnectedPrefixes(peer).containsKey(prefix)
          && !ctx.getInspector().hasBgpOrigination(peer, prefix)
          && ctx.hasBgpProcess(peer, vrf)) {
        StarLoomEdit peerOrig =
            new StarLoomEdit(
                StarLoomEdit.Kind.ADD_BGP_NETWORK,
                peer,
                "bgp",
                ImmutableMap.of("prefix", prefix.toString()),
                "originate " + prefix + " in BGP on " + peer);
        Set<SymbolicConstraint> connectedAssume =
            ImmutableSet.of(
                new SymbolicConstraint(
                    ObservationPoint.bestRoute(
                        vrf, peer, PrefixTarget.of(prefix), RouteField.PRESENT),
                    ConstraintOp.EQ,
                    ConstraintValue.ofBool(true)),
                new SymbolicConstraint(
                    ObservationPoint.bestRoute(
                        vrf, peer, PrefixTarget.of(prefix), RouteField.PROTOCOL),
                    ConstraintOp.EQ,
                    ConstraintValue.ofProtocol(RoutingProtocol.CONNECTED)));
        String bgpObj = ReactiveContext.objectId(peer, "bgp", vrf);
        ctx.recordOption(
            outOptions,
            new Option(
                ctx.nextTrialId("orig_peer"),
                connectedAssume,
                ImmutableList.of(goal),
                ImmutableList.of(peerOrig),
                ImmutableList.of(bgpObj),
                ImmutableList.of(bgpObj),
                ImmutableList.of()));
      } else {
        // Recursive upstream REQUEST asking peer for peer.best[prefix].present == true.
        SymbolicConstraint peerNeed =
            new SymbolicConstraint(
                ObservationPoint.bestRoute(vrf, peer, PrefixTarget.of(prefix), RouteField.PRESENT),
                ConstraintOp.EQ,
                ConstraintValue.ofBool(true));
        ReactiveQuery subReq =
            ReactiveQuery.request(
                messenger.nextQueryId(),
                query.getBranchId(),
                device,
                peer,
                new MessageScope(
                    vrf,
                    query.getScope().getAddressFamily(),
                    ImmutableList.of(PrefixTarget.of(prefix))),
                ImmutableList.of(peerNeed),
                query.getHopDepth() + 1);
        ReactiveReply subReply = messenger.dispatch(subReq);
        if (subReply.getStatus() == ReplyStatus.CONDITIONAL) {
          for (Option subOpt : subReply.getOptions()) {
            Set<SymbolicConstraint> assumes = new LinkedHashSet<>(subOpt.getAssume());
            assumes.add(peerNeed);
            ctx.recordOption(
                outOptions,
                new Option(
                    ctx.nextTrialId("upstream_req"),
                    assumes,
                    ImmutableList.of(goal),
                    subOpt.getEdits(),
                    subOpt.getReadObjects(),
                    subOpt.getWrittenObjects(),
                    subOpt.getResidualViolations()));
          }
        }
      }
    }
  }

  /**
   * Cross-protocol causal handoff: if an iBGP peer imports {@code prefix} with an unreachable
   * {@code nextHopIp}, issue a recursive {@code REQUEST} on {@code nextHopIp/32} so IGP or Static
   * contributors can repair underlay reachability.
   */
  private void proposeCrossProtocolIbgpNextHopRecovery(
      ReactiveQuery query,
      String device,
      String vrf,
      Prefix prefix,
      SymbolicConstraint goal,
      ReactiveContext ctx,
      ReactiveMessenger messenger,
      Map<String, Option> outOptions) {
    Map<String, Bgpv4Route> imported = ctx.getInspector().getImportedRoutes(device, prefix);
    if (imported.isEmpty()) {
      return;
    }
    for (Map.Entry<String, Bgpv4Route> e : imported.entrySet()) {
      String peer = e.getKey();
      Bgpv4Route route = e.getValue();
      if (route.getProtocol() != RoutingProtocol.IBGP) {
        continue;
      }
      Ip nhIp = route.getNextHopIp();
      if (nhIp == null || Ip.AUTO.equals(nhIp) || Ip.ZERO.equals(nhIp)) {
        continue;
      }
      Prefix nhPrefix = Prefix.create(nhIp, Prefix.MAX_PREFIX_LENGTH);
      if (nhPrefix.equals(prefix)) {
        continue;
      }
      SymbolicConstraint nhGoal =
          new SymbolicConstraint(
              ObservationPoint.forwarding(
                  vrf, device, PrefixTarget.of(nhPrefix), RouteField.PRESENT),
              ConstraintOp.EQ,
              ConstraintValue.ofBool(true));
      if (ctx.getEvaluator().evaluate(nhGoal)) {
        continue;
      }

      ReactiveQuery underlayReq =
          ReactiveQuery.request(
              messenger.nextQueryId(),
              query.getBranchId(),
              "ibgp_underlay:" + device,
              device,
              new MessageScope(
                  vrf,
                  query.getScope().getAddressFamily(),
                  ImmutableList.of(PrefixTarget.of(nhPrefix))),
              ImmutableList.of(nhGoal),
              query.getHopDepth() + 1);
      ReactiveReply underlayReply = messenger.dispatch(underlayReq);
      if (underlayReply.getStatus() == ReplyStatus.CONDITIONAL) {
        SymbolicConstraint peerPresent =
            new SymbolicConstraint(
                ObservationPoint.bestRoute(vrf, peer, PrefixTarget.of(prefix), RouteField.PRESENT),
                ConstraintOp.EQ,
                ConstraintValue.ofBool(true));
        for (Option uOpt : underlayReply.getOptions()) {
          Set<SymbolicConstraint> assumes = new LinkedHashSet<>(uOpt.getAssume());
          assumes.add(peerPresent);
          assumes.add(nhGoal);
          ctx.recordOption(
              outOptions,
              new Option(
                  ctx.nextTrialId("ibgp_underlay"),
                  assumes,
                  ImmutableList.of(goal),
                  uOpt.getEdits(),
                  uOpt.getReadObjects(),
                  uOpt.getWrittenObjects(),
                  uOpt.getResidualViolations()));
        }
      }
    }
  }

  private void proposeBlocking(
      ReactiveQuery query,
      String device,
      String vrf,
      Prefix prefix,
      SymbolicConstraint goal,
      ReactiveContext ctx,
      ReactiveMessenger messenger,
      Map<String, Option> outOptions) {
    Map<String, Bgpv4Route> imported = ctx.getInspector().getImportedRoutes(device, prefix);
    for (String peer : imported.keySet()) {
      proposeDenyPeerPrefix(device, peer, "in", vrf, prefix, goal, ctx, outOptions);
      proposeDenyPeerPrefix(peer, device, "out", vrf, prefix, goal, ctx, outOptions);
    }
    for (String peer : imported.keySet()) {
      if (ctx.hasIntactReachabilityOn(peer, vrf, prefix)) {
        continue;
      }
      SymbolicConstraint peerBlock =
          new SymbolicConstraint(
              ObservationPoint.bestRoute(vrf, peer, PrefixTarget.of(prefix), RouteField.PRESENT),
              ConstraintOp.EQ,
              ConstraintValue.ofBool(false));
      ReactiveQuery subReq =
          ReactiveQuery.request(
              messenger.nextQueryId(),
              query.getBranchId(),
              device,
              peer,
              new MessageScope(
                  vrf,
                  query.getScope().getAddressFamily(),
                  ImmutableList.of(PrefixTarget.of(prefix))),
              ImmutableList.of(peerBlock),
              query.getHopDepth() + 1);
      ReactiveReply subReply = messenger.dispatch(subReq);
      if (subReply.getStatus() == ReplyStatus.CONDITIONAL) {
        for (Option subOpt : subReply.getOptions()) {
          Set<SymbolicConstraint> assumes = new LinkedHashSet<>(subOpt.getAssume());
          assumes.add(peerBlock);
          ctx.recordOption(
              outOptions,
              new Option(
                  ctx.nextTrialId("upstream_block"),
                  assumes,
                  ImmutableList.of(goal),
                  subOpt.getEdits(),
                  subOpt.getReadObjects(),
                  subOpt.getWrittenObjects(),
                  subOpt.getResidualViolations()));
        }
      }
    }
  }

  private void proposeWaypoint(
      ReactiveQuery query,
      String device,
      String vrf,
      Prefix prefix,
      String waypoint,
      SymbolicConstraint goal,
      ReactiveContext ctx,
      ReactiveMessenger messenger,
      Map<String, Option> outOptions) {
    ForwardingGraph graph = ctx.getSnapshot().getForwardingGraphs(vrf).get(prefix);
    boolean reachable = graph != null && graph.getReachableNodes().contains(device);
    if (!reachable) {
      proposeReachability(query, device, vrf, prefix, goal, ctx, messenger, outOptions);
      return;
    }

    Map<String, Bgpv4Route> imported = ctx.getInspector().getImportedRoutes(device, prefix);
    Set<String> wpPeers = new LinkedHashSet<>();
    Set<String> bypassPeers = new LinkedHashSet<>();
    for (String peer : imported.keySet()) {
      if (ctx.peerReachesViaWaypoint(graph, peer, waypoint)) {
        wpPeers.add(peer);
      } else {
        bypassPeers.add(peer);
      }
    }

    if (!wpPeers.isEmpty() && !bypassPeers.isEmpty()) {
      proposeBgpPreferenceOptions(
          device,
          vrf,
          prefix,
          imported,
          NumericGoalKind.PREFER_BGP_AS_PATH,
          wpPeers,
          null,
          goal,
          ctx,
          outOptions);
      proposeBgpPreferenceOptions(
          device,
          vrf,
          prefix,
          imported,
          NumericGoalKind.PREFER_BGP_LOCAL_PREF,
          wpPeers,
          null,
          goal,
          ctx,
          outOptions);
      for (String bp : bypassPeers) {
        proposeDenyPeerPrefix(device, bp, "in", vrf, prefix, goal, ctx, outOptions);
        proposeDenyPeerPrefix(bp, device, "out", vrf, prefix, goal, ctx, outOptions);
      }
    }

    if (wpPeers.isEmpty()) {
      proposeReachability(query, device, vrf, prefix, goal, ctx, messenger, outOptions);
    }
  }

  private void proposeLoadBalancing(
      ReactiveQuery query,
      String device,
      String vrf,
      Prefix prefix,
      SymbolicConstraint goal,
      ReactiveContext ctx,
      ReactiveMessenger messenger,
      Map<String, Option> outOptions) {
    int targetK;
    boolean wantExactK;
    if (goal.getLhs().getField() == RouteField.LOAD_BALANCING_MATCH) {
      targetK = Integer.parseInt(requireNonNull(goal.getLhs().getQualifier(), "k").trim());
      wantExactK = isBooleanTrue(goal.getOp(), goal.getRhs());
    } else {
      if (goal.getRhs().getKind() != ConstraintValue.Kind.LONG) {
        return;
      }
      targetK = goal.getRhs().getLongValue().intValue();
      wantExactK = goal.getOp() == ConstraintOp.EQ || goal.getOp() == ConstraintOp.GE;
    }

    Map<String, Bgpv4Route> imported = ctx.getInspector().getImportedRoutes(device, prefix);
    if (!wantExactK) {
      for (String peer : imported.keySet()) {
        proposeBgpPreferenceOptions(
            device,
            vrf,
            prefix,
            imported,
            NumericGoalKind.PREFER_BGP_AS_PATH,
            ImmutableSet.of(peer),
            null,
            goal,
            ctx,
            outOptions);
        proposeDenyPeerPrefix(device, peer, "in", vrf, prefix, goal, ctx, outOptions);
      }
      return;
    }

    if (imported.size() >= targetK) {
      List<String> peers = new ArrayList<>(imported.keySet());
      Collections.sort(peers);
      for (Set<String> subset : ReactiveContext.chooseSubsets(peers, targetK)) {
        proposeBgpPreferenceOptions(
            device,
            vrf,
            prefix,
            imported,
            NumericGoalKind.EQUALIZE_BGP_AS_PATH,
            subset,
            null,
            goal,
            ctx,
            outOptions);
      }
    }
    if (imported.size() < targetK) {
      proposeReachability(query, device, vrf, prefix, goal, ctx, messenger, outOptions);
    }
  }

  private void proposeNextHops(
      ReactiveQuery query,
      String device,
      String vrf,
      Prefix prefix,
      SymbolicConstraint goal,
      ReactiveContext ctx,
      ReactiveMessenger messenger,
      Map<String, Option> outOptions) {
    ConstraintOp op = goal.getOp();
    Map<String, Bgpv4Route> imported = ctx.getInspector().getImportedRoutes(device, prefix);
    if (op == ConstraintOp.DISJOINT_FROM || op == ConstraintOp.NOT_CONTAINS) {
      Set<String> forbidden =
          op == ConstraintOp.NOT_CONTAINS
              ? ImmutableSet.of(goal.getRhs().getStringValue())
              : goal.getRhs().getStringSet();
      for (String bad : forbidden) {
        if (imported.containsKey(bad)) {
          proposeDenyPeerPrefix(device, bad, "in", vrf, prefix, goal, ctx, outOptions);
          proposeDenyPeerPrefix(bad, device, "out", vrf, prefix, goal, ctx, outOptions);
        }
      }
    } else if (op == ConstraintOp.EQ
        || op == ConstraintOp.CONTAINS_ALL
        || op == ConstraintOp.CONTAINS) {
      Set<String> desired =
          op == ConstraintOp.CONTAINS
              ? ImmutableSet.of(goal.getRhs().getStringValue())
              : goal.getRhs().getStringSet();
      if (!desired.isEmpty() && imported.keySet().containsAll(desired)) {
        NumericGoalKind kind =
            desired.size() > 1
                ? NumericGoalKind.EQUALIZE_BGP_AS_PATH
                : NumericGoalKind.PREFER_BGP_AS_PATH;
        proposeBgpPreferenceOptions(
            device, vrf, prefix, imported, kind, desired, null, goal, ctx, outOptions);
        if (desired.size() == 1) {
          proposeBgpPreferenceOptions(
              device,
              vrf,
              prefix,
              imported,
              NumericGoalKind.PREFER_BGP_LOCAL_PREF,
              desired,
              null,
              goal,
              ctx,
              outOptions);
        }
      } else {
        proposeReachability(query, device, vrf, prefix, goal, ctx, messenger, outOptions);
      }
    }
  }

  private void proposeRouteAttributes(
      ReactiveQuery query,
      String device,
      String vrf,
      Prefix prefix,
      SymbolicConstraint goal,
      ReactiveContext ctx,
      ReactiveMessenger messenger,
      Map<String, Option> outOptions) {
    Map<String, Bgpv4Route> imported = ctx.getInspector().getImportedRoutes(device, prefix);
    if (imported.isEmpty()) {
      proposeReachability(query, device, vrf, prefix, goal, ctx, messenger, outOptions);
      return;
    }

    RouteField field = goal.getLhs().getField();
    if (field == RouteField.COMMUNITIES
        && (goal.getOp() == ConstraintOp.CONTAINS || goal.getOp() == ConstraintOp.NOT_CONTAINS)) {
      StandardCommunity comm = requireNonNull(goal.getRhs().getCommunityValue(), "community");
      String attr = goal.getOp() == ConstraintOp.CONTAINS ? "addCommunity" : "deleteCommunity";
      for (String peer : imported.keySet()) {
        proposeSetPeerAttribute(
            peer, device, "out", vrf, prefix, attr, comm.toString(), goal, ctx, outOptions);
        proposeSetPeerAttribute(
            device, peer, "in", vrf, prefix, attr, comm.toString(), goal, ctx, outOptions);
      }
    } else if (field == RouteField.LOCAL_PREF
        && goal.getRhs().getKind() == ConstraintValue.Kind.LONG) {
      long targetLp = resolveTargetLong(goal.getOp(), goal.getRhs().getLongValue(), 10L);
      for (String peer : imported.keySet()) {
        proposeSetPeerAttribute(
            device,
            peer,
            "in",
            vrf,
            prefix,
            "localPref",
            Long.toString(targetLp),
            goal,
            ctx,
            outOptions);
      }
    } else if (field == RouteField.MED && goal.getRhs().getKind() == ConstraintValue.Kind.LONG) {
      long targetMed = resolveTargetLong(goal.getOp(), goal.getRhs().getLongValue(), 1L);
      for (String peer : imported.keySet()) {
        proposeSetPeerAttribute(
            peer,
            device,
            "out",
            vrf,
            prefix,
            "med",
            Long.toString(Math.max(0L, targetMed)),
            goal,
            ctx,
            outOptions);
      }
    } else if (field == RouteField.AS_PATH_LEN
        && goal.getRhs().getKind() == ConstraintValue.Kind.LONG) {
      long targetLen = resolveTargetLong(goal.getOp(), goal.getRhs().getLongValue(), 1L);
      for (String peer : imported.keySet()) {
        proposeBgpPreferenceOptions(
            device,
            vrf,
            prefix,
            imported,
            NumericGoalKind.EXACT_BGP_AS_PATH,
            ImmutableSet.of(peer),
            targetLen,
            goal,
            ctx,
            outOptions);
      }
    }
  }

  /**
   * Solves BGP preference knobs with pure-Java minimum-change family enumeration and synthesizes
   * minimal sufficient symbolic {@code A_R} assumptions using {@code RelativeFieldRef}.
   */
  private void proposeBgpPreferenceOptions(
      String device,
      String vrf,
      Prefix prefix,
      Map<String, Bgpv4Route> imported,
      NumericGoalKind goalKind,
      Set<String> targetPeers,
      @Nullable Long exactVal,
      SymbolicConstraint goal,
      ReactiveContext ctx,
      Map<String, Option> outOptions) {
    List<PathCandidate> candidates = new ArrayList<>();
    Map<String, ClauseTrace> exportTraces = new LinkedHashMap<>();
    Map<String, ClauseTrace> importTraces = new LinkedHashMap<>();
    Map<String, Integer> basePrepends = new LinkedHashMap<>();
    Map<String, Boolean> peerIsIbgp = new LinkedHashMap<>();

    List<String> sortedPeers = new ArrayList<>(imported.keySet());
    Collections.sort(sortedPeers);
    for (String peer : sortedPeers) {
      Bgpv4Route r = imported.get(peer);
      ClauseTrace expTrace = ctx.getInspector().getExportTrace(peer, device, prefix);
      ClauseTrace impTrace = ctx.getInspector().getImportTrace(device, peer, prefix);
      ClauseView expCv = resolveMatchedClause(peer, expTrace, ctx);
      int curPrepend = expCv == null ? 0 : expCv.prependAsns.size();
      boolean tunablePrepend = expCv != null;
      boolean tunableLp =
          impTrace != null && impTrace.policyName != null && impTrace.matchedSeq != null;

      exportTraces.put(peer, expTrace);
      importTraces.put(peer, impTrace);
      basePrepends.put(peer, curPrepend);
      peerIsIbgp.put(peer, r.getProtocol() == RoutingProtocol.IBGP);

      candidates.add(
          new PathCandidate(
              peer,
              r.getAsPath().length(),
              curPrepend,
              r.getLocalPreference(),
              r.getMetric(),
              1L,
              0L,
              tunablePrepend,
              tunableLp,
              false));
    }

    List<NumericSolution> solutions =
        ReactiveAnalysisSupport.solveNumericPreferences(
            candidates, goalKind, targetPeers, exactVal);
    for (NumericSolution sol : solutions) {
      if (sol.getChangedKnobs() == 0) {
        continue;
      }
      List<StarLoomEdit> edits = new ArrayList<>();
      Set<String> readObjs = new LinkedHashSet<>();
      Set<String> writtenObjs = new LinkedHashSet<>();
      Map<String, Integer> effectivePrepends = new LinkedHashMap<>(basePrepends);
      effectivePrepends.putAll(sol.getPrependCounts());

      boolean valid = true;
      for (Map.Entry<String, Integer> e : sol.getPrependCounts().entrySet()) {
        String peer = e.getKey();
        int newPrep = e.getValue();
        ClauseTrace expTrace = exportTraces.get(peer);
        Long peerAsn = ctx.getInspector().getDeviceAsn(peer);
        if (expTrace == null
            || expTrace.policyName == null
            || expTrace.matchedSeq == null
            || peerAsn == null) {
          valid = false;
          break;
        }
        edits.add(
            new StarLoomEdit(
                StarLoomEdit.Kind.SET_RM_ATTRIBUTE,
                peer,
                expTrace.policyName,
                ImmutableMap.of(
                    "seq",
                    Integer.toString(expTrace.matchedSeq),
                    "attribute",
                    "asPathPrepend",
                    "value",
                    repeatAsn(peerAsn, newPrep)),
                "set as-path prepend="
                    + newPrep
                    + " on "
                    + peer
                    + ":"
                    + expTrace.policyName
                    + " seq "
                    + expTrace.matchedSeq));
        String rmObj = ReactiveContext.objectId(peer, "route_map", expTrace.policyName);
        readObjs.add(rmObj);
        writtenObjs.add(rmObj);
      }

      for (Map.Entry<String, Long> e : sol.getLocalPrefs().entrySet()) {
        String peer = e.getKey();
        long newLp = e.getValue();
        ClauseTrace impTrace = importTraces.get(peer);
        if (impTrace == null || impTrace.policyName == null || impTrace.matchedSeq == null) {
          valid = false;
          break;
        }
        edits.add(
            new StarLoomEdit(
                StarLoomEdit.Kind.SET_RM_ATTRIBUTE,
                device,
                impTrace.policyName,
                ImmutableMap.of(
                    "seq",
                    Integer.toString(impTrace.matchedSeq),
                    "attribute",
                    "localPref",
                    "value",
                    Long.toString(newLp)),
                "set local-pref=" + newLp + " on " + device + ":" + impTrace.policyName));
        String rmObj = ReactiveContext.objectId(device, "route_map", impTrace.policyName);
        readObjs.add(rmObj);
        writtenObjs.add(rmObj);
      }

      if (!valid || edits.isEmpty()) {
        continue;
      }

      Set<SymbolicConstraint> assumes =
          buildSymbolicBgpAssumptions(
              vrf,
              prefix,
              goalKind,
              sortedPeers,
              targetPeers,
              exactVal,
              effectivePrepends,
              sol.getLocalPrefs(),
              peerIsIbgp,
              imported);

      ctx.recordOption(
          outOptions,
          new Option(
              ctx.nextTrialId("bgp_" + goalKind.name().toLowerCase(Locale.ROOT)),
              assumes,
              ImmutableList.of(goal),
              edits,
              readObjs,
              writtenObjs,
              ImmutableList.of()));
    }
  }

  /**
   * Builds minimal, sufficient, parameterized symbolic assumptions ({@code A_R}) reflecting BGP's
   * actual decision hierarchy (without overfitting to concrete snapshot lengths).
   */
  private static Set<SymbolicConstraint> buildSymbolicBgpAssumptions(
      String vrf,
      Prefix prefix,
      NumericGoalKind goalKind,
      List<String> allPeers,
      Set<String> targetPeers,
      @Nullable Long exactVal,
      Map<String, Integer> effectivePrepends,
      Map<String, Long> solvedLocalPrefs,
      Map<String, Boolean> peerIsIbgp,
      Map<String, Bgpv4Route> imported) {
    Set<SymbolicConstraint> assumes = new LinkedHashSet<>();
    PrefixTarget pt = PrefixTarget.of(prefix);
    List<String> sortedTargets = new ArrayList<>(targetPeers);
    Collections.sort(sortedTargets);
    String anchor = sortedTargets.get(0);
    int anchorPrep = effectivePrepends.getOrDefault(anchor, 0);
    int anchorWireHop = Boolean.TRUE.equals(peerIsIbgp.get(anchor)) ? 0 : 1;

    for (String t : sortedTargets) {
      assumes.add(
          new SymbolicConstraint(
              ObservationPoint.bestRoute(vrf, t, pt, RouteField.PRESENT),
              ConstraintOp.EQ,
              ConstraintValue.ofBool(true)));
    }

    if (goalKind == NumericGoalKind.EQUALIZE_BGP_AS_PATH) {
      for (int i = 1; i < sortedTargets.size(); i++) {
        String t = sortedTargets.get(i);
        int tPrep = effectivePrepends.getOrDefault(t, 0);
        int tWireHop = Boolean.TRUE.equals(peerIsIbgp.get(t)) ? 0 : 1;
        // t.asPathLen + tPrep + tWireHop == anchor.asPathLen + anchorPrep + anchorWireHop
        long offset = (long) (anchorPrep + anchorWireHop) - (long) (tPrep + tWireHop);
        assumes.add(
            new SymbolicConstraint(
                ObservationPoint.bestRoute(vrf, t, pt, RouteField.AS_PATH_LEN),
                ConstraintOp.EQ,
                ConstraintValue.relativeRef(
                    ObservationPoint.bestRoute(vrf, anchor, pt, RouteField.AS_PATH_LEN), offset)));
        // If both peers are iBGP, equal localPref is also required for ECMP tie.
        if (Boolean.TRUE.equals(peerIsIbgp.get(t)) && Boolean.TRUE.equals(peerIsIbgp.get(anchor))) {
          assumes.add(
              new SymbolicConstraint(
                  ObservationPoint.bestRoute(vrf, t, pt, RouteField.LOCAL_PREF),
                  ConstraintOp.EQ,
                  ConstraintValue.relativeRef(
                      ObservationPoint.bestRoute(vrf, anchor, pt, RouteField.LOCAL_PREF), 0L)));
        }
      }
      // Non-target peers must have strictly longer effective AS-path length.
      for (String other : allPeers) {
        if (targetPeers.contains(other)) {
          continue;
        }
        int oPrep = effectivePrepends.getOrDefault(other, 0);
        int oWireHop = Boolean.TRUE.equals(peerIsIbgp.get(other)) ? 0 : 1;
        long offset = (long) (anchorPrep + anchorWireHop) - (long) (oPrep + oWireHop);
        assumes.add(
            new SymbolicConstraint(
                ObservationPoint.bestRoute(vrf, other, pt, RouteField.AS_PATH_LEN),
                ConstraintOp.GT,
                ConstraintValue.relativeRef(
                    ObservationPoint.bestRoute(vrf, anchor, pt, RouteField.AS_PATH_LEN), offset)));
      }
    } else if (goalKind == NumericGoalKind.PREFER_BGP_AS_PATH) {
      for (String t : sortedTargets) {
        int tPrep = effectivePrepends.getOrDefault(t, 0);
        int tWireHop = Boolean.TRUE.equals(peerIsIbgp.get(t)) ? 0 : 1;
        for (String other : allPeers) {
          if (targetPeers.contains(other)) {
            continue;
          }
          int oPrep = effectivePrepends.getOrDefault(other, 0);
          int oWireHop = Boolean.TRUE.equals(peerIsIbgp.get(other)) ? 0 : 1;
          // t.asPathLen + tPrep + tWireHop < other.asPathLen + oPrep + oWireHop
          long offset = (long) (oPrep + oWireHop) - (long) (tPrep + tWireHop);
          assumes.add(
              new SymbolicConstraint(
                  ObservationPoint.bestRoute(vrf, t, pt, RouteField.AS_PATH_LEN),
                  ConstraintOp.LT,
                  ConstraintValue.relativeRef(
                      ObservationPoint.bestRoute(vrf, other, pt, RouteField.AS_PATH_LEN), offset)));
        }
      }
    } else if (goalKind == NumericGoalKind.PREFER_BGP_LOCAL_PREF) {
      // LocalPref overrides AS-path length: only require iBGP non-target LP strictly below solved.
      for (String other : allPeers) {
        if (targetPeers.contains(other) || !Boolean.TRUE.equals(peerIsIbgp.get(other))) {
          continue;
        }
        if (solvedLocalPrefs.containsKey(other)) {
          continue;
        }
        Long targetLp = solvedLocalPrefs.get(anchor);
        if (targetLp != null) {
          assumes.add(
              new SymbolicConstraint(
                  ObservationPoint.bestRoute(vrf, other, pt, RouteField.LOCAL_PREF),
                  ConstraintOp.LT,
                  ConstraintValue.ofLong(targetLp)));
        }
      }
    } else if (goalKind == NumericGoalKind.EXACT_BGP_AS_PATH && exactVal != null) {
      for (String t : sortedTargets) {
        int tPrep = effectivePrepends.getOrDefault(t, 0);
        int tWireHop = Boolean.TRUE.equals(peerIsIbgp.get(t)) ? 0 : 1;
        long neededUpstream = Math.max(0L, exactVal - tPrep - tWireHop);
        assumes.add(
            new SymbolicConstraint(
                ObservationPoint.bestRoute(vrf, t, pt, RouteField.AS_PATH_LEN),
                ConstraintOp.EQ,
                ConstraintValue.ofLong(neededUpstream)));
      }
    }

    // Preserve any matched community dependency if the imported route carries standard communities
    // needed by downstream matching clauses (kept minimal; only present peers included).
    for (String t : sortedTargets) {
      Bgpv4Route r = imported.get(t);
      if (r != null && r.getProtocol() == RoutingProtocol.IBGP) {
        // Explicit iBGP flag confirms tie-break rules applied.
        assumes.add(
            new SymbolicConstraint(
                ObservationPoint.bestRoute(vrf, t, pt, RouteField.PRESENT),
                ConstraintOp.EQ,
                ConstraintValue.ofBool(true)));
      }
    }
    return assumes;
  }

  private void proposeUnblockPolicyEdits(
      String owner,
      String peer,
      String direction,
      ClauseTrace trace,
      Prefix prefix,
      SymbolicConstraint peerAssume,
      SymbolicConstraint goal,
      ReactiveContext ctx,
      Map<String, Option> outOptions) {
    if (trace.policyName == null) {
      return;
    }
    Configuration ownerCfg = ctx.getSnapshot().getConfigurations().get(owner);
    if (ownerCfg == null) {
      return;
    }
    String rmName = trace.policyName;
    RoutingPolicy policy = ownerCfg.getRoutingPolicies().get(rmName);
    if (policy == null) {
      return;
    }
    List<ClauseView> clauses = PolicyEditApplier.extractClauses(policy);
    String rmObj = ReactiveContext.objectId(owner, "route_map", rmName);

    if ("deny".equals(trace.matchedAction) && trace.matchedSeq != null) {
      int denySeq = trace.matchedSeq;
      boolean protectsIsolation =
          isDenyClauseProtectingIsolation(owner, rmName, denySeq, peer, direction, ctx);
      if (!protectsIsolation) {
        StarLoomEdit del =
            new StarLoomEdit(
                StarLoomEdit.Kind.DELETE_RM_CLAUSE,
                owner,
                rmName,
                ImmutableMap.of("seq", Integer.toString(denySeq)),
                "delete blocking deny clause " + denySeq + " in " + owner + ":" + rmName);
        ctx.recordOption(
            outOptions,
            new Option(
                ctx.nextTrialId("del_deny"),
                ImmutableList.of(peerAssume),
                ImmutableList.of(goal),
                ImmutableList.of(del),
                ImmutableList.of(rmObj),
                ImmutableList.of(rmObj),
                ImmutableList.of()));

        StarLoomEdit flip =
            new StarLoomEdit(
                StarLoomEdit.Kind.FLIP_RM_CLAUSE,
                owner,
                rmName,
                ImmutableMap.of("seq", Integer.toString(denySeq)),
                "flip deny clause " + denySeq + " to permit in " + owner + ":" + rmName);
        ctx.recordOption(
            outOptions,
            new Option(
                ctx.nextTrialId("flip_deny"),
                ImmutableList.of(peerAssume),
                ImmutableList.of(goal),
                ImmutableList.of(flip),
                ImmutableList.of(rmObj),
                ImmutableList.of(rmObj),
                ImmutableList.of()));
      }

      int beforeSeq = Math.max(1, denySeq - 5);
      if (!hasClauseSeq(clauses, beforeSeq)) {
        String newPl =
            ReactiveContext.uniquePrefixListName(
                ownerCfg, "SL_PERMIT_" + ReactiveContext.sanitize(prefix.toString()));
        StarLoomEdit createPl =
            new StarLoomEdit(
                StarLoomEdit.Kind.CREATE_PREFIX_LIST,
                owner,
                newPl,
                ImmutableMap.of("action", "PERMIT", "prefixes", prefix.toString()),
                "create permit prefix-list " + newPl + " for " + prefix);
        StarLoomEdit addPermit =
            new StarLoomEdit(
                StarLoomEdit.Kind.ADD_RM_CLAUSE,
                owner,
                rmName,
                ImmutableMap.of(
                    "seq",
                    Integer.toString(beforeSeq),
                    "action",
                    "PERMIT",
                    "matchPrefixLists",
                    newPl),
                "insert permit clause " + beforeSeq + " for " + prefix + " in " + rmName);
        ctx.recordOption(
            outOptions,
            new Option(
                ctx.nextTrialId("insert_permit"),
                ImmutableList.of(peerAssume),
                ImmutableList.of(goal),
                ImmutableList.of(createPl, addPermit),
                ImmutableList.of(rmObj),
                ImmutableList.of(rmObj, ReactiveContext.objectId(owner, "prefix_list", newPl)),
                ImmutableList.of()));
      }
      return;
    }

    // Implicit deny: check shared-object conflict before in-place prefix-list mutation.
    for (CheckedPrefixList cpl : trace.checkedPrefixLists) {
      if (cpl.matched) {
        continue;
      }
      ClauseView cv = findClause(clauses, cpl.seq);
      if (cv == null || cv.action != LineAction.PERMIT) {
        continue;
      }
      String plName = cpl.name;
      String plObj = ReactiveContext.objectId(owner, "prefix_list", plName);
      SharedObjectVerdict verdict = checkPrefixListEditability(owner, plName, prefix, true, ctx);

      if (verdict.isEditableInPlace()) {
        StarLoomEdit addEntry =
            new StarLoomEdit(
                StarLoomEdit.Kind.ADD_PREFIX_LIST_ENTRY,
                owner,
                plName,
                ImmutableMap.of("action", "PERMIT", "prefix", prefix.toString()),
                "add " + prefix + " to prefix-list " + owner + ":" + plName);
        ctx.recordOption(
            outOptions,
            new Option(
                ctx.nextTrialId("extend_pl"),
                ImmutableList.of(peerAssume),
                ImmutableList.of(goal),
                ImmutableList.of(addEntry),
                ImmutableList.of(rmObj, plObj),
                ImmutableList.of(plObj),
                ImmutableList.of()));
      }

      RouteFilterList currentPl = ownerCfg.getRouteFilterLists().get(plName);
      for (Map.Entry<String, RouteFilterList> e : ownerCfg.getRouteFilterLists().entrySet()) {
        String candPlName = e.getKey();
        if (candPlName.equals(plName) || candPlName.startsWith("~")) {
          continue;
        }
        RouteFilterList candPl = e.getValue();
        if (candPl.permits(prefix)
            && preservesClauseProtectedPrefixes(owner, rmName, cpl.seq, currentPl, candPl, ctx)) {
          StarLoomEdit rebind =
              new StarLoomEdit(
                  StarLoomEdit.Kind.REBIND_RM_OBJECT,
                  owner,
                  rmName,
                  ImmutableMap.of(
                      "seq",
                      Integer.toString(cpl.seq),
                      "objectType",
                      "prefix_list",
                      "oldObject",
                      plName,
                      "newObject",
                      candPlName),
                  "rebind " + owner + ":" + rmName + " seq " + cpl.seq + " -> " + candPlName);
          ctx.recordOption(
              outOptions,
              new Option(
                  ctx.nextTrialId("rebind_pl"),
                  ImmutableList.of(peerAssume),
                  ImmutableList.of(goal),
                  ImmutableList.of(rebind),
                  ImmutableList.of(
                      rmObj, plObj, ReactiveContext.objectId(owner, "prefix_list", candPlName)),
                  ImmutableList.of(rmObj),
                  ImmutableList.of()));
        }
      }

      // Dedicated orthogonal split: Phase 1 CREATE_PREFIX_LIST + Phase 3 REBIND_RM_OBJECT.
      Set<String> splitPrefixes = new TreeSet<>();
      splitPrefixes.add(prefix.toString());
      if (currentPl != null) {
        for (Prefix p : ctx.getInspector().getPrefixesForConfig(owner + ":prefix_list:" + plName)) {
          if (currentPl.permits(p)) {
            splitPrefixes.add(p.toString());
          }
        }
      }
      String newPlName = ReactiveContext.uniquePrefixListName(ownerCfg, plName + "_SPLIT");
      StarLoomEdit createSplit =
          new StarLoomEdit(
              StarLoomEdit.Kind.CREATE_PREFIX_LIST,
              owner,
              newPlName,
              ImmutableMap.of("action", "PERMIT", "prefixes", String.join(",", splitPrefixes)),
              "create split prefix-list " + newPlName);
      StarLoomEdit rebindSplit =
          new StarLoomEdit(
              StarLoomEdit.Kind.REBIND_RM_OBJECT,
              owner,
              rmName,
              ImmutableMap.of(
                  "seq",
                  Integer.toString(cpl.seq),
                  "objectType",
                  "prefix_list",
                  "oldObject",
                  plName,
                  "newObject",
                  newPlName),
              "rebind " + owner + ":" + rmName + " seq " + cpl.seq + " -> " + newPlName);
      ctx.recordOption(
          outOptions,
          new Option(
              ctx.nextTrialId("split_pl"),
              ImmutableList.of(peerAssume),
              ImmutableList.of(goal),
              ImmutableList.of(createSplit, rebindSplit),
              ImmutableList.of(rmObj, plObj),
              ImmutableList.of(rmObj, ReactiveContext.objectId(owner, "prefix_list", newPlName)),
              ImmutableList.of()));
    }

    int nextSeq = clauses.isEmpty() ? 10 : clauses.get(clauses.size() - 1).seq + 10;
    String newPl =
        ReactiveContext.uniquePrefixListName(
            ownerCfg, "SL_ADD_" + ReactiveContext.sanitize(prefix.toString()));
    StarLoomEdit createPl =
        new StarLoomEdit(
            StarLoomEdit.Kind.CREATE_PREFIX_LIST,
            owner,
            newPl,
            ImmutableMap.of("action", "PERMIT", "prefixes", prefix.toString()),
            "create prefix-list " + newPl + " for " + prefix);
    StarLoomEdit addClause =
        new StarLoomEdit(
            StarLoomEdit.Kind.ADD_RM_CLAUSE,
            owner,
            rmName,
            ImmutableMap.of(
                "seq", Integer.toString(nextSeq), "action", "PERMIT", "matchPrefixLists", newPl),
            "append permit clause " + nextSeq + " to " + owner + ":" + rmName);
    ctx.recordOption(
        outOptions,
        new Option(
            ctx.nextTrialId("append_permit"),
            ImmutableList.of(peerAssume),
            ImmutableList.of(goal),
            ImmutableList.of(createPl, addClause),
            ImmutableList.of(rmObj),
            ImmutableList.of(rmObj, ReactiveContext.objectId(owner, "prefix_list", newPl)),
            ImmutableList.of()));
  }

  private void proposeDenyPeerPrefix(
      String owner,
      String peer,
      String direction,
      String vrf,
      Prefix prefix,
      SymbolicConstraint goal,
      ReactiveContext ctx,
      Map<String, Option> outOptions) {
    Configuration ownerCfg = ctx.getSnapshot().getConfigurations().get(owner);
    if (ownerCfg == null) {
      return;
    }
    BgpActivePeerConfig peerCfg = ctx.getInspector().getPeerConfig(owner, peer);
    if (peerCfg == null || peerCfg.getIpv4UnicastAddressFamily() == null) {
      return;
    }
    String rawPolicy =
        "out".equals(direction)
            ? peerCfg.getIpv4UnicastAddressFamily().getExportPolicy()
            : peerCfg.getIpv4UnicastAddressFamily().getImportPolicy();
    String rmName =
        "out".equals(direction)
            ? PolicyEditApplier.extractSourceExportRouteMap(ownerCfg, rawPolicy)
            : rawPolicy;

    String denyPl =
        ReactiveContext.uniquePrefixListName(
            ownerCfg, "SL_DENY_" + ReactiveContext.sanitize(prefix.toString()));
    StarLoomEdit createDenyPl =
        new StarLoomEdit(
            StarLoomEdit.Kind.CREATE_PREFIX_LIST,
            owner,
            denyPl,
            ImmutableMap.of("action", "PERMIT", "prefixes", prefix.toString()),
            "create match prefix-list " + denyPl + " for denying " + prefix);

    if (rmName != null && ownerCfg.getRoutingPolicies().containsKey(rmName)) {
      List<ClauseView> clauses =
          PolicyEditApplier.extractClauses(ownerCfg.getRoutingPolicies().get(rmName));
      int firstSeq = clauses.isEmpty() ? 10 : clauses.get(0).seq;
      int denySeq = firstSeq > 1 ? Math.max(1, firstSeq - 5) : 1;
      if (!hasClauseSeq(clauses, denySeq)) {
        StarLoomEdit addDeny =
            new StarLoomEdit(
                StarLoomEdit.Kind.ADD_RM_CLAUSE,
                owner,
                rmName,
                ImmutableMap.of(
                    "seq", Integer.toString(denySeq), "action", "DENY", "matchPrefixLists", denyPl),
                "insert deny clause " + denySeq + " for " + prefix + " in " + owner + ":" + rmName);
        String rmObj = ReactiveContext.objectId(owner, "route_map", rmName);
        ctx.recordOption(
            outOptions,
            new Option(
                ctx.nextTrialId("deny_rm"),
                ImmutableList.of(),
                ImmutableList.of(goal),
                ImmutableList.of(createDenyPl, addDeny),
                ImmutableList.of(rmObj),
                ImmutableList.of(rmObj, ReactiveContext.objectId(owner, "prefix_list", denyPl)),
                ImmutableList.of()));
      }
    } else {
      String newRm =
          ReactiveContext.uniqueRouteMapName(
              ownerCfg, "SL_FILTER_" + peer.toUpperCase(Locale.ROOT) + "_" + direction);
      StarLoomEdit createRm =
          new StarLoomEdit(
              StarLoomEdit.Kind.CREATE_ROUTE_MAP,
              owner,
              newRm,
              ImmutableMap.of(),
              "create filter route-map " + newRm + " on " + owner);
      StarLoomEdit attach =
          new StarLoomEdit(
              StarLoomEdit.Kind.ATTACH_PEER_POLICY,
              owner,
              newRm,
              ImmutableMap.of(
                  "vrf", vrf, "peerDevice", peer, "direction", direction, "routeMap", newRm),
              "attach " + newRm + " " + direction + " to " + peer + " on " + owner);
      StarLoomEdit denyClause =
          new StarLoomEdit(
              StarLoomEdit.Kind.ADD_RM_CLAUSE,
              owner,
              newRm,
              ImmutableMap.of("seq", "10", "action", "DENY", "matchPrefixLists", denyPl),
              "deny " + prefix + " in " + newRm);
      StarLoomEdit permitAll =
          new StarLoomEdit(
              StarLoomEdit.Kind.ADD_RM_CLAUSE,
              owner,
              newRm,
              ImmutableMap.of("seq", "20", "action", "PERMIT"),
              "permit remaining prefixes in " + newRm);
      String bgpObj = ReactiveContext.objectId(owner, "bgp", vrf);
      ctx.recordOption(
          outOptions,
          new Option(
              ctx.nextTrialId("create_deny_rm"),
              ImmutableList.of(),
              ImmutableList.of(goal),
              ImmutableList.of(createDenyPl, createRm, attach, denyClause, permitAll),
              ImmutableList.of(bgpObj),
              ImmutableList.of(
                  ReactiveContext.objectId(owner, "prefix_list", denyPl),
                  ReactiveContext.objectId(owner, "route_map", newRm),
                  bgpObj),
              ImmutableList.of()));
    }
  }

  private void proposeSetPeerAttribute(
      String owner,
      String peer,
      String direction,
      String vrf,
      Prefix prefix,
      String attribute,
      String value,
      SymbolicConstraint goal,
      ReactiveContext ctx,
      Map<String, Option> outOptions) {
    Configuration ownerCfg = ctx.getSnapshot().getConfigurations().get(owner);
    if (ownerCfg == null) {
      return;
    }
    String sourcePeer = "out".equals(direction) ? owner : peer;
    SymbolicConstraint presentAssume =
        new SymbolicConstraint(
            ObservationPoint.bestRoute(
                vrf, sourcePeer, PrefixTarget.of(prefix), RouteField.PRESENT),
            ConstraintOp.EQ,
            ConstraintValue.ofBool(true));

    ClauseTrace trace =
        "out".equals(direction)
            ? ctx.getInspector().getExportTrace(owner, peer, prefix)
            : ctx.getInspector().getImportTrace(owner, peer, prefix);
    if (trace != null && trace.policyName != null && trace.matchedSeq != null) {
      StarLoomEdit setAttr =
          new StarLoomEdit(
              StarLoomEdit.Kind.SET_RM_ATTRIBUTE,
              owner,
              trace.policyName,
              ImmutableMap.of(
                  "seq",
                  Integer.toString(trace.matchedSeq),
                  "attribute",
                  attribute,
                  "value",
                  value),
              "set " + attribute + "=" + value + " on " + owner + ":" + trace.policyName);
      String rmObj = ReactiveContext.objectId(owner, "route_map", trace.policyName);
      ctx.recordOption(
          outOptions,
          new Option(
              ctx.nextTrialId("set_" + attribute),
              ImmutableList.of(presentAssume),
              ImmutableList.of(goal),
              ImmutableList.of(setAttr),
              ImmutableList.of(rmObj),
              ImmutableList.of(rmObj),
              ImmutableList.of()));
      return;
    }

    String newPl =
        ReactiveContext.uniquePrefixListName(
            ownerCfg, "SL_ATTR_" + ReactiveContext.sanitize(prefix.toString()));
    String newRm =
        ReactiveContext.uniqueRouteMapName(
            ownerCfg, "SL_SET_" + peer.toUpperCase(Locale.ROOT) + "_" + direction);
    StarLoomEdit createPl =
        new StarLoomEdit(
            StarLoomEdit.Kind.CREATE_PREFIX_LIST,
            owner,
            newPl,
            ImmutableMap.of("action", "PERMIT", "prefixes", prefix.toString()),
            "create prefix-list " + newPl);
    StarLoomEdit createRm =
        new StarLoomEdit(
            StarLoomEdit.Kind.CREATE_ROUTE_MAP,
            owner,
            newRm,
            ImmutableMap.of(),
            "create route-map " + newRm);
    StarLoomEdit attach =
        new StarLoomEdit(
            StarLoomEdit.Kind.ATTACH_PEER_POLICY,
            owner,
            newRm,
            ImmutableMap.of(
                "vrf", vrf, "peerDevice", peer, "direction", direction, "routeMap", newRm),
            "attach " + newRm + " " + direction + " to " + peer);
    StarLoomEdit clause =
        new StarLoomEdit(
            StarLoomEdit.Kind.ADD_RM_CLAUSE,
            owner,
            newRm,
            ImmutableMap.of("seq", "10", "action", "PERMIT", "matchPrefixLists", newPl),
            "add permit clause 10 in " + newRm);
    StarLoomEdit setAttr =
        new StarLoomEdit(
            StarLoomEdit.Kind.SET_RM_ATTRIBUTE,
            owner,
            newRm,
            ImmutableMap.of("seq", "10", "attribute", attribute, "value", value),
            "set " + attribute + "=" + value + " in " + newRm);
    StarLoomEdit permitRest =
        new StarLoomEdit(
            StarLoomEdit.Kind.ADD_RM_CLAUSE,
            owner,
            newRm,
            ImmutableMap.of("seq", "20", "action", "PERMIT"),
            "permit remaining prefixes in " + newRm);
    String bgpObj = ReactiveContext.objectId(owner, "bgp", vrf);
    ctx.recordOption(
        outOptions,
        new Option(
            ctx.nextTrialId("create_set_" + attribute),
            ImmutableList.of(presentAssume),
            ImmutableList.of(goal),
            ImmutableList.of(createPl, createRm, attach, clause, setAttr, permitRest),
            ImmutableList.of(bgpObj),
            ImmutableList.of(
                ReactiveContext.objectId(owner, "prefix_list", newPl),
                ReactiveContext.objectId(owner, "route_map", newRm),
                bgpObj),
            ImmutableList.of()));
  }

  private SharedObjectVerdict checkPrefixListEditability(
      String owner, String plName, Prefix targetPrefix, boolean desiredMatch, ReactiveContext ctx) {
    List<BindingRequirement> reqs = new ArrayList<>();
    reqs.add(new BindingRequirement("repair", targetPrefix, desiredMatch));

    Configuration cfg = ctx.getSnapshot().getConfigurations().get(owner);
    if (cfg != null) {
      int referencingPeers = countPeersReferencingPrefixList(cfg, owner, plName, ctx);
      if (referencingPeers > 1) {
        for (NetworkIntent intact : ctx.getIntactIntents()) {
          if (intact.getTarget().contains(targetPrefix)
              && ("isolation".equals(intact.getCategory())
                  || "waypointing".equals(intact.getCategory()))) {
            reqs.add(new BindingRequirement("intact:" + intact.getId(), targetPrefix, false));
          }
        }
      }
      for (RoutingPolicy pol : cfg.getRoutingPolicies().values()) {
        if (pol.getName().startsWith("~")) {
          continue;
        }
        for (ClauseView cv : PolicyEditApplier.extractClauses(pol)) {
          if (cv.prefixLists.contains(plName) && cv.action == LineAction.DENY) {
            reqs.add(
                new BindingRequirement(
                    "deny_binding:" + pol.getName() + ":" + cv.seq, targetPrefix, false));
          }
        }
      }
    }
    return ReactiveAnalysisSupport.checkSharedObjectEditability(reqs);
  }

  private static int countPeersReferencingPrefixList(
      Configuration cfg, String owner, String plName, ReactiveContext ctx) {
    int count = 0;
    for (String peer : ctx.getInspector().getActivePeerDevices(owner)) {
      BgpActivePeerConfig pc = ctx.getInspector().getPeerConfig(owner, peer);
      if (pc == null || pc.getIpv4UnicastAddressFamily() == null) {
        continue;
      }
      String expRm =
          PolicyEditApplier.extractSourceExportRouteMap(
              cfg, pc.getIpv4UnicastAddressFamily().getExportPolicy());
      String impRm = pc.getIpv4UnicastAddressFamily().getImportPolicy();
      if (policyReferencesPrefixList(cfg, expRm, plName)
          || policyReferencesPrefixList(cfg, impRm, plName)) {
        count++;
      }
    }
    return count;
  }

  private static boolean policyReferencesPrefixList(
      Configuration cfg, @Nullable String rmName, String plName) {
    if (rmName == null) {
      return false;
    }
    RoutingPolicy pol = cfg.getRoutingPolicies().get(rmName);
    if (pol == null) {
      return false;
    }
    for (ClauseView cv : PolicyEditApplier.extractClauses(pol)) {
      if (cv.prefixLists.contains(plName)) {
        return true;
      }
    }
    return false;
  }

  private static boolean preservesClauseProtectedPrefixes(
      String owner,
      String rmName,
      int seq,
      @Nullable RouteFilterList currentPl,
      RouteFilterList candidatePl,
      ReactiveContext ctx) {
    Set<Prefix> coupled =
        ctx.getInspector().getPrefixesForConfig(owner + ":route_map:" + rmName + ":" + seq);
    for (Prefix p : coupled) {
      if (currentPl != null && currentPl.permits(p) && !candidatePl.permits(p)) {
        for (NetworkIntent intact : ctx.getIntactIntents()) {
          if (intact.getTarget().contains(p)) {
            return false;
          }
        }
      }
    }
    return true;
  }

  private static boolean isDenyClauseProtectingIsolation(
      String owner, String rmName, int seq, String peer, String direction, ReactiveContext ctx) {
    Configuration cfg = ctx.getSnapshot().getConfigurations().get(owner);
    if (cfg == null) {
      return false;
    }
    RoutingPolicy pol = cfg.getRoutingPolicies().get(rmName);
    if (pol == null) {
      return false;
    }
    ClauseView cv = findClause(PolicyEditApplier.extractClauses(pol), seq);
    if (cv == null) {
      return false;
    }
    String targetDev = "out".equals(direction) ? peer : owner;
    for (NetworkIntent intact : ctx.getIntactIntents()) {
      if (!targetDev.equals(intact.getDevice())) {
        continue;
      }
      if (!"isolation".equals(intact.getCategory())
          && !"waypointing".equals(intact.getCategory())) {
        continue;
      }
      for (Prefix p : intact.getTarget().getMembers()) {
        if (clauseMatchesPrefix(cfg, cv, p)) {
          return true;
        }
      }
    }
    return false;
  }

  private static boolean clauseMatchesPrefix(Configuration cfg, ClauseView cv, Prefix prefix) {
    if (cv.prefixLists.isEmpty()) {
      return true;
    }
    for (String plName : cv.prefixLists) {
      RouteFilterList rfl = cfg.getRouteFilterLists().get(plName);
      if (rfl != null && rfl.permits(prefix)) {
        return true;
      }
    }
    return false;
  }

  @Nullable
  private static ClauseView resolveMatchedClause(
      String owner, @Nullable ClauseTrace trace, ReactiveContext ctx) {
    if (trace == null || trace.policyName == null || trace.matchedSeq == null) {
      return null;
    }
    Configuration cfg = ctx.getSnapshot().getConfigurations().get(owner);
    if (cfg == null) {
      return null;
    }
    RoutingPolicy pol = cfg.getRoutingPolicies().get(trace.policyName);
    if (pol == null) {
      return null;
    }
    return findClause(PolicyEditApplier.extractClauses(pol), trace.matchedSeq);
  }

  private static boolean hasClauseSeq(List<ClauseView> clauses, int seq) {
    return findClause(clauses, seq) != null;
  }

  @Nullable
  private static ClauseView findClause(List<ClauseView> clauses, int seq) {
    for (ClauseView cv : clauses) {
      if (cv.seq == seq) {
        return cv;
      }
    }
    return null;
  }

  private static long resolveTargetLong(ConstraintOp op, long rhsVal, long step) {
    switch (op) {
      case GT:
      case NE:
        return rhsVal + step;
      case LT:
        return Math.max(0L, rhsVal - step);
      default:
        return rhsVal;
    }
  }

  private static String repeatAsn(long asn, int count) {
    if (count <= 0) {
      return "";
    }
    StringBuilder sb = new StringBuilder();
    for (int i = 0; i < count; i++) {
      if (i > 0) {
        sb.append(' ');
      }
      sb.append(asn);
    }
    return sb.toString();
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
