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
import java.util.SortedMap;
import javax.annotation.Nonnull;
import javax.annotation.Nullable;
import org.batfish.datamodel.AbstractRoute;
import org.batfish.datamodel.AnnotatedRoute;
import org.batfish.datamodel.Bgpv4Route;
import org.batfish.datamodel.ConcreteInterfaceAddress;
import org.batfish.datamodel.Configuration;
import org.batfish.datamodel.GenericRib;
import org.batfish.datamodel.Interface;
import org.batfish.datamodel.Ip;
import org.batfish.datamodel.Prefix;
import org.batfish.datamodel.RoutingProtocol;
import org.batfish.datamodel.bgp.community.StandardCommunity;
import org.batfish.starloom.edit.PolicyEditApplier.ClauseView;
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
import org.batfish.starloom.reactive.ReactiveAnalysisSupport.NumericGoalKind;
import org.batfish.starloom.reactive.ReactiveAnalysisSupport.NumericSolution;
import org.batfish.starloom.reactive.ReactiveAnalysisSupport.PathCandidate;
import org.batfish.starloom.sim.ForwardingGraph;
import org.batfish.starloom.sim.PolicySliceInspector;
import org.batfish.starloom.sim.PolicySliceInspector.ClauseTrace;

/**
 * Pluggable {@code BGP} + {@code POLICY} repair contributor operating on SpecLens router-level
 * boundaries (peers' export policies and the device's local configuration excluding its own export
 * policies).
 *
 * <p>Synthesizes minimal, sufficient, parameterized symbolic assumptions ({@code A_R}) using {@code
 * RelativeFieldRef} constraints for ECMP and waypoint route selection, distinguishes eBGP vs iBGP
 * session semantics (wire-hop, local-preference, MED, and AS-loop safety), handles multi-path
 * isolation soundly, propagates upstream {@code REQUEST}s, and performs LPM-guarded cross-protocol
 * recursive {@code REQUEST}s when an iBGP route's next-hop IP lacks underlay reachability.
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
    if (ctx.getInspector().getBackingConnectedPrefixes(vrf, device).containsKey(prefix)
        && !ctx.getInspector().hasBgpOrigination(vrf, device, prefix)
        && ctx.hasBgpProcess(device, vrf)) {
      StarLoomEdit orig =
          new StarLoomEdit(
              StarLoomEdit.Kind.ADD_BGP_NETWORK,
              device,
              "bgp",
              ImmutableMap.of("vrf", vrf, "prefix", prefix.toString()),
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

    // 2. Cross-protocol check: if an imported iBGP route's next-hop IP is NOT LPM-reachable in
    // device's VRF RIB, dispatch a recursive underlay REQUEST for its covering prefix.
    proposeCrossProtocolIbgpNextHopRecovery(
        query, device, vrf, prefix, goal, ctx, messenger, outOptions);

    // 3. Active BGP peers: unblock export/import, originate on peer if backing connected route
    // exists, or dispatch recursive REQUEST upstream.
    Long localAsn = ctx.getInspector().getDeviceAsn(vrf, device);
    for (String peer : ctx.getInspector().getActivePeerDevices(vrf, device)) {
      Bgpv4Route peerBest = ctx.getInspector().getBgpBest(vrf, peer, prefix);
      if (peerBest != null) {
        if (localAsn != null && PolicySliceInspector.containsAsn(peerBest.getAsPath(), localAsn)) {
          continue;
        }
        SymbolicConstraint peerPresent =
            new SymbolicConstraint(
                ObservationPoint.bestRoute(vrf, peer, PrefixTarget.of(prefix), RouteField.PRESENT),
                ConstraintOp.EQ,
                ConstraintValue.ofBool(true));

        ClauseTrace expTrace = ctx.getInspector().getExportTrace(vrf, peer, device, prefix);
        if (expTrace != null && !expTrace.accepted) {
          PolicyObjectRepairHelper.proposeUnblockPolicyEdits(
              peer, device, "out", expTrace, prefix, peerPresent, goal, ctx, outOptions);
        }
        ClauseTrace impTrace = ctx.getInspector().getImportTrace(vrf, device, peer, prefix);
        if (impTrace != null && !impTrace.accepted) {
          PolicyObjectRepairHelper.proposeUnblockPolicyEdits(
              device, peer, "in", impTrace, prefix, peerPresent, goal, ctx, outOptions);
        }
      } else if (ctx.getInspector().getBackingConnectedPrefixes(vrf, peer).containsKey(prefix)
          && !ctx.getInspector().hasBgpOrigination(vrf, peer, prefix)
          && ctx.hasBgpProcess(peer, vrf)) {
        StarLoomEdit peerOrig =
            new StarLoomEdit(
                StarLoomEdit.Kind.ADD_BGP_NETWORK,
                peer,
                "bgp",
                ImmutableMap.of("vrf", vrf, "prefix", prefix.toString()),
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
            // Preserve single-hop locality of A_R: this device's own assumption is only its
            // direct neighbor's route presence (`peerNeed`); upstream hops are closed separately.
            ctx.recordOption(
                outOptions,
                new Option(
                    ctx.nextTrialId("upstream_req"),
                    ImmutableList.of(peerNeed),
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
   * Cross-protocol causal handoff: checks whether an imported iBGP route's {@code nextHopIp} is
   * reachable via longest-prefix match in {@code device}'s VRF RIB; if not, dispatches a recursive
   * underlay {@code REQUEST} for the covering subnet prefix (e.g., {@code 10.0.23.0/30}).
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
    Map<String, Bgpv4Route> imported = ctx.getInspector().getImportedRoutes(vrf, device, prefix);
    if (imported.isEmpty()) {
      return;
    }
    for (Map.Entry<String, Bgpv4Route> e : imported.entrySet()) {
      String peer = e.getKey();
      Bgpv4Route route = e.getValue();
      if (!isIbgpSession(vrf, peer, device, ctx) && route.getProtocol() != RoutingProtocol.IBGP) {
        continue;
      }
      Ip nhIp = route.getNextHopIp();
      if (nhIp == null || Ip.AUTO.equals(nhIp) || Ip.ZERO.equals(nhIp)) {
        continue;
      }
      // If device's RIB already has a longest-prefix match for nhIp (e.g., connected /30), the
      // underlay is already reachable; do NOT emit a spurious underlay REQUEST.
      if (isIpReachableByLpm(device, vrf, nhIp, ctx)) {
        continue;
      }
      Prefix coveringPrefix = findCoveringUnderlayPrefix(nhIp, peer, vrf, ctx);
      if (coveringPrefix.equals(prefix)) {
        continue;
      }
      // BGP next-hop resolution requires a RIB route (BEST_ROUTE) covering nhIp, not data-plane
      // host acceptance across every IP in a transit subnet.
      SymbolicConstraint nhGoal =
          new SymbolicConstraint(
              ObservationPoint.bestRoute(
                  vrf, device, PrefixTarget.of(coveringPrefix), RouteField.PRESENT),
              ConstraintOp.EQ,
              ConstraintValue.ofBool(true));

      ReactiveQuery underlayReq =
          ReactiveQuery.request(
              messenger.nextQueryId(),
              query.getBranchId(),
              "ibgp_underlay:" + device,
              device,
              new MessageScope(
                  vrf,
                  query.getScope().getAddressFamily(),
                  ImmutableList.of(PrefixTarget.of(coveringPrefix))),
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

  /**
   * Sound multi-path BGP isolation: when multiple peers advertise {@code prefix}, combines denies
   * across ALL advertising peers for an assumption-free witness, and attaches explicit absence
   * assumptions for remaining peers on single-peer/upstream options.
   */
  private void proposeBlocking(
      ReactiveQuery query,
      String device,
      String vrf,
      Prefix prefix,
      SymbolicConstraint goal,
      ReactiveContext ctx,
      ReactiveMessenger messenger,
      Map<String, Option> outOptions) {
    Map<String, Bgpv4Route> imported = ctx.getInspector().getImportedRoutes(vrf, device, prefix);
    if (imported.isEmpty()) {
      return;
    }
    List<String> peers = new ArrayList<>(imported.keySet());
    Collections.sort(peers);

    if (peers.size() == 1) {
      String sole = peers.get(0);
      for (Option inOpt :
          PolicyObjectRepairHelper.buildDenyPeerPrefixOptions(
              device, sole, "in", vrf, prefix, ImmutableList.of(), goal, ctx)) {
        ctx.recordOption(outOptions, inOpt);
      }
      for (Option outOpt :
          PolicyObjectRepairHelper.buildDenyPeerPrefixOptions(
              sole, device, "out", vrf, prefix, ImmutableList.of(), goal, ctx)) {
        ctx.recordOption(outOptions, outOpt);
      }
    } else {
      // 1. Joint import deny across ALL advertising peers (complete, assume = empty).
      List<Option> allImports = new ArrayList<>();
      for (String p : peers) {
        Option opt =
            PolicyObjectRepairHelper.buildDenyPeerPrefixOption(
                device, p, "in", vrf, prefix, ImmutableList.of(), goal, ctx);
        if (opt != null) {
          allImports.add(opt);
        }
      }
      if (allImports.size() == peers.size()) {
        ReactiveMessenger.MergeResult merged = ReactiveMessenger.mergeOptions(allImports);
        if (merged.isCompatible()) {
          ctx.recordOption(
              outOptions,
              new Option(
                  ctx.nextTrialId("deny_all_in"),
                  merged.getMergedAssumes(),
                  ImmutableList.of(goal),
                  merged.getMergedEdits(),
                  merged.getMergedReadObjects(),
                  merged.getMergedWrittenObjects(),
                  merged.getMergedResidualViolations()));
        }
      }

      // 2. Joint export deny across ALL advertising peers (complete, assume = empty).
      List<Option> allExports = new ArrayList<>();
      for (String p : peers) {
        Option opt =
            PolicyObjectRepairHelper.buildDenyPeerPrefixOption(
                p, device, "out", vrf, prefix, ImmutableList.of(), goal, ctx);
        if (opt != null) {
          allExports.add(opt);
        }
      }
      if (allExports.size() == peers.size()) {
        ReactiveMessenger.MergeResult merged = ReactiveMessenger.mergeOptions(allExports);
        if (merged.isCompatible()) {
          ctx.recordOption(
              outOptions,
              new Option(
                  ctx.nextTrialId("deny_all_out"),
                  merged.getMergedAssumes(),
                  ImmutableList.of(goal),
                  merged.getMergedEdits(),
                  merged.getMergedReadObjects(),
                  merged.getMergedWrittenObjects(),
                  merged.getMergedResidualViolations()));
        }
      }

      // 3. Single-peer deny options carrying explicit absence assumptions on every other peer.
      for (String p : peers) {
        Set<SymbolicConstraint> otherAbsent = new LinkedHashSet<>();
        for (String other : peers) {
          if (!other.equals(p)) {
            otherAbsent.add(
                new SymbolicConstraint(
                    ObservationPoint.bestRoute(
                        vrf, other, PrefixTarget.of(prefix), RouteField.PRESENT),
                    ConstraintOp.EQ,
                    ConstraintValue.ofBool(false)));
          }
        }
        for (Option inOpt :
            PolicyObjectRepairHelper.buildDenyPeerPrefixOptions(
                device, p, "in", vrf, prefix, otherAbsent, goal, ctx)) {
          ctx.recordOption(outOptions, inOpt);
        }
        for (Option outOpt :
            PolicyObjectRepairHelper.buildDenyPeerPrefixOptions(
                p, device, "out", vrf, prefix, otherAbsent, goal, ctx)) {
          ctx.recordOption(outOptions, outOpt);
        }
      }
    }

    // 4. Upstream blocking REQUESTs (carrying absence assumptions on any other advertising peers).
    for (String peer : peers) {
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
          for (String other : peers) {
            if (!other.equals(peer)) {
              assumes.add(
                  new SymbolicConstraint(
                      ObservationPoint.bestRoute(
                          vrf, other, PrefixTarget.of(prefix), RouteField.PRESENT),
                      ConstraintOp.EQ,
                      ConstraintValue.ofBool(false)));
            }
          }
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

    Map<String, Bgpv4Route> imported = ctx.getInspector().getImportedRoutes(vrf, device, prefix);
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
      // Block all bypass peers (combined when > 1 bypass peer exists).
      List<Option> inDenies = new ArrayList<>();
      List<Option> outDenies = new ArrayList<>();
      Set<SymbolicConstraint> wpAssumes = new LinkedHashSet<>();
      for (String wp : wpPeers) {
        wpAssumes.add(
            new SymbolicConstraint(
                ObservationPoint.bestRoute(vrf, wp, PrefixTarget.of(prefix), RouteField.PRESENT),
                ConstraintOp.EQ,
                ConstraintValue.ofBool(true)));
      }
      for (String bp : bypassPeers) {
        Option inOpt =
            PolicyObjectRepairHelper.buildDenyPeerPrefixOption(
                device, bp, "in", vrf, prefix, wpAssumes, goal, ctx);
        if (inOpt != null) {
          inDenies.add(inOpt);
        }
        Option outOpt =
            PolicyObjectRepairHelper.buildDenyPeerPrefixOption(
                bp, device, "out", vrf, prefix, wpAssumes, goal, ctx);
        if (outOpt != null) {
          outDenies.add(outOpt);
        }
      }
      recordCombinedDenies(inDenies, bypassPeers.size(), goal, ctx, outOptions, "wp_deny_in");
      recordCombinedDenies(outDenies, bypassPeers.size(), goal, ctx, outOptions, "wp_deny_out");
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

    Map<String, Bgpv4Route> imported = ctx.getInspector().getImportedRoutes(vrf, device, prefix);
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
        for (Option deny :
            PolicyObjectRepairHelper.buildDenyPeerPrefixOptions(
                device, peer, "in", vrf, prefix, ImmutableList.of(), goal, ctx)) {
          ctx.recordOption(outOptions, deny);
        }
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
    Map<String, Bgpv4Route> imported = ctx.getInspector().getImportedRoutes(vrf, device, prefix);
    if (op == ConstraintOp.DISJOINT_FROM || op == ConstraintOp.NOT_CONTAINS) {
      Set<String> forbidden =
          op == ConstraintOp.NOT_CONTAINS
              ? ImmutableSet.of(goal.getRhs().getStringValue())
              : goal.getRhs().getStringSet();
      List<String> activeBad = new ArrayList<>();
      for (String bad : forbidden) {
        if (imported.containsKey(bad)) {
          activeBad.add(bad);
        }
      }
      if (!activeBad.isEmpty()) {
        List<Option> inDenies = new ArrayList<>();
        List<Option> outDenies = new ArrayList<>();
        for (String bad : activeBad) {
          Option inOpt =
              PolicyObjectRepairHelper.buildDenyPeerPrefixOption(
                  device, bad, "in", vrf, prefix, ImmutableList.of(), goal, ctx);
          if (inOpt != null) {
            inDenies.add(inOpt);
          }
          Option outOpt =
              PolicyObjectRepairHelper.buildDenyPeerPrefixOption(
                  bad, device, "out", vrf, prefix, ImmutableList.of(), goal, ctx);
          if (outOpt != null) {
            outDenies.add(outOpt);
          }
        }
        recordCombinedDenies(inDenies, activeBad.size(), goal, ctx, outOptions, "nh_deny_in");
        recordCombinedDenies(outDenies, activeBad.size(), goal, ctx, outOptions, "nh_deny_out");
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
    Map<String, Bgpv4Route> imported = ctx.getInspector().getImportedRoutes(vrf, device, prefix);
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
        PolicyObjectRepairHelper.proposeSetPeerAttribute(
            peer, device, "out", vrf, prefix, attr, comm.toString(), goal, ctx, outOptions);
        PolicyObjectRepairHelper.proposeSetPeerAttribute(
            device, peer, "in", vrf, prefix, attr, comm.toString(), goal, ctx, outOptions);
      }
    } else if (field == RouteField.LOCAL_PREF
        && goal.getRhs().getKind() == ConstraintValue.Kind.LONG) {
      long targetLp = resolveTargetLong(goal.getOp(), goal.getRhs().getLongValue(), 10L);
      for (String peer : imported.keySet()) {
        PolicyObjectRepairHelper.proposeSetPeerAttribute(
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
        PolicyObjectRepairHelper.proposeSetPeerAttribute(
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
    Map<String, Integer> baseExpPrepends = new LinkedHashMap<>();
    Map<String, Integer> baseImpPrepends = new LinkedHashMap<>();
    Map<String, Integer> basePrepends = new LinkedHashMap<>();
    Map<String, ClauseView> expClauseViews = new LinkedHashMap<>();
    Map<String, ClauseView> impClauseViews = new LinkedHashMap<>();
    Map<String, Boolean> peerIsIbgp = new LinkedHashMap<>();

    List<String> sortedPeers = new ArrayList<>(imported.keySet());
    Collections.sort(sortedPeers);
    for (String peer : sortedPeers) {
      Bgpv4Route r = imported.get(peer);
      ClauseTrace expTrace = ctx.getInspector().getExportTrace(vrf, peer, device, prefix);
      ClauseTrace impTrace = ctx.getInspector().getImportTrace(vrf, device, peer, prefix);
      ClauseView expCv = PolicyObjectRepairHelper.resolveMatchedClause(peer, expTrace, ctx);
      ClauseView impCv = PolicyObjectRepairHelper.resolveMatchedClause(device, impTrace, ctx);
      int expPrep = expCv == null ? 0 : expCv.prependAsns.size();
      int impPrep = impCv == null ? 0 : impCv.prependAsns.size();
      int curPrepend = expPrep + impPrep;
      boolean isIbgp = isIbgpSession(vrf, peer, device, ctx);
      // Prepending peerAsn on an iBGP session introduces receiver's own ASN (AS-loop drop),
      // so iBGP peers can only clear an existing prepend (curPrepend > 0 -> 0).
      boolean tunablePrepend = !isIbgp || curPrepend > 0;
      boolean tunableLp = true;

      exportTraces.put(peer, expTrace);
      importTraces.put(peer, impTrace);
      expClauseViews.put(peer, expCv);
      impClauseViews.put(peer, impCv);
      baseExpPrepends.put(peer, expPrep);
      baseImpPrepends.put(peer, impPrep);
      basePrepends.put(peer, curPrepend);
      peerIsIbgp.put(peer, isIbgp);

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
      Long receiverAsn = ctx.getInspector().getDeviceAsn(vrf, device);
      for (Map.Entry<String, Integer> e : sol.getPrependCounts().entrySet()) {
        String peer = e.getKey();
        int newPrep = e.getValue();
        Long peerAsn = ctx.getInspector().getDeviceAsn(vrf, peer);
        if (peerAsn == null) {
          valid = false;
          break;
        }
        ClauseTrace expTrace = exportTraces.get(peer);
        ClauseTrace impTrace = importTraces.get(peer);
        ClauseView expCv = expClauseViews.get(peer);
        ClauseView impCv = impClauseViews.get(peer);
        int expPrep = baseExpPrepends.getOrDefault(peer, 0);
        int impPrep = baseImpPrepends.getOrDefault(peer, 0);
        Long impSafeAsn = chooseSafePrependAsn(impCv, peerAsn, receiverAsn);
        Long expSafeAsn = chooseSafePrependAsn(expCv, peerAsn, receiverAsn);

        boolean canEditImpAlone =
            impCv != null && newPrep >= expPrep && (newPrep - expPrep == 0 || impSafeAsn != null);
        boolean canEditExpAlone =
            expCv != null && newPrep >= impPrep && (newPrep - impPrep == 0 || expSafeAsn != null);

        List<StarLoomEdit> attrEdits;
        if (canEditImpAlone && (!canEditExpAlone || impPrep > expPrep || expCv == null)) {
          // Single-edit import adjustment (handles both import-only and dual-sided shortening,
          // preserving any existing foreign ASN so iBGP shortening introduces no local AS loop).
          int targetImp = newPrep - expPrep;
          attrEdits =
              PolicyObjectRepairHelper.buildSetAttributeEdits(
                  device,
                  peer,
                  "in",
                  vrf,
                  prefix,
                  "asPathPrepend",
                  targetImp == 0 ? "" : repeatAsn(impSafeAsn, targetImp),
                  impTrace,
                  ctx,
                  readObjs,
                  writtenObjs);
        } else if (canEditExpAlone) {
          int targetExp = newPrep - impPrep;
          attrEdits =
              PolicyObjectRepairHelper.buildSetAttributeEdits(
                  peer,
                  device,
                  "out",
                  vrf,
                  prefix,
                  "asPathPrepend",
                  targetExp == 0 ? "" : repeatAsn(expSafeAsn, targetExp),
                  expTrace,
                  ctx,
                  readObjs,
                  writtenObjs);
        } else if (expCv != null && impCv != null && newPrep < expPrep && newPrep < impPrep) {
          // Both export and import exceed target total; clear export and adjust import (if safe).
          if (newPrep > 0 && impSafeAsn == null && expSafeAsn == null) {
            valid = false;
            break;
          }
          attrEdits = new ArrayList<>();
          if (newPrep == 0 || impSafeAsn != null) {
            attrEdits.addAll(
                PolicyObjectRepairHelper.buildSetAttributeEdits(
                    peer,
                    device,
                    "out",
                    vrf,
                    prefix,
                    "asPathPrepend",
                    "",
                    expTrace,
                    ctx,
                    readObjs,
                    writtenObjs));
            attrEdits.addAll(
                PolicyObjectRepairHelper.buildSetAttributeEdits(
                    device,
                    peer,
                    "in",
                    vrf,
                    prefix,
                    "asPathPrepend",
                    newPrep == 0 ? "" : repeatAsn(impSafeAsn, newPrep),
                    impTrace,
                    ctx,
                    readObjs,
                    writtenObjs));
          } else {
            attrEdits.addAll(
                PolicyObjectRepairHelper.buildSetAttributeEdits(
                    device,
                    peer,
                    "in",
                    vrf,
                    prefix,
                    "asPathPrepend",
                    "",
                    impTrace,
                    ctx,
                    readObjs,
                    writtenObjs));
            attrEdits.addAll(
                PolicyObjectRepairHelper.buildSetAttributeEdits(
                    peer,
                    device,
                    "out",
                    vrf,
                    prefix,
                    "asPathPrepend",
                    repeatAsn(expSafeAsn, newPrep),
                    expTrace,
                    ctx,
                    readObjs,
                    writtenObjs));
          }
        } else {
          int targetExp = Math.max(0, newPrep - impPrep);
          if (targetExp > 0 && expSafeAsn == null) {
            valid = false;
            break;
          }
          attrEdits =
              PolicyObjectRepairHelper.buildSetAttributeEdits(
                  peer,
                  device,
                  "out",
                  vrf,
                  prefix,
                  "asPathPrepend",
                  targetExp == 0 ? "" : repeatAsn(expSafeAsn, targetExp),
                  expTrace,
                  ctx,
                  readObjs,
                  writtenObjs);
        }
        if (attrEdits.isEmpty()) {
          valid = false;
          break;
        }
        edits.addAll(attrEdits);
      }

      if (valid) {
        for (Map.Entry<String, Long> e : sol.getLocalPrefs().entrySet()) {
          String peer = e.getKey();
          long newLp = e.getValue();
          ClauseTrace impTrace = importTraces.get(peer);
          List<StarLoomEdit> attrEdits =
              PolicyObjectRepairHelper.buildSetAttributeEdits(
                  device,
                  peer,
                  "in",
                  vrf,
                  prefix,
                  "localPref",
                  Long.toString(newLp),
                  impTrace,
                  ctx,
                  readObjs,
                  writtenObjs);
          if (attrEdits.isEmpty()) {
            valid = false;
            break;
          }
          edits.addAll(attrEdits);
        }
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
              ctx);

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

      // Also check if an earlier unmatched specialized clause in the matched route-map already
      // carries the exact target prepend/LP attribute (e.g., misbound shared prefix-list).
      if (sol.getPrependCounts().size() == 1 && sol.getLocalPrefs().isEmpty()) {
        Map.Entry<String, Integer> pe = sol.getPrependCounts().entrySet().iterator().next();
        String p = pe.getKey();
        int newPrep = pe.getValue();
        int expP = baseExpPrepends.getOrDefault(p, 0);
        int impP = baseImpPrepends.getOrDefault(p, 0);
        if (newPrep >= expP) {
          PolicyObjectRepairHelper.proposeUnmatchedSpecializedClauseRedirect(
              device,
              p,
              "in",
              importTraces.get(p),
              prefix,
              newPrep - expP,
              null,
              assumes,
              goal,
              ctx,
              outOptions);
          Long peerAsn = ctx.getInspector().getDeviceAsn(vrf, p);
          Long impSafeAsn =
              peerAsn == null
                  ? null
                  : chooseSafePrependAsn(impClauseViews.get(p), peerAsn, receiverAsn);
          int targetImp = newPrep - expP;
          if (targetImp == 0 || impSafeAsn != null) {
            PolicyObjectRepairHelper.proposeSharedRouteMapAttributeSplit(
                device,
                p,
                "in",
                vrf,
                "asPathPrepend",
                targetImp == 0 ? "" : repeatAsn(impSafeAsn, targetImp),
                importTraces.get(p),
                assumes,
                goal,
                ctx,
                outOptions);
          }
        }
        if (newPrep >= impP) {
          PolicyObjectRepairHelper.proposeUnmatchedSpecializedClauseRedirect(
              p,
              device,
              "out",
              exportTraces.get(p),
              prefix,
              newPrep - impP,
              null,
              assumes,
              goal,
              ctx,
              outOptions);
          Long peerAsn = ctx.getInspector().getDeviceAsn(vrf, p);
          Long expSafeAsn =
              peerAsn == null
                  ? null
                  : chooseSafePrependAsn(expClauseViews.get(p), peerAsn, receiverAsn);
          int targetExp = newPrep - impP;
          if (targetExp == 0 || expSafeAsn != null) {
            PolicyObjectRepairHelper.proposeSharedRouteMapAttributeSplit(
                p,
                device,
                "out",
                vrf,
                "asPathPrepend",
                targetExp == 0 ? "" : repeatAsn(expSafeAsn, targetExp),
                exportTraces.get(p),
                assumes,
                goal,
                ctx,
                outOptions);
          }
        }
      } else if (sol.getLocalPrefs().size() == 1 && sol.getPrependCounts().isEmpty()) {
        Map.Entry<String, Long> le = sol.getLocalPrefs().entrySet().iterator().next();
        PolicyObjectRepairHelper.proposeUnmatchedSpecializedClauseRedirect(
            device,
            le.getKey(),
            "in",
            importTraces.get(le.getKey()),
            prefix,
            null,
            le.getValue(),
            assumes,
            goal,
            ctx,
            outOptions);
        PolicyObjectRepairHelper.proposeSharedRouteMapAttributeSplit(
            device,
            le.getKey(),
            "in",
            vrf,
            "localPref",
            Long.toString(le.getValue()),
            importTraces.get(le.getKey()),
            assumes,
            goal,
            ctx,
            outOptions);
      }
    }
  }

  /**
   * Builds minimal, sufficient, parameterized symbolic assumptions ({@code A_R}) reflecting BGP's
   * decision hierarchy (AS-path, local-preference, MED, and CONNECTED originator handling).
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
      ReactiveContext ctx) {
    Set<SymbolicConstraint> assumes = new LinkedHashSet<>();
    PrefixTarget pt = PrefixTarget.of(prefix);
    List<String> sortedTargets = new ArrayList<>(targetPeers);
    Collections.sort(sortedTargets);
    String anchor = sortedTargets.get(0);
    int anchorPrep = effectivePrepends.getOrDefault(anchor, 0);
    int anchorWireHop = Boolean.TRUE.equals(peerIsIbgp.get(anchor)) ? 0 : 1;
    boolean anchorIsBgp = isBgpMainRibBest(anchor, vrf, prefix, ctx);

    for (String t : sortedTargets) {
      assumes.add(
          new SymbolicConstraint(
              ObservationPoint.bestRoute(vrf, t, pt, RouteField.PRESENT),
              ConstraintOp.EQ,
              ConstraintValue.ofBool(true)));
      if (!isBgpMainRibBest(t, vrf, prefix, ctx)) {
        // Originating router's installed main-RIB best route is CONNECTED (no BGP AS_PATH_LEN).
        assumes.add(
            new SymbolicConstraint(
                ObservationPoint.bestRoute(vrf, t, pt, RouteField.PROTOCOL),
                ConstraintOp.EQ,
                ConstraintValue.ofProtocol(RoutingProtocol.CONNECTED)));
      }
    }

    if (goalKind == NumericGoalKind.EQUALIZE_BGP_AS_PATH) {
      for (int i = 1; i < sortedTargets.size(); i++) {
        String t = sortedTargets.get(i);
        int tPrep = effectivePrepends.getOrDefault(t, 0);
        int tWireHop = Boolean.TRUE.equals(peerIsIbgp.get(t)) ? 0 : 1;
        boolean tIsBgp = isBgpMainRibBest(t, vrf, prefix, ctx);
        long offset = (long) (anchorPrep + anchorWireHop) - (long) (tPrep + tWireHop);
        if (tIsBgp && anchorIsBgp) {
          assumes.add(
              new SymbolicConstraint(
                  ObservationPoint.bestRoute(vrf, t, pt, RouteField.AS_PATH_LEN),
                  ConstraintOp.EQ,
                  ConstraintValue.relativeRef(
                      ObservationPoint.bestRoute(vrf, anchor, pt, RouteField.AS_PATH_LEN),
                      offset)));
          // Equal MED is required whenever Batfish compares MED across multipath candidates.
          assumes.add(
              new SymbolicConstraint(
                  ObservationPoint.bestRoute(vrf, t, pt, RouteField.MED),
                  ConstraintOp.EQ,
                  ConstraintValue.relativeRef(
                      ObservationPoint.bestRoute(vrf, anchor, pt, RouteField.MED), 0L)));
          if (Boolean.TRUE.equals(peerIsIbgp.get(t))
              && Boolean.TRUE.equals(peerIsIbgp.get(anchor))) {
            assumes.add(
                new SymbolicConstraint(
                    ObservationPoint.bestRoute(vrf, t, pt, RouteField.LOCAL_PREF),
                    ConstraintOp.EQ,
                    ConstraintValue.relativeRef(
                        ObservationPoint.bestRoute(vrf, anchor, pt, RouteField.LOCAL_PREF), 0L)));
          }
        } else if (tIsBgp) {
          // Anchor is a CONNECTED originator (unprepended AS-path length 0).
          assumes.add(
              new SymbolicConstraint(
                  ObservationPoint.bestRoute(vrf, t, pt, RouteField.AS_PATH_LEN),
                  ConstraintOp.EQ,
                  ConstraintValue.ofLong(Math.max(0L, offset))));
        } else if (anchorIsBgp) {
          assumes.add(
              new SymbolicConstraint(
                  ObservationPoint.bestRoute(vrf, anchor, pt, RouteField.AS_PATH_LEN),
                  ConstraintOp.EQ,
                  ConstraintValue.ofLong(Math.max(0L, -offset))));
        }
      }
      for (String other : allPeers) {
        if (targetPeers.contains(other) || !isBgpMainRibBest(other, vrf, prefix, ctx)) {
          continue;
        }
        int oPrep = effectivePrepends.getOrDefault(other, 0);
        int oWireHop = Boolean.TRUE.equals(peerIsIbgp.get(other)) ? 0 : 1;
        long offset = (long) (anchorPrep + anchorWireHop) - (long) (oPrep + oWireHop);
        if (anchorIsBgp) {
          assumes.add(
              new SymbolicConstraint(
                  ObservationPoint.bestRoute(vrf, other, pt, RouteField.AS_PATH_LEN),
                  ConstraintOp.GT,
                  ConstraintValue.relativeRef(
                      ObservationPoint.bestRoute(vrf, anchor, pt, RouteField.AS_PATH_LEN),
                      offset)));
        } else {
          assumes.add(
              new SymbolicConstraint(
                  ObservationPoint.bestRoute(vrf, other, pt, RouteField.AS_PATH_LEN),
                  ConstraintOp.GT,
                  ConstraintValue.ofLong(Math.max(0L, offset))));
        }
      }
    } else if (goalKind == NumericGoalKind.PREFER_BGP_AS_PATH) {
      for (String t : sortedTargets) {
        int tPrep = effectivePrepends.getOrDefault(t, 0);
        int tWireHop = Boolean.TRUE.equals(peerIsIbgp.get(t)) ? 0 : 1;
        boolean tIsBgp = isBgpMainRibBest(t, vrf, prefix, ctx);
        for (String other : allPeers) {
          if (targetPeers.contains(other) || !isBgpMainRibBest(other, vrf, prefix, ctx)) {
            continue;
          }
          int oPrep = effectivePrepends.getOrDefault(other, 0);
          int oWireHop = Boolean.TRUE.equals(peerIsIbgp.get(other)) ? 0 : 1;
          long offset = (long) (oPrep + oWireHop) - (long) (tPrep + tWireHop);
          if (tIsBgp) {
            assumes.add(
                new SymbolicConstraint(
                    ObservationPoint.bestRoute(vrf, t, pt, RouteField.AS_PATH_LEN),
                    ConstraintOp.LT,
                    ConstraintValue.relativeRef(
                        ObservationPoint.bestRoute(vrf, other, pt, RouteField.AS_PATH_LEN),
                        offset)));
          } else {
            assumes.add(
                new SymbolicConstraint(
                    ObservationPoint.bestRoute(vrf, other, pt, RouteField.AS_PATH_LEN),
                    ConstraintOp.GT,
                    ConstraintValue.ofLong(Math.max(0L, -offset))));
          }
        }
      }
    } else if (goalKind == NumericGoalKind.PREFER_BGP_LOCAL_PREF) {
      for (String other : allPeers) {
        if (targetPeers.contains(other)
            || !Boolean.TRUE.equals(peerIsIbgp.get(other))
            || !isBgpMainRibBest(other, vrf, prefix, ctx)) {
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
        if (!isBgpMainRibBest(t, vrf, prefix, ctx)) {
          continue; // Already recorded PRESENT==true & PROTOCOL==CONNECTED above.
        }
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

    return assumes;
  }

  private static void recordCombinedDenies(
      List<Option> denies,
      int expectedCount,
      SymbolicConstraint goal,
      ReactiveContext ctx,
      Map<String, Option> outOptions,
      String prefix) {
    if (denies.size() != expectedCount || denies.isEmpty()) {
      return;
    }
    if (denies.size() == 1) {
      ctx.recordOption(outOptions, denies.get(0));
      return;
    }
    ReactiveMessenger.MergeResult merged = ReactiveMessenger.mergeOptions(denies);
    if (merged.isCompatible()) {
      ctx.recordOption(
          outOptions,
          new Option(
              ctx.nextTrialId(prefix),
              merged.getMergedAssumes(),
              ImmutableList.of(goal),
              merged.getMergedEdits(),
              merged.getMergedReadObjects(),
              merged.getMergedWrittenObjects(),
              merged.getMergedResidualViolations()));
    }
  }

  private static boolean isIbgpSession(
      String vrf, String peerA, String peerB, ReactiveContext ctx) {
    Long asnA = ctx.getInspector().getDeviceAsn(vrf, peerA);
    Long asnB = ctx.getInspector().getDeviceAsn(vrf, peerB);
    return asnA != null && asnA.equals(asnB);
  }

  private static boolean isBgpMainRibBest(
      String device, String vrf, Prefix prefix, ReactiveContext ctx) {
    return ctx.getEvaluator()
            .evaluate(
                new SymbolicConstraint(
                    ObservationPoint.bestRoute(
                        vrf, device, PrefixTarget.of(prefix), RouteField.PROTOCOL),
                    ConstraintOp.EQ,
                    ConstraintValue.ofProtocol(RoutingProtocol.BGP)))
        || ctx.getEvaluator()
            .evaluate(
                new SymbolicConstraint(
                    ObservationPoint.bestRoute(
                        vrf, device, PrefixTarget.of(prefix), RouteField.PROTOCOL),
                    ConstraintOp.EQ,
                    ConstraintValue.ofProtocol(RoutingProtocol.IBGP)));
  }

  private static boolean isIpReachableByLpm(String device, String vrf, Ip ip, ReactiveContext ctx) {
    SortedMap<String, GenericRib<AnnotatedRoute<AbstractRoute>>> vrfRibs =
        ctx.getSnapshot().getDataPlane().getRibs().get(device);
    if (vrfRibs == null) {
      return false;
    }
    GenericRib<AnnotatedRoute<AbstractRoute>> rib = vrfRibs.get(vrf);
    if (rib == null) {
      return false;
    }
    return !rib.longestPrefixMatch(ip).isEmpty();
  }

  private static Prefix findCoveringUnderlayPrefix(
      Ip ip, String peer, String vrf, ReactiveContext ctx) {
    Prefix best = null;
    // 1. Prefer the longest covering route in peer's VRF RIB.
    SortedMap<String, GenericRib<AnnotatedRoute<AbstractRoute>>> peerRibs =
        ctx.getSnapshot().getDataPlane().getRibs().get(peer);
    if (peerRibs != null && peerRibs.containsKey(vrf)) {
      for (AbstractRoute r : peerRibs.get(vrf).getRoutes()) {
        Prefix net = r.getNetwork();
        if (net.containsIp(ip)
            && (best == null || net.getPrefixLength() > best.getPrefixLength())) {
          best = net;
        }
      }
    }
    if (best != null) {
      return best;
    }
    // 2. Fallback to any active interface address containing ip in the network.
    for (Configuration cfg : ctx.getSnapshot().getConfigurations().values()) {
      for (Interface iface : cfg.getAllInterfaces(vrf).values()) {
        if (!iface.getActive()) {
          continue;
        }
        for (ConcreteInterfaceAddress addr : iface.getAllConcreteAddresses()) {
          Prefix net = addr.getPrefix();
          if (net.containsIp(ip)
              && (best == null || net.getPrefixLength() > best.getPrefixLength())) {
            best = net;
          }
        }
      }
    }
    return best != null ? best : Prefix.create(ip, Prefix.MAX_PREFIX_LENGTH);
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

  /**
   * Returns an ASN safe to prepend on a clause without triggering receiver AS-loop rejection:
   * preserves any existing foreign ASN on {@code cv} (allowing safe shortening on iBGP), else uses
   * {@code peerAsn} if it differs from {@code receiverAsn}.
   */
  @Nullable
  private static Long chooseSafePrependAsn(
      @Nullable ClauseView cv, long peerAsn, @Nullable Long receiverAsn) {
    if (cv != null && !cv.prependAsns.isEmpty()) {
      for (Long asn : cv.prependAsns) {
        if (receiverAsn == null || !receiverAsn.equals(asn)) {
          return asn;
        }
      }
    }
    if (receiverAsn == null || peerAsn != receiverAsn) {
      return peerAsn;
    }
    return null;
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
