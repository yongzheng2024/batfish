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
import java.util.TreeMap;
import javax.annotation.Nonnull;
import javax.annotation.Nullable;
import org.batfish.datamodel.Bgpv4Route;
import org.batfish.datamodel.Configuration;
import org.batfish.datamodel.Ip;
import org.batfish.datamodel.LineAction;
import org.batfish.datamodel.Prefix;
import org.batfish.datamodel.RouteFilterList;
import org.batfish.datamodel.RoutingProtocol;
import org.batfish.datamodel.routing_policy.RoutingPolicy;
import org.batfish.starloom.edit.PolicyEditApplier;
import org.batfish.starloom.edit.PolicyEditApplier.ClauseView;
import org.batfish.starloom.model.NetworkIntent;
import org.batfish.starloom.model.PrefixTarget;
import org.batfish.starloom.model.ReactiveMessage.ChannelKind;
import org.batfish.starloom.model.ReactiveMessage.MessageScope;
import org.batfish.starloom.model.ReactiveMessage.OfferPayload;
import org.batfish.starloom.model.ReactiveMessage.Option;
import org.batfish.starloom.model.ReactiveMessage.ReactiveQuery;
import org.batfish.starloom.model.ReactiveMessage.ReactiveReply;
import org.batfish.starloom.model.ReactiveMessage.ReplyStatus;
import org.batfish.starloom.model.ReactiveMessage.RouteProfile;
import org.batfish.starloom.model.StarLoomEdit;
import org.batfish.starloom.model.SymbolicConstraint;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintOp;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintValue;
import org.batfish.starloom.model.SymbolicConstraint.ObservationPoint;
import org.batfish.starloom.model.SymbolicConstraint.RouteField;
import org.batfish.starloom.sim.ForwardingGraph;
import org.batfish.starloom.sim.PolicySliceInspector;

/**
 * Pluggable missing-channel contributor responsible for probing candidate eBGP peers, iBGP peers,
 * and static routes via {@code OFFER} messages, and evaluating incoming {@code OFFER} supply
 * payloads with side-effect residual violation detection and orthogonal filtered-channel synthesis.
 */
public final class MissingChannelRepairContributor implements ReactiveRepairContributor {

  @Override
  @Nonnull
  public String getName() {
    return "missing_channel";
  }

  @Override
  public void contributeRequest(
      @Nonnull ReactiveQuery query,
      @Nonnull SymbolicConstraint goal,
      @Nonnull Prefix memberPrefix,
      @Nonnull ReactiveContext ctx,
      @Nonnull ReactiveMessenger messenger,
      @Nonnull Map<String, Option> outOptions) {
    RouteField field = goal.getLhs().getField();
    boolean needsSupply =
        (field == RouteField.PRESENT && isBooleanTrue(goal.getOp(), goal.getRhs()))
            || (field == RouteField.WAYPOINT_ALL_PATHS
                && isBooleanTrue(goal.getOp(), goal.getRhs()))
            || (field == RouteField.LOAD_BALANCING_MATCH
                && isBooleanTrue(goal.getOp(), goal.getRhs()))
            || (field == RouteField.NEXT_HOP_COUNT
                && (goal.getOp() == ConstraintOp.EQ || goal.getOp() == ConstraintOp.GE));
    if (!needsSupply) {
      return;
    }

    String device = goal.getLhs().getDevice();
    String vrf = goal.getLhs().getVrf();

    // 1. Candidate eBGP & iBGP peers (default VRF).
    if (Configuration.DEFAULT_VRF_NAME.equals(vrf)) {
      for (String cand : ctx.getInspector().getCandidateEbgpNeighbors(device)) {
        dispatchCandidateBgpOffer(
            query,
            cand,
            device,
            vrf,
            memberPrefix,
            goal,
            ChannelKind.CANDIDATE_EBGP_PEER,
            StarLoomEdit.Kind.ADD_EBGP_PEER,
            ctx,
            messenger,
            outOptions);
      }
      for (String cand : ctx.getInspector().getCandidateIbgpNeighbors(device)) {
        dispatchCandidateBgpOffer(
            query,
            cand,
            device,
            vrf,
            memberPrefix,
            goal,
            ChannelKind.CANDIDATE_IBGP_PEER,
            StarLoomEdit.Kind.ADD_IBGP_PEER,
            ctx,
            messenger,
            outOptions);
      }
    }

    // 2. Candidate static routes via directly attached reachable L3 neighbors (any VRF).
    proposeCandidateStaticOffers(
        query, device, vrf, memberPrefix, goal, ctx, messenger, outOptions);
  }

  @Override
  public void contributeOffer(
      @Nonnull ReactiveQuery query,
      @Nonnull ReactiveContext ctx,
      @Nonnull ReactiveMessenger messenger,
      @Nonnull Map<String, Option> outOptions) {
    OfferPayload offer = requireNonNull(query.getOfferPayload(), "offerPayload");
    String provider = query.getFrom();
    String consumer = query.getTo();
    String vrf = query.getScope().getVrf();

    Set<Prefix> demandedPrefixes = new LinkedHashSet<>();
    for (SymbolicConstraint c : query.getProve()) {
      for (Prefix member : c.getLhs().getTarget().getMembers()) {
        SymbolicConstraint memberConstraint =
            new SymbolicConstraint(
                new ObservationPoint(
                    c.getLhs().getVrf(),
                    c.getLhs().getDevice(),
                    c.getLhs().getStage(),
                    PrefixTarget.of(member),
                    c.getLhs().getField(),
                    c.getLhs().getQualifier()),
                c.getOp(),
                c.getRhs());
        if (!ctx.getEvaluator().evaluate(memberConstraint)) {
          demandedPrefixes.add(member);
        }
      }
    }
    if (demandedPrefixes.isEmpty()) {
      return;
    }
    for (Prefix p : demandedPrefixes) {
      RouteProfile prof = lookupOfferedRoute(offer, p);
      if (prof == null || !prof.isPresent()) {
        return;
      }
    }

    List<StarLoomEdit> channelEdits = offer.getChannelEdits();
    Set<SymbolicConstraint> prereqAssumes = new LinkedHashSet<>(offer.getPrerequisiteAssumes());
    Set<String> channelWritten = ReactiveContext.collectEditObjectIds(channelEdits);
    List<NetworkIntent> residuals =
        detectOfferSideEffectResiduals(provider, consumer, vrf, offer, ctx);

    // Option 1: bare channel creation (carries predicted side-effect residual violations).
    ctx.recordOption(
        outOptions,
        new Option(
            ctx.nextTrialId("offer_bare"),
            prereqAssumes,
            query.getProve(),
            channelEdits,
            ImmutableList.of(),
            channelWritten,
            residuals));

    // Option 2: filtered BGP channel activation (reusing matching route-map or synthesizing a
    // dedicated Phase 1+2+3 filter).
    if (offer.getChannelKind() == ChannelKind.CANDIDATE_EBGP_PEER
        || offer.getChannelKind() == ChannelKind.CANDIDATE_IBGP_PEER) {
      Set<Prefix> sideEffectPrefixes = extractSideEffectPrefixes(residuals, demandedPrefixes);
      proposeFilteredBgpOfferOptions(
          provider,
          consumer,
          demandedPrefixes,
          sideEffectPrefixes,
          channelEdits,
          prereqAssumes,
          query.getProve(),
          ctx,
          outOptions);
    }
  }

  private void dispatchCandidateBgpOffer(
      ReactiveQuery query,
      String provider,
      String consumer,
      String vrf,
      Prefix prefix,
      SymbolicConstraint goal,
      ChannelKind channelKind,
      StarLoomEdit.Kind peerEditKind,
      ReactiveContext ctx,
      ReactiveMessenger messenger,
      Map<String, Option> outOptions) {
    Bgpv4Route providerBest = ctx.getInspector().getBgpBest(provider, prefix);
    if (providerBest == null) {
      return;
    }
    Long consumerAsn = ctx.getInspector().getDeviceAsn(consumer);
    if (consumerAsn != null
        && PolicySliceInspector.containsAsn(providerBest.getAsPath(), consumerAsn)) {
      return;
    }

    Map<PrefixTarget, RouteProfile> offeredRoutes = new TreeMap<>();
    for (Map.Entry<Prefix, Bgpv4Route> e : ctx.getInspector().getAllBgpBest(provider).entrySet()) {
      offeredRoutes.put(PrefixTarget.of(e.getKey()), ReactiveContext.toRouteProfile(e.getValue()));
    }

    Map<String, String> params = new LinkedHashMap<>();
    params.put("peerDevice", consumer);
    if (peerEditKind == StarLoomEdit.Kind.ADD_IBGP_PEER) {
      params.put("nextHopSelf", "true");
    }
    StarLoomEdit addPeer =
        new StarLoomEdit(
            peerEditKind,
            provider,
            consumer,
            params,
            "add " + peerEditKind + " between " + provider + " and " + consumer);

    SymbolicConstraint providerAssume =
        new SymbolicConstraint(
            ObservationPoint.bestRoute(vrf, provider, PrefixTarget.of(prefix), RouteField.PRESENT),
            ConstraintOp.EQ,
            ConstraintValue.ofBool(true));

    OfferPayload payload =
        new OfferPayload(
            channelKind,
            ImmutableList.of(addPeer),
            offeredRoutes,
            ImmutableList.of(providerAssume));
    ReactiveQuery offerQuery =
        ReactiveQuery.offer(
            messenger.nextQueryId(),
            query.getBranchId(),
            provider,
            consumer,
            new MessageScope(
                vrf,
                query.getScope().getAddressFamily(),
                ImmutableList.of(PrefixTarget.of(prefix))),
            payload,
            ImmutableList.of(goal),
            query.getHopDepth() + 1);
    ReactiveReply reply = messenger.dispatch(offerQuery);
    if (reply.getStatus() == ReplyStatus.CONDITIONAL) {
      for (Option opt : reply.getOptions()) {
        ctx.recordOption(outOptions, opt);
      }
    }
  }

  private void proposeCandidateStaticOffers(
      ReactiveQuery query,
      String device,
      String vrf,
      Prefix prefix,
      SymbolicConstraint goal,
      ReactiveContext ctx,
      ReactiveMessenger messenger,
      Map<String, Option> outOptions) {
    ForwardingGraph graph = ctx.getSnapshot().getForwardingGraphs(vrf).get(prefix);
    if (graph == null) {
      return;
    }
    for (String nbr : ctx.getInspector().getPhysicalL3Neighbors(device)) {
      if (!graph.getReachableNodes().contains(nbr)) {
        continue;
      }
      Ip nextHopIp = ctx.findNeighborLinkIp(device, nbr, vrf);
      if (nextHopIp == null) {
        continue;
      }
      Map<String, String> params = new LinkedHashMap<>();
      params.put("vrf", vrf);
      params.put("prefix", prefix.toString());
      params.put("nextHopIp", nextHopIp.toString());
      StarLoomEdit staticEdit =
          new StarLoomEdit(
              StarLoomEdit.Kind.ADD_STATIC_ROUTE,
              device,
              prefix.toString(),
              params,
              "add static route " + prefix + " via " + nextHopIp + " (" + nbr + ") on " + device);

      RouteProfile nbrProfile =
          new RouteProfile(
              true,
              RoutingProtocol.STATIC,
              null,
              null,
              null,
              0L,
              1L,
              0L,
              ImmutableList.of(),
              nextHopIp,
              false,
              "static");
      OfferPayload payload =
          new OfferPayload(
              ChannelKind.CANDIDATE_STATIC_ROUTE,
              ImmutableList.of(staticEdit),
              ImmutableMap.of(PrefixTarget.of(prefix), nbrProfile),
              ImmutableList.of(
                  new SymbolicConstraint(
                      ObservationPoint.forwarding(
                          vrf, nbr, PrefixTarget.of(prefix), RouteField.PRESENT),
                      ConstraintOp.EQ,
                      ConstraintValue.ofBool(true))));
      ReactiveQuery offerQuery =
          ReactiveQuery.offer(
              messenger.nextQueryId(),
              query.getBranchId(),
              nbr,
              device,
              new MessageScope(
                  vrf,
                  query.getScope().getAddressFamily(),
                  ImmutableList.of(PrefixTarget.of(prefix))),
              payload,
              ImmutableList.of(goal),
              query.getHopDepth() + 1);
      ReactiveReply reply = messenger.dispatch(offerQuery);
      if (reply.getStatus() == ReplyStatus.CONDITIONAL) {
        for (Option opt : reply.getOptions()) {
          ctx.recordOption(outOptions, opt);
        }
      }
    }
  }

  private void proposeFilteredBgpOfferOptions(
      String provider,
      String consumer,
      Set<Prefix> demandedPrefixes,
      Set<Prefix> sideEffectPrefixes,
      List<StarLoomEdit> channelEdits,
      Set<SymbolicConstraint> prereqAssumes,
      Set<SymbolicConstraint> observed,
      ReactiveContext ctx,
      Map<String, Option> outOptions) {
    Configuration provCfg = ctx.getSnapshot().getConfigurations().get(provider);
    if (provCfg == null) {
      return;
    }

    // 1. Reuse an existing export route-map on provider that permits demanded and blocks leaks.
    for (Map.Entry<String, RoutingPolicy> e : provCfg.getRoutingPolicies().entrySet()) {
      String rmName = e.getKey();
      if (rmName.startsWith("~")) {
        continue;
      }
      if (routeMapFiltersCleanly(provCfg, e.getValue(), demandedPrefixes, sideEffectPrefixes)) {
        List<StarLoomEdit> edits = new ArrayList<>(channelEdits);
        edits.add(
            new StarLoomEdit(
                StarLoomEdit.Kind.ATTACH_PEER_POLICY,
                provider,
                rmName,
                ImmutableMap.of("peerDevice", consumer, "direction", "out", "routeMap", rmName),
                "attach existing " + rmName + " out on " + provider + " -> " + consumer));
        ctx.recordOption(
            outOptions,
            new Option(
                ctx.nextTrialId("offer_attach_rm"),
                prereqAssumes,
                observed,
                edits,
                ImmutableSet.of(ReactiveContext.objectId(provider, "route_map", rmName)),
                ReactiveContext.collectEditObjectIds(edits),
                ImmutableList.of()));
      }
    }

    // 2. Synthesize an orthogonal dedicated filter route-map when side-effect prefixes exist.
    if (!sideEffectPrefixes.isEmpty()) {
      String plName =
          ReactiveContext.uniquePrefixListName(
              provCfg, "SL_OFFER_" + consumer.toUpperCase(Locale.ROOT));
      String rmName =
          ReactiveContext.uniqueRouteMapName(
              provCfg, "SL_OFFER_OUT_" + consumer.toUpperCase(Locale.ROOT));
      List<String> pfxStrs = new ArrayList<>();
      for (Prefix p : demandedPrefixes) {
        pfxStrs.add(p.toString());
      }
      Collections.sort(pfxStrs);

      List<StarLoomEdit> edits = new ArrayList<>(channelEdits);
      edits.add(
          new StarLoomEdit(
              StarLoomEdit.Kind.CREATE_PREFIX_LIST,
              provider,
              plName,
              ImmutableMap.of("action", "PERMIT", "prefixes", String.join(",", pfxStrs)),
              "create offer prefix-list " + plName));
      edits.add(
          new StarLoomEdit(
              StarLoomEdit.Kind.CREATE_ROUTE_MAP,
              provider,
              rmName,
              ImmutableMap.of(),
              "create offer route-map " + rmName));
      edits.add(
          new StarLoomEdit(
              StarLoomEdit.Kind.ATTACH_PEER_POLICY,
              provider,
              rmName,
              ImmutableMap.of("peerDevice", consumer, "direction", "out", "routeMap", rmName),
              "attach " + rmName + " out on " + provider + " -> " + consumer));
      edits.add(
          new StarLoomEdit(
              StarLoomEdit.Kind.ADD_RM_CLAUSE,
              provider,
              rmName,
              ImmutableMap.of("seq", "10", "action", "PERMIT", "matchPrefixLists", plName),
              "permit offered prefixes in " + rmName));
      ctx.recordOption(
          outOptions,
          new Option(
              ctx.nextTrialId("offer_synth_rm"),
              prereqAssumes,
              observed,
              edits,
              ImmutableList.of(),
              ReactiveContext.collectEditObjectIds(edits),
              ImmutableList.of()));
    }
  }

  private List<NetworkIntent> detectOfferSideEffectResiduals(
      String provider, String consumer, String vrf, OfferPayload offer, ReactiveContext ctx) {
    List<NetworkIntent> residuals = new ArrayList<>();
    for (NetworkIntent intact : ctx.getIntactIntents()) {
      if (!consumer.equals(intact.getDevice()) || !vrf.equals(intact.getVrf())) {
        continue;
      }
      for (Prefix p : intact.getTarget().getMembers()) {
        RouteProfile offered = lookupOfferedRoute(offer, p);
        if (offered == null || !offered.isPresent()) {
          continue;
        }
        if ("isolation".equals(intact.getCategory())) {
          residuals.add(intact);
          break;
        }
        if ("waypointing".equals(intact.getCategory())) {
          String wp = extractWaypointQualifier(intact);
          ForwardingGraph graph = ctx.getSnapshot().getForwardingGraphs(vrf).get(p);
          if (wp != null && (graph == null || !ctx.peerReachesViaWaypoint(graph, provider, wp))) {
            residuals.add(intact);
            break;
          }
        }
      }
    }
    return residuals;
  }

  private static boolean routeMapFiltersCleanly(
      Configuration cfg,
      RoutingPolicy policy,
      Set<Prefix> demandedPrefixes,
      Set<Prefix> sideEffectPrefixes) {
    List<ClauseView> clauses = PolicyEditApplier.extractClauses(policy);
    if (clauses.isEmpty()) {
      return false;
    }
    for (Prefix p : demandedPrefixes) {
      if (!evaluateSimpleRouteMapAccept(cfg, clauses, p)) {
        return false;
      }
    }
    for (Prefix bad : sideEffectPrefixes) {
      if (evaluateSimpleRouteMapAccept(cfg, clauses, bad)) {
        return false;
      }
    }
    return true;
  }

  private static boolean evaluateSimpleRouteMapAccept(
      Configuration cfg, List<ClauseView> clauses, Prefix prefix) {
    for (ClauseView cv : clauses) {
      if (!cv.communityLists.isEmpty()) {
        continue;
      }
      if (cv.prefixLists.isEmpty()) {
        return cv.action == LineAction.PERMIT;
      }
      for (String plName : cv.prefixLists) {
        RouteFilterList rfl = cfg.getRouteFilterLists().get(plName);
        if (rfl != null && rfl.permits(prefix)) {
          return cv.action == LineAction.PERMIT;
        }
      }
    }
    return false;
  }

  @Nullable
  private static String extractWaypointQualifier(NetworkIntent intent) {
    for (SymbolicConstraint c : intent.getGoalConstraints()) {
      if (c.getLhs().getField() == RouteField.WAYPOINT_ALL_PATHS) {
        return c.getLhs().getQualifier();
      }
    }
    return null;
  }

  private static Set<Prefix> extractSideEffectPrefixes(
      List<NetworkIntent> residuals, Set<Prefix> demandedPrefixes) {
    Set<Prefix> bad = new LinkedHashSet<>();
    for (NetworkIntent ni : residuals) {
      for (Prefix p : ni.getTarget().getMembers()) {
        if (!demandedPrefixes.contains(p)) {
          bad.add(p);
        }
      }
    }
    return bad;
  }

  @Nullable
  private static RouteProfile lookupOfferedRoute(OfferPayload offer, Prefix prefix) {
    for (Map.Entry<PrefixTarget, RouteProfile> e : offer.getOfferedRoutes().entrySet()) {
      if (e.getKey().contains(prefix)) {
        return e.getValue();
      }
    }
    return null;
  }

  private static boolean isBooleanTrue(ConstraintOp op, ConstraintValue rhs) {
    return rhs.getKind() == ConstraintValue.Kind.BOOLEAN
        && ((op == ConstraintOp.EQ && Boolean.TRUE.equals(rhs.getBoolValue()))
            || (op == ConstraintOp.NE && Boolean.FALSE.equals(rhs.getBoolValue())));
  }
}
