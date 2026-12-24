package org.batfish.starloom.slice;

import static java.util.Objects.requireNonNull;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableSortedMap;
import com.google.common.collect.ImmutableSortedSet;
import java.util.ArrayList;
import java.util.Collection;
import java.util.Collections;
import java.util.Comparator;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.SortedMap;
import java.util.TreeMap;
import java.util.TreeSet;
import javax.annotation.Nonnull;
import org.batfish.datamodel.Configuration;
import org.batfish.datamodel.Ip;
import org.batfish.datamodel.Prefix;
import org.batfish.starloom.slice.PolicyPathAnalyzer.EbgpEdgeSpec;
import org.batfish.starloom.slice.PolicyPathAnalyzer.EdgeTransferResult;
import org.batfish.starloom.slice.SliceModel.BestRoute;
import org.batfish.starloom.slice.SliceModel.Goal;
import org.batfish.starloom.slice.SliceModel.LocalIntent;
import org.batfish.starloom.slice.SliceModel.RequestMessage;
import org.batfish.starloom.slice.SliceModel.SliceAction;
import org.batfish.starloom.slice.SliceModel.SliceAction.EdgeOp;
import org.batfish.starloom.slice.SliceModel.SymbolicRoute;

/**
 * Single Router-Slice Processing Element {@code SlicePE(R)}.
 *
 * <p>Strictly aligned 1-to-1 with SpecLoom's {@code Slice(R)}: owns all peers' export policies
 * toward {@code R}, {@code R}'s own import policies, {@code R}'s {@code OVERALL_BEST} selection,
 * active + candidate (missing) eBGP peers, and {@code R}'s local intents.
 */
public final class SlicePE {

  /** Immutable set of candidate {@link SliceAction}s applied during distributed search. */
  public static final class PlanState {
    @Nonnull public final ImmutableList<SliceAction> actions;
    private final int _totalCost;

    private PlanState(@Nonnull Collection<SliceAction> actions) {
      List<SliceAction> sorted = new ArrayList<>(new LinkedHashSet<>(actions));
      Collections.sort(sorted);
      this.actions = ImmutableList.copyOf(sorted);
      int c = 0;
      for (SliceAction a : this.actions) {
        c += a.cost();
      }
      _totalCost = c;
    }

    public static PlanState empty() {
      return new PlanState(Collections.emptyList());
    }

    @Nonnull
    public PlanState withActions(@Nonnull Collection<SliceAction> extra) {
      List<SliceAction> combined = new ArrayList<>(actions);
      combined.addAll(extra);
      return new PlanState(combined);
    }

    public int totalCost() {
      return _totalCost;
    }

    public boolean isSliceModified(@Nonnull String router) {
      for (SliceAction a : actions) {
        if (a.sliceOwner.equals(router)) {
          return true;
        }
        if (a.kind == SliceAction.Kind.OPEN_NEIGHBOR && router.equals(a.peer)) {
          return true;
        }
      }
      return false;
    }

    public boolean isNeighborOpened(@Nonnull String a, @Nonnull String b) {
      for (SliceAction act : actions) {
        if (act.kind == SliceAction.Kind.OPEN_NEIGHBOR) {
          if ((a.equals(act.sliceOwner) && b.equals(act.peer))
              || (b.equals(act.sliceOwner) && a.equals(act.peer))) {
            return true;
          }
        }
      }
      return false;
    }

    public boolean isMultipathEnabled(@Nonnull String router) {
      for (SliceAction act : actions) {
        if (act.kind == SliceAction.Kind.SET_MULTIPATH && router.equals(act.sliceOwner)) {
          return true;
        }
      }
      return false;
    }

    public boolean isOriginated(@Nonnull String router, @Nonnull Prefix prefix) {
      for (SliceAction act : actions) {
        if (act.kind == SliceAction.Kind.ORIGINATE_PREFIX
            && router.equals(act.sliceOwner)
            && prefix.equals(act.prefix)) {
          return true;
        }
      }
      return false;
    }

    @Nonnull
    public List<SliceAction> edgeOverrides(
        @Nonnull String sliceOwner, @Nonnull String peer, @Nonnull Prefix prefix) {
      List<SliceAction> out = new ArrayList<>();
      for (SliceAction act : actions) {
        if (act.kind == SliceAction.Kind.MODIFY_EDGE_TRANSFER
            && sliceOwner.equals(act.sliceOwner)
            && peer.equals(act.peer)
            && prefix.equals(act.prefix)) {
          out.add(act);
        }
      }
      return out;
    }

    @Nonnull
    public String canonicalKey() {
      StringBuilder sb = new StringBuilder();
      for (SliceAction a : actions) {
        sb.append(a.canonicalKey()).append(';');
      }
      return sb.toString();
    }
  }

  /** Complete result of evaluating {@code Slice(R)} on one prefix. */
  public static final class SliceEvalResult {
    @Nonnull public final BestRoute bestRoute;
    @Nonnull public final ImmutableSortedMap<String, EdgeTransferResult> edgeResults;
    @Nonnull public final ImmutableSortedSet<String> activePeers;
    public final boolean multipathEnabled;
    public final boolean multipathRelax;

    public SliceEvalResult(
        @Nonnull BestRoute bestRoute,
        @Nonnull Map<String, EdgeTransferResult> edgeResults,
        @Nonnull Set<String> activePeers,
        boolean multipathEnabled,
        boolean multipathRelax) {
      this.bestRoute = requireNonNull(bestRoute, "bestRoute");
      this.edgeResults = ImmutableSortedMap.copyOf(edgeResults);
      this.activePeers = ImmutableSortedSet.copyOf(activePeers);
      this.multipathEnabled = multipathEnabled;
      this.multipathRelax = multipathRelax;
    }
  }

  /** Local slice actions + upstream REQUESTs proposed by one {@code SlicePE} for a {@link Goal}. */
  public static final class ProposedOptions {
    @Nonnull public final ImmutableList<ImmutableList<SliceAction>> localActionBundles;
    @Nonnull public final ImmutableList<RequestMessage> upstreamRequests;

    public ProposedOptions(
        @Nonnull List<List<SliceAction>> localActionBundles,
        @Nonnull List<RequestMessage> upstreamRequests) {
      ImmutableList.Builder<ImmutableList<SliceAction>> b = ImmutableList.builder();
      for (List<SliceAction> bundle : localActionBundles) {
        b.add(ImmutableList.copyOf(bundle));
      }
      this.localActionBundles = b.build();
      this.upstreamRequests = ImmutableList.copyOf(upstreamRequests);
    }
  }

  @Nonnull public final String router;
  public final long localAsn;
  public final boolean baselineMultipath;
  public final boolean baselineMultipathRelax;
  public final boolean alwaysCompareMed;
  @Nonnull public final ImmutableSortedMap<String, EbgpEdgeSpec> activeEdges;
  @Nonnull public final ImmutableSortedMap<String, EbgpEdgeSpec> candidateEdges;
  @Nonnull public final ImmutableSortedSet<Prefix> baselineOriginatedPrefixes;
  @Nonnull public final ImmutableSortedSet<Prefix> connectedCandidatePrefixes;
  @Nonnull public final ImmutableSortedMap<Prefix, ImmutableList<LocalIntent>> intentsByPrefix;

  public SlicePE(
      @Nonnull String router,
      long localAsn,
      boolean baselineMultipath,
      boolean baselineMultipathRelax,
      boolean alwaysCompareMed,
      @Nonnull Map<String, EbgpEdgeSpec> activeEdges,
      @Nonnull Map<String, EbgpEdgeSpec> candidateEdges,
      @Nonnull Set<Prefix> baselineOriginatedPrefixes,
      @Nonnull Set<Prefix> connectedCandidatePrefixes,
      @Nonnull Map<Prefix, List<LocalIntent>> intentsByPrefix) {
    this.router = requireNonNull(router, "router");
    this.localAsn = localAsn;
    this.baselineMultipath = baselineMultipath;
    this.baselineMultipathRelax = baselineMultipathRelax;
    this.alwaysCompareMed = alwaysCompareMed;
    this.activeEdges = ImmutableSortedMap.copyOf(activeEdges);
    this.candidateEdges = ImmutableSortedMap.copyOf(candidateEdges);
    this.baselineOriginatedPrefixes = ImmutableSortedSet.copyOf(baselineOriginatedPrefixes);
    this.connectedCandidatePrefixes = ImmutableSortedSet.copyOf(connectedCandidatePrefixes);
    ImmutableSortedMap.Builder<Prefix, ImmutableList<LocalIntent>> ib =
        ImmutableSortedMap.naturalOrder();
    for (Map.Entry<Prefix, List<LocalIntent>> e : intentsByPrefix.entrySet()) {
      ib.put(e.getKey(), ImmutableList.copyOf(e.getValue()));
    }
    this.intentsByPrefix = ib.build();
  }

  /** Returns all currently active eBGP edges under {@code plan} (baseline + opened neighbors). */
  @Nonnull
  public SortedMap<String, EbgpEdgeSpec> effectiveActiveEdges(@Nonnull PlanState plan) {
    SortedMap<String, EbgpEdgeSpec> out = new TreeMap<>(activeEdges);
    for (Map.Entry<String, EbgpEdgeSpec> e : candidateEdges.entrySet()) {
      if (plan.isNeighborOpened(router, e.getKey())) {
        out.put(e.getKey(), e.getValue());
      }
    }
    return out;
  }

  /** Evaluates {@code Slice(R)} on {@code prefix} given direct neighbors' {@code OVERALL_BEST}. */
  @Nonnull
  public SliceEvalResult evaluate(
      @Nonnull Prefix prefix,
      @Nonnull Map<String, BestRoute> peerBests,
      @Nonnull Map<String, Configuration> configs,
      @Nonnull PlanState plan) {
    SortedMap<String, EbgpEdgeSpec> edges = effectiveActiveEdges(plan);
    boolean mp = baselineMultipath || plan.isMultipathEnabled(router);
    boolean mpRelax = baselineMultipathRelax || plan.isMultipathEnabled(router);
    Configuration ownerCfg = configs.get(router);

    Map<String, EdgeTransferResult> edgeResults = new TreeMap<>();
    Map<String, SymbolicRoute> permitted = new TreeMap<>();
    for (Map.Entry<String, EbgpEdgeSpec> ee : edges.entrySet()) {
      String peer = ee.getKey();
      BestRoute peerBest = peerBests.get(peer);
      if (peerBest == null || !peerBest.isPresent() || peerBest.exportBest == null) {
        continue;
      }
      List<SliceAction> overrides = plan.edgeOverrides(router, peer, prefix);
      EdgeTransferResult res =
          PolicyPathAnalyzer.evaluateEdge(
              ee.getValue(), configs.get(peer), ownerCfg, peerBest.exportBest, overrides);
      edgeResults.put(peer, res);
      if (res.permitted && res.importedRoute != null) {
        permitted.put(peer, res.importedRoute);
      }
    }

    boolean originated =
        baselineOriginatedPrefixes.contains(prefix) || plan.isOriginated(router, prefix);
    if (originated) {
      SymbolicRoute localRoute = SymbolicRoute.originated(prefix, router);
      boolean localWins = true;
      for (SymbolicRoute cand : permitted.values()) {
        if (cand.weight > localRoute.weight
            || (cand.weight == localRoute.weight && cand.localPref > localRoute.localPref)) {
          localWins = false;
          break;
        }
      }
      if (localWins) {
        return new SliceEvalResult(
            BestRoute.local(localRoute), edgeResults, edges.keySet(), mp, mpRelax);
      }
    }

    if (permitted.isEmpty()) {
      return new SliceEvalResult(
          BestRoute.absent(prefix), edgeResults, edges.keySet(), mp, mpRelax);
    }

    // RFC 4271 §9.1.2.2 staged elimination: Weight -> LocalPref -> AsPathLen -> MED -> Multipath.
    List<String> survivors = new ArrayList<>(permitted.keySet());
    int maxWeight = survivors.stream().mapToInt(p -> permitted.get(p).weight).max().orElse(0);
    survivors.removeIf(p -> permitted.get(p).weight < maxWeight);

    long maxLp = survivors.stream().mapToLong(p -> permitted.get(p).localPref).max().orElse(0L);
    survivors.removeIf(p -> permitted.get(p).localPref < maxLp);

    long minLen =
        survivors.stream().mapToLong(p -> permitted.get(p).asPathLen()).min().orElse(Long.MAX_VALUE);
    survivors.removeIf(p -> permitted.get(p).asPathLen() > minLen);

    // MED elimination (safe non-transitive comparison per neighboring AS unless alwaysCompareMed).
    if (survivors.size() > 1) {
      if (alwaysCompareMed) {
        long minMed =
            survivors.stream().mapToLong(p -> permitted.get(p).med).min().orElse(Long.MAX_VALUE);
        survivors.removeIf(p -> permitted.get(p).med > minMed);
      } else {
        Set<String> medEliminated = new LinkedHashSet<>();
        for (String a : survivors) {
          long aAs = edges.get(a).peerAsn;
          long aMed = permitted.get(a).med;
          for (String b : survivors) {
            if (!a.equals(b) && edges.get(b).peerAsn == aAs && permitted.get(b).med < aMed) {
              medEliminated.add(a);
              break;
            }
          }
        }
        survivors.removeAll(medEliminated);
      }
    }

    // Deterministic tie-breaker for best export representative (lowest peer routerId, then name).
    survivors.sort(
        Comparator.comparing(
                (String p) -> {
                  Ip rid = edges.get(p).peerRouterId;
                  return rid != null ? rid.asLong() : Long.MAX_VALUE;
                })
            .thenComparing(Comparator.naturalOrder()));
    String bestPeer = survivors.get(0);
    SymbolicRoute bestRoute = permitted.get(bestPeer);

    Map<String, SymbolicRoute> winners = new TreeMap<>();
    if (mp) {
      for (String p : survivors) {
        SymbolicRoute r = permitted.get(p);
        if (r.med != bestRoute.med) {
          continue;
        }
        if (!mpRelax && !r.asPath.equals(bestRoute.asPath)) {
          continue;
        }
        winners.put(p, r);
      }
    } else {
      winners.put(bestPeer, bestRoute);
    }

    return new SliceEvalResult(
        BestRoute.learned(prefix, winners, bestRoute), edgeResults, edges.keySet(), mp, mpRelax);
  }

  /**
   * Declaratively proposes local {@link SliceAction} bundles and upstream {@link RequestMessage}s
   * to achieve {@code goal} on {@code prefix}.
   */
  @Nonnull
  public ProposedOptions proposeOptions(
      @Nonnull Prefix prefix,
      @Nonnull Goal goal,
      @Nonnull SliceEvalResult current,
      @Nonnull Map<String, BestRoute> peerBests,
      @Nonnull Map<String, Configuration> configs,
      @Nonnull PlanState plan) {
    List<List<SliceAction>> localBundles = new ArrayList<>();
    List<RequestMessage> requests = new ArrayList<>();
    SortedMap<String, EbgpEdgeSpec> active = effectiveActiveEdges(plan);

    switch (goal.kind) {
      case ABSENT:
        proposeAbsent(prefix, current, active, localBundles, requests);
        break;
      case REACHABLE:
        proposeReachable(prefix, current, active, peerBests, plan, localBundles, requests);
        break;
      case SELECT_EXACT_PEERS:
        proposeSelectPeers(
            prefix, goal.peers, current, active, peerBests, configs, localBundles, requests);
        break;
      case SELECT_K_PATHS:
        proposeSelectKPaths(
            prefix,
            (int) goal.numericParam,
            current,
            active,
            peerBests,
            configs,
            localBundles,
            requests);
        break;
      case AVOID_PEER:
        proposeAvoidPeer(
            prefix,
            goal.peers.first(),
            current,
            active,
            peerBests,
            localBundles,
            requests);
        break;
      case INCREASE_AS_PATH_LEN:
        proposeIncreaseAsPathLen(prefix, goal.numericParam, current, active, localBundles, requests);
        break;
      case CARRY_COMMUNITY:
        if (goal.community != null) {
          proposeCarryCommunity(prefix, goal.community, current, active, localBundles, requests);
        }
        break;
      default:
        break;
    }

    return new ProposedOptions(localBundles, requests);
  }

  private void proposeAbsent(
      Prefix prefix,
      SliceEvalResult current,
      SortedMap<String, EbgpEdgeSpec> active,
      List<List<SliceAction>> localBundles,
      List<RequestMessage> requests) {
    List<SliceAction> denyAll = new ArrayList<>();
    for (Map.Entry<String, EdgeTransferResult> e : current.edgeResults.entrySet()) {
      if (e.getValue().permitted) {
        EbgpEdgeSpec spec = active.get(e.getKey());
        denyAll.add(
            SliceAction.edgeTransfer(
                router,
                e.getKey(),
                prefix,
                EdgeOp.DENY,
                0L,
                null,
                spec != null && spec.isMissingImportPolicySlot()));
        requests.add(
            new RequestMessage(
                router, e.getKey(), prefix, Goal.absent(), "stop advertising isolated prefix"));
      }
    }
    if (!denyAll.isEmpty()) {
      localBundles.add(denyAll);
    }
  }

  private void proposeReachable(
      Prefix prefix,
      SliceEvalResult current,
      SortedMap<String, EbgpEdgeSpec> active,
      Map<String, BestRoute> peerBests,
      PlanState plan,
      List<List<SliceAction>> localBundles,
      List<RequestMessage> requests) {
    // 1. Local missing origination on connected prefix.
    if (connectedCandidatePrefixes.contains(prefix)
        && !baselineOriginatedPrefixes.contains(prefix)
        && !plan.isOriginated(router, prefix)) {
      localBundles.add(Collections.singletonList(SliceAction.originatePrefix(router, prefix)));
    }
    // 2. Local PERMIT on active peers currently denied by policy (not loop-blocked).
    for (Map.Entry<String, EbgpEdgeSpec> ee : active.entrySet()) {
      String peer = ee.getKey();
      BestRoute pb = peerBests.get(peer);
      if (pb != null && pb.isPresent()) {
        EdgeTransferResult er = current.edgeResults.get(peer);
        if (er != null && !er.permitted && !er.loopBlocked) {
          localBundles.add(
              Collections.singletonList(
                  SliceAction.edgeTransfer(
                      router,
                      peer,
                      prefix,
                      EdgeOp.PERMIT,
                      0L,
                      null,
                      ee.getValue().isMissingImportPolicySlot())));
        }
      } else {
        requests.add(
            new RequestMessage(
                router, peer, prefix, Goal.reachable(), "need route for unreachable prefix"));
      }
    }
    // 3. Missing eBGP neighbor (candidate peer with route available, or request upstream via it).
    for (Map.Entry<String, EbgpEdgeSpec> ce : candidateEdges.entrySet()) {
      String cand = ce.getKey();
      if (active.containsKey(cand)) {
        continue;
      }
      BestRoute cb = peerBests.get(cand);
      if (cb != null
          && cb.isPresent()
          && cb.exportBest != null
          && !cb.exportBest.asPath.containsAs(localAsn)) {
        localBundles.add(Collections.singletonList(SliceAction.openNeighbor(router, cand)));
      }
    }
  }

  private void proposeSelectKPaths(
      Prefix prefix,
      int k,
      SliceEvalResult current,
      SortedMap<String, EbgpEdgeSpec> active,
      Map<String, BestRoute> peerBests,
      Map<String, Configuration> configs,
      List<List<SliceAction>> localBundles,
      List<RequestMessage> requests) {
    // Rank candidate peers: currently permitted > currently present > candidate missing neighbors > others.
    List<String> pool = new ArrayList<>();
    for (String p : active.keySet()) {
      EdgeTransferResult er = current.edgeResults.get(p);
      if (er == null || !er.loopBlocked) {
        pool.add(p);
      }
    }
    for (String c : candidateEdges.keySet()) {
      if (!active.containsKey(c)) {
        BestRoute cb = peerBests.get(c);
        if (cb == null || !cb.isPresent() || !cb.exportBest.asPath.containsAs(localAsn)) {
          pool.add(c);
        }
      }
    }
    if (pool.size() < k) {
      return;
    }
    List<Set<String>> subsets = new ArrayList<>();
    collectSubsets(pool, k, 0, new ArrayList<>(), subsets);
    // Prioritize subsets whose peers already advertise the prefix.
    subsets.sort(
        Comparator.comparingInt(
                (Set<String> s) -> {
                  int score = 0;
                  for (String p : s) {
                    if (active.containsKey(p)) {
                      score += 10;
                    }
                    BestRoute pb = peerBests.get(p);
                    if (pb != null && pb.isPresent()) {
                      score += 100;
                    }
                    EdgeTransferResult er = current.edgeResults.get(p);
                    if (er != null && er.permitted) {
                      score += 1000;
                    }
                  }
                  return -score;
                })
            .thenComparing(Object::toString));

    int limit = Math.min(subsets.size(), 6);
    for (int i = 0; i < limit; i++) {
      proposeSelectPeers(
          prefix, subsets.get(i), current, active, peerBests, configs, localBundles, requests);
    }
  }

  private void proposeSelectPeers(
      Prefix prefix,
      Set<String> targetPeers,
      SliceEvalResult current,
      SortedMap<String, EbgpEdgeSpec> active,
      Map<String, BestRoute> peerBests,
      Map<String, Configuration> configs,
      List<List<SliceAction>> localBundles,
      List<RequestMessage> requests) {
    if (targetPeers.isEmpty()) {
      return;
    }
    List<SliceAction> baseActions = new ArrayList<>();
    if (targetPeers.size() > 1 && !(current.multipathEnabled && current.multipathRelax)) {
      baseActions.add(SliceAction.enableMultipath(router));
    }

    Map<String, SymbolicRoute> targetRoutes = new LinkedHashMap<>();
    boolean missingUpstream = false;
    for (String tp : targetPeers) {
      EbgpEdgeSpec spec = active.get(tp);
      if (spec == null) {
        spec = candidateEdges.get(tp);
        if (spec == null) {
          return;
        }
        baseActions.add(SliceAction.openNeighbor(router, tp));
      }
      BestRoute pb = peerBests.get(tp);
      if (pb == null || !pb.isPresent() || pb.exportBest == null) {
        requests.add(
            new RequestMessage(
                router, tp, prefix, Goal.reachable(), "need path from peer for target selection"));
        missingUpstream = true;
        continue;
      }
      EdgeTransferResult er = current.edgeResults.get(tp);
      if (er != null && er.loopBlocked) {
        return;
      }
      if (er == null || !er.permitted || er.importedRoute == null) {
        if (active.containsKey(tp)) {
          baseActions.add(
              SliceAction.edgeTransfer(
                  router, tp, prefix, EdgeOp.PERMIT, 0L, null, spec.isMissingImportPolicySlot()));
        }
        EdgeTransferResult probe =
            PolicyPathAnalyzer.evaluateEdge(
                spec,
                configs.get(tp),
                configs.get(router),
                pb.exportBest,
                active.containsKey(tp)
                    ? Collections.singletonList(
                        SliceAction.edgeTransfer(
                            router, tp, prefix, EdgeOp.PERMIT, 0L, null, spec.isMissingImportPolicySlot()))
                    : Collections.emptyList());
        if (!probe.permitted || probe.importedRoute == null) {
          return;
        }
        targetRoutes.put(tp, probe.importedRoute);
      } else {
        targetRoutes.put(tp, er.importedRoute);
      }
    }

    if (missingUpstream) {
      if (!baseActions.isEmpty()) {
        localBundles.add(baseActions);
      }
      return;
    }

    // Equalize LP and AS-path length across all target peers!
    long maxLen =
        targetRoutes.values().stream().mapToLong(SymbolicRoute::asPathLen).max().orElse(0L);
    long targetLp =
        targetRoutes.values().stream().mapToLong(r -> r.localPref).max().orElse(SliceModel.DEFAULT_LOCAL_PREF);

    // Check if any unwanted active peer would beat or tie targetPeers at (targetLp, maxLen).
    long maxUnwantedLp = Long.MIN_VALUE;
    List<String> competingUnwanted = new ArrayList<>();
    for (Map.Entry<String, EdgeTransferResult> ee : current.edgeResults.entrySet()) {
      String u = ee.getKey();
      if (targetPeers.contains(u) || !ee.getValue().permitted || ee.getValue().importedRoute == null) {
        continue;
      }
      SymbolicRoute ur = ee.getValue().importedRoute;
      if (ur.localPref > targetLp || (ur.localPref == targetLp && ur.asPathLen() <= maxLen)) {
        competingUnwanted.add(u);
        maxUnwantedLp = Math.max(maxUnwantedLp, ur.localPref);
      }
    }
    if (!competingUnwanted.isEmpty()) {
      targetLp = Math.max(targetLp, maxUnwantedLp + 10L);
    }

    List<SliceAction> equalizeLocal = new ArrayList<>(baseActions);
    for (Map.Entry<String, SymbolicRoute> e : targetRoutes.entrySet()) {
      String tp = e.getKey();
      SymbolicRoute tr = e.getValue();
      EbgpEdgeSpec spec = active.getOrDefault(tp, candidateEdges.get(tp));
      boolean missingSlot = spec != null && spec.isMissingImportPolicySlot();
      if (tr.localPref != targetLp) {
        equalizeLocal.add(
            SliceAction.edgeTransfer(router, tp, prefix, EdgeOp.SET_LP, targetLp, null, missingSlot));
      }
      long delta = maxLen - tr.asPathLen();
      if (delta > 0) {
        equalizeLocal.add(
            SliceAction.edgeTransfer(router, tp, prefix, EdgeOp.PREPEND, delta, null, missingSlot));
        // Also emit upstream REQUEST so distributed search can compare upstream vs local!
        requests.add(
            new RequestMessage(
                router,
                tp,
                prefix,
                Goal.increaseAsPathLen(delta),
                "equalize AS-path length with sibling ECMP peer"));
      }
    }
    if (!equalizeLocal.isEmpty()) {
      localBundles.add(equalizeLocal);
    }

    // Alternative when unwanted peers compete: deny or demote unwanted peer instead of raising LP.
    if (!competingUnwanted.isEmpty()) {
      List<SliceAction> demoteUnwanted = new ArrayList<>(baseActions);
      for (String u : competingUnwanted) {
        EbgpEdgeSpec spec = active.get(u);
        demoteUnwanted.add(
            SliceAction.edgeTransfer(
                router, u, prefix, EdgeOp.DENY, 0L, null, spec != null && spec.isMissingImportPolicySlot()));
      }
      localBundles.add(demoteUnwanted);
    }
  }

  private void proposeAvoidPeer(
      Prefix prefix,
      String badPeer,
      SliceEvalResult current,
      SortedMap<String, EbgpEdgeSpec> active,
      Map<String, BestRoute> peerBests,
      List<List<SliceAction>> localBundles,
      List<RequestMessage> requests) {
    EbgpEdgeSpec badSpec = active.get(badPeer);
    if (badSpec != null) {
      localBundles.add(
          Collections.singletonList(
              SliceAction.edgeTransfer(
                  router,
                  badPeer,
                  prefix,
                  EdgeOp.DENY,
                  0L,
                  null,
                  badSpec.isMissingImportPolicySlot())));
    }
    // Also ensure an alternative peer is available if badPeer was the sole route.
    for (String other : active.keySet()) {
      if (other.equals(badPeer)) {
        continue;
      }
      EdgeTransferResult er = current.edgeResults.get(other);
      if (er != null && !er.permitted && !er.loopBlocked) {
        EbgpEdgeSpec oSpec = active.get(other);
        localBundles.add(
            Collections.singletonList(
                SliceAction.edgeTransfer(
                    router,
                    other,
                    prefix,
                    EdgeOp.PERMIT,
                    0L,
                    null,
                    oSpec.isMissingImportPolicySlot())));
      } else if (peerBests.get(other) == null || !peerBests.get(other).isPresent()) {
        requests.add(
            new RequestMessage(
                router, other, prefix, Goal.reachable(), "need alternate path avoiding " + badPeer));
      }
    }
  }

  private void proposeIncreaseAsPathLen(
      Prefix prefix,
      long delta,
      SliceEvalResult current,
      SortedMap<String, EbgpEdgeSpec> active,
      List<List<SliceAction>> localBundles,
      List<RequestMessage> requests) {
    if (delta <= 0 || !current.bestRoute.isPresent() || current.bestRoute.locallyOriginated) {
      return;
    }
    List<SliceAction> prependWinners = new ArrayList<>();
    for (String winPeer : current.bestRoute.selectedPeers()) {
      EbgpEdgeSpec spec = active.get(winPeer);
      prependWinners.add(
          SliceAction.edgeTransfer(
              router,
              winPeer,
              prefix,
              EdgeOp.PREPEND,
              delta,
              null,
              spec != null && spec.isMissingImportPolicySlot()));
      requests.add(
          new RequestMessage(
              router,
              winPeer,
              prefix,
              Goal.increaseAsPathLen(delta),
              "propagate AS-path length increase upstream"));
    }
    if (!prependWinners.isEmpty()) {
      localBundles.add(prependWinners);
    }
  }

  private void proposeCarryCommunity(
      Prefix prefix,
      org.batfish.datamodel.bgp.community.StandardCommunity comm,
      SliceEvalResult current,
      SortedMap<String, EbgpEdgeSpec> active,
      List<List<SliceAction>> localBundles,
      List<RequestMessage> requests) {
    if (!current.bestRoute.isPresent() || current.bestRoute.locallyOriginated) {
      return;
    }
    List<SliceAction> tagWinners = new ArrayList<>();
    for (String winPeer : current.bestRoute.selectedPeers()) {
      EbgpEdgeSpec spec = active.get(winPeer);
      tagWinners.add(
          SliceAction.edgeTransfer(
              router,
              winPeer,
              prefix,
              EdgeOp.ADD_COMMUNITY,
              0L,
              comm,
              spec != null && spec.isMissingImportPolicySlot()));
      requests.add(
          new RequestMessage(
              router,
              winPeer,
              prefix,
              Goal.carryCommunity(comm),
              "propagate required community upstream"));
    }
    if (!tagWinners.isEmpty()) {
      localBundles.add(tagWinners);
    }
  }

  private static void collectSubsets(
      List<String> pool, int k, int idx, List<String> cur, List<Set<String>> out) {
    if (cur.size() == k) {
      out.add(new TreeSet<>(cur));
      return;
    }
    if (idx >= pool.size() || cur.size() + (pool.size() - idx) < k) {
      return;
    }
    cur.add(pool.get(idx));
    collectSubsets(pool, k, idx + 1, cur, out);
    cur.remove(cur.size() - 1);
    collectSubsets(pool, k, idx + 1, cur, out);
  }
}
