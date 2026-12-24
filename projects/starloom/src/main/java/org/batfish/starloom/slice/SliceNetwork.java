package org.batfish.starloom.slice;

import static java.util.Objects.requireNonNull;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableSortedMap;
import com.google.common.collect.ImmutableSortedSet;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Collections;
import java.util.Deque;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.SortedMap;
import java.util.TreeMap;
import java.util.TreeSet;
import javax.annotation.Nonnull;
import javax.annotation.Nullable;
import org.batfish.datamodel.BgpActivePeerConfig;
import org.batfish.datamodel.BgpProcess;
import org.batfish.datamodel.ConcreteInterfaceAddress;
import org.batfish.datamodel.Configuration;
import org.batfish.datamodel.Edge;
import org.batfish.datamodel.Interface;
import org.batfish.datamodel.Ip;
import org.batfish.datamodel.MultipathEquivalentAsPathMatchMode;
import org.batfish.datamodel.Prefix;
import org.batfish.datamodel.StaticRoute;
import org.batfish.datamodel.Vrf;
import org.batfish.starloom.edit.PolicyEditApplier;
import org.batfish.starloom.sim.BatfishSimulationAdapter.SimulationSnapshot;
import org.batfish.starloom.sim.PolicySliceInspector;
import org.batfish.starloom.slice.PolicyPathAnalyzer.EbgpEdgeSpec;
import org.batfish.starloom.slice.SliceModel.BestRoute;
import org.batfish.starloom.slice.SliceModel.LocalIntent;
import org.batfish.starloom.slice.SliceModel.OfferMessage;
import org.batfish.starloom.slice.SliceModel.ReplyMessage;
import org.batfish.starloom.slice.SlicePE.PlanState;
import org.batfish.starloom.slice.SlicePE.SliceEvalResult;

/**
 * Network of eBGP {@link SlicePE} nodes running prefix-incremental {@code OFFER(primary,
 * side-effect)} wavefront convergence and backward {@code REPLY} intent/cycle auditing.
 */
public final class SliceNetwork {

  private static final String VRF = Configuration.DEFAULT_VRF_NAME;

  /** Converged state across all routers and tracked prefixes for one {@link PlanState}. */
  public static final class ConvergedState {
    @Nonnull public final PlanState plan;
    public final boolean converged;
    public final boolean fibAcyclic;
    @Nonnull public final ImmutableSortedMap<Prefix, ImmutableSortedMap<String, SliceEvalResult>> evalsByPrefix;
    @Nonnull public final ImmutableList<LocalIntent> brokenIntents;
    @Nonnull public final ImmutableList<LocalIntent> brokenIntactIntents;
    @Nonnull public final ImmutableList<OfferMessage> offersEmitted;
    @Nonnull public final ImmutableList<ReplyMessage> replies;
    @Nonnull public final ImmutableList<String> cycleErrors;
    public final int simulatedPrefixCount;

    public ConvergedState(
        @Nonnull PlanState plan,
        boolean converged,
        boolean fibAcyclic,
        @Nonnull Map<Prefix, Map<String, SliceEvalResult>> evalsByPrefix,
        @Nonnull List<LocalIntent> brokenIntents,
        @Nonnull List<LocalIntent> brokenIntactIntents,
        @Nonnull List<OfferMessage> offersEmitted,
        @Nonnull List<ReplyMessage> replies,
        @Nonnull List<String> cycleErrors,
        int simulatedPrefixCount) {
      this.plan = requireNonNull(plan, "plan");
      this.converged = converged;
      this.fibAcyclic = fibAcyclic;
      ImmutableSortedMap.Builder<Prefix, ImmutableSortedMap<String, SliceEvalResult>> eb =
          ImmutableSortedMap.naturalOrder();
      for (Map.Entry<Prefix, Map<String, SliceEvalResult>> e : evalsByPrefix.entrySet()) {
        eb.put(e.getKey(), ImmutableSortedMap.copyOf(e.getValue()));
      }
      this.evalsByPrefix = eb.build();
      this.brokenIntents = ImmutableList.copyOf(brokenIntents);
      this.brokenIntactIntents = ImmutableList.copyOf(brokenIntactIntents);
      this.offersEmitted = ImmutableList.copyOf(offersEmitted);
      this.replies = ImmutableList.copyOf(replies);
      this.cycleErrors = ImmutableList.copyOf(cycleErrors);
      this.simulatedPrefixCount = simulatedPrefixCount;
    }

    public boolean allIntentsSatisfied() {
      return converged && fibAcyclic && brokenIntents.isEmpty();
    }

    @Nonnull
    public BestRoute bestOf(@Nonnull String router, @Nonnull Prefix prefix) {
      Map<String, SliceEvalResult> byDev = evalsByPrefix.get(prefix);
      if (byDev == null || !byDev.containsKey(router)) {
        return BestRoute.absent(prefix);
      }
      return byDev.get(router).bestRoute;
    }

    @Nonnull
    public Map<String, BestRoute> peerBestsFor(@Nonnull String router, @Nonnull Prefix prefix) {
      Map<String, SliceEvalResult> byDev = evalsByPrefix.get(prefix);
      if (byDev == null) {
        return Collections.emptyMap();
      }
      Map<String, BestRoute> out = new TreeMap<>();
      for (Map.Entry<String, SliceEvalResult> e : byDev.entrySet()) {
        if (!e.getKey().equals(router)) {
          out.put(e.getKey(), e.getValue().bestRoute);
        }
      }
      return out;
    }
  }

  @Nonnull public final SortedMap<String, Configuration> configs;
  @Nonnull public final ImmutableSortedMap<String, SlicePE> slices;
  @Nonnull public final ImmutableSortedSet<Prefix> trackedPrefixes;
  @Nonnull public final ImmutableList<LocalIntent> allIntents;

  private SliceNetwork(
      @Nonnull SortedMap<String, Configuration> configs,
      @Nonnull Map<String, SlicePE> slices,
      @Nonnull Set<Prefix> trackedPrefixes,
      @Nonnull List<LocalIntent> allIntents) {
    this.configs = Collections.unmodifiableSortedMap(new TreeMap<>(configs));
    this.slices = ImmutableSortedMap.copyOf(slices);
    this.trackedPrefixes = ImmutableSortedSet.copyOf(trackedPrefixes);
    this.allIntents = ImmutableList.copyOf(allIntents);
  }

  /** Builds a {@link SliceNetwork} directly from a Batfish {@link SimulationSnapshot}. */
  @Nonnull
  public static SliceNetwork fromSnapshot(
      @Nonnull SimulationSnapshot snap, @Nonnull List<LocalIntent> intents) {
    SortedMap<String, Configuration> configs = snap.getConfigurations();
    PolicySliceInspector inspector = new PolicySliceInspector(snap);

    Map<String, Map<Prefix, List<LocalIntent>>> intentsByDevPrefix = new TreeMap<>();
    Set<Prefix> tracked = new TreeSet<>();
    for (LocalIntent intent : intents) {
      tracked.add(intent.prefix);
      intentsByDevPrefix
          .computeIfAbsent(intent.device, k -> new TreeMap<>())
          .computeIfAbsent(intent.prefix, k -> new ArrayList<>())
          .add(intent);
    }

    // Collect connected / static backing prefixes & baseline BGP originations per router.
    Map<String, Set<Prefix>> connectedByDev = new TreeMap<>();
    Map<String, Set<Prefix>> originatedByDev = new TreeMap<>();
    Map<String, Long> asnByDev = new TreeMap<>();
    for (Map.Entry<String, Configuration> ce : configs.entrySet()) {
      String dev = ce.getKey();
      Configuration cfg = ce.getValue();
      Long asn = inspector.getDeviceAsn(VRF, dev);
      if (asn != null) {
        asnByDev.put(dev, asn);
      }
      Set<Prefix> backing = new TreeSet<>();
      for (Interface iface : cfg.getAllInterfaces(VRF).values()) {
        if (!iface.getActive()) {
          continue;
        }
        for (ConcreteInterfaceAddress addr : iface.getAllConcreteAddresses()) {
          backing.add(addr.getPrefix());
        }
      }
      Vrf vrf = cfg.getVrfs().get(VRF);
      if (vrf != null) {
        for (StaticRoute sr : vrf.getStaticRoutes()) {
          backing.add(sr.getNetwork());
        }
      }
      connectedByDev.put(dev, backing);

      Set<Prefix> orig = new TreeSet<>();
      for (Prefix p : backing) {
        if (inspector.hasBgpOrigination(VRF, dev, p)) {
          orig.add(p);
          tracked.add(p);
        }
      }
      originatedByDev.put(dev, orig);
    }
    // Also check tracked intent prefixes against hasBgpOrigination (in case of aggregate/null0).
    for (String dev : configs.keySet()) {
      Set<Prefix> backing = connectedByDev.getOrDefault(dev, Collections.emptySet());
      Set<Prefix> orig = originatedByDev.computeIfAbsent(dev, k -> new TreeSet<>());
      for (Prefix p : tracked) {
        if (backing.contains(p) && inspector.hasBgpOrigination(VRF, dev, p)) {
          orig.add(p);
        }
      }
    }

    // Build Layer-3 adjacency map to discover candidate (missing/broken) eBGP neighbors!
    Map<String, Set<String>> l3Neighbors = new TreeMap<>();
    for (Edge e : snap.getLayer3Topology().getEdges()) {
      String n1 = e.getNode1();
      String n2 = e.getNode2();
      if (!n1.equals(n2) && configs.containsKey(n1) && configs.containsKey(n2)) {
        l3Neighbors.computeIfAbsent(n1, k -> new TreeSet<>()).add(n2);
        l3Neighbors.computeIfAbsent(n2, k -> new TreeSet<>()).add(n1);
      }
    }

    Map<String, SlicePE> slices = new TreeMap<>();
    for (Map.Entry<String, Configuration> ce : configs.entrySet()) {
      String owner = ce.getKey();
      Configuration ownerCfg = ce.getValue();
      long ownerAsn = asnByDev.getOrDefault(owner, 0L);
      Vrf ownerVrf = ownerCfg.getVrfs().get(VRF);
      BgpProcess ownerProc = ownerVrf != null ? ownerVrf.getBgpProcess() : null;
      Ip ownerRid = ownerProc != null ? ownerProc.getRouterId() : null;
      boolean mp = ownerProc != null && ownerProc.getMultipathEbgp();
      boolean mpRelax =
          mp
              && ownerProc.getMultipathEquivalentAsPathMatchMode()
                  == MultipathEquivalentAsPathMatchMode.PATH_LENGTH;
      boolean alwaysCompareMed = false;

      Map<String, EbgpEdgeSpec> activeEdges = new TreeMap<>();
      for (String peer : inspector.getActivePeerDevices(VRF, owner)) {
        BgpActivePeerConfig peerToOwner = inspector.getPeerConfig(VRF, peer, owner);
        BgpActivePeerConfig ownerFromPeer = inspector.getPeerConfig(VRF, owner, peer);
        if (peerToOwner == null || ownerFromPeer == null) {
          continue;
        }
        Long pAsn = peerToOwner.getLocalAs();
        Long oAsn = ownerFromPeer.getLocalAs();
        if (pAsn == null || oAsn == null || pAsn.equals(oAsn)) {
          continue; // eBGP slice core: skip non-eBGP sessions cleanly.
        }
        Configuration peerCfg = configs.get(peer);
        Vrf pVrf = peerCfg != null ? peerCfg.getVrfs().get(VRF) : null;
        Ip peerRid = pVrf != null && pVrf.getBgpProcess() != null ? pVrf.getBgpProcess().getRouterId() : null;
        boolean sendComm =
            peerToOwner.getIpv4UnicastAddressFamily() != null
                && peerToOwner
                    .getIpv4UnicastAddressFamily()
                    .getAddressFamilyCapabilities()
                    .getSendCommunity();
        String rawExp =
            peerToOwner.getIpv4UnicastAddressFamily() != null
                ? peerToOwner.getIpv4UnicastAddressFamily().getExportPolicy()
                : null;
        String rawImp =
            ownerFromPeer.getIpv4UnicastAddressFamily() != null
                ? ownerFromPeer.getIpv4UnicastAddressFamily().getImportPolicy()
                : null;
        String expRm =
            peerCfg != null ? PolicyEditApplier.extractSourceExportRouteMap(peerCfg, rawExp) : null;
        String impRm = PolicyEditApplier.extractSourceExportRouteMap(ownerCfg, rawImp);
        activeEdges.put(
            peer,
            new EbgpEdgeSpec(
                peer,
                owner,
                pAsn,
                oAsn,
                sendComm,
                peerToOwner.getLocalIp(),
                peerRid,
                ownerRid,
                expRm,
                impRm,
                true));
      }

      // Discover candidate (missing/down) eBGP neighbors on direct L3 links with distinct ASNs!
      Map<String, EbgpEdgeSpec> candidateEdges = new TreeMap<>();
      for (String l3Peer : l3Neighbors.getOrDefault(owner, Collections.emptySet())) {
        if (activeEdges.containsKey(l3Peer)) {
          continue;
        }
        Long pAsn = asnByDev.get(l3Peer);
        if (pAsn == null || ownerAsn == 0L || pAsn.equals(ownerAsn)) {
          continue;
        }
        Configuration peerCfg = configs.get(l3Peer);
        Vrf pVrf = peerCfg != null ? peerCfg.getVrfs().get(VRF) : null;
        Ip peerRid = pVrf != null && pVrf.getBgpProcess() != null ? pVrf.getBgpProcess().getRouterId() : null;
        Ip peerLinkIp = findDirectLinkIp(l3Peer, owner, configs, snap);
        candidateEdges.put(
            l3Peer,
            new EbgpEdgeSpec(
                l3Peer,
                owner,
                pAsn,
                ownerAsn,
                true,
                peerLinkIp,
                peerRid,
                ownerRid,
                null,
                null,
                false));
      }

      slices.put(
          owner,
          new SlicePE(
              owner,
              ownerAsn,
              mp,
              mpRelax,
              alwaysCompareMed,
              activeEdges,
              candidateEdges,
              originatedByDev.getOrDefault(owner, Collections.emptySet()),
              connectedByDev.getOrDefault(owner, Collections.emptySet()),
              intentsByDevPrefix.getOrDefault(owner, Collections.emptyMap())));
    }

    return new SliceNetwork(configs, slices, tracked, intents);
  }

  /**
   * Runs the prefix-incremental {@code OFFER(primary, side-effect)} wavefront and backward {@code
   * REPLY} intent audit for {@code plan}.
   */
  @Nonnull
  public ConvergedState converge(
      @Nonnull PlanState plan,
      @Nullable Set<Prefix> dirtyPrefixes,
      @Nullable ConvergedState baseline,
      @Nullable Set<LocalIntent> baselineIntactIntents,
      @Nullable String primaryTargetRouter,
      @Nullable Prefix primaryPrefix) {
    Set<Prefix> toSimulate = new TreeSet<>();
    if (dirtyPrefixes == null || baseline == null) {
      toSimulate.addAll(trackedPrefixes);
    } else {
      for (Prefix dp : dirtyPrefixes) {
        toSimulate.add(dp);
        // Unavoidable LPM coupling: any tracked prefix overlapping dp must be re-simulated!
        for (Prefix q : trackedPrefixes) {
          if (dp.containsPrefix(q) || q.containsPrefix(dp)) {
            toSimulate.add(q);
          }
        }
      }
    }

    Map<Prefix, Map<String, SliceEvalResult>> evalsByPrefix = new TreeMap<>();
    if (baseline != null) {
      for (Prefix p : trackedPrefixes) {
        if (!toSimulate.contains(p) && baseline.evalsByPrefix.containsKey(p)) {
          evalsByPrefix.put(p, new TreeMap<>(baseline.evalsByPrefix.get(p)));
        }
      }
    }

    List<OfferMessage> offers = new ArrayList<>();
    List<String> cycleErrors = new ArrayList<>();
    boolean allConverged = true;

    for (Prefix p : toSimulate) {
      PrefixWaveResult wave =
          runOfferWavefrontForPrefix(
              p, plan, baseline, primaryTargetRouter, primaryPrefix, offers);
      if (!wave.converged) {
        allConverged = false;
      }
      evalsByPrefix.put(p, wave.evalsByRouter);
      String cycleErr = checkFibAcyclic(p, wave.evalsByRouter);
      if (cycleErr != null) {
        cycleErrors.add(cycleErr);
      }
    }

    // Backward REPLY audit over all intents!
    List<LocalIntent> broken = new ArrayList<>();
    List<LocalIntent> brokenIntact = new ArrayList<>();
    List<ReplyMessage> replies = new ArrayList<>();
    for (LocalIntent intent : allIntents) {
      boolean ok = evaluateIntent(intent, evalsByPrefix);
      if (!ok) {
        broken.add(intent);
        if (baselineIntactIntents != null && baselineIntactIntents.contains(intent)) {
          brokenIntact.add(intent);
          replies.add(
              ReplyMessage.reject(
                  intent.device,
                  primaryTargetRouter != null ? primaryTargetRouter : intent.device,
                  intent.prefix,
                  "intact intent broken: " + intent.id));
        }
      }
    }

    return new ConvergedState(
        plan,
        allConverged,
        cycleErrors.isEmpty(),
        evalsByPrefix,
        broken,
        brokenIntact,
        offers,
        replies,
        cycleErrors,
        toSimulate.size());
  }

  private static final class PrefixWaveResult {
    final boolean converged;
    final Map<String, SliceEvalResult> evalsByRouter;

    PrefixWaveResult(boolean converged, Map<String, SliceEvalResult> evalsByRouter) {
      this.converged = converged;
      this.evalsByRouter = evalsByRouter;
    }
  }

  private PrefixWaveResult runOfferWavefrontForPrefix(
      Prefix prefix,
      PlanState plan,
      @Nullable ConvergedState baseline,
      @Nullable String primaryTargetRouter,
      @Nullable Prefix primaryPrefix,
      List<OfferMessage> offersOut) {
    Map<String, BestRoute> currentBest = new TreeMap<>();
    Map<String, SliceEvalResult> currentEval = new TreeMap<>();
    for (String r : slices.keySet()) {
      currentBest.put(r, BestRoute.absent(prefix));
    }

    // Synchronous systolic rounds until exact fixed point (or oscillation bound).
    int maxRounds = Math.max(12, slices.size() * 4);
    Set<Integer> seenStateHashes = new HashSet<>();
    boolean converged = false;

    for (int round = 0; round < maxRounds; round++) {
      Map<String, BestRoute> nextBest = new TreeMap<>();
      Map<String, SliceEvalResult> nextEval = new TreeMap<>();
      boolean anyChanged = false;

      for (Map.Entry<String, SlicePE> se : slices.entrySet()) {
        String r = se.getKey();
        SlicePE pe = se.getValue();
        SliceEvalResult res = pe.evaluate(prefix, currentBest, configs, plan);
        nextEval.put(r, res);
        nextBest.put(r, res.bestRoute);
        BestRoute prev = currentBest.get(r);
        if (!res.bestRoute.equals(prev)) {
          anyChanged = true;
          // Emit OFFER messages to all active neighbors (marking side-effects explicitly!).
          if (baseline != null) {
            BestRoute baseRoute = baseline.bestOf(r, prefix);
            if (!res.bestRoute.equals(baseRoute)) {
              for (String nbr : res.activePeers) {
                boolean isPrimary =
                    prefix.equals(primaryPrefix) && nbr.equals(primaryTargetRouter);
                offersOut.add(
                    new OfferMessage(r, nbr, prefix, baseRoute, res.bestRoute, !isPrimary));
              }
            }
          }
        }
      }

      currentBest = nextBest;
      currentEval = nextEval;
      if (!anyChanged) {
        converged = true;
        break;
      }
      int hash = currentBest.hashCode();
      if (!seenStateHashes.add(hash)) {
        converged = false;
        break;
      }
    }

    return new PrefixWaveResult(converged, currentEval);
  }

  /** Evaluates a {@link LocalIntent} against the converged slice states (supports all-paths WAYPOINT). */
  public boolean evaluateIntent(
      @Nonnull LocalIntent intent,
      @Nonnull Map<Prefix, Map<String, SliceEvalResult>> evalsByPrefix) {
    Map<String, SliceEvalResult> byDev = evalsByPrefix.get(intent.prefix);
    SliceEvalResult eval = byDev != null ? byDev.get(intent.device) : null;
    BestRoute best = eval != null ? eval.bestRoute : BestRoute.absent(intent.prefix);

    switch (intent.kind) {
      case REACHABLE:
        return best.isPresent();
      case ISOLATED:
        return !best.isPresent();
      case LOAD_BALANCING:
        return best.isPresent() && best.selectedPeers().size() == intent.expectedCount;
      case NEXT_HOPS_EQUAL:
        return best.isPresent() && best.selectedPeers().equals(intent.expectedPeers);
      case WAYPOINT:
        return best.isPresent()
            && intent.waypoint != null
            && allForwardingPathsHitWaypoint(intent.device, intent.waypoint, byDev);
      default:
        return false;
    }
  }

  private boolean allForwardingPathsHitWaypoint(
      String start, String waypoint, @Nullable Map<String, SliceEvalResult> byDev) {
    if (byDev == null) {
      return false;
    }
    return dfsWaypoint(start, waypoint, false, new HashSet<>(), byDev);
  }

  private boolean dfsWaypoint(
      String cur,
      String waypoint,
      boolean seenWp,
      Set<String> onStack,
      Map<String, SliceEvalResult> byDev) {
    boolean nowSeen = seenWp || cur.equals(waypoint);
    SliceEvalResult eval = byDev.get(cur);
    if (eval == null || !eval.bestRoute.isPresent()) {
      return false;
    }
    if (eval.bestRoute.locallyOriginated) {
      return nowSeen;
    }
    if (!onStack.add(cur)) {
      return false; // cycle
    }
    boolean allOk = !eval.bestRoute.selectedPeers().isEmpty();
    for (String nh : eval.bestRoute.selectedPeers()) {
      if (!dfsWaypoint(nh, waypoint, nowSeen, onStack, byDev)) {
        allOk = false;
        break;
      }
    }
    onStack.remove(cur);
    return allOk;
  }

  @Nullable
  private static String checkFibAcyclic(Prefix prefix, Map<String, SliceEvalResult> byDev) {
    Map<String, Integer> color = new HashMap<>(); // 0=unvisited, 1=visiting, 2=done
    for (String start : byDev.keySet()) {
      if (color.getOrDefault(start, 0) != 0) {
        continue;
      }
      Deque<String> stack = new ArrayDeque<>();
      if (hasCycle(start, byDev, color, stack)) {
        return "FIB cycle on " + prefix + ": " + stack;
      }
    }
    return null;
  }

  private static boolean hasCycle(
      String u, Map<String, SliceEvalResult> byDev, Map<String, Integer> color, Deque<String> path) {
    color.put(u, 1);
    path.addLast(u);
    SliceEvalResult eval = byDev.get(u);
    if (eval != null && eval.bestRoute.isPresent() && !eval.bestRoute.locallyOriginated) {
      for (String nh : eval.bestRoute.selectedPeers()) {
        int c = color.getOrDefault(nh, 0);
        if (c == 1) {
          path.addLast(nh);
          return true;
        }
        if (c == 0 && hasCycle(nh, byDev, color, path)) {
          return true;
        }
      }
    }
    path.removeLast();
    color.put(u, 2);
    return false;
  }

  @Nullable
  private static Ip findDirectLinkIp(
      String sender,
      String receiver,
      SortedMap<String, Configuration> configs,
      SimulationSnapshot snap) {
    for (Edge e : snap.getLayer3Topology().getEdges()) {
      if (e.getNode1().equals(sender) && e.getNode2().equals(receiver)) {
        Configuration cfg = configs.get(sender);
        Interface iface = cfg != null ? cfg.getAllInterfaces().get(e.getInt1()) : null;
        if (iface != null && iface.getConcreteAddress() != null) {
          return iface.getConcreteAddress().getIp();
        }
      }
    }
    return null;
  }
}
