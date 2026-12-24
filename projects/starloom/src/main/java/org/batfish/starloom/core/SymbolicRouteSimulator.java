package org.batfish.starloom.core;

import static java.util.Objects.requireNonNull;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableMap;
import com.google.common.collect.ImmutableSet;
import com.google.common.collect.ImmutableSortedMap;
import com.google.common.collect.ImmutableSortedSet;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Collection;
import java.util.Collections;
import java.util.Comparator;
import java.util.Deque;
import java.util.HashMap;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Objects;
import java.util.PriorityQueue;
import java.util.Set;
import java.util.SortedMap;
import java.util.TreeMap;
import java.util.TreeSet;
import javax.annotation.Nonnull;
import javax.annotation.Nullable;
import org.batfish.datamodel.AbstractRoute;
import org.batfish.datamodel.AsPath;
import org.batfish.datamodel.BgpActivePeerConfig;
import org.batfish.datamodel.BgpProcess;
import org.batfish.datamodel.Bgpv4Route;
import org.batfish.datamodel.ConcreteInterfaceAddress;
import org.batfish.datamodel.Configuration;
import org.batfish.datamodel.ConnectedRoute;
import org.batfish.datamodel.Edge;
import org.batfish.datamodel.Interface;
import org.batfish.datamodel.Ip;
import org.batfish.datamodel.IsisRoute;
import org.batfish.datamodel.OriginType;
import org.batfish.datamodel.OspfIntraAreaRoute;
import org.batfish.datamodel.Prefix;
import org.batfish.datamodel.Route;
import org.batfish.datamodel.RoutingProtocol;
import org.batfish.datamodel.StaticRoute;
import org.batfish.datamodel.Vrf;
import org.batfish.datamodel.bgp.community.StandardCommunity;
import org.batfish.datamodel.isis.IsisInterfaceMode;
import org.batfish.datamodel.isis.IsisInterfaceSettings;
import org.batfish.datamodel.ospf.OspfInterfaceSettings;
import org.batfish.datamodel.routing_policy.Environment;
import org.batfish.datamodel.routing_policy.RoutingPolicy;
import org.batfish.starloom.core.BgpAttributeRules.BgpEdgeParams;
import org.batfish.starloom.core.BgpAttributeRules.BgpRouteAttrs;
import org.batfish.starloom.core.BgpAttributeRules.PreExportResult;
import org.batfish.starloom.core.CapabilityProfile.CapabilityReport;
import org.batfish.starloom.core.DeviceSemantics.BgpCandidate;
import org.batfish.starloom.core.DeviceSemantics.BgpSelectionConfig;
import org.batfish.starloom.core.DeviceSemantics.BgpSelectionResult;
import org.batfish.starloom.core.DeviceSemantics.FibStatus;
import org.batfish.starloom.core.DeviceSemantics.LsdbLink;
import org.batfish.starloom.core.DeviceSemantics.PolicyEvalTrace;
import org.batfish.starloom.core.DeviceSemantics.ResolvedFibEntry;
import org.batfish.starloom.core.DeviceSemantics.StaticCandidate;
import org.batfish.starloom.core.DeviceState.ConvergenceStatus;
import org.batfish.starloom.core.DeviceState.EmittedBgpAd;
import org.batfish.starloom.core.DeviceState.NetworkState;
import org.batfish.starloom.core.DeviceState.PreImportBgpAd;
import org.batfish.starloom.core.LocalDeviceView.ForwardingAdjacency;
import org.batfish.starloom.core.ObservationRef.ChannelKind;
import org.batfish.starloom.core.ObservationRef.Field;
import org.batfish.starloom.core.ProofBundle.CertificationResult;
import org.batfish.starloom.core.SymbolicExpr.AffineProvenance;
import org.batfish.starloom.core.TransferRouteDiff.ObjectKind;
import org.batfish.starloom.edit.PolicyEditApplier;
import org.batfish.starloom.model.NetworkIntent;
import org.batfish.starloom.model.SpecPredicate;
import org.batfish.starloom.model.SymbolicConstraint;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintValue;
import org.batfish.starloom.sim.BatfishSimulationAdapter.SimulationSnapshot;
import org.batfish.starloom.sim.PolicySliceInspector;

/**
 * Unified, zero-SMT pure-Java network execution scheduler over {@link TransferRouteDiff}s.
 *
 * <p>Delegates ALL per-device protocol transfer, policy evaluation, selection/multipath, LPM,
 * recursive static/next-hop resolution, structured one-way redistribution, and local LSDB SPF to
 * {@link DeviceSemantics} (Single Source of Truth), enforces {@link CapabilityProfile} Fail-Closed
 * checks, detects exact BGP convergence vs oscillation vs truncation, and outputs deeply immutable
 * {@link DeviceState} / {@link SimulationResult} snapshots.
 */
public final class SymbolicRouteSimulator {

  private static final String VRF = Configuration.DEFAULT_VRF_NAME;
  private static final long AD_CONNECTED = 0L;
  private static final long AD_EBGP = 20L;
  private static final long AD_OSPF = 110L;
  private static final long AD_ISIS = 115L;
  private static final long AD_IBGP = 200L;

  private SymbolicRouteSimulator() {}

  /** Converged IGP candidate route via one neighbor/interface carrying affine distance provenance. */
  public static final class IgpCandidate {
    @Nonnull public final String device;
    @Nonnull public final String neighborDevice;
    @Nonnull public final String egressInterface;
    @Nullable public final Ip nextHopIp;
    @Nonnull public final RoutingProtocol protocol;
    @Nonnull public final ChannelKind channelKind;
    public final long linkCost;
    @Nonnull public final AffineProvenance neighborDistance;
    @Nonnull public final AffineProvenance totalDistance;
    @Nullable public final Long externalMetric;

    IgpCandidate(
        String device,
        String neighborDevice,
        String egressInterface,
        @Nullable Ip nextHopIp,
        RoutingProtocol protocol,
        ChannelKind channelKind,
        long linkCost,
        AffineProvenance neighborDistance,
        AffineProvenance totalDistance,
        @Nullable Long externalMetric) {
      this.device = device;
      this.neighborDevice = neighborDevice;
      this.egressInterface = egressInterface;
      this.nextHopIp = nextHopIp;
      this.protocol = protocol;
      this.channelKind = channelKind;
      this.linkCost = linkCost;
      this.neighborDistance = neighborDistance;
      this.totalDistance = totalDistance;
      this.externalMetric = externalMetric;
    }
  }

  /**
   * Value-semantic converged BGP candidate imported on {@code receiver} from {@code sender},
   * carrying full {@link PolicyEvalTrace} for contract synthesis &amp; verification.
   */
  public static final class BgpImportedCandidate {
    @Nonnull public final String sender;
    @Nonnull public final String receiver;
    @Nonnull public final ChannelKind channelKind;
    @Nonnull public final BgpRouteAttrs wireAdv;
    @Nonnull public final BgpRouteAttrs importedAttrs;
    public final long igpCostToNextHop;
    @Nonnull public final PolicyEvalTrace importTrace;

    BgpImportedCandidate(
        String sender,
        String receiver,
        ChannelKind channelKind,
        BgpRouteAttrs wireAdv,
        BgpRouteAttrs importedAttrs,
        long igpCostToNextHop,
        PolicyEvalTrace importTrace) {
      this.sender = sender;
      this.receiver = receiver;
      this.channelKind = channelKind;
      this.wireAdv = wireAdv;
      this.importedAttrs = importedAttrs;
      this.igpCostToNextHop = igpCostToNextHop;
      this.importTrace = importTrace;
    }

    @Override
    public boolean equals(Object o) {
      if (this == o) {
        return true;
      }
      if (!(o instanceof BgpImportedCandidate)) {
        return false;
      }
      BgpImportedCandidate that = (BgpImportedCandidate) o;
      return igpCostToNextHop == that.igpCostToNextHop
          && sender.equals(that.sender)
          && receiver.equals(that.receiver)
          && channelKind == that.channelKind
          && wireAdv.equals(that.wireAdv)
          && importedAttrs.equals(that.importedAttrs);
    }

    @Override
    public int hashCode() {
      return Objects.hash(sender, receiver, channelKind, wireAdv, importedAttrs, igpCostToNextHop);
    }
  }

  /** Immutable converged Main RIB entry on one {@code (device, prefix)}. */
  public static final class ConvergedRoute {
    @Nonnull public final String device;
    @Nonnull public final Prefix prefix;
    @Nonnull public final RoutingProtocol protocol;
    public final long adminDistance;
    @Nullable public final BgpRouteAttrs bgpAttrs;
    @Nullable public final AffineProvenance igpDistance;
    @Nonnull public final ImmutableSet<ForwardingAdjacency> adjacencies;
    public final boolean locallyAccepted;
    public final boolean discard;
    @Nonnull public final ImmutableSet<String> selectedControlPeers;

    ConvergedRoute(
        String device,
        Prefix prefix,
        RoutingProtocol protocol,
        long adminDistance,
        @Nullable BgpRouteAttrs bgpAttrs,
        @Nullable AffineProvenance igpDistance,
        Set<ForwardingAdjacency> adjacencies,
        boolean locallyAccepted,
        boolean discard,
        Set<String> selectedControlPeers) {
      this.device = device;
      this.prefix = prefix;
      this.protocol = protocol;
      this.adminDistance = adminDistance;
      this.bgpAttrs = bgpAttrs;
      this.igpDistance = igpDistance;
      this.adjacencies = ImmutableSet.copyOf(adjacencies);
      this.locallyAccepted = locallyAccepted;
      this.discard = discard;
      this.selectedControlPeers = ImmutableSet.copyOf(selectedControlPeers);
    }
  }

  /** Deeply immutable output of a pure symbolic simulation run. */
  public static final class SimulationResult {
    private final boolean _allIntentsSatisfied;
    private final boolean _fibAcyclic;
    private final int _convergedRibDiffCount;
    private final boolean _hasUnenumerableCommunityGuard;
    @Nonnull private final CapabilityReport _capabilityReport;
    @Nonnull private final NetworkState _networkState;
    @Nonnull private final ImmutableList<NetworkIntent> _violatedIntents;
    @Nonnull private final ImmutableList<String> _fibCycleErrors;
    @Nonnull private final Map<Prefix, Map<String, ConvergedRoute>> _mainRib;
    @Nonnull private final Map<Prefix, Map<String, Map<String, BgpImportedCandidate>>> _bgpImported;
    @Nonnull private final Map<Prefix, Map<String, BgpRouteAttrs>> _bgpBest;
    @Nonnull private final Map<Prefix, Map<String, List<IgpCandidate>>> _igpCandidates;
    @Nonnull private final Map<Prefix, Map<String, Integer>> _fibRanksByPrefix;
    @Nonnull private final Map<Prefix, Set<String>> _acceptedByPrefix;
    @Nonnull private final Map<String, Set<StandardCommunity>> _matchedCommsByEdge;
    @Nonnull private final Map<String, Set<StandardCommunity>> _excludedCommsByEdge;
    @Nonnull private final Map<String, Map<String, ChannelKind>> _activeBgpPeersByDev;
    @Nonnull private final Map<String, Set<String>> _bgpPeersByPolicyKey;
    private final int _simulatedBgpPrefixCount;
    @Nullable final BaselineWaveState _waveState;

    SimulationResult(
        boolean allIntentsSatisfied,
        boolean fibAcyclic,
        int convergedRibDiffCount,
        boolean hasUnenumerableCommunityGuard,
        CapabilityReport capabilityReport,
        NetworkState networkState,
        List<NetworkIntent> violatedIntents,
        List<String> fibCycleErrors,
        Map<Prefix, Map<String, ConvergedRoute>> mainRib,
        Map<Prefix, Map<String, Map<String, BgpImportedCandidate>>> bgpImported,
        Map<Prefix, Map<String, BgpRouteAttrs>> bgpBest,
        Map<Prefix, Map<String, List<IgpCandidate>>> igpCandidates,
        Map<Prefix, Map<String, Integer>> fibRanksByPrefix,
        Map<Prefix, Set<String>> acceptedByPrefix,
        Map<String, Set<StandardCommunity>> matchedCommsByEdge,
        Map<String, Set<StandardCommunity>> excludedCommsByEdge,
        Map<String, Map<String, ChannelKind>> activeBgpPeersByDev,
        Map<String, Set<String>> bgpPeersByPolicyKey,
        int simulatedBgpPrefixCount,
        @Nullable BaselineWaveState waveState) {
      _allIntentsSatisfied = allIntentsSatisfied;
      _fibAcyclic = fibAcyclic;
      _convergedRibDiffCount = convergedRibDiffCount;
      _hasUnenumerableCommunityGuard = hasUnenumerableCommunityGuard;
      _capabilityReport = requireNonNull(capabilityReport, "capabilityReport");
      _networkState = requireNonNull(networkState, "networkState");
      _violatedIntents = ImmutableList.copyOf(violatedIntents);
      _fibCycleErrors = ImmutableList.copyOf(fibCycleErrors);
      _mainRib = freezeNested2(mainRib);
      _bgpImported = freezeNested3(bgpImported);
      _bgpBest = freezeNested2(bgpBest);
      _igpCandidates = freezeNested2List(igpCandidates);
      _fibRanksByPrefix = freezeNested2(fibRanksByPrefix);
      _acceptedByPrefix = freezeMapOfSets(acceptedByPrefix);
      _matchedCommsByEdge = freezeMapOfSets(matchedCommsByEdge);
      _excludedCommsByEdge = freezeMapOfSets(excludedCommsByEdge);
      _activeBgpPeersByDev = freezeNested2(activeBgpPeersByDev);
      _bgpPeersByPolicyKey = freezeMapOfSets(bgpPeersByPolicyKey);
      _simulatedBgpPrefixCount = simulatedBgpPrefixCount;
      _waveState = waveState;
    }

    /** Number of BGP prefixes actively propagated in this forward affine wavefront. */
    public int getSimulatedBgpPrefixCount() {
      return _simulatedBgpPrefixCount;
    }

    /**
     * Returns direct BGP peers attached to {@code policyName} on {@code dev} in {@code direction}
     * ({@code "in"} or {@code "out"}), used strictly internally to map protocol diffs to their
     * 2-stage behavioral slices.
     */
    @Nonnull
    public Set<String> getBgpPeersForPolicy(
        @Nonnull String dev, @Nonnull String direction, @Nonnull String policyName) {
      String key = dev + "|" + direction.toUpperCase(java.util.Locale.ROOT) + "|" + policyName;
      return _bgpPeersByPolicyKey.getOrDefault(key, Collections.emptySet());
    }

    public boolean isAllIntentsSatisfied() {
      return _allIntentsSatisfied;
    }

    public boolean isFibAcyclic() {
      return _fibAcyclic;
    }

    public boolean isConverged() {
      return _networkState.isConverged();
    }

    @Nonnull
    public ConvergenceStatus getConvergenceStatus() {
      return _networkState.getConvergenceStatus();
    }

    public boolean isSupportedByCapabilityProfile() {
      return _capabilityReport.isSupported() && !_hasUnenumerableCommunityGuard;
    }

    public boolean hasUnenumerableCommunityGuard() {
      return _hasUnenumerableCommunityGuard;
    }

    @Nonnull
    public CapabilityReport getCapabilityReport() {
      return _capabilityReport;
    }

    @Nonnull
    public NetworkState getNetworkState() {
      return _networkState;
    }

    /** True iff converged, capability-supported, FIB-acyclic, and every intent is satisfied. */
    public boolean isFeasible() {
      return _allIntentsSatisfied
          && _fibAcyclic
          && _networkState.isConverged()
          && _capabilityReport.isSupported();
    }

    public int getConvergedRibDiffCount() {
      return _convergedRibDiffCount;
    }

    @Nonnull
    public List<NetworkIntent> getViolatedIntents() {
      return _violatedIntents;
    }

    @Nonnull
    public List<String> getFibCycleErrors() {
      return _fibCycleErrors;
    }

    @Nonnull
    public Map<Prefix, Map<String, ConvergedRoute>> getMainRib() {
      return _mainRib;
    }

    @Nonnull
    public Map<Prefix, Map<String, Map<String, BgpImportedCandidate>>> getBgpImported() {
      return _bgpImported;
    }

    @Nonnull
    public Map<Prefix, Map<String, BgpRouteAttrs>> getBgpBest() {
      return _bgpBest;
    }

    @Nonnull
    public Map<Prefix, Map<String, List<IgpCandidate>>> getIgpCandidates() {
      return _igpCandidates;
    }

    @Nonnull
    public Map<Prefix, Map<String, Integer>> getFibRanksByPrefix() {
      return _fibRanksByPrefix;
    }

    @Nonnull
    public Map<Prefix, Set<String>> getAcceptedByPrefix() {
      return _acceptedByPrefix;
    }

    @Nonnull
    public Map<String, Set<StandardCommunity>> getMatchedCommsByEdge() {
      return _matchedCommsByEdge;
    }

    @Nonnull
    public Map<String, Set<StandardCommunity>> getExcludedCommsByEdge() {
      return _excludedCommsByEdge;
    }

    /** Returns active converged BGP peer sessions ({@code peerDevice -> EBGP|IBGP}) for {@code dev}. */
    @Nonnull
    public Map<String, ChannelKind> getActiveBgpPeers(@Nonnull String dev) {
      return _activeBgpPeersByDev.getOrDefault(dev, Collections.emptyMap());
    }

    public static String edgePrefixKey(String sender, String receiver, Prefix prefix) {
      return sender + "->" + receiver + "|" + prefix;
    }

    private static <K1 extends Comparable<K1>, K2 extends Comparable<K2>, V>
        Map<K1, Map<K2, V>> freezeNested2(Map<K1, Map<K2, V>> src) {
      Map<K1, Map<K2, V>> b = new TreeMap<>();
      for (Map.Entry<K1, Map<K2, V>> e : src.entrySet()) {
        b.put(e.getKey(), ImmutableSortedMap.copyOf(e.getValue()));
      }
      return Collections.unmodifiableMap(b);
    }

    private static <
            K1 extends Comparable<K1>, K2 extends Comparable<K2>, K3 extends Comparable<K3>, V>
        Map<K1, Map<K2, Map<K3, V>>> freezeNested3(Map<K1, Map<K2, Map<K3, V>>> src) {
      Map<K1, Map<K2, Map<K3, V>>> b = new TreeMap<>();
      for (Map.Entry<K1, Map<K2, Map<K3, V>>> e : src.entrySet()) {
        b.put(e.getKey(), freezeNested2(e.getValue()));
      }
      return Collections.unmodifiableMap(b);
    }

    private static <K1 extends Comparable<K1>, K2 extends Comparable<K2>, V>
        Map<K1, Map<K2, List<V>>> freezeNested2List(Map<K1, Map<K2, List<V>>> src) {
      Map<K1, Map<K2, List<V>>> b = new TreeMap<>();
      for (Map.Entry<K1, Map<K2, List<V>>> e : src.entrySet()) {
        Map<K2, List<V>> inner = new TreeMap<>();
        for (Map.Entry<K2, List<V>> ie : e.getValue().entrySet()) {
          inner.put(ie.getKey(), ImmutableList.copyOf(ie.getValue()));
        }
        b.put(e.getKey(), Collections.unmodifiableMap(inner));
      }
      return Collections.unmodifiableMap(b);
    }

    private static <K extends Comparable<K>, V extends Comparable<? super V>>
        Map<K, Set<V>> freezeMapOfSets(Map<K, Set<V>> src) {
      Map<K, Set<V>> b = new TreeMap<>();
      for (Map.Entry<K, Set<V>> e : src.entrySet()) {
        b.put(e.getKey(), ImmutableSortedSet.copyOf(e.getValue()));
      }
      return Collections.unmodifiableMap(b);
    }
  }

  private static final class BgpSessionEdge {
    final String sender;
    final String receiver;
    @Nullable final String sessionId;
    final BgpEdgeParams params;
    @Nullable final String exportRm;
    @Nullable final String importRm;
    @Nullable final Ip remotePeerIp;

    BgpSessionEdge(
        String sender,
        String receiver,
        @Nullable String sessionId,
        BgpEdgeParams params,
        @Nullable String exportRm,
        @Nullable String importRm,
        @Nullable Ip remotePeerIp) {
      this.sender = sender;
      this.receiver = receiver;
      this.sessionId = sessionId;
      this.params = params;
      this.exportRm = exportRm;
      this.importRm = importRm;
      this.remotePeerIp = remotePeerIp;
    }
  }

  private static final class IgpLink {
    final String from;
    final String to;
    final String localInterface;
    @Nullable final Ip remoteIp;
    final ChannelKind proto;
    final long cost;
    final boolean isisLevel1;

    IgpLink(
        String from,
        String to,
        String localInterface,
        @Nullable Ip remoteIp,
        ChannelKind proto,
        long cost,
        boolean isisLevel1) {
      this.from = from;
      this.to = to;
      this.localInterface = localInterface;
      this.remoteIp = remoteIp;
      this.proto = proto;
      this.cost = cost;
      this.isisLevel1 = isisLevel1;
    }
  }

  /**
   * Immutable baseline wavefront snapshot enabling O(|dirtyPrefixes|) exact incremental BGP
   * forward-wave evaluation whenever candidate diffs touch only prefix-guarded BGP policies.
   */
  static final class BaselineWaveState {
    final Set<Prefix> allPrefixes;
    final Set<Prefix> bgpPrefixes;
    final CapabilityReport baseCapReport;
    final Map<String, Set<Prefix>> connectedByDev;
    final Map<String, Map<String, Edge>> l3EdgeByLocalIface;
    final Map<String, Map<String, Edge>> l3EdgeByPair;
    final List<IgpLink> activeOspfLinks;
    final List<IgpLink> activeIsisLinks;
    final Map<Prefix, Map<String, ConvergedRoute>> underlayRib;
    final Map<Prefix, Map<String, List<IgpCandidate>>> igpCandidatesByPrefix;
    final List<BgpSessionEdge> activeBgpEdges;
    final Map<String, BgpSelectionConfig> bgpSelCfgByDev;
    final Map<Prefix, Map<String, BgpSelectionResult>> bgpSelectionByPrefix;
    final Map<String, Map<String, Map<Prefix, Long>>> localLsdbByDev;
    final Map<Prefix, Map<String, Set<StandardCommunity>>> matchedCommsByPrefix;
    final Map<Prefix, Map<String, Set<StandardCommunity>>> excludedCommsByPrefix;
    final Set<Prefix> unenumerablePrefixes;
    final Map<Prefix, ConvergenceStatus> convergenceByPrefix;
    final int maxBgpRoundsUsed;

    BaselineWaveState(
        Set<Prefix> allPrefixes,
        Set<Prefix> bgpPrefixes,
        CapabilityReport baseCapReport,
        Map<String, Set<Prefix>> connectedByDev,
        Map<String, Map<String, Edge>> l3EdgeByLocalIface,
        Map<String, Map<String, Edge>> l3EdgeByPair,
        List<IgpLink> activeOspfLinks,
        List<IgpLink> activeIsisLinks,
        Map<Prefix, Map<String, ConvergedRoute>> underlayRib,
        Map<Prefix, Map<String, List<IgpCandidate>>> igpCandidatesByPrefix,
        List<BgpSessionEdge> activeBgpEdges,
        Map<String, BgpSelectionConfig> bgpSelCfgByDev,
        Map<Prefix, Map<String, BgpSelectionResult>> bgpSelectionByPrefix,
        Map<String, Map<String, Map<Prefix, Long>>> localLsdbByDev,
        Map<Prefix, Map<String, Set<StandardCommunity>>> matchedCommsByPrefix,
        Map<Prefix, Map<String, Set<StandardCommunity>>> excludedCommsByPrefix,
        Set<Prefix> unenumerablePrefixes,
        Map<Prefix, ConvergenceStatus> convergenceByPrefix,
        int maxBgpRoundsUsed) {
      this.allPrefixes = allPrefixes;
      this.bgpPrefixes = bgpPrefixes;
      this.baseCapReport = baseCapReport;
      this.connectedByDev = connectedByDev;
      this.l3EdgeByLocalIface = l3EdgeByLocalIface;
      this.l3EdgeByPair = l3EdgeByPair;
      this.activeOspfLinks = activeOspfLinks;
      this.activeIsisLinks = activeIsisLinks;
      this.underlayRib = underlayRib;
      this.igpCandidatesByPrefix = igpCandidatesByPrefix;
      this.activeBgpEdges = activeBgpEdges;
      this.bgpSelCfgByDev = bgpSelCfgByDev;
      this.bgpSelectionByPrefix = bgpSelectionByPrefix;
      this.localLsdbByDev = localLsdbByDev;
      this.matchedCommsByPrefix = matchedCommsByPrefix;
      this.excludedCommsByPrefix = excludedCommsByPrefix;
      this.unenumerablePrefixes = unenumerablePrefixes;
      this.convergenceByPrefix = convergenceByPrefix;
      this.maxBgpRoundsUsed = maxBgpRoundsUsed;
    }
  }

  /** Indexed view of normalized {@link TransferRouteDiff}s for fast lookup during simulation. */
  private static final class DiffIndex {
    final boolean compatible;
    final List<String> conflictErrors;
    final boolean allDiffsHaveGuardPrefix;
    final Set<Prefix> guardPrefixes = new TreeSet<>();
    final Map<String, List<TransferRouteDiff>> byObjectAndPrefix = new HashMap<>();
    final Map<String, Long> igpCostOverride = new HashMap<>();
    final Set<String> igpPassiveCleared = new HashSet<>();
    final Set<String> bgpOriginated = new HashSet<>();
    final Set<String> bgpWithdrawn = new HashSet<>();
    final Map<String, Set<String>> bgpSessionEndpointsByChannel = new HashMap<>();
    final Map<String, ChannelKind> bgpSessionKindByChannel = new HashMap<>();
    final List<TransferRouteDiff> addedStatics = new ArrayList<>();
    final Set<String> removedStaticIds = new HashSet<>();

    DiffIndex(Collection<TransferRouteDiff> rawDiffs) {
      TransferRouteDiff.MergeResult merged = TransferRouteDiff.mergeAndNormalize(rawDiffs);
      this.compatible = merged.isCompatible();
      this.conflictErrors = merged.getConflicts();
      // R3-08 Fail-Closed: NEVER fall back to raw conflicting diffs!
      Collection<TransferRouteDiff> diffs =
          merged.isCompatible() ? merged.getNormalizedDiffs() : Collections.emptyList();
      boolean allGuarded = true;
      for (TransferRouteDiff d : diffs) {
        String objId = d.getTarget().objectId();
        if (d.getGuardPrefix() != null) {
          guardPrefixes.add(d.getGuardPrefix());
          byObjectAndPrefix
              .computeIfAbsent(objId + "|" + d.getGuardPrefix(), k -> new ArrayList<>())
              .add(d);
        } else {
          allGuarded = false;
        }
        switch (d.getOperation()) {
          case SET_IGP_COST:
            if (d.getWitnessParam() != null) {
              igpCostOverride.put(objId, d.getWitnessParam());
            }
            break;
          case CLEAR_IGP_PASSIVE:
            igpPassiveCleared.add(objId);
            break;
          case ORIGINATE_BGP_PREFIX:
            if (d.getGuardPrefix() != null) {
              bgpOriginated.add(d.getTarget().getOwner() + "|" + d.getGuardPrefix());
            }
            break;
          case WITHDRAW_BGP_ORIGINATION:
            if (d.getGuardPrefix() != null) {
              bgpWithdrawn.add(d.getTarget().getOwner() + "|" + d.getGuardPrefix());
            }
            break;
          case ADD_BGP_SESSION_ENDPOINT:
            String chId = d.getTarget().getObjectName();
            bgpSessionEndpointsByChannel
                .computeIfAbsent(chId, k -> new TreeSet<>())
                .add(d.getTarget().getOwner());
            if (d.getTarget().getChannelKind() != null) {
              bgpSessionKindByChannel.put(chId, d.getTarget().getChannelKind());
            }
            break;
          case ADD_STATIC_ROUTE:
            addedStatics.add(d);
            break;
          case REMOVE_STATIC_ROUTE:
            removedStaticIds.add(objId);
            break;
          default:
            break;
        }
      }
      this.allDiffsHaveGuardPrefix = allGuarded;
    }

    boolean isPurePerPrefixBgpOnly() {
      return compatible
          && allDiffsHaveGuardPrefix
          && igpCostOverride.isEmpty()
          && igpPassiveCleared.isEmpty()
          && bgpSessionEndpointsByChannel.isEmpty()
          && addedStatics.isEmpty()
          && removedStaticIds.isEmpty();
    }

    List<TransferRouteDiff> policyOverridesFor(
        String owner,
        String peer,
        String dir,
        @Nullable String existingRm,
        Prefix prefix) {
      String peerObjId = owner + "|" + ObjectKind.PEER_POLICY_BINDING.name() + "|" + peer + ":" + dir;
      List<TransferRouteDiff> peerDiffs = byObjectAndPrefix.get(peerObjId + "|" + prefix);
      if (peerDiffs != null && !peerDiffs.isEmpty()) {
        return peerDiffs;
      }
      if (existingRm != null) {
        String rmObjId = owner + "|" + ObjectKind.ROUTE_MAP.name() + "|" + existingRm;
        List<TransferRouteDiff> rmDiffs = byObjectAndPrefix.get(rmObjId + "|" + prefix);
        if (rmDiffs != null && !rmDiffs.isEmpty()) {
          return rmDiffs;
        }
      }
      return Collections.emptyList();
    }
  }

  /** Simulates {@code diffs} over {@code baseSnapshot} and evaluates all {@code allIntents}. */
  @Nonnull
  public static SimulationResult simulate(
      @Nonnull SimulationSnapshot baseSnapshot,
      @Nonnull PolicySliceInspector baseInspector,
      @Nonnull Collection<TransferRouteDiff> diffs,
      @Nonnull Collection<NetworkIntent> allIntents) {
    return simulate(baseSnapshot, baseInspector, diffs, allIntents, null);
  }

  /**
   * Simulates {@code diffs} over {@code baseSnapshot}, reusing untouched underlay and per-prefix
   * BGP forward wavefronts from {@code baselineCache} when {@code diffs} touch only prefix-guarded
   * BGP policies (100% exact, zero approximation!).
   */
  @Nonnull
  public static SimulationResult simulate(
      @Nonnull SimulationSnapshot baseSnapshot,
      @Nonnull PolicySliceInspector baseInspector,
      @Nonnull Collection<TransferRouteDiff> diffs,
      @Nonnull Collection<NetworkIntent> allIntents,
      @Nullable SimulationResult baselineCache) {
    requireNonNull(baseSnapshot, "baseSnapshot");
    requireNonNull(baseInspector, "baseInspector");
    requireNonNull(diffs, "diffs");
    requireNonNull(allIntents, "allIntents");

    DiffIndex idx = new DiffIndex(diffs);
    SortedMap<String, Configuration> configs = baseSnapshot.getConfigurations();

    // 1. Collect all simulated prefixes: intents + diffs + connected + ALL static route NLRIs!
    Set<Prefix> intentPrefixes = new TreeSet<>();
    for (NetworkIntent intent : allIntents) {
      if (VRF.equals(intent.getVrf())) {
        intentPrefixes.addAll(intent.getTarget().getMembers());
      }
    }
    Set<Prefix> diffPrefixes = new TreeSet<>();
    for (TransferRouteDiff d : diffs) {
      if (d.getGuardPrefix() != null) {
        diffPrefixes.add(d.getGuardPrefix());
      }
    }

    BaselineWaveState baseWave = baselineCache == null ? null : baselineCache._waveState;
    boolean useIncremental =
        baseWave != null
            && idx.isPurePerPrefixBgpOnly()
            && baseWave.allPrefixes.containsAll(intentPrefixes)
            && baseWave.allPrefixes.containsAll(diffPrefixes)
            && baseWave.bgpPrefixes.containsAll(intentPrefixes)
            && baseWave.bgpPrefixes.containsAll(diffPrefixes);

    Set<Prefix> allPrefixes;
    Map<String, Set<Prefix>> connectedByDev;
    CapabilityReport baseCapReport;
    Map<String, Map<String, Edge>> l3EdgeByLocalIface;
    Map<String, Map<String, Edge>> l3EdgeByPair;
    Map<Prefix, Map<String, ConvergedRoute>> underlayRib;
    Map<Prefix, Map<String, List<IgpCandidate>>> igpCandidatesByPrefix;
    List<IgpLink> activeOspfLinks;
    List<IgpLink> activeIsisLinks;
    List<BgpSessionEdge> activeBgpEdges;
    Map<String, BgpSelectionConfig> bgpSelCfgByDev;
    Set<Prefix> bgpPrefixes;

    if (useIncremental) {
      allPrefixes = baseWave.allPrefixes;
      connectedByDev = baseWave.connectedByDev;
      baseCapReport = baseWave.baseCapReport;
      l3EdgeByLocalIface = baseWave.l3EdgeByLocalIface;
      l3EdgeByPair = baseWave.l3EdgeByPair;
      underlayRib = baseWave.underlayRib;
      igpCandidatesByPrefix = baseWave.igpCandidatesByPrefix;
      activeOspfLinks = baseWave.activeOspfLinks;
      activeIsisLinks = baseWave.activeIsisLinks;
      activeBgpEdges = baseWave.activeBgpEdges;
      bgpSelCfgByDev = baseWave.bgpSelCfgByDev;
      bgpPrefixes = baseWave.bgpPrefixes;
    } else {
      allPrefixes = new TreeSet<>(intentPrefixes);
      allPrefixes.addAll(diffPrefixes);
      connectedByDev = new TreeMap<>();
      for (Map.Entry<String, Configuration> ce : configs.entrySet()) {
        String dev = ce.getKey();
        Configuration cfg = ce.getValue();
        Set<Prefix> conn = new TreeSet<>();
        for (Interface iface : cfg.getAllInterfaces(VRF).values()) {
          if (!iface.getActive()) {
            continue;
          }
          for (ConcreteInterfaceAddress addr : iface.getAllConcreteAddresses()) {
            conn.add(addr.getPrefix());
            allPrefixes.add(addr.getPrefix());
          }
        }
        connectedByDev.put(dev, conn);
        Vrf v = cfg.getVrfs().get(VRF);
        if (v != null) {
          for (StaticRoute sr : v.getStaticRoutes()) {
            allPrefixes.add(sr.getNetwork());
          }
        }
      }

      baseCapReport = CapabilityProfile.checkCapabilities(baseSnapshot, allIntents, allPrefixes);

      // 2. Build L3 neighbor lookups by (from, localIface) AND (from, to).
      l3EdgeByLocalIface = new HashMap<>();
      l3EdgeByPair = new HashMap<>();
      for (Edge e : baseSnapshot.getLayer3Topology().getEdges()) {
        l3EdgeByLocalIface.computeIfAbsent(e.getNode1(), k -> new HashMap<>()).put(e.getInt1(), e);
        l3EdgeByPair.computeIfAbsent(e.getNode1(), k -> new HashMap<>()).put(e.getNode2(), e);
      }

      // 3. Layer 1 + Layer 2: Connected + OSPF/IS-IS SPF + Static (respecting real AD, metric,
      //    Null0 discard, and recursive local NH resolution!).
      underlayRib = new TreeMap<>();
      igpCandidatesByPrefix = new TreeMap<>();
      activeOspfLinks = buildActiveIgpLinks(configs, baseSnapshot, idx, ChannelKind.OSPF);
      activeIsisLinks = buildActiveIgpLinks(configs, baseSnapshot, idx, ChannelKind.ISIS);

      Map<String, Map<Prefix, ResolvedFibEntry>> underlayFibByDev = new TreeMap<>();
      for (Prefix p : allPrefixes) {
        Map<String, ConvergedRoute> perDev = new TreeMap<>();
        for (String dev : configs.keySet()) {
          if (connectedByDev.getOrDefault(dev, Collections.emptySet()).contains(p)) {
            perDev.put(
                dev,
                new ConvergedRoute(
                    dev,
                    p,
                    RoutingProtocol.CONNECTED,
                    AD_CONNECTED,
                    null,
                    AffineProvenance.constant(0L),
                    Collections.emptySet(),
                    true,
                    false,
                    Collections.emptySet()));
          }
        }
        Map<String, List<IgpCandidate>> igpCandsForP = new TreeMap<>();
        runIgpSpf(p, configs, activeOspfLinks, ChannelKind.OSPF, AD_OSPF, perDev, igpCandsForP);
        runIgpSpf(p, configs, activeIsisLinks, ChannelKind.ISIS, AD_ISIS, perDev, igpCandsForP);
        if (!igpCandsForP.isEmpty()) {
          igpCandidatesByPrefix.put(p, igpCandsForP);
        }
        underlayRib.put(p, perDev);
        for (Map.Entry<String, ConvergedRoute> de : perDev.entrySet()) {
          ConvergedRoute cr = de.getValue();
          FibStatus st =
              cr.locallyAccepted
                  ? FibStatus.LOCAL_ACCEPT
                  : (cr.adjacencies.isEmpty() ? FibStatus.UNRESOLVED : FibStatus.FORWARDING);
          underlayFibByDev
              .computeIfAbsent(de.getKey(), k -> new TreeMap<>())
              .put(p, new ResolvedFibEntry(p, st, cr.adjacencies));
        }
      }

      Map<Prefix, Map<String, ConvergedRoute>> baseConnectedIgpRib = new TreeMap<>();
      for (Map.Entry<Prefix, Map<String, ConvergedRoute>> pe : underlayRib.entrySet()) {
        baseConnectedIgpRib.put(pe.getKey(), new TreeMap<>(pe.getValue()));
      }
      Map<Prefix, Map<String, List<StaticCandidate>>> allStaticsByPrefix = new TreeMap<>();
      for (Prefix p : allPrefixes) {
        allStaticsByPrefix.put(p, collectEffectiveStatics(configs, idx, p));
      }
      int maxStaticRounds = Math.max(4, allPrefixes.size() + 2);
      for (int sRound = 0; sRound < maxStaticRounds; sRound++) {
        boolean changed = false;
        for (Prefix p : allPrefixes) {
          Map<String, ConvergedRoute> perDev = underlayRib.get(p);
          Map<String, List<StaticCandidate>> staticsByDev = allStaticsByPrefix.get(p);
          for (Map.Entry<String, List<StaticCandidate>> se : staticsByDev.entrySet()) {
            String dev = se.getKey();
            Configuration devCfg = configs.get(dev);
            if (devCfg == null) {
              continue;
            }
            Map<String, List<StaticCandidate>> byAdMetric = new TreeMap<>();
            for (StaticCandidate sc : se.getValue()) {
              String k = String.format("%010d|%020d", sc.adminDistance, sc.metric);
              byAdMetric.computeIfAbsent(k, x -> new ArrayList<>()).add(sc);
            }
            ConvergedRoute baseNonStatic =
                baseConnectedIgpRib.getOrDefault(p, Collections.emptyMap()).get(dev);
            ConvergedRoute chosen = baseNonStatic;
            for (List<StaticCandidate> group : byAdMetric.values()) {
              int staticAd = group.get(0).adminDistance;
              if (baseNonStatic != null && baseNonStatic.adminDistance < staticAd) {
                break;
              }
              boolean anyDiscard = false;
              Set<ForwardingAdjacency> resolvedAdjs = new TreeSet<>();
              for (StaticCandidate sc : group) {
                if (sc.discard) {
                  anyDiscard = true;
                } else {
                  resolvedAdjs.addAll(
                      DeviceSemantics.resolveStaticCandidate(
                          dev,
                          sc,
                          devCfg,
                          l3EdgeByLocalIface.getOrDefault(dev, Collections.emptyMap()),
                          underlayFibByDev.getOrDefault(dev, Collections.emptyMap()),
                          configs));
                }
              }
              if (anyDiscard || !resolvedAdjs.isEmpty()) {
                chosen =
                    new ConvergedRoute(
                        dev,
                        p,
                        RoutingProtocol.STATIC,
                        staticAd,
                        null,
                        AffineProvenance.constant(group.get(0).metric),
                        anyDiscard ? Collections.emptySet() : resolvedAdjs,
                        false,
                        anyDiscard,
                        Collections.emptySet());
                break;
              }
            }
            ConvergedRoute prev = perDev.get(dev);
            boolean routeChanged =
                (prev == null && chosen != null)
                    || (prev != null && chosen == null)
                    || (prev != null
                        && chosen != null
                        && (prev.protocol != chosen.protocol
                            || prev.adminDistance != chosen.adminDistance
                            || prev.discard != chosen.discard
                            || !prev.adjacencies.equals(chosen.adjacencies)));
            if (routeChanged) {
              changed = true;
              if (chosen == null) {
                perDev.remove(dev);
                underlayFibByDev.getOrDefault(dev, Collections.emptyMap()).remove(p);
              } else {
                perDev.put(dev, chosen);
                FibStatus st =
                    chosen.locallyAccepted
                        ? FibStatus.LOCAL_ACCEPT
                        : (chosen.discard
                            ? FibStatus.DISCARD
                            : (chosen.adjacencies.isEmpty()
                                ? FibStatus.UNRESOLVED
                                : FibStatus.FORWARDING));
                underlayFibByDev
                    .computeIfAbsent(dev, k -> new TreeMap<>())
                    .put(p, new ResolvedFibEntry(p, st, chosen.adjacencies));
              }
            }
          }
        }
        if (!changed) {
          break;
        }
      }

      // 4. Layer 3: BGP Fixpoint (eBGP + iBGP) with exact DeviceSemantics, session liveness check,
      //    structured one-way redistribution, full pre-import/emitted tracing, and oscillation check!
      List<BgpSessionEdge> allBgpEdges =
          buildBgpSessionEdges(configs, baseSnapshot, baseInspector, idx);
      activeBgpEdges = new ArrayList<>();
      for (BgpSessionEdge e : allBgpEdges) {
        if (e.params.isIbgp() && e.remotePeerIp != null) {
          Map<Prefix, ConvergedRoute> senderUnderlay = ribForDevice(e.sender, underlayRib);
          Map.Entry<Prefix, ConvergedRoute> hit =
              DeviceSemantics.lpmLookupIp(senderUnderlay, e.remotePeerIp);
          if (hit == null || hit.getValue().discard) {
            continue;
          }
        }
        activeBgpEdges.add(e);
      }

      bgpSelCfgByDev = new HashMap<>();
      for (Map.Entry<String, Configuration> ce : configs.entrySet()) {
        bgpSelCfgByDev.put(ce.getKey(), BgpSelectionConfig.fromConfiguration(ce.getValue()));
      }

      bgpPrefixes = new TreeSet<>(intentPrefixes);
      bgpPrefixes.addAll(diffPrefixes);
      for (String dev : configs.keySet()) {
        for (Bgpv4Route br : baseSnapshot.getBgpRoutes(dev, VRF)) {
          Prefix bp = br.getNetwork();
          for (Prefix ip : intentPrefixes) {
            if (bp.containsPrefix(ip) || ip.containsPrefix(bp)) {
              bgpPrefixes.add(bp);
              allPrefixes.add(bp);
              underlayRib.computeIfAbsent(bp, k -> new TreeMap<>());
              break;
            }
          }
        }
      }
    }

    List<String> combinedCapReasons = new ArrayList<>(baseCapReport.getUnsupportedReasons());
    if (!idx.compatible) {
      for (String err : idx.conflictErrors) {
        combinedCapReasons.add("Conflicting TransferRouteDiffs: " + err);
      }
    }
    CapabilityReport capReport =
        new CapabilityReport(baseCapReport.getProfileVersion(), combinedCapReasons);

    // Compute exact dirty prefix wavefront (guarded prefixes + any LPM-overlapping prefix!).
    Set<Prefix> dirtyPrefixes = new TreeSet<>();
    if (useIncremental) {
      for (Prefix p : bgpPrefixes) {
        for (Prefix gp : idx.guardPrefixes) {
          if (p.equals(gp) || p.containsPrefix(gp) || gp.containsPrefix(p)) {
            dirtyPrefixes.add(p);
            break;
          }
        }
      }
    } else {
      dirtyPrefixes.addAll(bgpPrefixes);
    }

    Map<Prefix, Map<String, BgpRouteAttrs>> bgpBestByPrefix = new TreeMap<>();
    Map<Prefix, Map<String, Map<String, BgpImportedCandidate>>> bgpImportedByPrefix = new TreeMap<>();
    Map<Prefix, Map<String, BgpSelectionResult>> bgpSelectionByPrefix = new TreeMap<>();
    Map<String, Map<Prefix, Map<String, PreImportBgpAd>>> preImportByDev = new TreeMap<>();
    Map<String, Map<Prefix, Map<String, BgpCandidate>>> postImportByDev = new TreeMap<>();
    Map<String, Map<Prefix, List<EmittedBgpAd>>> emittedByDev = new TreeMap<>();
    Map<String, Set<StandardCommunity>> matchedCommsByEdge = new TreeMap<>();
    Map<String, Set<StandardCommunity>> excludedCommsByEdge = new TreeMap<>();
    Map<Prefix, Map<String, Set<StandardCommunity>>> matchedCommsByPrefix = new TreeMap<>();
    Map<Prefix, Map<String, Set<StandardCommunity>>> excludedCommsByPrefix = new TreeMap<>();
    Set<Prefix> unenumerablePrefixes = new TreeSet<>();
    Map<Prefix, ConvergenceStatus> convergenceByPrefix = new TreeMap<>();
    boolean anyUnenumerableGuard = false;
    ConvergenceStatus overallConvergence = ConvergenceStatus.CONVERGED;
    int maxBgpRoundsUsed = useIncremental ? baseWave.maxBgpRoundsUsed : 0;
    int simulatedBgpPrefixCount = 0;

    for (Prefix p : bgpPrefixes) {
      if (useIncremental && !dirtyPrefixes.contains(p)) {
        // O(1) exact wavefront reuse for untouched prefix p!
        Map<String, BgpRouteAttrs> cachedBest = baselineCache._bgpBest.get(p);
        if (cachedBest != null) {
          bgpBestByPrefix.put(p, cachedBest);
        }
        Map<String, Map<String, BgpImportedCandidate>> cachedImp = baselineCache._bgpImported.get(p);
        if (cachedImp != null) {
          bgpImportedByPrefix.put(p, cachedImp);
        }
        Map<String, BgpSelectionResult> cachedSel = baseWave.bgpSelectionByPrefix.get(p);
        if (cachedSel != null) {
          bgpSelectionByPrefix.put(p, cachedSel);
        }
        for (String dev : configs.keySet()) {
          DeviceState baseDs = baselineCache._networkState.getDeviceState(dev);
          if (baseDs == null) {
            continue;
          }
          Map<String, PreImportBgpAd> pi = baseDs.getPreImportBgpAds(p);
          if (!pi.isEmpty()) {
            preImportByDev.computeIfAbsent(dev, k -> new TreeMap<>()).put(p, new TreeMap<>(pi));
          }
          Map<String, BgpCandidate> po = baseDs.getPostImportBgpCandidates(p);
          if (!po.isEmpty()) {
            postImportByDev.computeIfAbsent(dev, k -> new TreeMap<>()).put(p, new TreeMap<>(po));
          }
          List<EmittedBgpAd> em = baseDs.getEmittedBgpAds(p);
          if (!em.isEmpty()) {
            emittedByDev.computeIfAbsent(dev, k -> new TreeMap<>()).put(p, em);
          }
        }
        Map<String, Set<StandardCommunity>> mc = baseWave.matchedCommsByPrefix.get(p);
        if (mc != null) {
          matchedCommsByEdge.putAll(mc);
        }
        Map<String, Set<StandardCommunity>> ec = baseWave.excludedCommsByPrefix.get(p);
        if (ec != null) {
          excludedCommsByEdge.putAll(ec);
        }
        if (baseWave.unenumerablePrefixes.contains(p)) {
          anyUnenumerableGuard = true;
        }
        ConvergenceStatus cs =
            baseWave.convergenceByPrefix.getOrDefault(p, ConvergenceStatus.CONVERGED);
        if (cs != ConvergenceStatus.CONVERGED) {
          overallConvergence = cs;
        }
        continue;
      }
      simulatedBgpPrefixCount++;
      Map<String, BgpRouteAttrs> bestByDev = new TreeMap<>();
      Map<String, Map<String, BgpCandidate>> importedByDev = new TreeMap<>();
      Map<String, BgpSelectionResult> selByDev = new TreeMap<>();

      // 4a. Seed BGP originators (explicit `network` + structured one-way redistribution!).
      Map<String, BgpRouteAttrs> originatedByDev = new TreeMap<>();
      for (String dev : configs.keySet()) {
        String key = dev + "|" + p;
        if (idx.bgpWithdrawn.contains(key)) {
          continue;
        }
        Configuration cfg = configs.get(dev);
        Vrf v = cfg.getVrfs().get(VRF);
        if (v == null || v.getBgpProcess() == null) {
          continue;
        }
        ConvergedRoute underlayEntry = underlayRib.getOrDefault(p, Collections.emptyMap()).get(dev);
        // Per Cisco IOS / Batfish BGP semantics, a Null0 discard static route IS a valid RIB
        // backing route for BGP `network` origination (standard ISP aggregate origination idiom).
        boolean hasUnderlayBacking =
            connectedByDev.getOrDefault(dev, Collections.emptySet()).contains(p)
                || underlayEntry != null;
        if (!hasUnderlayBacking) {
          continue;
        }

        ObservationRef rootAs = ObservationRef.bestRoute(dev, p, Field.AS_PATH_LEN);
        BgpRouteAttrs origAttrs = null;
        boolean baseOrig = baseInspector.hasBgpOrigination(VRF, dev, p);
        if (baseOrig || idx.bgpOriginated.contains(key)) {
          Ip rid = v.getBgpProcess().getRouterId();
          long seedMed =
              underlayEntry != null && underlayEntry.igpDistance != null
                  ? underlayEntry.igpDistance.getConcreteWitness()
                  : 0L;
          origAttrs =
              new BgpRouteAttrs(
                  RoutingProtocol.BGP,
                  AffineProvenance.constant(BgpAttributeRules.DEFAULT_LOCAL_PREF),
                  AffineProvenance.freeRoot(rootAs, 0L),
                  AffineProvenance.constant(seedMed),
                  OriginType.IGP,
                  AsPath.empty(),
                  Collections.emptyList(),
                  Ip.ZERO,
                  true,
                  false,
                  rid,
                  Collections.emptyList(),
                  32768);
        } else if (underlayEntry != null) {
          // Structured one-way redistribution (Connected / Static / OSPF / IS-IS -> BGP):
          // runs Batfish's real redistribution RoutingPolicy (`~BGP_COMMON_EXPORT_POLICY`)!
          AbstractRoute srcRoute = buildSourceRouteForRedistribution(underlayEntry);
          if (srcRoute != null) {
            origAttrs = DeviceSemantics.evaluateStructuredRedistribution(cfg, srcRoute, rootAs);
          }
        }
        if (origAttrs != null) {
          originatedByDev.put(dev, origAttrs);
          bestByDev.put(dev, origAttrs);
        }
      }

      // 4b. Propagate BGP routes across active sessions until exact fixed point (with cycle check!).
      int maxRounds = Math.max(12, configs.size() * 4);
      Set<Integer> seenStateHashes = new HashSet<>();
      boolean convergedForPrefix = false;
      int roundsRun = 0;

      for (int round = 0; round < maxRounds; round++) {
        roundsRun = round + 1;
        Map<String, Map<String, BgpCandidate>> nextImported = new TreeMap<>();
        for (BgpSessionEdge edge : activeBgpEdges) {
          BgpRouteAttrs senderBest = bestByDev.get(edge.sender);
          if (senderBest == null) {
            continue;
          }
          // R3-09 alignment with SpecLoom/Minesweeper OVERALL_BEST export semantics:
          // A learned (non-originated) BGP route that is shadowed in Main RIB by a strictly lower-AD
          // Static/Connected/IGP route is NOT active in OVERALL_BEST and therefore not exported.
          ConvergedRoute senderUnderlay =
              underlayRib.getOrDefault(p, Collections.emptyMap()).get(edge.sender);
          if (!senderBest.isOriginatedLocally() && senderUnderlay != null) {
            boolean senderIsEbgp = senderBest.getSourceProtocol() == RoutingProtocol.BGP;
            long senderBgpAd = bgpAdminDistance(configs.get(edge.sender), senderIsEbgp);
            if (senderUnderlay.adminDistance < senderBgpAd) {
              continue;
            }
          }
          PreExportResult preExp = BgpAttributeRules.preExportTransform(senderBest, edge.params);
          if (!preExp.isPermitted() || preExp.getAttrs() == null) {
            continue;
          }
          List<TransferRouteDiff> expOverrides =
              idx.policyOverridesFor(edge.sender, edge.receiver, "out", edge.exportRm, p);
          PolicyEvalTrace expTrace =
              DeviceSemantics.evaluateBgpPolicy(
                  configs.get(edge.sender),
                  edge.exportRm,
                  edge.receiver,
                  p,
                  preExp.getAttrs(),
                  "out",
                  edge.params.isEbgp(),
                  edge.params.getSenderAsn(),
                  expOverrides);
          if (!expTrace.permitted || expTrace.outputAttrs == null) {
            continue;
          }
          BgpRouteAttrs wireAdv = expTrace.outputAttrs;
          BgpRouteAttrs preImp = BgpAttributeRules.preImportTransform(wireAdv, edge.params);
          List<TransferRouteDiff> impOverrides =
              idx.policyOverridesFor(edge.receiver, edge.sender, "in", edge.importRm, p);
          PolicyEvalTrace impTrace =
              DeviceSemantics.evaluateBgpPolicy(
                  configs.get(edge.receiver),
                  edge.importRm,
                  edge.sender,
                  p,
                  preImp,
                  "in",
                  edge.params.isEbgp(),
                  edge.params.getReceiverAsn(),
                  impOverrides);
          if (!impTrace.permitted || impTrace.outputAttrs == null) {
            continue;
          }
          BgpRouteAttrs postImp = impTrace.outputAttrs;
          long igpCostToNh = 0L;
          if (edge.params.isIbgp()) {
            Ip nhIp = postImp.getNextHopIp();
            if (nhIp == null || Ip.AUTO.equals(nhIp) || Ip.ZERO.equals(nhIp)) {
              continue;
            }
            Map<Prefix, ConvergedRoute> recvUnderlay = ribForDevice(edge.receiver, underlayRib);
            Map.Entry<Prefix, ConvergedRoute> nhHit =
                DeviceSemantics.lpmLookupIp(recvUnderlay, nhIp);
            if (nhHit == null || nhHit.getValue().discard) {
              continue;
            }
            ConvergedRoute nhRoute = nhHit.getValue();
            igpCostToNh =
                nhRoute.igpDistance != null ? nhRoute.igpDistance.getConcreteWitness() : 0L;
          }
          BgpCandidate candidate =
              new BgpCandidate(
                  edge.sender,
                  edge.params.isEbgp() ? ChannelKind.EBGP : ChannelKind.IBGP,
                  edge.sessionId,
                  wireAdv,
                  postImp,
                  igpCostToNh,
                  edge.params.getSenderRouterId(),
                  edge.params.getSenderLinkIp(),
                  impTrace);
          // R3-01 (RFC 4271 §9.1.2.1): filter unresolvable BGP next-hops (both eBGP and iBGP)
          // BEFORE best-path selection so an unresolvable route can never shadow a valid backup!
          if (resolveBgpNextHopToAdjacencies(
                  edge.receiver, candidate, l3EdgeByPair, configs, underlayRib, baseSnapshot)
              .isEmpty()) {
            continue;
          }
          nextImported
              .computeIfAbsent(edge.receiver, k -> new TreeMap<>())
              .put(edge.sender, candidate);
        }

        Map<String, BgpRouteAttrs> nextBest = new TreeMap<>();
        Map<String, BgpSelectionResult> nextSel = new TreeMap<>();
        for (String dev : configs.keySet()) {
          BgpRouteAttrs orig = originatedByDev.get(dev);
          Map<String, BgpCandidate> cands = nextImported.getOrDefault(dev, Collections.emptyMap());
          BgpSelectionResult sel =
              DeviceSemantics.selectBgpBestAndMultipath(
                  orig, cands.values(), bgpSelCfgByDev.get(dev));
          nextSel.put(dev, sel);
          if (sel.bestForExport != null) {
            nextBest.put(dev, sel.bestForExport);
          }
        }

        if (nextBest.equals(bestByDev) && nextImported.equals(importedByDev)) {
          selByDev = nextSel;
          convergedForPrefix = true;
          break;
        }
        int stateHash = Objects.hash(nextBest, nextImported);
        if (!seenStateHashes.add(stateHash) && round >= 2) {
          bestByDev = nextBest;
          importedByDev = nextImported;
          selByDev = nextSel;
          overallConvergence = ConvergenceStatus.NON_CONVERGED_OSCILLATION;
          break;
        }
        bestByDev = nextBest;
        importedByDev = nextImported;
        selByDev = nextSel;
      }

      maxBgpRoundsUsed = Math.max(maxBgpRoundsUsed, roundsRun);
      if (!convergedForPrefix && overallConvergence == ConvergenceStatus.CONVERGED) {
        overallConvergence = ConvergenceStatus.TRUNCATED_MAX_ROUNDS;
      }

      bgpBestByPrefix.put(p, bestByDev);
      bgpSelectionByPrefix.put(p, selByDev);
      Map<String, Map<String, BgpImportedCandidate>> legacyImpMap = new TreeMap<>();
      for (Map.Entry<String, Map<String, BgpCandidate>> re : importedByDev.entrySet()) {
        String recv = re.getKey();
        Map<String, BgpImportedCandidate> perSender = new TreeMap<>();
        for (Map.Entry<String, BgpCandidate> se : re.getValue().entrySet()) {
          BgpCandidate bc = se.getValue();
          perSender.put(
              se.getKey(),
              new BgpImportedCandidate(
                  bc.sender,
                  recv,
                  bc.channelKind,
                  bc.wireAdv,
                  bc.importedAttrs,
                  bc.igpCostToNextHop,
                  bc.importTrace));
        }
        legacyImpMap.put(recv, perSender);
        postImportByDev.computeIfAbsent(recv, k -> new TreeMap<>()).put(p, re.getValue());
      }
      bgpImportedByPrefix.put(p, legacyImpMap);

      // 4c. Record ALL converged pre-import wire ads (INCLUDING import-denied!) AND emitted ads
      //     with full import+export community path conditions!
      for (BgpSessionEdge edge : activeBgpEdges) {
        BgpRouteAttrs senderBest = bestByDev.get(edge.sender);
        if (senderBest == null) {
          continue;
        }
        ConvergedRoute senderUnderlay =
            underlayRib.getOrDefault(p, Collections.emptyMap()).get(edge.sender);
        if (!senderBest.isOriginatedLocally() && senderUnderlay != null) {
          boolean senderIsEbgp = senderBest.getSourceProtocol() == RoutingProtocol.BGP;
          long senderBgpAd = bgpAdminDistance(configs.get(edge.sender), senderIsEbgp);
          if (senderUnderlay.adminDistance < senderBgpAd) {
            continue;
          }
        }
        PreExportResult preExp = BgpAttributeRules.preExportTransform(senderBest, edge.params);
        if (!preExp.isPermitted() || preExp.getAttrs() == null) {
          continue;
        }
        List<TransferRouteDiff> expOverrides =
            idx.policyOverridesFor(edge.sender, edge.receiver, "out", edge.exportRm, p);
        PolicyEvalTrace expTrace =
            DeviceSemantics.evaluateBgpPolicy(
                configs.get(edge.sender),
                edge.exportRm,
                edge.receiver,
                p,
                preExp.getAttrs(),
                "out",
                edge.params.isEbgp(),
                edge.params.getSenderAsn(),
                expOverrides);
        ChannelKind ck = edge.params.isEbgp() ? ChannelKind.EBGP : ChannelKind.IBGP;
        emittedByDev
            .computeIfAbsent(edge.sender, k -> new TreeMap<>())
            .computeIfAbsent(p, k -> new ArrayList<>())
            .add(
                new EmittedBgpAd(
                    edge.receiver, ck, edge.sessionId, p, expTrace.permitted, expTrace.outputAttrs, expTrace));
        String ek = SimulationResult.edgePrefixKey(edge.sender, edge.receiver, p);
        if (!expTrace.matchedCommunities.isEmpty()) {
          matchedCommsByEdge
              .computeIfAbsent(ek + "|out", k -> new TreeSet<>())
              .addAll(expTrace.matchedCommunities);
          matchedCommsByPrefix
              .computeIfAbsent(p, k -> new TreeMap<>())
              .computeIfAbsent(ek + "|out", k -> new TreeSet<>())
              .addAll(expTrace.matchedCommunities);
        }
        if (!expTrace.excludedBypassedCommunities.isEmpty()) {
          excludedCommsByEdge
              .computeIfAbsent(ek + "|out", k -> new TreeSet<>())
              .addAll(expTrace.excludedBypassedCommunities);
          excludedCommsByPrefix
              .computeIfAbsent(p, k -> new TreeMap<>())
              .computeIfAbsent(ek + "|out", k -> new TreeSet<>())
              .addAll(expTrace.excludedBypassedCommunities);
        }
        if (expTrace.hasUnenumerableBypassedGuard || expTrace.hasUnsupportedAttributeTransform) {
          anyUnenumerableGuard = true;
          unenumerablePrefixes.add(p);
        }
        if (!expTrace.permitted || expTrace.outputAttrs == null) {
          continue;
        }

        BgpRouteAttrs wireAdv = expTrace.outputAttrs;
        BgpRouteAttrs preImp = BgpAttributeRules.preImportTransform(wireAdv, edge.params);
        List<TransferRouteDiff> impOverrides =
            idx.policyOverridesFor(edge.receiver, edge.sender, "in", edge.importRm, p);
        PolicyEvalTrace impTrace =
            DeviceSemantics.evaluateBgpPolicy(
                configs.get(edge.receiver),
                edge.importRm,
                edge.sender,
                p,
                preImp,
                "in",
                edge.params.isEbgp(),
                edge.params.getReceiverAsn(),
                impOverrides);
        // Record pre-import wire ad EVEN IF import denied it (enables export+import depth>=2 cascade!).
        preImportByDev
            .computeIfAbsent(edge.receiver, k -> new TreeMap<>())
            .computeIfAbsent(p, k -> new TreeMap<>())
            .put(
                edge.sender,
                new PreImportBgpAd(
                    edge.sender,
                    ck,
                    edge.sessionId,
                    wireAdv,
                    preImp,
                    impTrace.permitted,
                    impTrace));
        if (!impTrace.matchedCommunities.isEmpty()) {
          matchedCommsByEdge
              .computeIfAbsent(ek, k -> new TreeSet<>())
              .addAll(impTrace.matchedCommunities);
          matchedCommsByPrefix
              .computeIfAbsent(p, k -> new TreeMap<>())
              .computeIfAbsent(ek, k -> new TreeSet<>())
              .addAll(impTrace.matchedCommunities);
        }
        if (!impTrace.excludedBypassedCommunities.isEmpty()) {
          excludedCommsByEdge
              .computeIfAbsent(ek, k -> new TreeSet<>())
              .addAll(impTrace.excludedBypassedCommunities);
          excludedCommsByPrefix
              .computeIfAbsent(p, k -> new TreeMap<>())
              .computeIfAbsent(ek, k -> new TreeSet<>())
              .addAll(impTrace.excludedBypassedCommunities);
        }
        if (impTrace.hasUnenumerableBypassedGuard || impTrace.hasUnsupportedAttributeTransform) {
          anyUnenumerableGuard = true;
          unenumerablePrefixes.add(p);
        }
      }
      convergenceByPrefix.put(
          p,
          convergedForPrefix
              ? ConvergenceStatus.CONVERGED
              : ConvergenceStatus.NON_CONVERGED_OSCILLATION);
    }

    // 5. Layer 4: Merge Main RIB across ALL prefixes + Resolve Deduplicated FIB + Certify FIB DAG!
    Map<Prefix, Map<String, ConvergedRoute>> mainRib = new TreeMap<>();
    Map<String, Map<Prefix, ConvergedRoute>> mainRibByDev = new TreeMap<>();
    Map<String, Map<Prefix, ResolvedFibEntry>> resolvedFibByDev = new TreeMap<>();
    Map<Prefix, Map<String, Integer>> fibRanksByPrefix = new TreeMap<>();
    Map<Prefix, Set<String>> acceptedByPrefix = new TreeMap<>();
    List<String> fibCycleErrors = new ArrayList<>();

    for (Prefix p : allPrefixes) {
      Map<String, ConvergedRoute> perDev = new TreeMap<>();
      Map<String, Set<ForwardingAdjacency>> fibByDev = new TreeMap<>();
      Set<String> accepted = new TreeSet<>();

      for (String dev : configs.keySet()) {
        ConvergedRoute underlay = underlayRib.getOrDefault(p, Collections.emptyMap()).get(dev);
        BgpSelectionResult bgpSel =
            bgpSelectionByPrefix.getOrDefault(p, Collections.emptyMap()).get(dev);
        List<BgpCandidate> bgpWinners =
            bgpSel != null ? bgpSel.multipathWinners : Collections.emptyList();

        ConvergedRoute winner = underlay;
        if (!bgpWinners.isEmpty()) {
          boolean isEbgp = bgpWinners.get(0).channelKind == ChannelKind.EBGP;
          long bgpAd = bgpAdminDistance(configs.get(dev), isEbgp);
          if (winner == null || bgpAd < winner.adminDistance) {
            Set<ForwardingAdjacency> resolvedAdjs = new TreeSet<>();
            Set<String> selectedPeers = new TreeSet<>();
            for (BgpCandidate w : bgpWinners) {
              selectedPeers.add(w.sender);
              resolvedAdjs.addAll(
                  resolveBgpNextHopToAdjacencies(
                      dev, w, l3EdgeByPair, configs, underlayRib, baseSnapshot));
            }
            if (!resolvedAdjs.isEmpty()) {
              winner =
                  new ConvergedRoute(
                      dev,
                      p,
                      isEbgp ? RoutingProtocol.BGP : RoutingProtocol.IBGP,
                      bgpAd,
                      bgpWinners.get(0).importedAttrs,
                      null,
                      resolvedAdjs,
                      false,
                      false,
                      selectedPeers);
            }
          }
        }
        if (winner != null) {
          perDev.put(dev, winner);
          mainRibByDev.computeIfAbsent(dev, k -> new TreeMap<>()).put(p, winner);
          FibStatus status =
              winner.locallyAccepted
                  ? FibStatus.LOCAL_ACCEPT
                  : (winner.discard
                      ? FibStatus.DISCARD
                      : (winner.adjacencies.isEmpty()
                          ? FibStatus.UNRESOLVED
                          : FibStatus.FORWARDING));
          resolvedFibByDev
              .computeIfAbsent(dev, k -> new TreeMap<>())
              .put(p, new ResolvedFibEntry(p, status, winner.adjacencies));
          if (winner.locallyAccepted) {
            accepted.add(dev);
          }
          if (!winner.adjacencies.isEmpty() && !winner.discard) {
            fibByDev.put(dev, new TreeSet<>(winner.adjacencies));
          }
        }
      }

      if (intentPrefixes.contains(p)) {
        // Build LPM-resolved forwarding graph for FIB acyclicity check on intent prefix p.
        Map<String, Set<ForwardingAdjacency>> lpmFibForP = new TreeMap<>();
        Set<String> lpmAccepted = new TreeSet<>(accepted);
        for (String dev : configs.keySet()) {
          Map.Entry<Prefix, ResolvedFibEntry> lpm =
              DeviceSemantics.lpmLookupPrefix(
                  resolvedFibByDev.getOrDefault(dev, Collections.emptyMap()), p);
          if (lpm != null) {
            ResolvedFibEntry entry = lpm.getValue();
            if (entry.status == FibStatus.LOCAL_ACCEPT) {
              lpmAccepted.add(dev);
            } else if (entry.status == FibStatus.FORWARDING && !entry.adjacencies.isEmpty()) {
              lpmFibForP.put(dev, new TreeSet<>(entry.adjacencies));
            }
          }
        }
        CertificationResult fibCert = ProofBundle.certifyFibAcyclic(p, lpmFibForP, lpmAccepted);
        if (!fibCert.isCertified()) {
          fibCycleErrors.addAll(fibCert.getErrors());
        } else {
          fibRanksByPrefix.put(p, new TreeMap<>(fibCert.getFibRanks()));
        }
        acceptedByPrefix.put(p, lpmAccepted);
        mainRib.put(p, perDev);
      }
    }

    // 5b. Build strictly local LSDB neighbor distances (cached when incremental!) and immutable DeviceState.
    Map<String, DeviceState> deviceStates = new TreeMap<>();
    Map<String, Map<String, Map<Prefix, Long>>> localLsdbByDev;
    if (useIncremental) {
      localLsdbByDev = baseWave.localLsdbByDev;
    } else {
      localLsdbByDev = new TreeMap<>();
      List<LsdbLink> ospfLsdbLinks = toLsdbLinks(activeOspfLinks);
      List<LsdbLink> isisLsdbLinks = toLsdbLinks(activeIsisLinks);
      Map<Prefix, Map<String, Long>> ospfSeeds =
          collectIgpSeeds(configs, allPrefixes, ChannelKind.OSPF);
      Map<Prefix, Map<String, Long>> isisSeeds =
          collectIgpSeeds(configs, allPrefixes, ChannelKind.ISIS);

      for (String dev : configs.keySet()) {
        Set<String> directOspfNbrs = new TreeSet<>();
        for (IgpLink l : activeOspfLinks) {
          if (dev.equals(l.from)) {
            directOspfNbrs.add(l.to);
          }
        }
        Set<String> directIsisNbrs = new TreeSet<>();
        for (IgpLink l : activeIsisLinks) {
          if (dev.equals(l.from)) {
            directIsisNbrs.add(l.to);
          }
        }
        Map<String, Map<Prefix, Long>> localLsdb = new TreeMap<>();
        if (!directOspfNbrs.isEmpty()) {
          DeviceSemantics.computeLocalLsdbNeighborDistances(
                  dev, directOspfNbrs, ospfLsdbLinks, ospfSeeds)
              .forEach((nbr, m) -> localLsdb.put(nbr, new TreeMap<>(m)));
        }
        if (!directIsisNbrs.isEmpty()) {
          DeviceSemantics.computeLocalLsdbNeighborDistances(
                  dev, directIsisNbrs, isisLsdbLinks, isisSeeds)
              .forEach(
                  (nbr, m) -> {
                    Map<Prefix, Long> merged = localLsdb.computeIfAbsent(nbr, k -> new TreeMap<>());
                    m.forEach((pf, d) -> merged.merge(pf, d, Math::min));
                  });
        }
        localLsdbByDev.put(dev, localLsdb);
      }
    }

    for (String dev : configs.keySet()) {
      Map<Prefix, BgpSelectionResult> devBgpSel = new TreeMap<>();
      for (Map.Entry<Prefix, Map<String, BgpSelectionResult>> pe : bgpSelectionByPrefix.entrySet()) {
        BgpSelectionResult s = pe.getValue().get(dev);
        if (s != null) {
          devBgpSel.put(pe.getKey(), s);
        }
      }

      deviceStates.put(
          dev,
          new DeviceState(
              dev,
              0L,
              preImportByDev.getOrDefault(dev, Collections.emptyMap()),
              postImportByDev.getOrDefault(dev, Collections.emptyMap()),
              devBgpSel,
              resolvedFibByDev.getOrDefault(dev, Collections.emptyMap()),
              emittedByDev.getOrDefault(dev, Collections.emptyMap()),
              localLsdbByDev.getOrDefault(dev, Collections.emptyMap())));
    }

    NetworkState netState = new NetworkState(0L, overallConvergence, maxBgpRoundsUsed, deviceStates);

    // 6. Evaluate EVERY NetworkIntent (violated + intact, SpecPredicate + generic goalConstraints)
    //    using unified LPM!
    List<NetworkIntent> remainingViolated = new ArrayList<>();
    for (NetworkIntent intent : allIntents) {
      if (!VRF.equals(intent.getVrf())) {
        remainingViolated.add(intent);
        continue;
      }
      if (!evaluateIntent(intent, mainRibByDev, resolvedFibByDev, bgpBestByPrefix, acceptedByPrefix)) {
        remainingViolated.add(intent);
      }
    }

    // 7. Compute true converged RIB blast radius across ALL simulated prefixes (protocol + adjacencies).
    int ribDiffCount = computeConvergedRibDiffCount(baseSnapshot, allPrefixes, mainRib);

    Map<String, Map<String, ChannelKind>> activeBgpPeersByDev = new TreeMap<>();
    Map<String, Set<String>> bgpPeersByPolicyKey = new TreeMap<>();
    for (BgpSessionEdge e : activeBgpEdges) {
      ChannelKind ck = e.params.isEbgp() ? ChannelKind.EBGP : ChannelKind.IBGP;
      activeBgpPeersByDev.computeIfAbsent(e.receiver, k -> new TreeMap<>()).put(e.sender, ck);
      activeBgpPeersByDev.computeIfAbsent(e.sender, k -> new TreeMap<>()).put(e.receiver, ck);
      if (e.exportRm != null && !e.exportRm.isEmpty()) {
        bgpPeersByPolicyKey
            .computeIfAbsent(e.sender + "|OUT|" + e.exportRm, k -> new TreeSet<>())
            .add(e.receiver);
      }
      if (e.importRm != null && !e.importRm.isEmpty()) {
        bgpPeersByPolicyKey
            .computeIfAbsent(e.receiver + "|IN|" + e.importRm, k -> new TreeSet<>())
            .add(e.sender);
      }
    }

    BaselineWaveState waveStateOut =
        diffs.isEmpty()
            ? new BaselineWaveState(
                allPrefixes,
                bgpPrefixes,
                baseCapReport,
                connectedByDev,
                l3EdgeByLocalIface,
                l3EdgeByPair,
                activeOspfLinks,
                activeIsisLinks,
                underlayRib,
                igpCandidatesByPrefix,
                activeBgpEdges,
                bgpSelCfgByDev,
                bgpSelectionByPrefix,
                localLsdbByDev,
                matchedCommsByPrefix,
                excludedCommsByPrefix,
                unenumerablePrefixes,
                convergenceByPrefix,
                maxBgpRoundsUsed)
            : null;

    return new SimulationResult(
        remainingViolated.isEmpty(),
        fibCycleErrors.isEmpty(),
        ribDiffCount,
        anyUnenumerableGuard,
        capReport,
        netState,
        remainingViolated,
        fibCycleErrors,
        mainRib,
        bgpImportedByPrefix,
        bgpBestByPrefix,
        igpCandidatesByPrefix,
        fibRanksByPrefix,
        acceptedByPrefix,
        matchedCommsByEdge,
        excludedCommsByEdge,
        activeBgpPeersByDev,
        bgpPeersByPolicyKey,
        simulatedBgpPrefixCount,
        waveStateOut);
  }

  private static long bgpAdminDistance(@Nullable Configuration cfg, boolean isEbgp) {
    if (cfg != null) {
      Vrf v = cfg.getVrfs().get(VRF);
      if (v != null && v.getBgpProcess() != null) {
        return v.getBgpProcess().getAdminCost(isEbgp ? RoutingProtocol.BGP : RoutingProtocol.IBGP);
      }
    }
    return isEbgp ? AD_EBGP : AD_IBGP;
  }

  @Nullable
  private static AbstractRoute buildSourceRouteForRedistribution(ConvergedRoute r) {
    long metric = r.igpDistance != null ? r.igpDistance.getConcreteWitness() : 0L;
    switch (r.protocol) {
      case STATIC:
        return StaticRoute.testBuilder()
            .setNetwork(r.prefix)
            .setAdministrativeCost((int) r.adminDistance)
            .setMetric(metric)
            .setNextHop(org.batfish.datamodel.route.nh.NextHopDiscard.instance())
            .build();
      case CONNECTED:
        return ConnectedRoute.builder().setNetwork(r.prefix).setNextHopInterface("connected").build();
      case OSPF:
        return OspfIntraAreaRoute.builder()
            .setNetwork(r.prefix)
            .setMetric(metric)
            .setArea(0L)
            .setNextHop(org.batfish.datamodel.route.nh.NextHopInterface.of("ospf"))
            .build();
      case ISIS_L1:
      case ISIS_L2:
        return IsisRoute.builder()
            .setNetwork(r.prefix)
            .setMetric(metric)
            .setProtocol(r.protocol)
            .setLevel(
                r.protocol == RoutingProtocol.ISIS_L1
                    ? org.batfish.datamodel.isis.IsisLevel.LEVEL_1
                    : org.batfish.datamodel.isis.IsisLevel.LEVEL_2)
            .setArea("0000")
            .setSystemId("0000.0000.0001")
            .setNextHop(org.batfish.datamodel.route.nh.NextHopInterface.of("isis"))
            .build();
      default:
        return null;
    }
  }

  private static Map<Prefix, ConvergedRoute> ribForDevice(
      String device, Map<Prefix, Map<String, ConvergedRoute>> byPrefix) {
    Map<Prefix, ConvergedRoute> out = new TreeMap<>();
    for (Map.Entry<Prefix, Map<String, ConvergedRoute>> e : byPrefix.entrySet()) {
      ConvergedRoute r = e.getValue().get(device);
      if (r != null) {
        out.put(e.getKey(), r);
      }
    }
    return out;
  }

  private static List<IgpLink> buildActiveIgpLinks(
      SortedMap<String, Configuration> configs,
      SimulationSnapshot snap,
      DiffIndex idx,
      ChannelKind proto) {
    List<IgpLink> links = new ArrayList<>();
    for (Edge e : snap.getLayer3Topology().getEdges()) {
      Configuration c1 = configs.get(e.getNode1());
      Configuration c2 = configs.get(e.getNode2());
      if (c1 == null || c2 == null) {
        continue;
      }
      Interface if1 = c1.getAllInterfaces(VRF).get(e.getInt1());
      Interface if2 = c2.getAllInterfaces(VRF).get(e.getInt2());
      if (if1 == null || if2 == null || !if1.getActive() || !if2.getActive()) {
        continue;
      }
      if (proto == ChannelKind.OSPF) {
        // RFC 2328: OSPF adjacency requires matching area IDs on both endpoints!
        OspfInterfaceSettings os1 = if1.getOspfSettings();
        OspfInterfaceSettings os2 = if2.getOspfSettings();
        if (os1 == null
            || os2 == null
            || !os1.getEnabled()
            || !os2.getEnabled()
            || !Objects.equals(os1.getAreaName(), os2.getAreaName())) {
          continue;
        }
      } else {
        // IS-IS: L1-only and L2-only interfaces cannot form an adjacency!
        IsisInterfaceSettings is1 = if1.getIsis();
        IsisInterfaceSettings is2 = if2.getIsis();
        if (is1 == null || is2 == null) {
          continue;
        }
        boolean l1Match = isIsisLevelActive(is1.getLevel1()) && isIsisLevelActive(is2.getLevel1());
        boolean l2Match = isIsisLevelActive(is1.getLevel2()) && isIsisLevelActive(is2.getLevel2());
        if (!l1Match && !l2Match) {
          continue;
        }
      }
      Long cost1 = effectiveIgpInterfaceCost(e.getNode1(), e.getInt1(), if1, proto, idx);
      Long cost2 = effectiveIgpInterfaceCost(e.getNode2(), e.getInt2(), if2, proto, idx);
      if (cost1 == null || cost2 == null) {
        continue;
      }
      boolean isisL1 =
          proto == ChannelKind.ISIS
              && if1.getIsis() != null
              && !isIsisLevelActive(if1.getIsis().getLevel2())
              && isIsisLevelActive(if1.getIsis().getLevel1());
      Ip remoteIp =
          if2.getConcreteAddress() != null ? if2.getConcreteAddress().getIp() : null;
      links.add(new IgpLink(e.getNode1(), e.getNode2(), e.getInt1(), remoteIp, proto, cost1, isisL1));
    }
    return links;
  }

  private static boolean isIsisLevelActive(
      @Nullable org.batfish.datamodel.isis.IsisInterfaceLevelSettings lvl) {
    return lvl != null && lvl.getMode() != IsisInterfaceMode.UNSET;
  }

  @Nullable
  private static Long effectiveIgpInterfaceCost(
      String dev, String ifaceName, Interface iface, ChannelKind proto, DiffIndex idx) {
    String objId = TransferRouteDiff.RepairObject.igpInterface(dev, ifaceName, proto).objectId();
    boolean passiveCleared = idx.igpPassiveCleared.contains(objId);
    if (proto == ChannelKind.OSPF) {
      OspfInterfaceSettings os = iface.getOspfSettings();
      if (os == null || !os.getEnabled()) {
        return null;
      }
      if (os.getPassive() && !passiveCleared) {
        return null;
      }
      Long override = idx.igpCostOverride.get(objId);
      if (override != null) {
        return override;
      }
      return os.getCost() != null ? os.getCost().longValue() : 1L;
    } else {
      IsisInterfaceSettings is = iface.getIsis();
      if (is == null || (!isIsisLevelActive(is.getLevel1()) && !isIsisLevelActive(is.getLevel2()))) {
        return null;
      }
      boolean passive =
          (isIsisLevelActive(is.getLevel2()) && is.getLevel2().getMode() == IsisInterfaceMode.PASSIVE)
              || (!isIsisLevelActive(is.getLevel2())
                  && isIsisLevelActive(is.getLevel1())
                  && is.getLevel1().getMode() == IsisInterfaceMode.PASSIVE);
      if (passive && !passiveCleared) {
        return null;
      }
      Long override = idx.igpCostOverride.get(objId);
      if (override != null) {
        return override;
      }
      if (isIsisLevelActive(is.getLevel2()) && is.getLevel2().getCost() != null) {
        return is.getLevel2().getCost();
      }
      if (isIsisLevelActive(is.getLevel1()) && is.getLevel1().getCost() != null) {
        return is.getLevel1().getCost();
      }
      return 10L;
    }
  }

  private static Map<Prefix, Map<String, Long>> collectIgpSeeds(
      SortedMap<String, Configuration> configs, Set<Prefix> prefixes, ChannelKind proto) {
    Map<Prefix, Map<String, Long>> out = new TreeMap<>();
    for (Prefix p : prefixes) {
      Map<String, Long> seeds = collectIgpSeedsForPrefix(configs, p, proto);
      if (!seeds.isEmpty()) {
        out.put(p, seeds);
      }
    }
    return out;
  }

  private static Map<String, Long> collectIgpSeedsForPrefix(
      SortedMap<String, Configuration> configs, Prefix prefix, ChannelKind proto) {
    Map<String, Long> seedDist = new TreeMap<>();
    for (Map.Entry<String, Configuration> ce : configs.entrySet()) {
      String dev = ce.getKey();
      Configuration cfg = ce.getValue();
      Vrf v = cfg.getVrfs().get(VRF);
      if (v == null) {
        continue;
      }
      boolean runsProto =
          proto == ChannelKind.OSPF
              ? !v.getOspfProcesses().isEmpty()
              : v.getIsisProcess() != null;
      if (!runsProto) {
        continue;
      }
      for (Interface iface : cfg.getAllInterfaces(VRF).values()) {
        if (!iface.getActive()) {
          continue;
        }
        Long origCost = null;
        if (proto == ChannelKind.OSPF) {
          OspfInterfaceSettings os = iface.getOspfSettings();
          if (os != null && os.getEnabled()) {
            origCost = os.getCost() != null ? os.getCost().longValue() : 1L;
          }
        } else {
          IsisInterfaceSettings is = iface.getIsis();
          if (is != null && (isIsisLevelActive(is.getLevel1()) || isIsisLevelActive(is.getLevel2()))) {
            if (isIsisLevelActive(is.getLevel2()) && is.getLevel2().getCost() != null) {
              origCost = is.getLevel2().getCost();
            } else if (isIsisLevelActive(is.getLevel1()) && is.getLevel1().getCost() != null) {
              origCost = is.getLevel1().getCost();
            } else {
              origCost = 10L;
            }
          }
        }
        if (origCost == null) {
          continue;
        }
        for (ConcreteInterfaceAddress addr : iface.getAllConcreteAddresses()) {
          if (prefix.equals(addr.getPrefix())) {
            seedDist.merge(dev, origCost, Math::min);
          }
        }
      }
    }
    return seedDist;
  }

  private static List<LsdbLink> toLsdbLinks(List<IgpLink> links) {
    List<LsdbLink> out = new ArrayList<>(links.size());
    for (IgpLink l : links) {
      out.add(new LsdbLink(l.from, l.to, l.localInterface, l.cost));
    }
    return out;
  }

  /** Exact Dijkstra SPF preserving originating interface cost and IS-IS L1/L2 protocol identity. */
  private static void runIgpSpf(
      Prefix prefix,
      SortedMap<String, Configuration> configs,
      List<IgpLink> links,
      ChannelKind proto,
      long protoAd,
      Map<String, ConvergedRoute> ribByDev,
      Map<String, List<IgpCandidate>> outCandidates) {
    Map<String, Long> seedDist = collectIgpSeedsForPrefix(configs, prefix, proto);
    if (seedDist.isEmpty()) {
      return;
    }
    boolean isisL1Only = proto == ChannelKind.ISIS && !links.isEmpty() && links.stream().allMatch(l -> l.isisLevel1);

    Map<String, List<IgpLink>> incomingTo = new HashMap<>();
    for (IgpLink l : links) {
      incomingTo.computeIfAbsent(l.to, k -> new ArrayList<>()).add(l);
    }

    Map<String, Long> dist = new TreeMap<>(seedDist);
    Map<String, String> rootOriginByDev = new TreeMap<>();
    for (String s : seedDist.keySet()) {
      rootOriginByDev.put(s, s);
    }
    PriorityQueue<String> pq =
        new PriorityQueue<>(Comparator.comparingLong(d -> dist.getOrDefault(d, Long.MAX_VALUE)));
    pq.addAll(seedDist.keySet());

    while (!pq.isEmpty()) {
      String u = pq.poll();
      long du = dist.get(u);
      for (IgpLink l : incomingTo.getOrDefault(u, Collections.emptyList())) {
        long cand = du + l.cost;
        if (cand < dist.getOrDefault(l.from, Long.MAX_VALUE)) {
          dist.put(l.from, cand);
          rootOriginByDev.put(l.from, rootOriginByDev.get(u));
          pq.add(l.from);
        }
      }
    }

    Map<String, List<IgpLink>> outgoingFrom = new HashMap<>();
    for (IgpLink l : links) {
      outgoingFrom.computeIfAbsent(l.from, k -> new ArrayList<>()).add(l);
    }

    RoutingProtocol rp =
        proto == ChannelKind.OSPF
            ? RoutingProtocol.OSPF
            : (isisL1Only ? RoutingProtocol.ISIS_L1 : RoutingProtocol.ISIS_L2);

    for (String dev : configs.keySet()) {
      if (seedDist.containsKey(dev)) {
        continue;
      }
      Long bestTotal = dist.get(dev);
      if (bestTotal == null) {
        continue;
      }
      List<IgpCandidate> devCands = new ArrayList<>();
      Set<ForwardingAdjacency> ecmpAdjs = new TreeSet<>();
      Set<String> selectedPeers = new TreeSet<>();
      for (IgpLink l : outgoingFrom.getOrDefault(dev, Collections.emptyList())) {
        Long nbrDist = dist.get(l.to);
        if (nbrDist == null) {
          continue;
        }
        String origDev = rootOriginByDev.getOrDefault(l.to, l.to);
        ObservationRef rootRef = ObservationRef.bestRoute(origDev, prefix, Field.METRIC);
        AffineProvenance nbrProv = AffineProvenance.freeRoot(rootRef, 0L).shift(nbrDist);
        AffineProvenance totalProv = nbrProv.shift(l.cost);
        devCands.add(
            new IgpCandidate(
                dev, l.to, l.localInterface, l.remoteIp, rp, proto, l.cost, nbrProv, totalProv, null));
        if (nbrDist + l.cost == bestTotal) {
          ecmpAdjs.add(new ForwardingAdjacency(l.localInterface, l.remoteIp, l.to));
          selectedPeers.add(l.to);
        }
      }
      if (!devCands.isEmpty()) {
        outCandidates.computeIfAbsent(dev, k -> new ArrayList<>()).addAll(devCands);
      }
      ConvergedRoute existing = ribByDev.get(dev);
      if (!ecmpAdjs.isEmpty() && (existing == null || protoAd < existing.adminDistance)) {
        String origDev = rootOriginByDev.getOrDefault(dev, dev);
        ObservationRef rootRef = ObservationRef.bestRoute(origDev, prefix, Field.METRIC);
        ribByDev.put(
            dev,
            new ConvergedRoute(
                dev,
                prefix,
                rp,
                protoAd,
                null,
                AffineProvenance.freeRoot(rootRef, 0L).shift(bestTotal),
                ecmpAdjs,
                false,
                false,
                selectedPeers));
      }
    }
  }

  private static Map<String, List<StaticCandidate>> collectEffectiveStatics(
      SortedMap<String, Configuration> configs, DiffIndex idx, Prefix prefix) {
    Map<String, List<StaticCandidate>> result = new TreeMap<>();
    for (Map.Entry<String, Configuration> ce : configs.entrySet()) {
      String dev = ce.getKey();
      Vrf v = ce.getValue().getVrfs().get(VRF);
      if (v == null) {
        continue;
      }
      for (StaticRoute sr : v.getStaticRoutes()) {
        if (!prefix.equals(sr.getNetwork())) {
          continue;
        }
        String objId =
            TransferRouteDiff.RepairObject.staticRouteEntry(
                    dev, prefix, sr.getNextHopIp(), sr.getNextHopInterface())
                .objectId();
        if (idx.removedStaticIds.contains(objId)) {
          continue;
        }
        result.computeIfAbsent(dev, k -> new ArrayList<>()).add(StaticCandidate.fromBatfish(sr));
      }
    }
    for (TransferRouteDiff add : idx.addedStatics) {
      if (!prefix.equals(add.getGuardPrefix())) {
        continue;
      }
      String dev = add.getTarget().getOwner();
      String objName = add.getTarget().getObjectName();
      int at = objName.indexOf('@');
      int colon = objName.indexOf(':', at + 1);
      String ipStr =
          at >= 0 ? (colon >= 0 ? objName.substring(at + 1, colon) : objName.substring(at + 1)) : "";
      String iface = colon >= 0 ? objName.substring(colon + 1) : null;
      Ip nhIp = ipStr.isEmpty() ? null : Ip.parse(ipStr);
      result
          .computeIfAbsent(dev, k -> new ArrayList<>())
          .add(new StaticCandidate(prefix, 1, 0L, nhIp, iface, false));
    }
    return result;
  }

  private static List<BgpSessionEdge> buildBgpSessionEdges(
      SortedMap<String, Configuration> configs,
      SimulationSnapshot snap,
      PolicySliceInspector inspector,
      DiffIndex idx) {
    List<BgpSessionEdge> edges = new ArrayList<>();
    Set<String> seenPairs = new HashSet<>();

    for (String sender : configs.keySet()) {
      Configuration sCfg = configs.get(sender);
      Vrf sVrf = sCfg.getVrfs().get(VRF);
      BgpProcess sProc = sVrf == null ? null : sVrf.getBgpProcess();
      if (sProc == null) {
        continue;
      }
      for (String receiver : inspector.getActivePeerDevices(VRF, sender)) {
        Configuration rCfg = configs.get(receiver);
        if (rCfg == null) {
          continue;
        }
        BgpActivePeerConfig sPeer = inspector.getPeerConfig(VRF, sender, receiver);
        BgpActivePeerConfig rPeer = inspector.getPeerConfig(VRF, receiver, sender);
        if (sPeer == null || rPeer == null) {
          continue;
        }
        Vrf rVrf = rCfg.getVrfs().get(VRF);
        BgpProcess rProc = rVrf == null ? null : rVrf.getBgpProcess();
        Long sAsn = sPeer.getLocalAs();
        Long rAsn = rPeer.getLocalAs();
        if (sAsn == null || rAsn == null) {
          continue;
        }
        boolean ebgp = !sAsn.equals(rAsn);
        boolean sendComm =
            sPeer.getIpv4UnicastAddressFamily() != null
                && sPeer.getIpv4UnicastAddressFamily()
                    .getAddressFamilyCapabilities()
                    .getSendCommunity();
        String rawExp =
            sPeer.getIpv4UnicastAddressFamily() != null
                ? sPeer.getIpv4UnicastAddressFamily().getExportPolicy()
                : null;
        String rawImp =
            rPeer.getIpv4UnicastAddressFamily() != null
                ? rPeer.getIpv4UnicastAddressFamily().getImportPolicy()
                : null;
        String expRm = PolicyEditApplier.extractSourceExportRouteMap(sCfg, rawExp);
        String impRm = PolicyEditApplier.extractSourceExportRouteMap(rCfg, rawImp);
        // RFC 4456: sender's RR-client setting controls reflection TO receiver; receiver's
        // RR-client setting controls whether receiver marks imported route as receivedFromRrClient!
        boolean sendingToRrClient =
            sPeer.getIpv4UnicastAddressFamily() != null
                && sPeer.getIpv4UnicastAddressFamily().getRouteReflectorClient();
        boolean receivingFromRrClient =
            rPeer.getIpv4UnicastAddressFamily() != null
                && rPeer.getIpv4UnicastAddressFamily().getRouteReflectorClient();
        boolean nhs = ebgp || detectNextHopSelf(sCfg, rawExp, sPeer.getLocalIp());
        Set<Long> rClusterIds = rProc != null ? rProc.getClusterIds() : Collections.emptySet();
        String sessionId =
            (sPeer.getLocalIp() != null ? sPeer.getLocalIp() : "")
                + "->"
                + (sPeer.getPeerAddress() != null ? sPeer.getPeerAddress() : "");

        BgpEdgeParams params =
            new BgpEdgeParams(
                ebgp,
                sAsn,
                rAsn,
                sendComm,
                nhs,
                sPeer.getLocalIp(),
                sProc.getRouterId(),
                rProc != null ? rProc.getRouterId() : null,
                sendingToRrClient,
                receivingFromRrClient,
                sPeer.getClusterId(),
                rClusterIds);
        edges.add(
            new BgpSessionEdge(
                sender, receiver, sessionId, params, expRm, impRm, sPeer.getPeerAddress()));
        seenPairs.add(sender + "->" + receiver);
      }
    }

    // Add candidate BGP sessions when BOTH endpoints have matching ADD_BGP_SESSION_ENDPOINT diffs.
    for (Map.Entry<String, Set<String>> ce : idx.bgpSessionEndpointsByChannel.entrySet()) {
      if (ce.getValue().size() != 2) {
        continue;
      }
      List<String> pair = new ArrayList<>(ce.getValue());
      String a = pair.get(0);
      String b = pair.get(1);
      ChannelKind ck = idx.bgpSessionKindByChannel.getOrDefault(ce.getKey(), ChannelKind.EBGP);
      Long asnA = inspector.getDeviceAsn(VRF, a);
      Long asnB = inspector.getDeviceAsn(VRF, b);
      if (asnA == null || asnB == null) {
        continue;
      }
      boolean ebgp = ck == ChannelKind.EBGP && !asnA.equals(asnB);
      addCandidateDirectedBgpEdge(a, b, asnA, asnB, ebgp, configs, snap, seenPairs, edges);
      addCandidateDirectedBgpEdge(b, a, asnB, asnA, ebgp, configs, snap, seenPairs, edges);
    }
    return edges;
  }

  /**
   * Detects true {@code next-hop-self} on an iBGP peer export policy by running Batfish's own
   * generated peer export policy on a probe route (instead of brittle policy-name string matching).
   */
  private static boolean detectNextHopSelf(
      Configuration senderCfg, @Nullable String rawExportPolicy, @Nullable Ip senderLocalIp) {
    if (rawExportPolicy == null) {
      return false;
    }
    RoutingPolicy pol = senderCfg.getRoutingPolicies().get(rawExportPolicy);
    if (pol == null) {
      return rawExportPolicy.toLowerCase().contains("next_hop_self");
    }
    Ip probeNh = Ip.parse("192.0.2.254");
    Bgpv4Route probeIn =
        Bgpv4Route.testBuilder()
            .setNetwork(Prefix.parse("198.51.100.0/24"))
            .setProtocol(RoutingProtocol.BGP)
            .setAsPath(AsPath.ofSingletonAsSets(65500L))
            .setLocalPreference(100L)
            .setOriginType(OriginType.IGP)
            .setOriginatorIp(Ip.parse("192.0.2.1"))
            .setReceivedFromIp(probeNh)
            .setNextHopIp(probeNh)
            .build();
    Bgpv4Route.Builder out = probeIn.toBuilder().setNextHopIp(Route.UNSET_ROUTE_NEXT_HOP_IP);
    pol.process(probeIn, out, Environment.Direction.OUT);
    Ip outNh = out.getNextHopIp();
    if (outNh == null || Route.UNSET_ROUTE_NEXT_HOP_IP.equals(outNh)) {
      // Fallback: check AST representation for SetNextHop(SelfNextHop).
      return pol.getStatements().toString().contains("SelfNextHop");
    }
    return Objects.equals(outNh, senderLocalIp) || !probeNh.equals(outNh);
  }

  private static void addCandidateDirectedBgpEdge(
      String sender,
      String receiver,
      long sAsn,
      long rAsn,
      boolean ebgp,
      SortedMap<String, Configuration> configs,
      SimulationSnapshot snap,
      Set<String> seenPairs,
      List<BgpSessionEdge> edges) {
    if (!seenPairs.add(sender + "->" + receiver)) {
      return;
    }
    Ip senderLinkIp = findDirectLinkIp(sender, receiver, configs, snap);
    Ip receiverLinkIp = findDirectLinkIp(receiver, sender, configs, snap);
    Vrf sVrf = configs.get(sender).getVrfs().get(VRF);
    Vrf rVrf = configs.get(receiver).getVrfs().get(VRF);
    Ip sRid = sVrf != null && sVrf.getBgpProcess() != null ? sVrf.getBgpProcess().getRouterId() : null;
    Ip rRid = rVrf != null && rVrf.getBgpProcess() != null ? rVrf.getBgpProcess().getRouterId() : null;
    BgpEdgeParams params =
        new BgpEdgeParams(
            ebgp,
            sAsn,
            rAsn,
            true,
            true,
            senderLinkIp,
            sRid,
            rRid,
            false,
            false,
            null,
            Collections.emptySet());
    edges.add(new BgpSessionEdge(sender, receiver, "cand:" + sender + "->" + receiver, params, null, null, receiverLinkIp));
  }

  @Nullable
  private static Ip findDirectLinkIp(
      String sender,
      String receiver,
      SortedMap<String, Configuration> configs,
      SimulationSnapshot snap) {
    for (Edge e : snap.getLayer3Topology().getEdges()) {
      if (sender.equals(e.getNode1()) && receiver.equals(e.getNode2())) {
        Interface iface = configs.get(sender).getAllInterfaces(VRF).get(e.getInt1());
        if (iface != null && iface.getConcreteAddress() != null) {
          return iface.getConcreteAddress().getIp();
        }
      }
    }
    return null;
  }

  private static Set<ForwardingAdjacency> resolveBgpNextHopToAdjacencies(
      String dev,
      BgpCandidate winner,
      Map<String, Map<String, Edge>> l3EdgeByPair,
      SortedMap<String, Configuration> configs,
      Map<Prefix, Map<String, ConvergedRoute>> underlayRib,
      SimulationSnapshot snap) {
    Edge direct = l3EdgeByPair.getOrDefault(dev, Collections.emptyMap()).get(winner.sender);
    Ip nhIp = winner.importedAttrs.getNextHopIp();
    if (direct != null && winner.channelKind == ChannelKind.EBGP && !winner.importTrace.overwroteNextHop) {
      Interface remoteIf = configs.get(winner.sender).getAllInterfaces(VRF).get(direct.getInt2());
      Ip remoteIp =
          remoteIf != null && remoteIf.getConcreteAddress() != null
              ? remoteIf.getConcreteAddress().getIp()
              : nhIp;
      if (nhIp == null
          || Route.UNSET_ROUTE_NEXT_HOP_IP.equals(nhIp)
          || Objects.equals(nhIp, remoteIp)) {
        return ImmutableSet.of(new ForwardingAdjacency(direct.getInt1(), remoteIp, winner.sender));
      }
    }
    if (nhIp != null && !Route.UNSET_ROUTE_NEXT_HOP_IP.equals(nhIp)) {
      Map<Prefix, ConvergedRoute> devUnderlay = ribForDevice(dev, underlayRib);
      Map.Entry<Prefix, ConvergedRoute> nhHit = DeviceSemantics.lpmLookupIp(devUnderlay, nhIp);
      if (nhHit != null && !nhHit.getValue().discard) {
        ConvergedRoute nhRoute = nhHit.getValue();
        if (!nhRoute.adjacencies.isEmpty()) {
          return nhRoute.adjacencies;
        }
        if (nhRoute.locallyAccepted) {
          String owner = findOwnerDevice(snap.getIpOwners(), nhIp, dev);
          if (owner != null) {
            Edge link = l3EdgeByPair.getOrDefault(dev, Collections.emptyMap()).get(owner);
            if (link != null) {
              return ImmutableSet.of(new ForwardingAdjacency(link.getInt1(), nhIp, owner));
            }
          }
        }
      }
    }
    return Collections.emptySet();
  }

  /** Evaluates both {@link SpecPredicate}-backed intents and generic constraint {@link NetworkIntent}s using unified LPM. */
  private static boolean evaluateIntent(
      NetworkIntent intent,
      Map<String, Map<Prefix, ConvergedRoute>> mainRibByDev,
      Map<String, Map<Prefix, ResolvedFibEntry>> resolvedFibByDev,
      Map<Prefix, Map<String, BgpRouteAttrs>> bgpBestByPrefix,
      Map<Prefix, Set<String>> acceptedByPrefix) {
    SpecPredicate sp = intent.getSourcePredicate();
    String dev = intent.getDevice();
    if (sp != null) {
      for (Prefix p : intent.getTarget().getMembers()) {
        Set<String> accepted = acceptedByPrefix.getOrDefault(p, Collections.emptySet());
        boolean predVal;
        switch (sp.getType()) {
          case REACHABILITY:
            predVal = canReachAcceptedLpm(dev, p, resolvedFibByDev, accepted);
            break;
          case ISOLATION:
            predVal = !canReachAcceptedLpm(dev, p, resolvedFibByDev, accepted);
            break;
          case LOAD_BALANCING:
            Map.Entry<Prefix, ResolvedFibEntry> lpm =
                DeviceSemantics.lpmLookupPrefix(
                    resolvedFibByDev.getOrDefault(dev, Collections.emptyMap()), p);
            int k = sp.getNumRoutes() != null ? sp.getNumRoutes() : 2;
            int adjCount =
                lpm == null || lpm.getValue().status != FibStatus.FORWARDING
                    ? 0
                    : ProofBundle.deduplicatedFibNextHopCount(lpm.getValue().adjacencies);
            predVal = adjCount == k && canReachAcceptedLpm(dev, p, resolvedFibByDev, accepted);
            break;
          case WAYPOINTING:
            predVal =
                canReachAcceptedLpm(dev, p, resolvedFibByDev, accepted)
                    && allPathsVisitWaypointLpm(dev, sp.getWaypoint(), p, resolvedFibByDev, accepted);
            break;
          default:
            predVal = false;
            break;
        }
        if (predVal != sp.expectedInRepaired()) {
          return false;
        }
      }
      return true;
    }

    // Generic NetworkIntent: evaluate EVERY goalConstraint explicitly (never silently pass!).
    if (intent.getGoalConstraints().isEmpty()) {
      return false;
    }
    for (SymbolicConstraint gc : intent.getGoalConstraints()) {
      String cDev = gc.getLhs().getDevice();
      for (Prefix p : gc.getLhs().getTarget().getMembers()) {
        if (!evaluateSingleGoalConstraint(
            gc, cDev, p, mainRibByDev, resolvedFibByDev, bgpBestByPrefix, acceptedByPrefix)) {
          return false;
        }
      }
    }
    return true;
  }

  private static boolean evaluateSingleGoalConstraint(
      SymbolicConstraint gc,
      String dev,
      Prefix p,
      Map<String, Map<Prefix, ConvergedRoute>> mainRibByDev,
      Map<String, Map<Prefix, ResolvedFibEntry>> resolvedFibByDev,
      Map<Prefix, Map<String, BgpRouteAttrs>> bgpBestByPrefix,
      Map<Prefix, Set<String>> acceptedByPrefix) {
    Map.Entry<Prefix, ConvergedRoute> ribHit =
        DeviceSemantics.lpmLookupPrefix(mainRibByDev.getOrDefault(dev, Collections.emptyMap()), p);
    ConvergedRoute cr = ribHit == null ? null : ribHit.getValue();
    // R3-09: for BEST_ROUTE, NEVER read attributes from a losing BGP route when Static/Connected/IGP
    // won Main RIB! Only read `bgpBestByPrefix` when explicitly querying BGP_BEST.
    BgpRouteAttrs bgp;
    if (gc.getLhs().getStage() == SymbolicConstraint.ObservationStage.BEST_ROUTE) {
      bgp =
          (cr != null
                  && (cr.protocol == RoutingProtocol.BGP || cr.protocol == RoutingProtocol.IBGP))
              ? cr.bgpAttrs
              : null;
    } else {
      bgp = bgpBestByPrefix.getOrDefault(p, Collections.emptyMap()).get(dev);
      if (bgp == null && cr != null) {
        bgp = cr.bgpAttrs;
      }
    }
    Set<String> accepted = acceptedByPrefix.getOrDefault(p, Collections.emptySet());
    ConstraintValue rhs = gc.getRhs();
    SymbolicConstraint.ConstraintOp op = gc.getOp();
    switch (gc.getLhs().getField()) {
      case PRESENT:
        boolean present =
            gc.getLhs().getStage() == SymbolicConstraint.ObservationStage.FORWARDING
                ? canReachAcceptedLpm(dev, p, resolvedFibByDev, accepted)
                : (cr != null && !cr.discard);
        Boolean wantBool = rhs.getBoolValue();
        return wantBool != null && (op == SymbolicConstraint.ConstraintOp.EQ ? present == wantBool : present != wantBool);
      case LOCAL_PREF:
        if (bgp == null || rhs.getLongValue() == null) {
          return false;
        }
        long lp =
            bgp.getLocalPref() != null
                ? bgp.getLocalPref().getConcreteWitness()
                : BgpAttributeRules.DEFAULT_LOCAL_PREF;
        return compareLongOp(lp, op, rhs.getLongValue());
      case AS_PATH_LEN:
        if (bgp == null || rhs.getLongValue() == null) {
          return false;
        }
        return compareLongOp(bgp.getAsPathLen().getConcreteWitness(), op, rhs.getLongValue());
      case MED:
        if (bgp == null || rhs.getLongValue() == null) {
          return false;
        }
        return compareLongOp(bgp.getMed().getConcreteWitness(), op, rhs.getLongValue());
      case METRIC:
        if (cr == null || cr.igpDistance == null || rhs.getLongValue() == null) {
          return false;
        }
        return compareLongOp(cr.igpDistance.getConcreteWitness(), op, rhs.getLongValue());
      case COMMUNITIES:
        if (bgp == null) {
          return false;
        }
        if (op == SymbolicConstraint.ConstraintOp.CONTAINS && rhs.getCommunityValue() != null) {
          return bgp.getCommunities().contains(rhs.getCommunityValue());
        }
        if (op == SymbolicConstraint.ConstraintOp.NOT_CONTAINS && rhs.getCommunityValue() != null) {
          return !bgp.getCommunities().contains(rhs.getCommunityValue());
        }
        return false;
      case NEXT_HOP_COUNT:
        if (rhs.getLongValue() == null) {
          return false;
        }
        Map.Entry<Prefix, ResolvedFibEntry> lpm =
            DeviceSemantics.lpmLookupPrefix(
                resolvedFibByDev.getOrDefault(dev, Collections.emptyMap()), p);
        long count =
            lpm == null || lpm.getValue().status != FibStatus.FORWARDING
                ? 0L
                : ProofBundle.deduplicatedFibNextHopCount(lpm.getValue().adjacencies);
        return compareLongOp(count, op, rhs.getLongValue());
      case WAYPOINT_ALL_PATHS:
        Boolean wantWp = rhs.getBoolValue();
        boolean wpOk =
            canReachAcceptedLpm(dev, p, resolvedFibByDev, accepted)
                && allPathsVisitWaypointLpm(
                    dev, gc.getLhs().getQualifier(), p, resolvedFibByDev, accepted);
        return wantWp != null && (op == SymbolicConstraint.ConstraintOp.EQ ? wpOk == wantWp : wpOk != wantWp);
      default:
        return false;
    }
  }

  private static boolean compareLongOp(long actual, SymbolicConstraint.ConstraintOp op, long rhs) {
    switch (op) {
      case EQ:
        return actual == rhs;
      case NE:
        return actual != rhs;
      case LT:
        return actual < rhs;
      case LE:
        return actual <= rhs;
      case GT:
        return actual > rhs;
      case GE:
        return actual >= rhs;
      default:
        return false;
    }
  }

  private static boolean canReachAcceptedLpm(
      String start,
      Prefix p,
      Map<String, Map<Prefix, ResolvedFibEntry>> resolvedFibByDev,
      Set<String> accepted) {
    Set<String> visited = new HashSet<>();
    Deque<String> q = new ArrayDeque<>();
    q.add(start);
    visited.add(start);
    while (!q.isEmpty()) {
      String cur = q.poll();
      Map.Entry<Prefix, ResolvedFibEntry> lpm =
          DeviceSemantics.lpmLookupPrefix(
              resolvedFibByDev.getOrDefault(cur, Collections.emptyMap()), p);
      if (lpm != null && lpm.getValue().status == FibStatus.DISCARD) {
        continue; // More-specific Null0 discard blocks traffic!
      }
      if (accepted.contains(cur) || (lpm != null && lpm.getValue().status == FibStatus.LOCAL_ACCEPT)) {
        return true;
      }
      if (lpm == null || lpm.getValue().status != FibStatus.FORWARDING) {
        continue;
      }
      for (ForwardingAdjacency adj : lpm.getValue().adjacencies) {
        if (adj.getNextHopDevice() != null && visited.add(adj.getNextHopDevice())) {
          q.add(adj.getNextHopDevice());
        }
      }
    }
    return false;
  }

  private static boolean allPathsVisitWaypointLpm(
      String start,
      @Nullable String waypoint,
      Prefix p,
      Map<String, Map<Prefix, ResolvedFibEntry>> resolvedFibByDev,
      Set<String> accepted) {
    if (waypoint == null) {
      return false;
    }
    if (start.equals(waypoint)) {
      return canReachAcceptedLpm(start, p, resolvedFibByDev, accepted);
    }
    Set<String> visited = new HashSet<>();
    Deque<String> q = new ArrayDeque<>();
    q.add(start);
    visited.add(start);
    while (!q.isEmpty()) {
      String cur = q.poll();
      if (cur.equals(waypoint)) {
        continue;
      }
      Map.Entry<Prefix, ResolvedFibEntry> lpm =
          DeviceSemantics.lpmLookupPrefix(
              resolvedFibByDev.getOrDefault(cur, Collections.emptyMap()), p);
      if (lpm != null && lpm.getValue().status == FibStatus.DISCARD) {
        continue;
      }
      if (accepted.contains(cur) || (lpm != null && lpm.getValue().status == FibStatus.LOCAL_ACCEPT)) {
        return false;
      }
      if (lpm == null || lpm.getValue().status != FibStatus.FORWARDING) {
        continue;
      }
      for (ForwardingAdjacency adj : lpm.getValue().adjacencies) {
        String nxt = adj.getNextHopDevice();
        if (nxt != null && !nxt.equals(waypoint) && visited.add(nxt)) {
          q.add(nxt);
        }
      }
    }
    return true;
  }

  private static int computeConvergedRibDiffCount(
      SimulationSnapshot baseSnapshot,
      Set<Prefix> prefixes,
      Map<Prefix, Map<String, ConvergedRoute>> mainRib) {
    int diff = 0;
    for (Prefix p : prefixes) {
      Map<String, ConvergedRoute> cur = mainRib.getOrDefault(p, Collections.emptyMap());
      for (String dev : baseSnapshot.getConfigurations().keySet()) {
        Set<String> baseSigs = new TreeSet<>();
        for (AbstractRoute r : baseSnapshot.getMainRibRoutes(dev, VRF)) {
          if (p.equals(r.getNetwork())) {
            baseSigs.add(r.getProtocol().name() + "|" + r.getNextHopIp());
          }
        }
        ConvergedRoute cr = cur.get(dev);
        Set<String> curSigs = new TreeSet<>();
        if (cr != null && !cr.discard) {
          if (cr.adjacencies.isEmpty()) {
            curSigs.add(cr.protocol.name() + "|" + Route.UNSET_ROUTE_NEXT_HOP_IP);
          } else {
            for (ForwardingAdjacency adj : cr.adjacencies) {
              curSigs.add(cr.protocol.name() + "|" + adj.getNextHopIp());
            }
          }
        }
        if (!baseSigs.equals(curSigs)) {
          diff++;
        }
      }
    }
    return diff;
  }

  @Nullable
  private static String findOwnerDevice(
      Map<Ip, Set<String>> ipOwners, @Nullable Ip ip, String excludeDev) {
    if (ip == null) {
      return null;
    }
    Set<String> owners = ipOwners.get(ip);
    if (owners == null) {
      return null;
    }
    for (String o : owners) {
      if (!excludeDev.equals(o)) {
        return o;
      }
    }
    return null;
  }

  /** Helper returning an immutable map view if callers need snapshot safety. */
  @Nonnull
  public static <K, V> ImmutableMap<K, V> immutableCopy(@Nonnull Map<K, V> map) {
    return ImmutableMap.copyOf(map);
  }
}
