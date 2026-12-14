package org.batfish.starloom.sym;

import static java.util.Objects.requireNonNull;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableSortedMap;
import com.google.common.collect.ImmutableSortedSet;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Collections;
import java.util.Deque;
import java.util.HashSet;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Locale;
import java.util.Map;
import java.util.Objects;
import java.util.Set;
import java.util.SortedMap;
import java.util.SortedSet;
import java.util.TreeMap;
import java.util.TreeSet;
import javax.annotation.Nonnull;
import javax.annotation.Nullable;
import org.batfish.datamodel.AbstractRoute;
import org.batfish.datamodel.AclLine;
import org.batfish.datamodel.AnnotatedRoute;
import org.batfish.datamodel.AsPath;
import org.batfish.datamodel.AsPathAccessList;
import org.batfish.datamodel.AsSet;
import org.batfish.datamodel.BgpActivePeerConfig;
import org.batfish.datamodel.BgpProcess;
import org.batfish.datamodel.Bgpv4Route;
import org.batfish.datamodel.CommunityList;
import org.batfish.datamodel.ConcreteInterfaceAddress;
import org.batfish.datamodel.Configuration;
import org.batfish.datamodel.ConnectedRoute;
import org.batfish.datamodel.Edge;
import org.batfish.datamodel.ExprAclLine;
import org.batfish.datamodel.Flow;
import org.batfish.datamodel.GeneratedRoute;
import org.batfish.datamodel.GenericRib;
import org.batfish.datamodel.Interface;
import org.batfish.datamodel.Ip;
import org.batfish.datamodel.IpAccessList;
import org.batfish.datamodel.IpProtocol;
import org.batfish.datamodel.IsisRoute;
import org.batfish.datamodel.LineAction;
import org.batfish.datamodel.OriginType;
import org.batfish.datamodel.OspfExternalRoute;
import org.batfish.datamodel.OspfIntraAreaRoute;
import org.batfish.datamodel.Prefix;
import org.batfish.datamodel.Route;
import org.batfish.datamodel.RouteFilterLine;
import org.batfish.datamodel.RouteFilterList;
import org.batfish.datamodel.RoutingProtocol;
import org.batfish.datamodel.StaticRoute;
import org.batfish.datamodel.Vrf;
import org.batfish.datamodel.acl.AclLineMatchExpr;
import org.batfish.datamodel.bgp.community.StandardCommunity;
import org.batfish.datamodel.isis.IsisInterfaceLevelSettings;
import org.batfish.datamodel.isis.IsisInterfaceMode;
import org.batfish.datamodel.isis.IsisInterfaceSettings;
import org.batfish.datamodel.isis.IsisLevel;
import org.batfish.datamodel.isis.IsisProcess;
import org.batfish.datamodel.ospf.OspfInterfaceSettings;
import org.batfish.datamodel.ospf.OspfMetricType;
import org.batfish.datamodel.ospf.OspfProcess;
import org.batfish.datamodel.route.nh.NextHopDiscard;
import org.batfish.datamodel.routing_policy.Environment;
import org.batfish.datamodel.routing_policy.RoutingPolicy;
import org.batfish.datamodel.routing_policy.expr.AsPathSetExpr;
import org.batfish.datamodel.routing_policy.expr.BooleanExpr;
import org.batfish.datamodel.routing_policy.expr.BooleanExprs;
import org.batfish.datamodel.routing_policy.expr.Conjunction;
import org.batfish.datamodel.routing_policy.expr.Disjunction;
import org.batfish.datamodel.routing_policy.expr.MatchAsPath;
import org.batfish.datamodel.routing_policy.expr.MatchCommunitySet;
import org.batfish.datamodel.routing_policy.expr.MatchPrefixSet;
import org.batfish.datamodel.routing_policy.expr.NamedAsPathSet;
import org.batfish.datamodel.routing_policy.expr.NamedCommunitySet;
import org.batfish.datamodel.routing_policy.expr.NamedPrefixSet;
import org.batfish.datamodel.routing_policy.expr.Not;
import org.batfish.datamodel.routing_policy.expr.SelfNextHop;
import org.batfish.datamodel.routing_policy.expr.WithEnvironmentExpr;
import org.batfish.datamodel.routing_policy.statement.If;
import org.batfish.datamodel.routing_policy.statement.SetNextHop;
import org.batfish.datamodel.routing_policy.statement.Statement;
import org.batfish.starloom.edit.AclEditApplier;
import org.batfish.starloom.edit.PolicyEditApplier;
import org.batfish.starloom.edit.PolicyEditApplier.ClauseView;
import org.batfish.starloom.model.DeviceContract;
import org.batfish.starloom.model.NetworkIntent;
import org.batfish.starloom.model.SymbolicConstraint;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintOp;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintValue;
import org.batfish.starloom.model.SymbolicConstraint.ObservationPoint;
import org.batfish.starloom.model.SymbolicConstraint.ObservationStage;
import org.batfish.starloom.model.SymbolicConstraint.RouteField;
import org.batfish.starloom.reactive.ConstraintEvaluator;
import org.batfish.starloom.refine.BidirectionalContractRefiner;
import org.batfish.starloom.refine.BidirectionalContractRefiner.BgpEdgeSummary;
import org.batfish.starloom.refine.BidirectionalContractRefiner.RefinementResult;
import org.batfish.starloom.refine.BidirectionalContractRefiner.SymbolicSimulationTrace;
import org.batfish.starloom.refine.CommunityPathConditionExtractor;
import org.batfish.starloom.sim.BatfishSimulationAdapter;
import org.batfish.starloom.sim.BatfishSimulationAdapter.ForwardingRow;
import org.batfish.starloom.sim.BatfishSimulationAdapter.SimulationSnapshot;
import org.batfish.starloom.sim.PolicySliceInspector;
import org.batfish.starloom.sim.PolicySliceInspector.ClauseTrace;
import org.batfish.starloom.sim.PolicySliceInspector.ConfigUsage;
import org.batfish.starloom.sym.SymbolicRepairPlan.EdgeAction;
import org.batfish.starloom.sym.SymbolicRepairPlan.NodeSelectionDirective;
import org.batfish.starloom.sym.SymbolicRepairPlan.SelectionMode;
import org.batfish.starloom.sym.SymbolicRepairPlan.SymbolicAclLineEdit;
import org.batfish.starloom.sym.SymbolicRepairPlan.SymbolicBgpSession;
import org.batfish.starloom.sym.SymbolicRepairPlan.SymbolicCommunityLine;
import org.batfish.starloom.sym.SymbolicRepairPlan.SymbolicEdgeDirective;
import org.batfish.starloom.sym.SymbolicRepairPlan.SymbolicFlowSpec;
import org.batfish.starloom.sym.SymbolicRepairPlan.SymbolicGeneratedRoute;
import org.batfish.starloom.sym.SymbolicRepairPlan.SymbolicIgpOverride;
import org.batfish.starloom.sym.SymbolicRepairPlan.SymbolicOrigination;
import org.batfish.starloom.sym.SymbolicRepairPlan.SymbolicRedistribution;
import org.batfish.starloom.sym.SymbolicRepairPlan.SyntheticClause;
import org.batfish.starloom.sym.SymbolicRouteState.Presence;

/**
 * General multi-protocol selective symbolic simulation engine (pure Java, zero SMT solver).
 *
 * <p>Operates directly on an unmodified (potentially severely broken) {@link SimulationSnapshot}
 * combined with a {@link SymbolicRepairPlan} produced by distributed {@code REQUEST / OFFER /
 * REPLY} communication:
 *
 * <ol>
 *   <li><b>Phase 1 (Underlay Fixed-Point)</b>: Connected, Static, OSPF, and IS-IS propagation
 *       across all active VRFs and underlay/target prefixes (enabling recursive iBGP next-hop
 *       recovery even when the initial underlay is broken).
 *   <li><b>Phase 2 (BGP Fixed-Point)</b>: eBGP and iBGP propagation across existing and candidate
 *       symbolic sessions with AS-loop prevention, split-horizon, and recursive underlay next-hop
 *       resolution. Non-whitelisted policies execute concretely on Batfish IR; localized target
 *       objects apply selective symbolic route attribute transfers. Unconstrained sibling and
 *       downstream nodes propagate freely so cascading effects and shared-policy leaks are detected
 *       automatically.
 *   <li><b>Phase 3 (Data-Plane Forwarding &amp; ACLs)</b>: Resolves forwarding graphs with concrete
 *       or localized symbolic outgoing/incoming interface ACL evaluation, verifying all violated
 *       and intact {@link NetworkIntent}s.
 *   <li><b>Phase 4 (3-Tier Contract &amp; DAG Synthesis)</b>: Skips uncoupled intact prefixes (Tier
 *       1), pins coupled intact prefixes and sibling consumer slices via Fixed Propagation
 *       guardrails (Tier 2), synthesizes closed symbolic {@code A_R => G_R} {@link DeviceContract}s
 *       and {@code sharedObjectSliceOverlaps} (Tier 3), and verifies global DAG acyclicity via Kahn
 *       topological sort.
 * </ol>
 */
public final class SelectiveSymbolicSimulator {

  private SelectiveSymbolicSimulator() {}

  /** Complete immutable result of a selective symbolic simulation run. */
  public static final class SymbolicSimulationResult {
    private final boolean _feasible;
    private final boolean _dependencyGraphAcyclic;
    @Nonnull private final ImmutableList<String> _conflicts;
    @Nonnull private final ImmutableList<String> _siblingLeakages;
    @Nonnull private final ImmutableSortedMap<String, SymbolicRouteState> _convergedRoutes;
    @Nonnull private final ImmutableSortedMap<String, SymbolicRouteState> _edgeRoutes;
    @Nonnull private final ImmutableSortedMap<String, SortedSet<String>> _selectedNextHops;
    @Nonnull private final ImmutableSortedMap<String, DeviceContract> _contracts;
    @Nonnull private final ImmutableSortedMap<String, SortedSet<String>> _sharedObjectSliceOverlaps;
    @Nonnull private final ImmutableList<NetworkIntent> _satisfiedViolatedIntents;
    @Nonnull private final ImmutableList<NetworkIntent> _unsatisfiedViolatedIntents;
    @Nonnull private final ImmutableList<NetworkIntent> _regressedIntactIntents;
    @Nonnull private final ImmutableSortedSet<Prefix> _simulatedTargetPrefixes;
    @Nonnull private final ImmutableSortedSet<Prefix> _simulatedUnderlayPrefixes;
    @Nonnull private final ImmutableSortedMap<String, SymbolicRouteState> _bgpBestRoutes;
    @Nonnull private final Map<String, Map<String, SortedSet<String>>> _forwardingAdjByVrfPrefix;
    @Nonnull private final ImmutableList<ForwardingRow> _aclBlockedRows;
    @Nonnull private final ImmutableSortedSet<String> _establishedBgpEdgeKeys;
    @Nonnull private final ImmutableSortedMap<String, List<SymbolicRouteState>> _overlayMainRoutes;
    @Nonnull private final ImmutableSortedMap<String, List<SymbolicRouteState>> _overlayBgpRoutes;
    @Nonnull private final ImmutableSortedSet<Prefix> _refreshedUnderlayPrefixes;

    SymbolicSimulationResult(
        boolean feasible,
        boolean dependencyGraphAcyclic,
        List<String> conflicts,
        List<String> siblingLeakages,
        Map<String, SymbolicRouteState> convergedRoutes,
        Map<String, SymbolicRouteState> edgeRoutes,
        Map<String, SortedSet<String>> selectedNextHops,
        Map<String, DeviceContract> contracts,
        Map<String, SortedSet<String>> sharedObjectSliceOverlaps,
        List<NetworkIntent> satisfiedViolatedIntents,
        List<NetworkIntent> unsatisfiedViolatedIntents,
        List<NetworkIntent> regressedIntactIntents,
        Set<Prefix> simulatedTargetPrefixes,
        Set<Prefix> simulatedUnderlayPrefixes,
        Map<String, SymbolicRouteState> bgpBestRoutes,
        Map<String, Map<String, SortedSet<String>>> forwardingAdjByVrfPrefix,
        List<ForwardingRow> aclBlockedRows,
        Set<String> establishedBgpEdgeKeys) {
      this(
          feasible,
          dependencyGraphAcyclic,
          conflicts,
          siblingLeakages,
          convergedRoutes,
          edgeRoutes,
          selectedNextHops,
          contracts,
          sharedObjectSliceOverlaps,
          satisfiedViolatedIntents,
          unsatisfiedViolatedIntents,
          regressedIntactIntents,
          simulatedTargetPrefixes,
          simulatedUnderlayPrefixes,
          bgpBestRoutes,
          forwardingAdjByVrfPrefix,
          aclBlockedRows,
          establishedBgpEdgeKeys,
          Collections.emptyMap(),
          Collections.emptyMap(),
          Collections.emptySet());
    }

    SymbolicSimulationResult(
        boolean feasible,
        boolean dependencyGraphAcyclic,
        List<String> conflicts,
        List<String> siblingLeakages,
        Map<String, SymbolicRouteState> convergedRoutes,
        Map<String, SymbolicRouteState> edgeRoutes,
        Map<String, SortedSet<String>> selectedNextHops,
        Map<String, DeviceContract> contracts,
        Map<String, SortedSet<String>> sharedObjectSliceOverlaps,
        List<NetworkIntent> satisfiedViolatedIntents,
        List<NetworkIntent> unsatisfiedViolatedIntents,
        List<NetworkIntent> regressedIntactIntents,
        Set<Prefix> simulatedTargetPrefixes,
        Set<Prefix> simulatedUnderlayPrefixes,
        Map<String, SymbolicRouteState> bgpBestRoutes,
        Map<String, Map<String, SortedSet<String>>> forwardingAdjByVrfPrefix,
        List<ForwardingRow> aclBlockedRows,
        Set<String> establishedBgpEdgeKeys,
        Map<String, List<SymbolicRouteState>> overlayMainRoutes,
        Map<String, List<SymbolicRouteState>> overlayBgpRoutes,
        Set<Prefix> refreshedUnderlayPrefixes) {
      _feasible = feasible;
      _dependencyGraphAcyclic = dependencyGraphAcyclic;
      _conflicts = ImmutableList.copyOf(conflicts);
      _siblingLeakages = ImmutableList.copyOf(siblingLeakages);
      _convergedRoutes = ImmutableSortedMap.copyOf(convergedRoutes);
      _edgeRoutes = ImmutableSortedMap.copyOf(edgeRoutes);
      Map<String, SortedSet<String>> nhCopy = new TreeMap<>();
      for (Map.Entry<String, SortedSet<String>> e : selectedNextHops.entrySet()) {
        nhCopy.put(e.getKey(), ImmutableSortedSet.copyOf(e.getValue()));
      }
      _selectedNextHops = ImmutableSortedMap.copyOf(nhCopy);
      _contracts = ImmutableSortedMap.copyOf(contracts);
      Map<String, SortedSet<String>> ovCopy = new TreeMap<>();
      for (Map.Entry<String, SortedSet<String>> e : sharedObjectSliceOverlaps.entrySet()) {
        ovCopy.put(e.getKey(), ImmutableSortedSet.copyOf(e.getValue()));
      }
      _sharedObjectSliceOverlaps = ImmutableSortedMap.copyOf(ovCopy);
      _satisfiedViolatedIntents = ImmutableList.copyOf(satisfiedViolatedIntents);
      _unsatisfiedViolatedIntents = ImmutableList.copyOf(unsatisfiedViolatedIntents);
      _regressedIntactIntents = ImmutableList.copyOf(regressedIntactIntents);
      _simulatedTargetPrefixes = ImmutableSortedSet.copyOf(simulatedTargetPrefixes);
      _simulatedUnderlayPrefixes = ImmutableSortedSet.copyOf(simulatedUnderlayPrefixes);
      _bgpBestRoutes = ImmutableSortedMap.copyOf(bgpBestRoutes);
      Map<String, Map<String, SortedSet<String>>> fwdCopy = new TreeMap<>();
      for (Map.Entry<String, Map<String, SortedSet<String>>> e :
          forwardingAdjByVrfPrefix.entrySet()) {
        Map<String, SortedSet<String>> devAdj = new TreeMap<>();
        for (Map.Entry<String, SortedSet<String>> de : e.getValue().entrySet()) {
          devAdj.put(de.getKey(), ImmutableSortedSet.copyOf(de.getValue()));
        }
        fwdCopy.put(e.getKey(), Collections.unmodifiableMap(devAdj));
      }
      _forwardingAdjByVrfPrefix = Collections.unmodifiableMap(fwdCopy);
      _aclBlockedRows = ImmutableList.copyOf(aclBlockedRows);
      _establishedBgpEdgeKeys = ImmutableSortedSet.copyOf(establishedBgpEdgeKeys);
      Map<String, List<SymbolicRouteState>> mainCopy = new TreeMap<>();
      for (Map.Entry<String, List<SymbolicRouteState>> e : overlayMainRoutes.entrySet()) {
        mainCopy.put(e.getKey(), ImmutableList.copyOf(e.getValue()));
      }
      _overlayMainRoutes = ImmutableSortedMap.copyOf(mainCopy);
      Map<String, List<SymbolicRouteState>> bgpCopy = new TreeMap<>();
      for (Map.Entry<String, List<SymbolicRouteState>> e : overlayBgpRoutes.entrySet()) {
        bgpCopy.put(e.getKey(), ImmutableList.copyOf(e.getValue()));
      }
      _overlayBgpRoutes = ImmutableSortedMap.copyOf(bgpCopy);
      _refreshedUnderlayPrefixes = ImmutableSortedSet.copyOf(refreshedUnderlayPrefixes);
    }

    public boolean isFeasible() {
      return _feasible;
    }

    public boolean isDependencyGraphAcyclic() {
      return _dependencyGraphAcyclic;
    }

    @Nonnull
    public List<String> getConflicts() {
      return _conflicts;
    }

    @Nonnull
    public List<String> getSiblingLeakages() {
      return _siblingLeakages;
    }

    /** Converged best route per {@code device|vrf|prefix}. */
    @Nonnull
    public SortedMap<String, SymbolicRouteState> getConvergedRoutes() {
      return _convergedRoutes;
    }

    /** Converged BGP edge route per {@code vrf|sender|receiver|prefix}. */
    @Nonnull
    public SortedMap<String, SymbolicRouteState> getEdgeRoutes() {
      return _edgeRoutes;
    }

    /** Selected forwarding next-hop devices per {@code device|vrf|prefix}. */
    @Nonnull
    public SortedMap<String, SortedSet<String>> getSelectedNextHops() {
      return _selectedNextHops;
    }

    /** Per-device {@code A_R => G_R} contracts keyed by {@code device|vrf}. */
    @Nonnull
    public SortedMap<String, DeviceContract> getContracts() {
      return _contracts;
    }

    /**
     * Localized objects shared across {@code > 1} 2-stage consumer slices without per-peer split.
     */
    @Nonnull
    public SortedMap<String, SortedSet<String>> getSharedObjectSliceOverlaps() {
      return _sharedObjectSliceOverlaps;
    }

    @Nonnull
    public List<NetworkIntent> getSatisfiedViolatedIntents() {
      return _satisfiedViolatedIntents;
    }

    @Nonnull
    public List<NetworkIntent> getUnsatisfiedViolatedIntents() {
      return _unsatisfiedViolatedIntents;
    }

    @Nonnull
    public List<NetworkIntent> getRegressedIntactIntents() {
      return _regressedIntactIntents;
    }

    /** Target + Tier-2 coupled prefixes simulated in BGP/forwarding phases. */
    @Nonnull
    public SortedSet<Prefix> getSimulatedTargetPrefixes() {
      return _simulatedTargetPrefixes;
    }

    /** Underlay prefixes simulated in the IGP/Connected/Static fixed-point phase. */
    @Nonnull
    public SortedSet<Prefix> getSimulatedUnderlayPrefixes() {
      return _simulatedUnderlayPrefixes;
    }

    /** Converged BGP RIB best route per {@code device|vrf|prefix} (including originations). */
    @Nonnull
    public SortedMap<String, SymbolicRouteState> getBgpBestRoutes() {
      return _bgpBestRoutes;
    }

    /** Symbolic forwarding adjacency {@code (vrf|prefix) -> (device -> permittedNextHops)}. */
    @Nonnull
    public Map<String, Map<String, SortedSet<String>>> getForwardingAdjByVrfPrefix() {
      return _forwardingAdjByVrfPrefix;
    }

    /** Data-plane hops blocked by interface ACLs during symbolic forwarding. */
    @Nonnull
    public List<ForwardingRow> getAclBlockedRows() {
      return _aclBlockedRows;
    }

    /** Active BGP session edge keys {@code vrf|sender|receiver} (including symbolic sessions). */
    @Nonnull
    public SortedSet<String> getEstablishedBgpEdgeKeys() {
      return _establishedBgpEdgeKeys;
    }

    /**
     * Witness-narrowed equal-cost Main-RIB winning routes per {@code device|vrf|prefix} for
     * materializing consistent multi-path symbolic snapshot overlays.
     */
    @Nonnull
    public SortedMap<String, List<SymbolicRouteState>> getOverlayMainRoutes() {
      return _overlayMainRoutes;
    }

    /**
     * Witness-narrowed equal-cost BGP-RIB winning routes per {@code device|vrf|prefix} for
     * materializing consistent multi-path symbolic snapshot overlays.
     */
    @Nonnull
    public SortedMap<String, List<SymbolicRouteState>> getOverlayBgpRoutes() {
      return _overlayBgpRoutes;
    }

    /**
     * Non-target underlay prefixes whose underlay routes/forwarding were actively modified or
     * recursively depended upon and should be refreshed in {@link SymbolicSnapshotOverlay}.
     */
    @Nonnull
    public SortedSet<Prefix> getRefreshedUnderlayPrefixes() {
      return _refreshedUnderlayPrefixes;
    }
  }

  private static final class EffectiveBgpEdge {
    final String vrf;
    final String sender;
    final String receiver;
    final boolean isIbgp;
    @Nullable final Long senderAsn;
    @Nullable final Long receiverAsn;
    final boolean nextHopSelf;
    final boolean receiverIsRrClient;
    final boolean senderIsRrClientOfReceiver;
    @Nullable final Ip senderLocalIp;
    @Nullable final Ip receiverLocalIp;
    final boolean fromBaseTopology;
    @Nullable final Ip senderRouterId;
    @Nullable final Ip receiverRouterId;
    @Nullable final Long senderClusterId;
    final Set<Long> receiverClusterIds;
    @Nullable final String exportRm;
    @Nullable final String importRm;
    final Set<String> exportPolicyKeys;
    final Set<String> importPolicyKeys;
    final List<GeneratedRoute> generatedRoutes;
    final List<SymbolicGeneratedRoute> symbolicGeneratedRoutes;

    EffectiveBgpEdge(
        String vrf,
        String sender,
        String receiver,
        boolean isIbgp,
        @Nullable Long senderAsn,
        @Nullable Long receiverAsn,
        boolean nextHopSelf,
        boolean receiverIsRrClient,
        boolean senderIsRrClientOfReceiver,
        @Nullable Ip senderLocalIp,
        @Nullable Ip receiverLocalIp,
        boolean fromBaseTopology,
        @Nullable Ip senderRouterId,
        @Nullable Ip receiverRouterId,
        @Nullable Long senderClusterId,
        Set<Long> receiverClusterIds,
        @Nullable String exportRm,
        @Nullable String importRm,
        Set<String> exportPolicyKeys,
        Set<String> importPolicyKeys,
        List<GeneratedRoute> generatedRoutes,
        List<SymbolicGeneratedRoute> symbolicGeneratedRoutes) {
      this.vrf = vrf;
      this.sender = sender;
      this.receiver = receiver;
      this.isIbgp = isIbgp;
      this.senderAsn = senderAsn;
      this.receiverAsn = receiverAsn;
      this.nextHopSelf = nextHopSelf;
      this.receiverIsRrClient = receiverIsRrClient;
      this.senderIsRrClientOfReceiver = senderIsRrClientOfReceiver;
      this.senderLocalIp = senderLocalIp;
      this.receiverLocalIp = receiverLocalIp;
      this.fromBaseTopology = fromBaseTopology;
      this.senderRouterId = senderRouterId;
      this.receiverRouterId = receiverRouterId;
      this.senderClusterId = senderClusterId;
      this.receiverClusterIds = receiverClusterIds;
      this.exportRm = exportRm;
      this.importRm = importRm;
      this.exportPolicyKeys = exportPolicyKeys;
      this.importPolicyKeys = importPolicyKeys;
      this.generatedRoutes = generatedRoutes;
      this.symbolicGeneratedRoutes = symbolicGeneratedRoutes;
    }
  }

  /**
   * Unified clause view spanning concrete Batfish {@link ClauseView} and {@link SyntheticClause}.
   */
  private static final class EffectiveClause {
    final int seq;
    final LineAction action;
    @Nullable final BooleanExpr guardExpr;
    final List<String> prefixLists;
    final List<String> communityLists;
    final List<String> asPathLists;
    final List<AsPathSetExpr> asPathExprs;
    final List<Long> prependAsns;
    @Nullable final Long localPref;
    @Nullable final Long med;
    final List<String> setCommunities;
    final List<String> addCommunities;
    final List<String> deleteCommunities;
    final List<String> deleteCommunityLists;
    final boolean deleteAllCommunities;

    EffectiveClause(ClauseView cv) {
      this.seq = cv.seq;
      this.action = cv.action;
      this.guardExpr = cv.ifStmt.getGuard();
      this.prefixLists = cv.prefixLists;
      this.communityLists = cv.communityLists;
      this.asPathLists = cv.asPathLists;
      this.asPathExprs = cv.asPathExprs;
      this.prependAsns = cv.prependAsns;
      this.localPref = cv.localPref;
      this.med = cv.med;
      this.setCommunities = cv.setCommunities;
      this.addCommunities = cv.addCommunities;
      this.deleteCommunities = cv.deleteCommunities;
      this.deleteCommunityLists = cv.deleteCommunityLists;
      this.deleteAllCommunities = cv.deleteAllCommunities;
    }

    EffectiveClause(SyntheticClause sc) {
      this.seq = sc.seq;
      this.action = sc.action;
      this.guardExpr = null;
      this.prefixLists = sc.prefixLists;
      this.communityLists = sc.communityLists;
      this.asPathLists = sc.asPathLists;
      this.asPathExprs = Collections.emptyList();
      this.prependAsns = Collections.emptyList();
      this.localPref = null;
      this.med = null;
      this.setCommunities = Collections.emptyList();
      this.addCommunities = Collections.emptyList();
      this.deleteCommunities = Collections.emptyList();
      this.deleteCommunityLists = Collections.emptyList();
      this.deleteAllCommunities = false;
    }
  }

  private static final class EffectiveIgpLink {
    final String vrf;
    final String from;
    final String to;
    final RoutingProtocol protocol;
    final SymInt cost;
    final boolean localized;
    @Nullable final Ip nextHopIp;

    EffectiveIgpLink(
        String vrf,
        String from,
        String to,
        RoutingProtocol protocol,
        SymInt cost,
        boolean localized,
        @Nullable Ip nextHopIp) {
      this.vrf = vrf;
      this.from = from;
      this.to = to;
      this.protocol = protocol;
      this.cost = cost;
      this.localized = localized;
      this.nextHopIp = nextHopIp;
    }
  }

  /**
   * Executes general multi-protocol selective symbolic simulation on {@code baseSnapshot} guided by
   * {@code plan}.
   */
  @Nonnull
  public static SymbolicSimulationResult simulate(
      @Nonnull SimulationSnapshot baseSnapshot,
      @Nonnull PolicySliceInspector baseInspector,
      @Nonnull SymbolicRepairPlan plan,
      @Nonnull List<NetworkIntent> allIntents,
      @Nonnull List<NetworkIntent> violatedIntents) {
    return simulate(baseSnapshot, baseInspector, plan, allIntents, violatedIntents, false);
  }

  /**
   * Executes general multi-protocol selective symbolic simulation on {@code baseSnapshot} guided by
   * {@code plan}. When {@code skipRefinementOnUnsatisfied} is {@code true}, Phase 4 contract
   * refinement is skipped whenever intents remain unsatisfied or regressed (for fast search).
   */
  @Nonnull
  public static SymbolicSimulationResult simulate(
      @Nonnull SimulationSnapshot baseSnapshot,
      @Nonnull PolicySliceInspector baseInspector,
      @Nonnull SymbolicRepairPlan plan,
      @Nonnull List<NetworkIntent> allIntents,
      @Nonnull List<NetworkIntent> violatedIntents,
      boolean skipRefinementOnUnsatisfied) {
    requireNonNull(baseSnapshot, "baseSnapshot");
    requireNonNull(baseInspector, "baseInspector");
    requireNonNull(plan, "plan");
    requireNonNull(allIntents, "allIntents");
    requireNonNull(violatedIntents, "violatedIntents");

    List<String> conflicts = new ArrayList<>();
    List<String> siblingLeakages = new ArrayList<>();
    Set<NetworkIntent> violatedSet = new HashSet<>(violatedIntents);

    // Phase 0: collect VRFs, simulated target prefixes (including Tier-2 coupled intact prefixes),
    // underlay next-hop prefixes, and effective multi-protocol graphs (BGP + OSPF + IS-IS).
    Set<String> activeVrfs = collectActiveVrfs(baseSnapshot, plan, allIntents);
    Set<Prefix> targetPrefixes =
        collectTargetPrefixes(plan, violatedIntents, allIntents, violatedSet, baseInspector);
    Set<Prefix> underlayPrefixes = collectUnderlayPrefixes(baseSnapshot, targetPrefixes);
    Map<String, List<EffectiveBgpEdge>> bgpEdgesByVrf =
        buildEffectiveBgpGraph(baseSnapshot, baseInspector, plan, activeVrfs);
    Map<String, List<EffectiveIgpLink>> igpLinksByVrf =
        buildEffectiveIgpGraph(baseSnapshot, plan, activeVrfs);

    // Index per-(device|vrf|prefix) numeric goal constraints across all intents for joint
    // selection-dominance + numeric-goal feasibility auditing.
    Map<String, List<SymbolicConstraint>> intentNumericByNode = new LinkedHashMap<>();
    for (NetworkIntent intent : allIntents) {
      for (SymbolicConstraint g : intent.getGoalConstraints()) {
        if (g.getLhs().getStage() == ObservationStage.BEST_ROUTE
            && isNumericBestRouteField(g.getLhs().getField())
            && g.getRhs().getKind() == ConstraintValue.Kind.LONG) {
          for (Prefix mp : g.getLhs().getTarget().getMembers()) {
            String nk = SymbolicRepairPlan.nodeKey(g.getLhs().getDevice(), g.getLhs().getVrf(), mp);
            intentNumericByNode.computeIfAbsent(nk, k -> new ArrayList<>()).add(g);
          }
        }
      }
    }

    // Phase 1 & 2: Cross-protocol fixed-point between Underlay (Connected/Static/OSPF E1&E2/IS-IS)
    // and BGP (eBGP/iBGP/RR/default-originate/redistribution). Converges in 1 pass when no
    // cross-protocol redistribution exists, and dynamically iterates across alternating domains.
    Map<String, SymbolicRouteState> underlayBest = new TreeMap<>();
    Map<String, SortedSet<String>> underlayNextHops = new TreeMap<>();
    Map<String, SymbolicRouteState> convergedRoutes = new TreeMap<>();
    Map<String, List<SymbolicRouteState>> convergedAll = new TreeMap<>();
    Map<String, SymbolicRouteState> bgpBest = new TreeMap<>();
    Map<String, List<SymbolicRouteState>> bgpBestAll = new TreeMap<>();
    Map<String, SymbolicRouteState> edgeRoutes = new TreeMap<>();
    Map<String, SortedSet<String>> selectedNextHops = new TreeMap<>();
    Map<String, Map<String, SymbolicRouteState>> importedByNode = new LinkedHashMap<>();
    Map<String, Set<Prefix>> underlayDepsByNode = new LinkedHashMap<>();
    Map<String, Set<StandardCommunity>> matchedCommsByEdge = new LinkedHashMap<>();
    Map<String, Set<StandardCommunity>> excludedCommsByEdge = new LinkedHashMap<>();
    Set<String> exactCommunityGuardEdges = new HashSet<>();
    Map<String, Long> edgeAsDeltaByEdge = new LinkedHashMap<>();
    Set<String> ibgpEdgeKeys = new HashSet<>();
    Set<String> edgeOverwroteMed = new HashSet<>();
    Set<String> edgeOverwroteLp = new HashSet<>();
    Map<String, List<String>> ibgpUnresolvableByNode = new LinkedHashMap<>();
    Set<String> generatedOriginators = new HashSet<>();
    Map<String, List<EffectiveBgpEdge>> establishedBgpEdgesByVrf = new LinkedHashMap<>();

    boolean hasRedist = hasAnyRedistribution(baseSnapshot, plan);
    int maxOuter = hasRedist ? Math.max(8, baseSnapshot.getConfigurations().size() + 2) : 1;
    for (int outer = 0; outer < maxOuter; outer++) {
      Map<String, SymbolicRouteState> prevUnderlay = new TreeMap<>(underlayBest);
      Map<String, SymbolicRouteState> prevBgp = new TreeMap<>(bgpBest);

      underlayBest.clear();
      underlayNextHops.clear();
      runUnderlayFixedPoint(
          baseSnapshot,
          plan,
          activeVrfs,
          underlayPrefixes,
          igpLinksByVrf,
          bgpBest,
          underlayBest,
          underlayNextHops);

      establishedBgpEdgesByVrf =
          filterEstablishedBgpEdges(
              baseSnapshot, plan, bgpEdgesByVrf, underlayBest, underlayNextHops, conflicts);

      convergedRoutes.clear();
      convergedRoutes.putAll(underlayBest);
      convergedAll.clear();
      for (Map.Entry<String, SymbolicRouteState> ue : underlayBest.entrySet()) {
        convergedAll.put(ue.getKey(), new ArrayList<>(Collections.singletonList(ue.getValue())));
      }
      selectedNextHops.clear();
      selectedNextHops.putAll(underlayNextHops);
      importedByNode.clear();
      underlayDepsByNode.clear();
      matchedCommsByEdge.clear();
      excludedCommsByEdge.clear();
      exactCommunityGuardEdges.clear();
      edgeAsDeltaByEdge.clear();
      ibgpEdgeKeys.clear();
      edgeOverwroteMed.clear();
      edgeOverwroteLp.clear();
      ibgpUnresolvableByNode.clear();
      generatedOriginators.clear();
      bgpBestAll.clear();
      if (outer > 0) {
        edgeRoutes.clear();
        bgpBest.clear();
      }
      List<String> passConflicts = new ArrayList<>();
      runBgpFixedPoint(
          baseSnapshot,
          baseInspector,
          plan,
          activeVrfs,
          targetPrefixes,
          establishedBgpEdgesByVrf,
          underlayBest,
          underlayNextHops,
          bgpBest,
          bgpBestAll,
          convergedRoutes,
          convergedAll,
          edgeRoutes,
          selectedNextHops,
          importedByNode,
          underlayDepsByNode,
          matchedCommsByEdge,
          excludedCommsByEdge,
          exactCommunityGuardEdges,
          edgeAsDeltaByEdge,
          ibgpEdgeKeys,
          edgeOverwroteMed,
          edgeOverwroteLp,
          ibgpUnresolvableByNode,
          generatedOriginators,
          intentNumericByNode,
          passConflicts);

      boolean stable = underlayBest.equals(prevUnderlay) && bgpBest.equals(prevBgp);
      if (stable || outer == maxOuter - 1) {
        conflicts.addAll(passConflicts);
        if (hasRedist && !stable) {
          conflicts.add(
              "Cross-protocol redistribution failed to converge within " + maxOuter + " passes");
        }
        break;
      }
    }

    // Phase 3: Data-plane forwarding graph + ACL evaluation and intent verification.
    ConstraintEvaluator baseEval = new ConstraintEvaluator(baseSnapshot);
    Set<Prefix> refreshedUnderlayPrefixes =
        collectRefreshedUnderlayPrefixes(
            baseSnapshot,
            plan,
            activeVrfs,
            targetPrefixes,
            underlayPrefixes,
            underlayBest,
            underlayDepsByNode,
            baseEval);
    Set<Prefix> forwardingPrefixes = new TreeSet<>(targetPrefixes);
    forwardingPrefixes.addAll(refreshedUnderlayPrefixes);

    List<ForwardingRow> permittedForwardingRows = new ArrayList<>();
    List<ForwardingRow> aclBlockedRows = new ArrayList<>();
    Map<String, Map<String, SortedSet<String>>> forwardingByVrfPrefix =
        buildSymbolicForwardingGraphs(
            baseSnapshot,
            plan,
            activeVrfs,
            forwardingPrefixes,
            convergedRoutes,
            selectedNextHops,
            importedByNode,
            underlayBest,
            underlayNextHops,
            permittedForwardingRows,
            aclBlockedRows,
            conflicts);

    List<NetworkIntent> satisfiedViolated = new ArrayList<>();
    List<NetworkIntent> unsatisfiedViolated = new ArrayList<>();
    List<NetworkIntent> regressedIntact = new ArrayList<>();

    for (NetworkIntent intent : violatedIntents) {
      if (evaluateIntentSymbolic(
          intent,
          baseSnapshot,
          convergedRoutes,
          selectedNextHops,
          forwardingByVrfPrefix,
          permittedForwardingRows,
          aclBlockedRows,
          generatedOriginators,
          targetPrefixes,
          baseEval)) {
        satisfiedViolated.add(intent);
      } else {
        unsatisfiedViolated.add(intent);
        conflicts.add(
            "Violated intent remains unsatisfied after selective symbolic simulation: "
                + intent.getId()
                + " on "
                + intent.getDevice());
      }
    }

    for (NetworkIntent intent : allIntents) {
      if (violatedSet.contains(intent)) {
        continue;
      }
      boolean touchesSimulated = false;
      for (Prefix p : intent.getTarget().getMembers()) {
        if (targetPrefixes.contains(p)) {
          touchesSimulated = true;
          break;
        }
      }
      if (!touchesSimulated) {
        continue;
      }
      if (!evaluateIntentSymbolic(
          intent,
          baseSnapshot,
          convergedRoutes,
          selectedNextHops,
          forwardingByVrfPrefix,
          permittedForwardingRows,
          aclBlockedRows,
          generatedOriginators,
          targetPrefixes,
          baseEval)) {
        regressedIntact.add(intent);
        String msg =
            "Intact intent regressed on "
                + intent.getDevice()
                + "|"
                + intent.getVrf()
                + " ("
                + intent.getCategory()
                + " "
                + intent.getTarget()
                + ")";
        siblingLeakages.add(msg);
        conflicts.add(msg);
      }
    }

    Set<String> establishedEdgeKeys = new TreeSet<>();
    for (List<EffectiveBgpEdge> edges : establishedBgpEdgesByVrf.values()) {
      for (EffectiveBgpEdge edge : edges) {
        establishedEdgeKeys.add(edge.vrf + "|" + edge.sender + "|" + edge.receiver);
      }
    }

    // Phase 4: Hand off converged symbolic trace to Pillar 3 (BidirectionalContractRefiner).
    Map<String, DeviceContract> built;
    Map<String, SortedSet<String>> overlaps;
    boolean acyclic;
    if (skipRefinementOnUnsatisfied
        && (!unsatisfiedViolated.isEmpty() || !regressedIntact.isEmpty())) {
      built = Collections.emptyMap();
      overlaps = Collections.emptyMap();
      acyclic = true;
    } else {
      Map<String, List<BgpEdgeSummary>> bgpSummariesByVrf = new LinkedHashMap<>();
      for (Map.Entry<String, List<EffectiveBgpEdge>> e : establishedBgpEdgesByVrf.entrySet()) {
        List<BgpEdgeSummary> list = new ArrayList<>(e.getValue().size());
        for (EffectiveBgpEdge edge : e.getValue()) {
          list.add(
              new BgpEdgeSummary(
                  edge.vrf, edge.sender, edge.receiver, edge.exportRm, edge.importRm));
        }
        bgpSummariesByVrf.put(e.getKey(), list);
      }
      RefinementResult refined =
          BidirectionalContractRefiner.refine(
              new SymbolicSimulationTrace(
                  baseSnapshot,
                  baseInspector,
                  plan,
                  allIntents,
                  violatedIntents,
                  violatedSet,
                  targetPrefixes,
                  convergedRoutes,
                  selectedNextHops,
                  importedByNode,
                  underlayDepsByNode,
                  matchedCommsByEdge,
                  excludedCommsByEdge,
                  exactCommunityGuardEdges,
                  edgeAsDeltaByEdge,
                  ibgpEdgeKeys,
                  edgeOverwroteMed,
                  edgeOverwroteLp,
                  bgpSummariesByVrf,
                  forwardingByVrfPrefix,
                  generatedOriginators,
                  baseEval,
                  null));

      built = refined.contracts;
      overlaps = refined.sharedObjectOverlaps;
      acyclic = refined.acyclic;
      conflicts.addAll(refined.conflicts);
    }

    // Build witness-narrowed multi-path routes for consistent SymbolicSnapshotOverlay projection
    // (satisfying all intact & satisfied numeric goals plus ECMP ties without mutating the full
    // symbolic domains exposed via getConvergedRoutes()).
    Map<String, List<SymbolicConstraint>> satisfiedNumericByNode =
        collectSatisfiedNumericGoalsByNode(
            allIntents, violatedSet, satisfiedViolated, regressedIntact, plan);
    Map<String, List<SymbolicRouteState>> overlayMainRoutes =
        narrowOverlayRouteLists(convergedAll, satisfiedNumericByNode);
    Map<String, List<SymbolicRouteState>> overlayBgpRoutes =
        narrowOverlayRouteLists(bgpBestAll, satisfiedNumericByNode);

    boolean feasible =
        conflicts.isEmpty()
            && acyclic
            && unsatisfiedViolated.isEmpty()
            && regressedIntact.isEmpty();

    return new SymbolicSimulationResult(
        feasible,
        acyclic,
        conflicts,
        siblingLeakages,
        convergedRoutes,
        edgeRoutes,
        selectedNextHops,
        built,
        overlaps,
        satisfiedViolated,
        unsatisfiedViolated,
        regressedIntact,
        targetPrefixes,
        underlayPrefixes,
        bgpBest,
        forwardingByVrfPrefix,
        aclBlockedRows,
        establishedEdgeKeys,
        overlayMainRoutes,
        overlayBgpRoutes,
        refreshedUnderlayPrefixes);
  }

  // ==================== Phase 0: Scope & Effective Graphs ====================

  private static Set<String> collectActiveVrfs(
      SimulationSnapshot snap, SymbolicRepairPlan plan, List<NetworkIntent> allIntents) {
    Set<String> vrfs = new TreeSet<>();
    vrfs.add(Configuration.DEFAULT_VRF_NAME);
    for (Configuration cfg : snap.getConfigurations().values()) {
      vrfs.addAll(cfg.getVrfs().keySet());
    }
    for (NetworkIntent intent : allIntents) {
      vrfs.add(intent.getVrf());
    }
    for (SymbolicBgpSession s : plan.getSymbolicSessions()) {
      vrfs.add(s.vrf);
    }
    for (SymbolicOrigination o : plan.getSymbolicOriginations()) {
      vrfs.add(o.vrf);
    }
    for (SymbolicIgpOverride g : plan.getSymbolicIgpOverrides()) {
      vrfs.add(g.vrf);
    }
    for (SymbolicRedistribution r : plan.getSymbolicRedistributions()) {
      vrfs.add(r.vrf);
    }
    for (SymbolicGeneratedRoute g : plan.getSymbolicGeneratedRoutes()) {
      vrfs.add(g.vrf);
    }
    return vrfs;
  }

  private static boolean hasAnyRedistribution(SimulationSnapshot snap, SymbolicRepairPlan plan) {
    if (!plan.getSymbolicRedistributions().isEmpty()) {
      return true;
    }
    for (Configuration cfg : snap.getConfigurations().values()) {
      for (Vrf vrf : cfg.getVrfs().values()) {
        if (vrf.getBgpProcess() != null && vrf.getBgpProcess().getRedistributionPolicy() != null) {
          return true;
        }
        if (vrf.getIsisProcess() != null && vrf.getIsisProcess().getExportPolicy() != null) {
          return true;
        }
        for (OspfProcess op : vrf.getOspfProcesses().values()) {
          if (op.getExportPolicy() != null) {
            return true;
          }
        }
      }
    }
    return false;
  }

  private static Set<Prefix> collectTargetPrefixes(
      SymbolicRepairPlan plan,
      List<NetworkIntent> violatedIntents,
      List<NetworkIntent> allIntents,
      Set<NetworkIntent> violatedSet,
      PolicySliceInspector baseInspector) {
    Set<Prefix> prefixes = new TreeSet<>(plan.getTargetPrefixes());
    for (NetworkIntent intent : violatedIntents) {
      prefixes.addAll(intent.getTarget().getMembers());
    }
    for (SymbolicOrigination o : plan.getSymbolicOriginations()) {
      prefixes.add(o.prefix);
    }
    for (SymbolicGeneratedRoute g : plan.getSymbolicGeneratedRoutes()) {
      prefixes.add(g.prefix);
    }
    // Tier-2 coupling: automatically simulate intact prefixes coupled to localized targets so
    // shared-policy regressions are detected even when the caller did not manually list them.
    Set<Prefix> intactPrefixes = new TreeSet<>();
    for (NetworkIntent intent : allIntents) {
      if (!violatedSet.contains(intent)) {
        intactPrefixes.addAll(intent.getTarget().getMembers());
      }
    }
    if (!intactPrefixes.isEmpty()) {
      // Structural channel, redistribution, or underlay changes can advertise or reroute any
      // network prefix across newly connected/modified paths; include all intact prefixes so
      // isolation/waypointing/attribute regressions are never left outside the simulation scope.
      if (!plan.getSymbolicSessions().isEmpty()
          || !plan.getSymbolicRedistributions().isEmpty()
          || !plan.getSymbolicIgpOverrides().isEmpty()) {
        prefixes.addAll(intactPrefixes);
      }
      for (String target : plan.getLocalizedTargets()) {
        for (Prefix coupled : baseInspector.getPrefixesForConfig(target)) {
          if (intactPrefixes.contains(coupled)) {
            prefixes.add(coupled);
          }
        }
        for (ConfigUsage usage : baseInspector.getUsagesForConfig(target)) {
          if (intactPrefixes.contains(usage.prefix)) {
            prefixes.add(usage.prefix);
          }
        }
      }
    }
    return prefixes;
  }

  private static Set<Prefix> collectUnderlayPrefixes(
      SimulationSnapshot snap, Set<Prefix> targetPrefixes) {
    Set<Prefix> prefixes = new TreeSet<>(targetPrefixes);
    for (Configuration cfg : snap.getConfigurations().values()) {
      for (Interface iface : cfg.getAllInterfaces().values()) {
        if (!iface.getActive()) {
          continue;
        }
        for (ConcreteInterfaceAddress addr : iface.getAllConcreteAddresses()) {
          prefixes.add(addr.getPrefix());
        }
      }
    }
    return prefixes;
  }

  private static Map<String, List<EffectiveBgpEdge>> buildEffectiveBgpGraph(
      SimulationSnapshot snap,
      PolicySliceInspector inspector,
      SymbolicRepairPlan plan,
      Set<String> activeVrfs) {
    Map<String, List<EffectiveBgpEdge>> byVrf = new LinkedHashMap<>();
    Set<String> seenEdges = new HashSet<>();

    for (String vrf : activeVrfs) {
      List<EffectiveBgpEdge> edges = byVrf.computeIfAbsent(vrf, k -> new ArrayList<>());
      for (String sender : snap.getConfigurations().keySet()) {
        Configuration sCfg = snap.getConfigurations().get(sender);
        for (String receiver : inspector.getActivePeerDevices(vrf, sender)) {
          Configuration rCfg = snap.getConfigurations().get(receiver);
          if (rCfg == null) {
            continue;
          }
          BgpActivePeerConfig nbSender = inspector.getPeerConfig(vrf, sender, receiver);
          BgpActivePeerConfig nbReceiver = inspector.getPeerConfig(vrf, receiver, sender);
          if (nbSender == null
              || nbReceiver == null
              || nbSender.getIpv4UnicastAddressFamily() == null
              || nbReceiver.getIpv4UnicastAddressFamily() == null) {
            continue;
          }
          Long sAsn = nbSender.getLocalAs();
          Long rAsn = nbReceiver.getLocalAs();
          boolean isIbgp = sAsn != null && sAsn.equals(rAsn);
          String rawExp = nbSender.getIpv4UnicastAddressFamily().getExportPolicy();
          String expRm = PolicyEditApplier.extractSourceExportRouteMap(sCfg, rawExp);
          String attachedExp = plan.getAttachedPeerPolicy(vrf, sender, receiver, "export");
          if (attachedExp != null) {
            expRm = attachedExp.isEmpty() ? null : attachedExp;
          }
          String impRm =
              PolicyEditApplier.extractSourceExportRouteMap(
                  rCfg, nbReceiver.getIpv4UnicastAddressFamily().getImportPolicy());
          String attachedImp = plan.getAttachedPeerPolicy(vrf, receiver, sender, "import");
          if (attachedImp != null) {
            impRm = attachedImp.isEmpty() ? null : attachedImp;
          }
          boolean nhs = !isIbgp || hasNextHopSelf(sCfg, rawExp);
          boolean receiverIsRrClient =
              nbSender.getIpv4UnicastAddressFamily().getRouteReflectorClient();
          boolean senderIsRrClientOfReceiver =
              nbReceiver.getIpv4UnicastAddressFamily().getRouteReflectorClient();
          Vrf sVrf = sCfg.getVrfs().get(vrf);
          Vrf rVrf = rCfg.getVrfs().get(vrf);
          BgpProcess sProc = sVrf == null ? null : sVrf.getBgpProcess();
          BgpProcess rProc = rVrf == null ? null : rVrf.getBgpProcess();
          Ip sRouterId = sProc == null ? null : sProc.getRouterId();
          Ip rRouterId = rProc == null ? null : rProc.getRouterId();
          Long sClusterId =
              nbSender.getClusterId() != null
                  ? nbSender.getClusterId()
                  : (sRouterId != null ? sRouterId.asLong() : null);
          Set<Long> rClusterIds = collectReceiverClusterIds(rProc, rRouterId);
          List<GeneratedRoute> genRoutes =
              nbSender.getGeneratedRoutes() == null
                  ? Collections.emptyList()
                  : new ArrayList<>(nbSender.getGeneratedRoutes());
          List<SymbolicGeneratedRoute> symGenRoutes =
              matchingSymbolicGenRoutes(plan, vrf, sender, receiver);
          edges.add(
              new EffectiveBgpEdge(
                  vrf,
                  sender,
                  receiver,
                  isIbgp,
                  sAsn,
                  rAsn,
                  nhs,
                  receiverIsRrClient,
                  senderIsRrClientOfReceiver,
                  nbSender.getLocalIp(),
                  nbReceiver.getLocalIp(),
                  true,
                  sRouterId,
                  rRouterId,
                  sClusterId,
                  rClusterIds,
                  expRm,
                  impRm,
                  collectPolicyKeys(sCfg, sender, expRm, plan),
                  collectPolicyKeys(rCfg, receiver, impRm, plan),
                  genRoutes,
                  symGenRoutes));
          seenEdges.add(vrf + "|" + sender + "|" + receiver);
        }
      }
    }

    // Add missing candidate BGP sessions from SymbolicRepairPlan bidirectionally.
    for (SymbolicBgpSession s : plan.getSymbolicSessions()) {
      List<EffectiveBgpEdge> edges = byVrf.computeIfAbsent(s.vrf, k -> new ArrayList<>());
      addSymbolicSessionDirection(
          snap,
          inspector,
          plan,
          edges,
          seenEdges,
          s.vrf,
          s.deviceA,
          s.deviceB,
          s.isIbgp,
          s.nextHopSelfA);
      addSymbolicSessionDirection(
          snap,
          inspector,
          plan,
          edges,
          seenEdges,
          s.vrf,
          s.deviceB,
          s.deviceA,
          s.isIbgp,
          s.nextHopSelfB);
    }
    return byVrf;
  }

  private static Set<Long> collectReceiverClusterIds(
      @Nullable BgpProcess proc, @Nullable Ip routerId) {
    Set<Long> ids = new TreeSet<>();
    if (proc != null) {
      ids.addAll(proc.getClusterIds());
      boolean hasAnyClient = false;
      for (BgpActivePeerConfig nb : proc.getActiveNeighbors().values()) {
        if (nb.getIpv4UnicastAddressFamily() != null
            && nb.getIpv4UnicastAddressFamily().getRouteReflectorClient()) {
          hasAnyClient = true;
          if (nb.getClusterId() != null) {
            ids.add(nb.getClusterId());
          }
        }
      }
      if (hasAnyClient && routerId != null) {
        ids.add(routerId.asLong());
      }
    }
    return ids;
  }

  private static List<SymbolicGeneratedRoute> matchingSymbolicGenRoutes(
      SymbolicRepairPlan plan, String vrf, String sender, String receiver) {
    List<SymbolicGeneratedRoute> out = new ArrayList<>();
    for (SymbolicGeneratedRoute g : plan.getSymbolicGeneratedRoutes()) {
      if (vrf.equals(g.vrf)
          && sender.equals(g.device)
          && (g.peerDevice == null || receiver.equals(g.peerDevice))) {
        out.add(g);
      }
    }
    return out;
  }

  private static void addSymbolicSessionDirection(
      SimulationSnapshot snap,
      PolicySliceInspector inspector,
      SymbolicRepairPlan plan,
      List<EffectiveBgpEdge> edges,
      Set<String> seenEdges,
      String vrf,
      String sender,
      String receiver,
      boolean isIbgp,
      boolean nextHopSelf) {
    String key = vrf + "|" + sender + "|" + receiver;
    if (!seenEdges.add(key)) {
      return;
    }
    Long sAsn = inspector.getDeviceAsn(vrf, sender);
    Long rAsn = inspector.getDeviceAsn(vrf, receiver);
    if (sAsn == null) {
      sAsn = inspector.getDeviceAsn(sender);
    }
    if (rAsn == null) {
      rAsn = inspector.getDeviceAsn(receiver);
    }
    Ip localIp = inferPeerLocalIp(snap, vrf, sender, receiver, isIbgp);
    Ip remoteLocalIp = inferPeerLocalIp(snap, vrf, receiver, sender, isIbgp);
    Configuration sCfg = snap.getConfigurations().get(sender);
    Configuration rCfg = snap.getConfigurations().get(receiver);
    BgpProcess sProc =
        sCfg == null || sCfg.getVrfs().get(vrf) == null
            ? null
            : sCfg.getVrfs().get(vrf).getBgpProcess();
    BgpProcess rProc =
        rCfg == null || rCfg.getVrfs().get(vrf) == null
            ? null
            : rCfg.getVrfs().get(vrf).getBgpProcess();
    Ip sRouterId = sProc != null && sProc.getRouterId() != null ? sProc.getRouterId() : localIp;
    Ip rRouterId =
        rProc != null && rProc.getRouterId() != null ? rProc.getRouterId() : remoteLocalIp;
    String rawAttachedExp = plan.getAttachedPeerPolicy(vrf, sender, receiver, "export");
    String rawAttachedImp = plan.getAttachedPeerPolicy(vrf, receiver, sender, "import");
    String expRm = rawAttachedExp == null || rawAttachedExp.isEmpty() ? null : rawAttachedExp;
    String impRm = rawAttachedImp == null || rawAttachedImp.isEmpty() ? null : rawAttachedImp;
    edges.add(
        new EffectiveBgpEdge(
            vrf,
            sender,
            receiver,
            isIbgp,
            sAsn,
            rAsn,
            !isIbgp || nextHopSelf,
            false,
            false,
            localIp,
            remoteLocalIp,
            false,
            sRouterId,
            rRouterId,
            sRouterId == null ? null : sRouterId.asLong(),
            collectReceiverClusterIds(rProc, rRouterId),
            expRm,
            impRm,
            sCfg == null ? Collections.emptySet() : collectPolicyKeys(sCfg, sender, expRm, plan),
            rCfg == null ? Collections.emptySet() : collectPolicyKeys(rCfg, receiver, impRm, plan),
            Collections.emptyList(),
            matchingSymbolicGenRoutes(plan, vrf, sender, receiver)));
  }

  @Nullable
  private static Ip inferPeerLocalIp(
      SimulationSnapshot snap, String vrf, String sender, String receiver, boolean isIbgp) {
    Configuration cfg = snap.getConfigurations().get(sender);
    if (cfg == null) {
      return null;
    }
    if (!isIbgp) {
      for (Edge e : snap.getLayer3Topology().getEdges()) {
        if (e.getNode1().equals(sender) && e.getNode2().equals(receiver)) {
          Interface iface = cfg.getAllInterfaces().get(e.getInt1());
          if (iface != null
              && iface.getActive()
              && vrf.equals(vrfNameOf(iface))
              && iface.getConcreteAddress() != null) {
            return iface.getConcreteAddress().getIp();
          }
        }
      }
    }
    // Prefer Loopback0 / first active loopback in vrf for iBGP, then any active interface IP.
    for (Interface iface : cfg.getAllInterfaces().values()) {
      if (iface.getActive()
          && vrf.equals(vrfNameOf(iface))
          && iface.getName().toLowerCase(Locale.ROOT).startsWith("loopback")
          && iface.getConcreteAddress() != null) {
        return iface.getConcreteAddress().getIp();
      }
    }
    for (Interface iface : cfg.getAllInterfaces().values()) {
      if (iface.getActive() && vrf.equals(vrfNameOf(iface)) && iface.getConcreteAddress() != null) {
        return iface.getConcreteAddress().getIp();
      }
    }
    return null;
  }

  private static Set<String> collectPolicyKeys(
      Configuration cfg, String owner, @Nullable String rmName, SymbolicRepairPlan plan) {
    if (rmName == null) {
      return Collections.emptySet();
    }
    Set<String> keys = new LinkedHashSet<>();
    keys.add(PolicySliceInspector.configKey(owner, "route_map", rmName));
    if (plan.hasSyntheticRouteMap(owner, rmName)) {
      for (SyntheticClause sc : plan.getSyntheticRouteMapClauses(owner, rmName)) {
        for (String pl : sc.prefixLists) {
          keys.add(PolicySliceInspector.configKey(owner, "prefix_list", pl));
        }
        for (String cl : sc.communityLists) {
          keys.add(PolicySliceInspector.configKey(owner, "community_list", cl));
        }
        for (String apl : sc.asPathLists) {
          keys.add(PolicySliceInspector.configKey(owner, "as_path_list", apl));
        }
      }
      return keys;
    }
    RoutingPolicy pol = cfg.getRoutingPolicies().get(rmName);
    if (pol != null) {
      for (ClauseView cv : PolicyEditApplier.extractClauses(pol)) {
        for (String pl : cv.prefixLists) {
          keys.add(PolicySliceInspector.configKey(owner, "prefix_list", pl));
        }
        for (String cl : cv.communityLists) {
          keys.add(PolicySliceInspector.configKey(owner, "community_list", cl));
        }
        for (String dcl : cv.deleteCommunityLists) {
          keys.add(PolicySliceInspector.configKey(owner, "community_list", dcl));
        }
        for (String apl : cv.asPathLists) {
          keys.add(PolicySliceInspector.configKey(owner, "as_path_list", apl));
        }
      }
    }
    for (SyntheticClause sc : plan.getInsertedClauses(owner, rmName)) {
      for (String pl : sc.prefixLists) {
        keys.add(PolicySliceInspector.configKey(owner, "prefix_list", pl));
      }
      for (String cl : sc.communityLists) {
        keys.add(PolicySliceInspector.configKey(owner, "community_list", cl));
      }
      for (String apl : sc.asPathLists) {
        keys.add(PolicySliceInspector.configKey(owner, "as_path_list", apl));
      }
    }
    return keys;
  }

  private static Map<String, List<EffectiveIgpLink>> buildEffectiveIgpGraph(
      SimulationSnapshot snap, SymbolicRepairPlan plan, Set<String> activeVrfs) {
    Map<String, SymbolicIgpOverride> overrideByDevIface = new LinkedHashMap<>();
    for (SymbolicIgpOverride ov : plan.getSymbolicIgpOverrides()) {
      overrideByDevIface.put(ov.device + "|" + ov.vrf + "|" + ov.interfaceName, ov);
    }

    Map<String, List<EffectiveIgpLink>> byVrf = new LinkedHashMap<>();
    for (String vrf : activeVrfs) {
      byVrf.put(vrf, new ArrayList<>());
    }
    for (Edge e : snap.getLayer3Topology().getEdges()) {
      Configuration c1 = snap.getConfigurations().get(e.getNode1());
      Configuration c2 = snap.getConfigurations().get(e.getNode2());
      if (c1 == null || c2 == null) {
        continue;
      }
      Interface i1 = c1.getAllInterfaces().get(e.getInt1());
      Interface i2 = c2.getAllInterfaces().get(e.getInt2());
      if (i1 == null || i2 == null || !i1.getActive() || !i2.getActive()) {
        continue;
      }
      String vrf1 = vrfNameOf(i1);
      if (!vrf1.equals(vrfNameOf(i2))) {
        continue;
      }
      List<EffectiveIgpLink> links = byVrf.computeIfAbsent(vrf1, k -> new ArrayList<>());
      SymbolicIgpOverride ov1 =
          overrideByDevIface.get(e.getNode1() + "|" + vrf1 + "|" + e.getInt1());
      SymbolicIgpOverride ov2 =
          overrideByDevIface.get(e.getNode2() + "|" + vrf1 + "|" + e.getInt2());

      // OSPF adjacency check.
      OspfInterfaceSettings o1 = i1.getOspfSettings();
      OspfInterfaceSettings o2 = i2.getOspfSettings();
      if (o1 != null && o2 != null && o1.getEnabled() && o2.getEnabled()) {
        boolean p1 =
            ov1 != null && ov1.passiveOverride != null ? ov1.passiveOverride : o1.getPassive();
        boolean p2 =
            ov2 != null && ov2.passiveOverride != null ? ov2.passiveOverride : o2.getPassive();
        boolean sameArea = o1.getAreaName() != null && o1.getAreaName().equals(o2.getAreaName());
        if (!p1 && !p2 && sameArea) {
          long baseCost = o1.getCost() != null ? o1.getCost() : 1L;
          long effCost = ov1 != null && ov1.costOverride != null ? ov1.costOverride : baseCost;
          boolean loc =
              ov1 != null
                  || plan.isLocalizedTarget(
                      PolicySliceInspector.configKey(e.getNode1(), "ospf", vrf1));
          SymInt symCost =
              ov1 != null && ov1.costOverride != null
                  ? SymInt.concrete(effCost)
                  : (loc
                      ? SymInt.withSymbolicDelta(
                          baseCost,
                          "ospf_" + e.getNode1() + "_" + e.getInt1(),
                          1L - baseCost,
                          1000L)
                      : SymInt.concrete(baseCost));
          Ip remoteIp = i2.getConcreteAddress() == null ? null : i2.getConcreteAddress().getIp();
          links.add(
              new EffectiveIgpLink(
                  vrf1, e.getNode1(), e.getNode2(), RoutingProtocol.OSPF, symCost, loc, remoteIp));
        }
      }

      // IS-IS adjacency check.
      IsisInterfaceSettings is1 = i1.getIsis();
      IsisInterfaceSettings is2 = i2.getIsis();
      if (is1 != null && is2 != null) {
        boolean active1 = is1.getLevel2() != null || is1.getLevel1() != null;
        boolean active2 = is2.getLevel2() != null || is2.getLevel1() != null;
        if (active1 && active2) {
          long baseCost =
              is1.getLevel2() != null && is1.getLevel2().getCost() != null
                  ? is1.getLevel2().getCost()
                  : (is1.getLevel1() != null && is1.getLevel1().getCost() != null
                      ? is1.getLevel1().getCost()
                      : 10L);
          long effCost = ov1 != null && ov1.costOverride != null ? ov1.costOverride : baseCost;
          boolean loc =
              ov1 != null
                  || plan.isLocalizedTarget(
                      PolicySliceInspector.configKey(e.getNode1(), "isis", vrf1));
          SymInt symCost =
              ov1 != null && ov1.costOverride != null
                  ? SymInt.concrete(effCost)
                  : (loc
                      ? SymInt.withSymbolicDelta(
                          baseCost,
                          "isis_" + e.getNode1() + "_" + e.getInt1(),
                          1L - baseCost,
                          1000L)
                      : SymInt.concrete(baseCost));
          Ip remoteIp = i2.getConcreteAddress() == null ? null : i2.getConcreteAddress().getIp();
          links.add(
              new EffectiveIgpLink(
                  vrf1,
                  e.getNode1(),
                  e.getNode2(),
                  RoutingProtocol.ISIS_L2,
                  symCost,
                  loc,
                  remoteIp));
        }
      }
    }
    return byVrf;
  }

  // ==================== Phase 1: Underlay Fixed-Point ====================

  private static void runUnderlayFixedPoint(
      SimulationSnapshot snap,
      SymbolicRepairPlan plan,
      Set<String> activeVrfs,
      Set<Prefix> prefixes,
      Map<String, List<EffectiveIgpLink>> igpLinksByVrf,
      Map<String, SymbolicRouteState> externalBgpRoutes,
      Map<String, SymbolicRouteState> underlayBest,
      Map<String, SortedSet<String>> underlayNextHops) {
    // 1. Seed Connected routes.
    for (Configuration cfg : snap.getConfigurations().values()) {
      String dev = cfg.getHostname();
      for (Interface iface : cfg.getAllInterfaces().values()) {
        if (!iface.getActive()) {
          continue;
        }
        String vrf = vrfNameOf(iface);
        for (ConcreteInterfaceAddress addr : iface.getAllConcreteAddresses()) {
          Prefix p = addr.getPrefix();
          if (!prefixes.contains(p)) {
            continue;
          }
          String nk = SymbolicRepairPlan.nodeKey(dev, vrf, p);
          SymbolicRouteState conn =
              SymbolicRouteState.builder(p, RoutingProtocol.CONNECTED)
                  .setPresence(Presence.PRESENT)
                  .setAdminDistance(SymInt.concrete(0L))
                  .setIgpMetric(SymInt.concrete(0L))
                  .setNextHopIp(addr.getIp())
                  .setOriginatorDevice(dev)
                  .setSymbolic(false)
                  .build();
          underlayBest.put(nk, conn);
          underlayNextHops.put(nk, new TreeSet<>());
        }
      }
    }

    // 2. Seed existing Static routes (minus selective withdrawals) + symbolic Static additions,
    // activating only static routes whose next-hop is resolvable (matching Batfish RIB activation).
    List<SymbolicOrigination> staticWithdrawals = new ArrayList<>();
    for (SymbolicOrigination o : plan.getSymbolicOriginations()) {
      if (o.protocol == RoutingProtocol.STATIC && o.withdraw) {
        staticWithdrawals.add(o);
      }
    }
    activateStaticRoutes(snap, plan, prefixes, staticWithdrawals, underlayBest, underlayNextHops);

    // 3. Seed IGP-advertised connected prefixes and run Bellman-Ford fixed-point per VRF.
    int maxRounds = snap.getConfigurations().size() + 2;
    for (String vrf : activeVrfs) {
      List<EffectiveIgpLink> links = igpLinksByVrf.getOrDefault(vrf, Collections.emptyList());
      if (links.isEmpty()) {
        continue;
      }
      // Track which devices participate in OSPF / IS-IS in this VRF and which connected prefixes
      // are advertised into OSPF / IS-IS.
      Map<String, Set<Prefix>> ospfOriginByDev = new LinkedHashMap<>();
      Map<String, Set<Prefix>> isisOriginByDev = new LinkedHashMap<>();
      Map<String, Long> isisOriginCostByDevPrefix = new LinkedHashMap<>();
      Map<String, SymbolicIgpOverride> igpOverridesByDevIface = new LinkedHashMap<>();
      for (SymbolicIgpOverride ov : plan.getSymbolicIgpOverrides()) {
        if (vrf.equals(ov.vrf)) {
          igpOverridesByDevIface.put(ov.device + "|" + ov.interfaceName, ov);
        }
      }
      for (Configuration cfg : snap.getConfigurations().values()) {
        String dev = cfg.getHostname();
        for (Interface iface : cfg.getAllInterfaces().values()) {
          if (!iface.getActive() || !vrf.equals(vrfNameOf(iface))) {
            continue;
          }
          SymbolicIgpOverride ov = igpOverridesByDevIface.get(dev + "|" + iface.getName());
          for (ConcreteInterfaceAddress addr : iface.getAllConcreteAddresses()) {
            Prefix p = addr.getPrefix();
            if (!prefixes.contains(p)) {
              continue;
            }
            if (iface.getOspfSettings() != null && iface.getOspfSettings().getEnabled()) {
              ospfOriginByDev.computeIfAbsent(dev, k -> new TreeSet<>()).add(p);
            }
            if (iface.getIsis() != null
                && (iface.getIsis().getLevel1() != null || iface.getIsis().getLevel2() != null)) {
              isisOriginByDev.computeIfAbsent(dev, k -> new TreeSet<>()).add(p);
              IsisInterfaceLevelSettings lvl =
                  iface.getIsis().getLevel2() != null
                      ? iface.getIsis().getLevel2()
                      : iface.getIsis().getLevel1();
              long originCost =
                  lvl.getMode() == IsisInterfaceMode.PASSIVE
                      ? 0L
                      : (ov != null && ov.costOverride != null
                          ? ov.costOverride
                          : (lvl.getCost() != null ? lvl.getCost() : IsisRoute.DEFAULT_METRIC));
              String dpKey = dev + "|" + p;
              isisOriginCostByDevPrefix.merge(dpKey, originCost, Math::min);
            }
          }
        }
      }

      // Seed redistributed external routes into OSPF (E1/E2) and IS-IS (EL2) from concrete
      // export policies and symbolic redistribution directives.
      Map<String, SymbolicRouteState> ospfExternalOrigin = new LinkedHashMap<>();
      Map<String, SymbolicRouteState> isisExternalOrigin = new LinkedHashMap<>();
      seedIgpRedistributions(
          snap,
          plan,
          vrf,
          prefixes,
          underlayBest,
          externalBgpRoutes,
          ospfExternalOrigin,
          isisExternalOrigin);

      for (int round = 0; round < maxRounds; round++) {
        boolean changed = false;
        for (EffectiveIgpLink link : links) {
          // Propagate prefixes originated on link.to OR redistributed on link.to OR learned via
          // the same IGP on link.to backward along link (link.from routes via link.to).
          for (Prefix p : prefixes) {
            String toKey = SymbolicRepairPlan.nodeKey(link.to, vrf, p);
            SymbolicRouteState toBest = underlayBest.get(toKey);
            SymbolicRouteState extSeed =
                link.protocol == RoutingProtocol.OSPF
                    ? ospfExternalOrigin.get(toKey)
                    : isisExternalOrigin.get(toKey);
            List<SymbolicRouteState> advertiseList = new ArrayList<>(2);
            if (toBest != null && toBest.isReachableCandidate()) {
              boolean eligible = false;
              if (toBest.getProtocol() == RoutingProtocol.CONNECTED) {
                eligible =
                    link.protocol == RoutingProtocol.OSPF
                        ? ospfOriginByDev.getOrDefault(link.to, Collections.emptySet()).contains(p)
                        : isisOriginByDev.getOrDefault(link.to, Collections.emptySet()).contains(p);
              } else if (link.protocol == RoutingProtocol.OSPF && toBest.isOspfProtocol()) {
                eligible = true;
              } else if (link.protocol == RoutingProtocol.ISIS_L2
                  && (toBest.getProtocol() == RoutingProtocol.ISIS_L1
                      || toBest.getProtocol() == RoutingProtocol.ISIS_L2
                      || toBest.getProtocol() == RoutingProtocol.ISIS_EL1
                      || toBest.getProtocol() == RoutingProtocol.ISIS_EL2)) {
                eligible = true;
              }
              if (eligible) {
                advertiseList.add(toBest);
              }
            }
            if (extSeed != null && extSeed.isReachableCandidate()) {
              advertiseList.add(extSeed);
            }
            for (SymbolicRouteState adv : advertiseList) {
              // Never install a propagated IGP/external route back onto its own originator.
              if (link.from.equals(adv.getOriginatorDevice())) {
                continue;
              }
              RoutingProtocol propProto =
                  adv.getProtocol() == RoutingProtocol.CONNECTED
                      ? link.protocol
                      : adv.getProtocol();
              SymInt baseMetric = adv.getIgpMetric();
              if (adv.getProtocol() == RoutingProtocol.CONNECTED
                  && link.protocol == RoutingProtocol.ISIS_L2) {
                long originCost =
                    isisOriginCostByDevPrefix.getOrDefault(
                        link.to + "|" + p, IsisRoute.DEFAULT_METRIC);
                baseMetric = baseMetric.addConstant(originCost);
              }
              SymInt newIgpMetric = baseMetric.add(link.cost);
              SymInt newExtMetric = adv.getOspfExternalMetric();
              if (propProto == RoutingProtocol.OSPF_E1 && adv == extSeed) {
                // OSPF E1 total cost = external seed metric + internal path cost.
                newIgpMetric = adv.getOspfExternalMetric().add(link.cost);
              }
              SymbolicRouteState cand =
                  SymbolicRouteState.builder(p, propProto)
                      .setPresence(Presence.PRESENT)
                      .setAdminDistance(
                          SymInt.concrete(SymbolicRouteState.defaultAdminDistance(propProto)))
                      .setIgpMetric(newIgpMetric)
                      .setOspfExternalMetric(newExtMetric)
                      .setNextHopPeer(link.to)
                      .setNextHopIp(link.nextHopIp)
                      .setOriginatorDevice(adv.getOriginatorDevice())
                      .setSymbolic(adv.isSymbolic() || link.localized)
                      .addProvenanceTargets(adv.getProvenanceTargets())
                      .build();
              if (link.localized) {
                String kind = link.protocol == RoutingProtocol.OSPF ? "ospf" : "isis";
                cand =
                    cand.toBuilder()
                        .addProvenanceTarget(PolicySliceInspector.configKey(link.from, kind, vrf))
                        .build();
              }
              String fromKey = SymbolicRepairPlan.nodeKey(link.from, vrf, p);
              if (mergeUnderlayCandidate(fromKey, cand, link.to, underlayBest, underlayNextHops)) {
                changed = true;
              }
            }
          }
        }
        if (!changed) {
          break;
        }
      }
    }

    // 4. Re-run static activation after IGP convergence so IGP-recursive static routes activate.
    activateStaticRoutes(snap, plan, prefixes, staticWithdrawals, underlayBest, underlayNextHops);
  }

  private static void activateStaticRoutes(
      SimulationSnapshot snap,
      SymbolicRepairPlan plan,
      Set<Prefix> prefixes,
      List<SymbolicOrigination> staticWithdrawals,
      Map<String, SymbolicRouteState> underlayBest,
      Map<String, SortedSet<String>> underlayNextHops) {
    int maxStaticRounds = 4;
    for (int round = 0; round < maxStaticRounds; round++) {
      boolean changed = false;
      for (Configuration cfg : snap.getConfigurations().values()) {
        String dev = cfg.getHostname();
        for (Vrf vrf : cfg.getVrfs().values()) {
          for (StaticRoute sr : vrf.getStaticRoutes()) {
            Prefix p = sr.getNetwork();
            if (!prefixes.contains(p)) {
              continue;
            }
            if (matchesStaticWithdrawal(dev, vrf.getName(), sr, staticWithdrawals)) {
              continue;
            }
            boolean isDiscard = sr.getNextHop() instanceof NextHopDiscard;
            if (!isStaticRouteResolvable(
                snap,
                dev,
                vrf.getName(),
                sr.getNextHopIp(),
                sr.getNextHopInterface(),
                isDiscard,
                underlayBest)) {
              continue;
            }
            String nk = SymbolicRepairPlan.nodeKey(dev, vrf.getName(), p);
            String nhPeer = resolvePeerForIp(snap, dev, vrf.getName(), sr.getNextHopIp());
            SymbolicRouteState st =
                SymbolicRouteState.builder(p, RoutingProtocol.STATIC)
                    .setPresence(Presence.PRESENT)
                    .setAdminDistance(SymInt.concrete(sr.getAdministrativeCost()))
                    .setIgpMetric(SymInt.concrete(sr.getMetric()))
                    .setNextHopPeer(nhPeer)
                    .setNextHopIp(sr.getNextHopIp())
                    .setOriginatorDevice(dev)
                    .build();
            if (mergeUnderlayCandidate(nk, st, nhPeer, underlayBest, underlayNextHops)) {
              changed = true;
            }
          }
        }
      }
      for (SymbolicOrigination o : plan.getSymbolicOriginations()) {
        if (o.protocol != RoutingProtocol.STATIC || o.withdraw) {
          continue;
        }
        if (!prefixes.contains(o.prefix)) {
          continue;
        }
        if (!isStaticRouteResolvable(
            snap, o.device, o.vrf, o.nextHopIp, o.nextHopInterface, o.discard, underlayBest)) {
          continue;
        }
        String nk = SymbolicRepairPlan.nodeKey(o.device, o.vrf, o.prefix);
        String nhPeer =
            o.nextHopPeer != null
                ? o.nextHopPeer
                : resolvePeerForIp(snap, o.device, o.vrf, o.nextHopIp);
        SymbolicRouteState st =
            SymbolicRouteState.builder(o.prefix, RoutingProtocol.STATIC)
                .setPresence(Presence.PRESENT)
                .setAdminDistance(SymInt.concrete(o.adminDistance))
                .setIgpMetric(SymInt.concrete(o.metric))
                .setNextHopPeer(nhPeer)
                .setNextHopIp(o.nextHopIp)
                .setOriginatorDevice(o.device)
                .setSymbolic(true)
                .addProvenanceTarget(PolicySliceInspector.configKey(o.device, "static", o.vrf))
                .build();
        if (mergeUnderlayCandidate(nk, st, nhPeer, underlayBest, underlayNextHops)) {
          changed = true;
        }
      }
      if (!changed) {
        break;
      }
    }
  }

  private static boolean matchesStaticWithdrawal(
      String dev, String vrfName, StaticRoute sr, List<SymbolicOrigination> withdrawals) {
    for (SymbolicOrigination w : withdrawals) {
      boolean sameTarget =
          w.device.equals(dev) && w.vrf.equals(vrfName) && w.prefix.equals(sr.getNetwork());
      boolean sameIp = w.nextHopIp == null || w.nextHopIp.equals(sr.getNextHopIp());
      boolean sameIface =
          w.nextHopInterface == null
              || w.nextHopInterface.isEmpty()
              || w.nextHopInterface.equals(sr.getNextHopInterface());
      boolean sameAdmin =
          w.filterAdminDistance == null
              || w.filterAdminDistance.longValue() == sr.getAdministrativeCost();
      if (sameTarget && sameIp && sameIface && sameAdmin) {
        return true;
      }
    }
    return false;
  }

  private static boolean isStaticRouteResolvable(
      SimulationSnapshot snap,
      String dev,
      String vrfName,
      @Nullable Ip nextHopIp,
      @Nullable String nextHopInterface,
      boolean discard,
      Map<String, SymbolicRouteState> underlayBest) {
    if (discard) {
      return true;
    }
    Configuration cfg = snap.getConfigurations().get(dev);
    if (cfg == null || !cfg.getVrfs().containsKey(vrfName)) {
      return false;
    }
    if (nextHopInterface != null
        && !nextHopInterface.isEmpty()
        && !Route.UNSET_NEXT_HOP_INTERFACE.equals(nextHopInterface)) {
      Interface iface = cfg.getAllInterfaces().get(nextHopInterface);
      return iface != null && iface.getActive() && vrfName.equals(vrfNameOf(iface));
    }
    if (nextHopIp == null || Route.UNSET_ROUTE_NEXT_HOP_IP.equals(nextHopIp)) {
      return false;
    }
    // 1. Check active connected interface subnets on (dev, vrfName).
    for (Interface iface : cfg.getAllInterfaces().values()) {
      if (!iface.getActive() || !vrfName.equals(vrfNameOf(iface))) {
        continue;
      }
      for (ConcreteInterfaceAddress addr : iface.getAllConcreteAddresses()) {
        if (addr.getPrefix().containsIp(nextHopIp) && !addr.getIp().equals(nextHopIp)) {
          return true;
        }
      }
    }
    // 2. Check installed underlay routes (connected/IGP/recursive static) on (dev, vrfName).
    String prefixHead = dev + "|" + vrfName + "|";
    for (Map.Entry<String, SymbolicRouteState> e : underlayBest.entrySet()) {
      if (!e.getKey().startsWith(prefixHead)) {
        continue;
      }
      SymbolicRouteState st = e.getValue();
      if (st != null && st.isReachableCandidate() && st.getPrefix().containsIp(nextHopIp)) {
        return true;
      }
    }
    return false;
  }

  private static void seedIgpRedistributions(
      SimulationSnapshot snap,
      SymbolicRepairPlan plan,
      String vrf,
      Set<Prefix> prefixes,
      Map<String, SymbolicRouteState> underlayBest,
      Map<String, SymbolicRouteState> externalBgpRoutes,
      Map<String, SymbolicRouteState> ospfExternalOrigin,
      Map<String, SymbolicRouteState> isisExternalOrigin) {
    // 1. Concrete Batfish OSPF & IS-IS export policies.
    for (Configuration cfg : snap.getConfigurations().values()) {
      String dev = cfg.getHostname();
      Vrf vrfObj = cfg.getVrfs().get(vrf);
      if (vrfObj == null) {
        continue;
      }
      for (OspfProcess op : vrfObj.getOspfProcesses().values()) {
        String expName = op.getExportPolicy();
        RoutingPolicy expPol = expName == null ? null : cfg.getRoutingPolicies().get(expName);
        if (expPol == null) {
          continue;
        }
        for (Prefix p : prefixes) {
          String nk = SymbolicRepairPlan.nodeKey(dev, vrf, p);
          SymbolicRouteState src =
              pickRedistSource(underlayBest.get(nk), externalBgpRoutes.get(nk));
          if (src == null || src.isOspfProtocol()) {
            continue;
          }
          AbstractRoute inRoute = toConcreteBatfishRoute(src, dev);
          OspfExternalRoute.Builder outB =
              OspfExternalRoute.builder()
                  .setNetwork(p)
                  .setNextHop(NextHopDiscard.instance())
                  .setArea(0L)
                  .setAdvertiser(dev)
                  .setCostToAdvertiser(0L)
                  .setLsaMetric(20L)
                  .setMetric(20L)
                  .setOspfMetricType(OspfMetricType.E2);
          boolean accepted = expPol.process(inRoute, outB, Environment.Direction.OUT);
          if (accepted) {
            OspfMetricType mType =
                outB.getOspfMetricType() == null ? OspfMetricType.E2 : outB.getOspfMetricType();
            RoutingProtocol outProto = mType.toRoutingProtocol();
            long extMetric = outB.getMetric();
            SymbolicRouteState ext =
                SymbolicRouteState.builder(p, outProto)
                    .setPresence(Presence.PRESENT)
                    .setAdminDistance(SymInt.concrete(110L))
                    .setIgpMetric(
                        SymInt.concrete(outProto == RoutingProtocol.OSPF_E1 ? extMetric : 0L))
                    .setOspfExternalMetric(SymInt.concrete(extMetric))
                    .setOriginatorDevice(dev)
                    .setSymbolic(src.isSymbolic())
                    .addProvenanceTargets(src.getProvenanceTargets())
                    .addProvenanceTarget(PolicySliceInspector.configKey(dev, "ospf", vrf))
                    .build();
            ospfExternalOrigin.put(nk, ext);
          }
        }
      }
      IsisProcess isis = vrfObj.getIsisProcess();
      if (isis != null && isis.getExportPolicy() != null) {
        RoutingPolicy expPol = cfg.getRoutingPolicies().get(isis.getExportPolicy());
        if (expPol != null) {
          for (Prefix p : prefixes) {
            String nk = SymbolicRepairPlan.nodeKey(dev, vrf, p);
            SymbolicRouteState src =
                pickRedistSource(underlayBest.get(nk), externalBgpRoutes.get(nk));
            if (src == null
                || src.getProtocol() == RoutingProtocol.ISIS_L1
                || src.getProtocol() == RoutingProtocol.ISIS_L2
                || src.getProtocol() == RoutingProtocol.ISIS_EL1
                || src.getProtocol() == RoutingProtocol.ISIS_EL2) {
              continue;
            }
            AbstractRoute inRoute = toConcreteBatfishRoute(src, dev);
            IsisRoute.Builder outB =
                IsisRoute.builder()
                    .setNetwork(p)
                    .setNextHop(NextHopDiscard.instance())
                    .setArea("49.0001")
                    .setSystemId("0000.0000.0001")
                    .setLevel(IsisLevel.LEVEL_2)
                    .setProtocol(RoutingProtocol.ISIS_EL2)
                    .setMetric(10L);
            if (expPol.process(inRoute, outB, Environment.Direction.OUT)) {
              SymbolicRouteState ext =
                  SymbolicRouteState.builder(p, RoutingProtocol.ISIS_EL2)
                      .setPresence(Presence.PRESENT)
                      .setAdminDistance(SymInt.concrete(115L))
                      .setIgpMetric(SymInt.concrete(outB.getMetric()))
                      .setOriginatorDevice(dev)
                      .setSymbolic(src.isSymbolic())
                      .addProvenanceTargets(src.getProvenanceTargets())
                      .addProvenanceTarget(PolicySliceInspector.configKey(dev, "isis", vrf))
                      .build();
              isisExternalOrigin.put(nk, ext);
            }
          }
        }
      }
    }

    // 2. Symbolic redistribution rules targeting OSPF / IS-IS.
    for (SymbolicRedistribution red : plan.getSymbolicRedistributions()) {
      if (!vrf.equals(red.vrf)) {
        continue;
      }
      boolean toOspf =
          red.targetProtocol == RoutingProtocol.OSPF
              || red.targetProtocol == RoutingProtocol.OSPF_E1
              || red.targetProtocol == RoutingProtocol.OSPF_E2;
      boolean toIsis =
          red.targetProtocol == RoutingProtocol.ISIS_L1
              || red.targetProtocol == RoutingProtocol.ISIS_L2
              || red.targetProtocol == RoutingProtocol.ISIS_EL2;
      if (!toOspf && !toIsis) {
        continue;
      }
      Configuration cfg = snap.getConfigurations().get(red.device);
      for (Prefix p : prefixes) {
        String nk = SymbolicRepairPlan.nodeKey(red.device, vrf, p);
        SymbolicRouteState src =
            matchRedistSourceProtocol(
                red.sourceProtocol, underlayBest.get(nk), externalBgpRoutes.get(nk));
        if (src == null) {
          continue;
        }
        SymbolicRouteState seededSrc =
            src.toBuilder().setMed(SymInt.concrete(red.seedMetric)).build();
        SymbolicRouteState filtered =
            red.routeMapName == null
                ? seededSrc
                : applyStandaloneRouteMap(cfg, red.routeMapName, seededSrc, plan, p);
        if (!filtered.isReachableCandidate()) {
          continue;
        }
        long effMetric = filtered.getMed().getConstant();
        if (toOspf) {
          OspfMetricType mType =
              red.ospfMetricType != null
                  ? red.ospfMetricType
                  : (red.targetProtocol == RoutingProtocol.OSPF_E1
                      ? OspfMetricType.E1
                      : OspfMetricType.E2);
          if (red.routeMapName != null
              && cfg != null
              && !plan.hasClauseOverlay(red.device, red.routeMapName)
              && cfg.getRoutingPolicies().containsKey(red.routeMapName)) {
            OspfExternalRoute.Builder outB =
                OspfExternalRoute.builder()
                    .setNetwork(p)
                    .setNextHop(NextHopDiscard.instance())
                    .setArea(0L)
                    .setAdvertiser(red.device)
                    .setCostToAdvertiser(0L)
                    .setLsaMetric(red.seedMetric)
                    .setMetric(red.seedMetric)
                    .setOspfMetricType(mType);
            RoutingPolicy pol = cfg.getRoutingPolicies().get(red.routeMapName);
            if (!pol.process(
                toConcreteBatfishRoute(src, red.device), outB, Environment.Direction.OUT)) {
              continue;
            }
            effMetric = outB.getMetric();
            if (outB.getOspfMetricType() != null) {
              mType = outB.getOspfMetricType();
            }
          }
          RoutingProtocol outProto = mType.toRoutingProtocol();
          SymbolicRouteState ext =
              SymbolicRouteState.builder(p, outProto)
                  .setPresence(Presence.PRESENT)
                  .setAdminDistance(SymInt.concrete(110L))
                  .setIgpMetric(
                      SymInt.concrete(outProto == RoutingProtocol.OSPF_E1 ? effMetric : 0L))
                  .setOspfExternalMetric(SymInt.concrete(effMetric))
                  .setOriginatorDevice(red.device)
                  .setSymbolic(true)
                  .addProvenanceTargets(filtered.getProvenanceTargets())
                  .addProvenanceTarget(PolicySliceInspector.configKey(red.device, "ospf", vrf))
                  .build();
          ospfExternalOrigin.put(nk, ext);
        } else {
          SymbolicRouteState ext =
              SymbolicRouteState.builder(p, RoutingProtocol.ISIS_EL2)
                  .setPresence(Presence.PRESENT)
                  .setAdminDistance(SymInt.concrete(115L))
                  .setIgpMetric(SymInt.concrete(effMetric))
                  .setOriginatorDevice(red.device)
                  .setSymbolic(true)
                  .addProvenanceTargets(filtered.getProvenanceTargets())
                  .addProvenanceTarget(PolicySliceInspector.configKey(red.device, "isis", vrf))
                  .build();
          isisExternalOrigin.put(nk, ext);
        }
      }
    }
  }

  @Nullable
  private static SymbolicRouteState pickRedistSource(
      @Nullable SymbolicRouteState underlay, @Nullable SymbolicRouteState bgp) {
    if (bgp != null && bgp.isReachableCandidate()) {
      if (underlay == null || !underlay.isReachableCandidate()) {
        return bgp;
      }
      return SymbolicRouteState.comparePreferenceDeterministic(bgp, underlay) <= 0 ? bgp : underlay;
    }
    return underlay != null && underlay.isReachableCandidate() ? underlay : null;
  }

  @Nullable
  private static SymbolicRouteState matchRedistSourceProtocol(
      RoutingProtocol want,
      @Nullable SymbolicRouteState underlay,
      @Nullable SymbolicRouteState bgp) {
    if ((want == RoutingProtocol.BGP || want == RoutingProtocol.IBGP)
        && bgp != null
        && bgp.isReachableCandidate()) {
      return bgp;
    }
    if (underlay != null && underlay.isReachableCandidate()) {
      if (underlay.getProtocol() == want
          || (want == RoutingProtocol.OSPF && underlay.isOspfProtocol())
          || ((want == RoutingProtocol.ISIS_L1 || want == RoutingProtocol.ISIS_L2)
              && (underlay.getProtocol() == RoutingProtocol.ISIS_L1
                  || underlay.getProtocol() == RoutingProtocol.ISIS_L2
                  || underlay.getProtocol() == RoutingProtocol.ISIS_EL1
                  || underlay.getProtocol() == RoutingProtocol.ISIS_EL2))) {
        return underlay;
      }
    }
    return null;
  }

  private static AbstractRoute toConcreteBatfishRoute(SymbolicRouteState state, String dev) {
    if (state.getBackingConcreteRoute() != null) {
      return state.getBackingConcreteRoute();
    }
    Prefix p = state.getPrefix();
    Ip nhIp = state.getNextHopIp() == null ? Ip.ZERO : state.getNextHopIp();
    switch (state.getProtocol()) {
      case CONNECTED:
        return ConnectedRoute.builder().setNetwork(p).setNextHopInterface("Loopback0").build();
      case STATIC:
        return StaticRoute.testBuilder()
            .setNetwork(p)
            .setNextHopIp(nhIp)
            .setAdministrativeCost((int) state.getAdminDistance().getConstant())
            .setMetric(state.getIgpMetric().getConstant())
            .build();
      case OSPF:
      case OSPF_IA:
        return OspfIntraAreaRoute.builder()
            .setNetwork(p)
            .setNextHop(NextHopDiscard.instance())
            .setArea(0L)
            .setMetric(state.getIgpMetric().getConstant())
            .build();
      case OSPF_E1:
      case OSPF_E2:
        return OspfExternalRoute.builder()
            .setNetwork(p)
            .setNextHop(NextHopDiscard.instance())
            .setArea(0L)
            .setAdvertiser(dev)
            .setCostToAdvertiser(state.getIgpMetric().getConstant())
            .setLsaMetric(state.getOspfExternalMetric().getConstant())
            .setMetric(state.getOspfExternalMetric().getConstant())
            .setOspfMetricType(
                state.getProtocol() == RoutingProtocol.OSPF_E1
                    ? OspfMetricType.E1
                    : OspfMetricType.E2)
            .build();
      case ISIS_L1:
      case ISIS_L2:
      case ISIS_EL1:
      case ISIS_EL2:
        return IsisRoute.builder()
            .setNetwork(p)
            .setNextHop(NextHopDiscard.instance())
            .setArea("49.0001")
            .setSystemId("0000.0000.0001")
            .setLevel(IsisLevel.LEVEL_2)
            .setProtocol(state.getProtocol())
            .setMetric(state.getIgpMetric().getConstant())
            .build();
      default:
        return Bgpv4Route.testBuilder()
            .setNetwork(p)
            .setProtocol(state.getProtocol())
            .setOriginType(OriginType.IGP)
            .setOriginatorIp(state.getOriginatorId() == null ? Ip.ZERO : state.getOriginatorId())
            .setReceivedFromIp(nhIp)
            .setNextHopIp(nhIp)
            .setLocalPreference(state.getLocalPref().getConstant())
            .setMetric(state.getMed().getConstant())
            .setAsPath(state.toBatfishAsPath())
            .setCommunities(state.getConcreteCommunities())
            .build();
    }
  }

  private static boolean mergeUnderlayCandidate(
      String nk,
      SymbolicRouteState cand,
      @Nullable String nhPeer,
      Map<String, SymbolicRouteState> bestMap,
      Map<String, SortedSet<String>> nhMap) {
    SymbolicRouteState cur = bestMap.get(nk);
    if (cur == null || !cur.isReachableCandidate()) {
      bestMap.put(nk, cand);
      SortedSet<String> nhs = new TreeSet<>();
      if (nhPeer != null) {
        nhs.add(nhPeer);
      }
      nhMap.put(nk, nhs);
      return true;
    }
    int cmp = SymbolicRouteState.comparePreferenceDeterministic(cand, cur);
    if (cmp < 0) {
      bestMap.put(nk, cand);
      SortedSet<String> nhs = new TreeSet<>();
      if (nhPeer != null) {
        nhs.add(nhPeer);
      }
      nhMap.put(nk, nhs);
      return true;
    }
    if (cmp == 0 && nhPeer != null) {
      return nhMap.computeIfAbsent(nk, k -> new TreeSet<>()).add(nhPeer);
    }
    return false;
  }

  // ==================== Phase 2: BGP Fixed-Point ====================

  private static void runBgpFixedPoint(
      SimulationSnapshot snap,
      PolicySliceInspector inspector,
      SymbolicRepairPlan plan,
      Set<String> activeVrfs,
      Set<Prefix> targetPrefixes,
      Map<String, List<EffectiveBgpEdge>> bgpEdgesByVrf,
      Map<String, SymbolicRouteState> underlayBest,
      Map<String, SortedSet<String>> underlayNextHops,
      Map<String, SymbolicRouteState> bgpBest,
      Map<String, List<SymbolicRouteState>> bgpBestAll,
      Map<String, SymbolicRouteState> overallBest,
      Map<String, List<SymbolicRouteState>> overallBestAll,
      Map<String, SymbolicRouteState> edgeRoutes,
      Map<String, SortedSet<String>> selectedNextHops,
      Map<String, Map<String, SymbolicRouteState>> importedByNode,
      Map<String, Set<Prefix>> underlayDepsByNode,
      Map<String, Set<StandardCommunity>> matchedCommsByEdge,
      Map<String, Set<StandardCommunity>> excludedCommsByEdge,
      Set<String> exactCommunityGuardEdges,
      Map<String, Long> edgeAsDeltaByEdge,
      Set<String> ibgpEdgeKeys,
      Set<String> edgeOverwroteMed,
      Set<String> edgeOverwroteLp,
      Map<String, List<String>> ibgpUnresolvableByNode,
      Set<String> generatedOriginators,
      Map<String, List<SymbolicConstraint>> intentNumericByNode,
      List<String> conflicts) {
    // 1. Seed local BGP originations (existing concrete + symbolic missing originations).
    Map<String, SymbolicRouteState> localBgpOrigin = new TreeMap<>();
    for (String vrf : activeVrfs) {
      for (String dev : snap.getConfigurations().keySet()) {
        for (Prefix p : targetPrefixes) {
          String nk = SymbolicRepairPlan.nodeKey(dev, vrf, p);
          Bgpv4Route baseBest = inspector.getBgpBest(vrf, dev, p);
          if (baseBest != null && isLocallyOriginatedBgp(inspector, vrf, dev, p, baseBest)) {
            SymbolicRouteState orig = SymbolicRouteState.fromConcreteRoute(baseBest, null, dev);
            localBgpOrigin.put(nk, orig);
            bgpBest.put(nk, orig);
          }
        }
      }
    }
    for (SymbolicOrigination o : plan.getSymbolicOriginations()) {
      if (o.protocol != RoutingProtocol.BGP || o.withdraw) {
        continue;
      }
      String nk = SymbolicRepairPlan.nodeKey(o.device, o.vrf, o.prefix);
      Ip origIp = inferPeerLocalIp(snap, o.vrf, o.device, o.device, true);
      SymbolicRouteState orig =
          SymbolicRouteState.builder(o.prefix, RoutingProtocol.BGP)
              .setPresence(Presence.PRESENT)
              .setAdminDistance(SymInt.concrete(o.adminDistance))
              .setLocalPref(SymInt.concrete(100L))
              .setAsPathLen(SymInt.concrete(0L))
              .setMed(SymInt.concrete(o.metric))
              .setNextHopIp(origIp)
              .setOriginatorDevice(o.device)
              .setSymbolic(true)
              .addProvenanceTarget(PolicySliceInspector.configKey(o.device, "bgp", o.vrf))
              .build();
      localBgpOrigin.put(nk, orig);
      bgpBest.put(nk, orig);
    }

    // 1b. Seed BGP redistributions (concrete BgpProcess.redistributionPolicy + symbolic).
    seedBgpRedistributions(
        snap, plan, activeVrfs, targetPrefixes, underlayBest, localBgpOrigin, bgpBest);

    int maxRounds = Math.max(20, snap.getConfigurations().size() * 4);
    for (int round = 0; round < maxRounds; round++) {
      boolean changed = false;

      // 2a. Propagate along all effective BGP edges.
      for (String vrf : activeVrfs) {
        List<EffectiveBgpEdge> edges = bgpEdgesByVrf.getOrDefault(vrf, Collections.emptyList());
        for (Prefix p : targetPrefixes) {
          for (EffectiveBgpEdge e : edges) {
            String ek = SymbolicRepairPlan.edgeKey(vrf, e.sender, e.receiver, p);
            matchedCommsByEdge.remove(ek);
            excludedCommsByEdge.remove(ek);
            exactCommunityGuardEdges.remove(ek);
            edgeOverwroteMed.remove(ek);
            edgeOverwroteLp.remove(ek);
            if (e.isIbgp) {
              ibgpEdgeKeys.add(ek);
            } else {
              edgeOverwroteMed.add(ek);
              edgeOverwroteLp.add(ek);
            }
            SymbolicRouteState senderRoute =
                bgpBest.get(SymbolicRepairPlan.nodeKey(e.sender, vrf, p));
            SymbolicRouteState received =
                transferAcrossBgpEdge(
                    snap,
                    plan,
                    e,
                    p,
                    targetPrefixes,
                    senderRoute,
                    bgpBest,
                    underlayBest,
                    underlayDepsByNode,
                    matchedCommsByEdge,
                    excludedCommsByEdge,
                    exactCommunityGuardEdges,
                    edgeAsDeltaByEdge,
                    edgeOverwroteMed,
                    edgeOverwroteLp,
                    ibgpUnresolvableByNode,
                    generatedOriginators);
            SymbolicRouteState prev = edgeRoutes.get(ek);
            if (!received.equals(prev)) {
              edgeRoutes.put(ek, received);
              changed = true;
            }
          }
        }
      }

      // 2b. Recompute node best-route selection (BGP + multi-protocol overall).
      for (String vrf : activeVrfs) {
        for (String dev : snap.getConfigurations().keySet()) {
          Configuration devCfg = snap.getConfigurations().get(dev);
          BgpProcess devBgp =
              devCfg == null || devCfg.getVrfs().get(vrf) == null
                  ? null
                  : devCfg.getVrfs().get(vrf).getBgpProcess();
          boolean mpEbgp = devBgp != null && devBgp.getMultipathEbgp();
          boolean mpIbgp = devBgp != null && devBgp.getMultipathIbgp();
          boolean bgpLocalized =
              plan.isLocalizedTarget(PolicySliceInspector.configKey(dev, "bgp", vrf));
          for (Prefix p : targetPrefixes) {
            String nk = SymbolicRepairPlan.nodeKey(dev, vrf, p);
            Map<String, SymbolicRouteState> peerCands = new TreeMap<>();
            for (EffectiveBgpEdge e : bgpEdgesByVrf.getOrDefault(vrf, Collections.emptyList())) {
              if (!e.receiver.equals(dev)) {
                continue;
              }
              SymbolicRouteState er =
                  edgeRoutes.get(SymbolicRepairPlan.edgeKey(vrf, e.sender, dev, p));
              if (er != null && er.isReachableCandidate()) {
                peerCands.put(e.sender, er);
              }
            }
            importedByNode.put(nk, peerCands);

            SymbolicRouteState prevBgp = bgpBest.get(nk);
            SymbolicRouteState prevOverall = overallBest.get(nk);
            SortedSet<String> prevNhs = selectedNextHops.get(nk);

            List<SymbolicRouteState> newBgpWinners = new ArrayList<>();
            SymbolicRouteState newBgp =
                selectNodeBest(
                    null,
                    localBgpOrigin.get(nk),
                    peerCands,
                    plan.getNodeSelection(dev, vrf, p),
                    mpEbgp,
                    mpIbgp,
                    bgpLocalized,
                    null,
                    newBgpWinners);
            SortedSet<String> newNhs = new TreeSet<>();
            List<SymbolicRouteState> newOverallWinners = new ArrayList<>();
            SymbolicRouteState newOverall =
                selectNodeBest(
                    underlayBest.get(nk),
                    localBgpOrigin.get(nk),
                    peerCands,
                    plan.getNodeSelection(dev, vrf, p),
                    mpEbgp,
                    mpIbgp,
                    bgpLocalized,
                    newNhs,
                    newOverallWinners);
            if (newOverall != null
                && !newOverall.isBgpProtocol()
                && underlayNextHops.containsKey(nk)) {
              newNhs.clear();
              newNhs.addAll(underlayNextHops.get(nk));
            }

            if (newBgp == null) {
              bgpBestAll.remove(nk);
              if (prevBgp != null) {
                bgpBest.remove(nk);
                changed = true;
              }
            } else {
              bgpBestAll.put(nk, newBgpWinners);
              if (!newBgp.equals(prevBgp)) {
                bgpBest.put(nk, newBgp);
                changed = true;
              }
            }
            if (newOverall == null) {
              overallBestAll.remove(nk);
              if (prevOverall != null) {
                overallBest.remove(nk);
                selectedNextHops.remove(nk);
                changed = true;
              }
            } else {
              overallBestAll.put(nk, newOverallWinners);
              if (!newOverall.equals(prevOverall) || !newNhs.equals(prevNhs)) {
                overallBest.put(nk, newOverall);
                selectedNextHops.put(nk, newNhs);
                changed = true;
              }
            }
          }
        }
      }

      if (!changed) {
        break;
      }
    }

    // 3. Final feasibility audit of every NodeSelectionDirective on the converged fixed-point.
    for (String vrf : activeVrfs) {
      for (String dev : snap.getConfigurations().keySet()) {
        Configuration devCfg = snap.getConfigurations().get(dev);
        BgpProcess devBgp =
            devCfg == null || devCfg.getVrfs().get(vrf) == null
                ? null
                : devCfg.getVrfs().get(vrf).getBgpProcess();
        boolean mpEbgp = devBgp != null && devBgp.getMultipathEbgp();
        boolean mpIbgp = devBgp != null && devBgp.getMultipathIbgp();
        boolean bgpLocalized =
            plan.isLocalizedTarget(PolicySliceInspector.configKey(dev, "bgp", vrf));
        for (Prefix p : targetPrefixes) {
          String nk = SymbolicRepairPlan.nodeKey(dev, vrf, p);
          NodeSelectionDirective sel = plan.getNodeSelection(dev, vrf, p);
          if (sel == null || sel.mode == SelectionMode.FREE) {
            continue;
          }
          auditNodeSelectionFeasibility(
              dev,
              vrf,
              p,
              sel,
              mpEbgp,
              mpIbgp,
              bgpLocalized,
              underlayBest.get(nk),
              localBgpOrigin.get(nk),
              importedByNode.getOrDefault(nk, Collections.emptyMap()),
              overallBest.get(nk),
              ibgpUnresolvableByNode.getOrDefault(nk, Collections.emptyList()),
              intentNumericByNode.getOrDefault(nk, Collections.emptyList()),
              conflicts);
        }
      }
    }
  }

  private static void seedBgpRedistributions(
      SimulationSnapshot snap,
      SymbolicRepairPlan plan,
      Set<String> activeVrfs,
      Set<Prefix> targetPrefixes,
      Map<String, SymbolicRouteState> underlayBest,
      Map<String, SymbolicRouteState> localBgpOrigin,
      Map<String, SymbolicRouteState> bgpBest) {
    // 1. Concrete Batfish BgpProcess.getRedistributionPolicy().
    for (String vrf : activeVrfs) {
      for (Configuration cfg : snap.getConfigurations().values()) {
        String dev = cfg.getHostname();
        Vrf vrfObj = cfg.getVrfs().get(vrf);
        if (vrfObj == null || vrfObj.getBgpProcess() == null) {
          continue;
        }
        String redistName = vrfObj.getBgpProcess().getRedistributionPolicy();
        RoutingPolicy redistPol =
            redistName == null ? null : cfg.getRoutingPolicies().get(redistName);
        if (redistPol == null) {
          continue;
        }
        Ip routerId =
            vrfObj.getBgpProcess().getRouterId() != null
                ? vrfObj.getBgpProcess().getRouterId()
                : inferPeerLocalIp(snap, vrf, dev, dev, true);
        for (Prefix p : targetPrefixes) {
          String nk = SymbolicRepairPlan.nodeKey(dev, vrf, p);
          if (localBgpOrigin.containsKey(nk)) {
            continue;
          }
          SymbolicRouteState u = underlayBest.get(nk);
          if (u == null || !u.isReachableCandidate()) {
            continue;
          }
          AbstractRoute inRoute = toConcreteBatfishRoute(u, dev);
          Bgpv4Route.Builder outB =
              Bgpv4Route.testBuilder()
                  .setNetwork(p)
                  .setProtocol(RoutingProtocol.BGP)
                  .setOriginType(OriginType.INCOMPLETE)
                  .setOriginatorIp(routerId == null ? Ip.ZERO : routerId)
                  .setReceivedFromIp(Ip.ZERO)
                  .setNextHopIp(Route.UNSET_ROUTE_NEXT_HOP_IP)
                  .setLocalPreference(100L)
                  .setMetric(u.getIgpMetric().getConstant());
          if (redistPol.process(inRoute, outB, Environment.Direction.OUT)) {
            Bgpv4Route built = outB.build();
            SymbolicRouteState orig =
                SymbolicRouteState.fromConcreteRoute(built, null, dev).toBuilder()
                    .setAdminDistance(SymInt.concrete(200L))
                    .setSymbolic(u.isSymbolic())
                    .addProvenanceTargets(u.getProvenanceTargets())
                    .addProvenanceTarget(PolicySliceInspector.configKey(dev, "bgp", vrf))
                    .build();
            localBgpOrigin.put(nk, orig);
            bgpBest.put(nk, orig);
          }
        }
      }
    }

    // 2. Symbolic redistribution directives targeting BGP.
    for (SymbolicRedistribution red : plan.getSymbolicRedistributions()) {
      if (red.targetProtocol != RoutingProtocol.BGP && red.targetProtocol != RoutingProtocol.IBGP) {
        continue;
      }
      Configuration cfg = snap.getConfigurations().get(red.device);
      Ip origIp = inferPeerLocalIp(snap, red.vrf, red.device, red.device, true);
      for (Prefix p : targetPrefixes) {
        String nk = SymbolicRepairPlan.nodeKey(red.device, red.vrf, p);
        if (localBgpOrigin.containsKey(nk)) {
          continue;
        }
        SymbolicRouteState u =
            matchRedistSourceProtocol(red.sourceProtocol, underlayBest.get(nk), null);
        if (u == null) {
          continue;
        }
        SymbolicRouteState seed =
            SymbolicRouteState.builder(p, RoutingProtocol.BGP)
                .setPresence(Presence.PRESENT)
                .setAdminDistance(SymInt.concrete(200L))
                .setLocalPref(SymInt.concrete(100L))
                .setAsPathLen(SymInt.concrete(0L))
                .setMed(red.seedMetric > 0L ? SymInt.concrete(red.seedMetric) : u.getIgpMetric())
                .setNextHopIp(origIp)
                .setOriginatorDevice(red.device)
                .setOriginatorId(origIp)
                .setSymbolic(true)
                .addProvenanceTargets(u.getProvenanceTargets())
                .addProvenanceTarget(PolicySliceInspector.configKey(red.device, "bgp", red.vrf))
                .build();
        if (red.routeMapName != null) {
          seed = applyStandaloneRouteMap(cfg, red.routeMapName, seed, plan, p);
        }
        if (seed.isReachableCandidate()) {
          localBgpOrigin.put(nk, seed);
          bgpBest.put(nk, seed);
        }
      }
    }
  }

  private static SymbolicRouteState applyStandaloneRouteMap(
      @Nullable Configuration cfg,
      String rmName,
      SymbolicRouteState in,
      SymbolicRepairPlan plan,
      Prefix prefix) {
    EffectiveBgpEdge dummy =
        new EffectiveBgpEdge(
            Configuration.DEFAULT_VRF_NAME,
            cfg == null ? "" : cfg.getHostname(),
            "",
            true,
            null,
            null,
            false,
            false,
            false,
            in.getNextHopIp(),
            null,
            false,
            in.getOriginatorId(),
            null,
            null,
            Collections.emptySet(),
            rmName,
            null,
            Collections.emptySet(),
            Collections.emptySet(),
            Collections.emptyList(),
            Collections.emptyList());
    return applyPolicyWithOverlay(
        cfg, rmName, in, dummy, false, null, plan, null, null, null, null, null, prefix);
  }

  private static boolean isLocallyOriginatedBgp(
      PolicySliceInspector inspector, String vrf, String dev, Prefix p, Bgpv4Route best) {
    if (inspector.hasBgpOrigination(vrf, dev, p)) {
      return true;
    }
    return best.getAsPath().length() == 0
        && (best.getReceivedFromIp() == null || Ip.ZERO.equals(best.getReceivedFromIp()));
  }

  @Nonnull
  private static SymbolicRouteState transferAcrossBgpEdge(
      SimulationSnapshot snap,
      SymbolicRepairPlan plan,
      EffectiveBgpEdge e,
      Prefix prefix,
      Set<Prefix> simulatedPrefixes,
      @Nullable SymbolicRouteState senderRoute,
      Map<String, SymbolicRouteState> bgpBest,
      Map<String, SymbolicRouteState> underlayBest,
      Map<String, Set<Prefix>> underlayDepsByNode,
      Map<String, Set<StandardCommunity>> matchedCommsByEdge,
      Map<String, Set<StandardCommunity>> excludedCommsByEdge,
      Set<String> exactCommunityGuardEdges,
      Map<String, Long> edgeAsDeltaByEdge,
      Set<String> edgeOverwroteMed,
      Set<String> edgeOverwroteLp,
      Map<String, List<String>> ibgpUnresolvableByNode,
      Set<String> generatedOriginators) {
    Configuration sCfg = snap.getConfigurations().get(e.sender);
    Configuration rCfg = snap.getConfigurations().get(e.receiver);

    // BGP peer GeneratedRoute (e.g., default-originate for 0.0.0.0/0) fallback when sender has no
    // active BGP route for prefix.
    SymbolicRouteState effectiveSenderRoute = senderRoute;
    if (effectiveSenderRoute == null || !effectiveSenderRoute.isReachableCandidate()) {
      effectiveSenderRoute =
          tryGeneratePeerRoute(
              snap, sCfg, e, prefix, simulatedPrefixes, bgpBest, underlayBest, plan);
      if (effectiveSenderRoute != null && effectiveSenderRoute.isReachableCandidate()) {
        generatedOriginators.add(SymbolicRepairPlan.nodeKey(e.sender, e.vrf, prefix));
      }
    }
    if (effectiveSenderRoute == null || !effectiveSenderRoute.isReachableCandidate()) {
      return SymbolicRouteState.absent(prefix);
    }
    if (e.receiverAsn != null && effectiveSenderRoute.containsAsn(e.receiverAsn)) {
      return SymbolicRouteState.absent(prefix);
    }

    // RFC 4456 iBGP reflection rule: Non-client -> Non-client is dropped by split-horizon;
    // Client -> Client, Client -> Non-client, and Non-client -> Client are reflected with
    // ORIGINATOR_ID + CLUSTER_LIST stamping.
    boolean reflectingIbgp = e.isIbgp && effectiveSenderRoute.getProtocol() == RoutingProtocol.IBGP;
    boolean injectingEbgpToIbgp =
        e.isIbgp && effectiveSenderRoute.getProtocol() == RoutingProtocol.BGP;
    if (reflectingIbgp) {
      if (!effectiveSenderRoute.isReceivedFromRrClient() && !e.receiverIsRrClient) {
        return SymbolicRouteState.absent(prefix);
      }
      SymbolicRouteState.Builder rrB = effectiveSenderRoute.toBuilder();
      if (effectiveSenderRoute.getOriginatorId() == null) {
        Ip origId =
            effectiveSenderRoute.getPeerRouterId() != null
                ? effectiveSenderRoute.getPeerRouterId()
                : (effectiveSenderRoute.getNextHopIp() != null
                    ? effectiveSenderRoute.getNextHopIp()
                    : e.senderRouterId);
        rrB.setOriginatorId(origId);
      }
      if (e.senderClusterId != null) {
        rrB.addClusterId(e.senderClusterId);
      }
      effectiveSenderRoute = rrB.setBackingConcreteRoute(null).build();
    } else if (injectingEbgpToIbgp) {
      // RFC 4456 §8: border router injecting an eBGP/local route into iBGP carries no ORIGINATOR_ID
      // until the first Route Reflector reflects it (and stamps the border router's router-id).
      effectiveSenderRoute = effectiveSenderRoute.toBuilder().setOriginatorId(null).build();
    }

    SymbolicEdgeDirective dir = plan.getEdgeDirective(e.vrf, e.sender, e.receiver, prefix);
    if (dir != null && dir.action == EdgeAction.BLOCK) {
      return SymbolicRouteState.absent(prefix);
    }

    boolean exportLocalized = anyTargetLocalized(e.exportPolicyKeys, plan);
    boolean importLocalized = anyTargetLocalized(e.importPolicyKeys, plan);
    boolean exportOverlay =
        e.exportRm != null
            && (plan.hasClauseOverlay(e.sender, e.exportRm)
                || hasListOverlay(e.sender, e.exportPolicyKeys, plan));
    boolean importOverlay =
        e.importRm != null
            && (plan.hasClauseOverlay(e.receiver, e.importRm)
                || hasListOverlay(e.receiver, e.importPolicyKeys, plan));

    // Step A: Export transfer on sender -> receiver.
    SymbolicRouteState exported;
    if (exportOverlay) {
      exported =
          applyPolicyWithOverlay(
              sCfg,
              e.exportRm,
              effectiveSenderRoute,
              e,
              true,
              dir,
              plan,
              matchedCommsByEdge,
              excludedCommsByEdge,
              exactCommunityGuardEdges,
              edgeOverwroteMed,
              edgeOverwroteLp,
              prefix);
    } else if (dir != null || exportLocalized) {
      exported =
          applySymbolicExportTransfer(
              effectiveSenderRoute,
              e,
              dir,
              plan,
              matchedCommsByEdge,
              edgeOverwroteMed,
              edgeOverwroteLp,
              prefix);
    } else if (!effectiveSenderRoute.isSymbolic()
        && effectiveSenderRoute.getBackingConcreteRoute() instanceof Bgpv4Route
        && sCfg != null) {
      exported =
          applyConcreteExportTransfer(
              sCfg,
              e,
              (Bgpv4Route) effectiveSenderRoute.getBackingConcreteRoute(),
              matchedCommsByEdge,
              excludedCommsByEdge,
              exactCommunityGuardEdges,
              edgeOverwroteMed,
              edgeOverwroteLp,
              prefix);
    } else {
      exported =
          applyPolicyWithOverlay(
              sCfg,
              e.exportRm,
              effectiveSenderRoute,
              e,
              true,
              null,
              plan,
              matchedCommsByEdge,
              excludedCommsByEdge,
              exactCommunityGuardEdges,
              edgeOverwroteMed,
              edgeOverwroteLp,
              prefix);
    }
    if (!exported.isReachableCandidate()) {
      return SymbolicRouteState.absent(prefix);
    }

    // Apply RFC 4271 wire eBGP AS-path prepend & loop check after export policy.
    if (!e.isIbgp && e.senderAsn != null) {
      if (e.receiverAsn != null && exported.containsAsn(e.receiverAsn)) {
        return SymbolicRouteState.absent(prefix);
      }
      if (exported.getBackingConcreteRoute() == null || exported.isSymbolic()) {
        exported =
            exported.toBuilder()
                .setProtocol(RoutingProtocol.BGP)
                .setAdminDistance(SymInt.concrete(20L))
                .setAsPathLen(exported.getAsPathLen().addConstant(1L))
                .prependAsPathAsn(e.senderAsn)
                .build();
      }
    }

    // RFC 4456 loop prevention on iBGP receive: reject own ORIGINATOR_ID or own CLUSTER_ID.
    if (e.isIbgp) {
      if (e.receiverRouterId != null && e.receiverRouterId.equals(exported.getOriginatorId())) {
        return SymbolicRouteState.absent(prefix);
      }
      if (!e.receiverClusterIds.isEmpty()
          && !Collections.disjoint(exported.getClusterList(), e.receiverClusterIds)) {
        return SymbolicRouteState.absent(prefix);
      }
    }

    // Step B: Import transfer on receiver <- sender.
    SymbolicRouteState imported;
    if (importOverlay) {
      imported =
          applyPolicyWithOverlay(
              rCfg,
              e.importRm,
              exported,
              e,
              false,
              dir,
              plan,
              matchedCommsByEdge,
              excludedCommsByEdge,
              exactCommunityGuardEdges,
              edgeOverwroteMed,
              edgeOverwroteLp,
              prefix);
    } else if (dir != null || importLocalized) {
      imported =
          applySymbolicImportTransfer(
              exported, e, dir, plan, edgeOverwroteMed, edgeOverwroteLp, prefix);
    } else if (!exported.isSymbolic()
        && exported.getBackingConcreteRoute() instanceof Bgpv4Route
        && rCfg != null) {
      imported =
          applyConcreteImportTransfer(
              rCfg,
              e,
              (Bgpv4Route) exported.getBackingConcreteRoute(),
              exported.getOriginatorId(),
              matchedCommsByEdge,
              excludedCommsByEdge,
              exactCommunityGuardEdges,
              edgeOverwroteMed,
              edgeOverwroteLp,
              prefix);
    } else {
      imported =
          applyPolicyWithOverlay(
              rCfg,
              e.importRm,
              exported,
              e,
              false,
              null,
              plan,
              matchedCommsByEdge,
              excludedCommsByEdge,
              exactCommunityGuardEdges,
              edgeOverwroteMed,
              edgeOverwroteLp,
              prefix);
    }
    if (!imported.isReachableCandidate()) {
      return SymbolicRouteState.absent(prefix);
    }

    // Step C: Cross-protocol iBGP recursive next-hop resolution against Phase 1 underlay.
    if (e.isIbgp && imported.getNextHopIp() != null) {
      SymbolicRouteState underlayNh =
          resolveUnderlayLpm(e.receiver, e.vrf, imported.getNextHopIp(), underlayBest);
      String recNk = SymbolicRepairPlan.nodeKey(e.receiver, e.vrf, prefix);
      if (underlayNh == null || !underlayNh.isReachableCandidate()) {
        ibgpUnresolvableByNode
            .computeIfAbsent(recNk, k -> new ArrayList<>())
            .add(
                "iBGP route from "
                    + e.sender
                    + " to "
                    + e.receiver
                    + " has unreachable next-hop "
                    + imported.getNextHopIp()
                    + " in VRF "
                    + e.vrf);
        return SymbolicRouteState.absent(prefix);
      }
      underlayDepsByNode.computeIfAbsent(recNk, k -> new TreeSet<>()).add(underlayNh.getPrefix());
      imported =
          imported.toBuilder()
              .setIgpMetric(underlayNh.getIgpMetric())
              .setSymbolic(imported.isSymbolic() || underlayNh.isSymbolic())
              .addProvenanceTargets(underlayNh.getProvenanceTargets())
              .build();
    }

    long asDelta =
        imported.getAsPathLen().getConstant() - effectiveSenderRoute.getAsPathLen().getConstant();
    edgeAsDeltaByEdge.put(SymbolicRepairPlan.edgeKey(e.vrf, e.sender, e.receiver, prefix), asDelta);
    return imported.toBuilder()
        .setNextHopPeer(e.sender)
        .setPeerRouterId(e.senderRouterId)
        .setReceivedFromIp(e.senderLocalIp)
        .setReceivedFromRrClient(e.isIbgp && e.senderIsRrClientOfReceiver)
        .build();
  }

  @Nullable
  private static SymbolicRouteState tryGeneratePeerRoute(
      SimulationSnapshot snap,
      @Nullable Configuration sCfg,
      EffectiveBgpEdge e,
      Prefix prefix,
      Set<Prefix> simulatedPrefixes,
      Map<String, SymbolicRouteState> bgpBest,
      Map<String, SymbolicRouteState> underlayBest,
      SymbolicRepairPlan plan) {
    // 1. Concrete Batfish peer GeneratedRoutes (e.g., default-originate).
    for (GeneratedRoute gr : e.generatedRoutes) {
      if (!prefix.equals(gr.getNetwork())) {
        continue;
      }
      if (!isGenerationPolicySatisfied(
          snap,
          sCfg,
          gr.getGenerationPolicy(),
          e.sender,
          e.vrf,
          simulatedPrefixes,
          bgpBest,
          underlayBest)) {
        continue;
      }
      SymbolicRouteState seed =
          SymbolicRouteState.builder(prefix, RoutingProtocol.BGP)
              .setPresence(Presence.PRESENT)
              .setAdminDistance(SymInt.concrete(20L))
              .setLocalPref(SymInt.concrete(100L))
              .setAsPathLen(SymInt.concrete(0L))
              .setMed(SymInt.concrete(gr.getMetric()))
              .setNextHopIp(e.senderLocalIp)
              .setOriginatorDevice(e.sender)
              .setOriginatorId(e.senderRouterId)
              .setSymbolic(false)
              .build();
      if (gr.getAttributePolicy() != null && sCfg != null) {
        seed = applyStandaloneRouteMap(sCfg, gr.getAttributePolicy(), seed, plan, prefix);
      }
      if (seed.isReachableCandidate()) {
        return seed;
      }
    }

    // 2. Symbolic peer GeneratedRoutes (e.g., missing default-originate repair).
    for (SymbolicGeneratedRoute sgr : e.symbolicGeneratedRoutes) {
      if (!prefix.equals(sgr.prefix)) {
        continue;
      }
      if (!isGenerationPolicySatisfied(
          snap,
          sCfg,
          sgr.generationPolicy,
          e.sender,
          e.vrf,
          simulatedPrefixes,
          bgpBest,
          underlayBest)) {
        continue;
      }
      SymbolicRouteState seed =
          SymbolicRouteState.builder(prefix, RoutingProtocol.BGP)
              .setPresence(Presence.PRESENT)
              .setAdminDistance(SymInt.concrete(20L))
              .setLocalPref(SymInt.concrete(100L))
              .setAsPathLen(SymInt.concrete(0L))
              .setMed(SymInt.concrete(0L))
              .setNextHopIp(e.senderLocalIp)
              .setOriginatorDevice(e.sender)
              .setOriginatorId(e.senderRouterId)
              .setSymbolic(true)
              .addProvenanceTarget(PolicySliceInspector.configKey(e.sender, "bgp", e.vrf))
              .build();
      if (sgr.attributePolicy != null && sCfg != null) {
        seed = applyStandaloneRouteMap(sCfg, sgr.attributePolicy, seed, plan, prefix);
      }
      if (seed.isReachableCandidate()) {
        return seed;
      }
    }
    return null;
  }

  private static boolean isGenerationPolicySatisfied(
      SimulationSnapshot snap,
      @Nullable Configuration sCfg,
      @Nullable String genPolicyName,
      String dev,
      String vrf,
      Set<Prefix> simulatedPrefixes,
      Map<String, SymbolicRouteState> bgpBest,
      Map<String, SymbolicRouteState> underlayBest) {
    if (genPolicyName == null) {
      return true;
    }
    if (sCfg == null) {
      return false;
    }
    RoutingPolicy pol = sCfg.getRoutingPolicies().get(genPolicyName);
    if (pol == null) {
      return false;
    }
    String head = dev + "|" + vrf + "|";
    for (Map<String, SymbolicRouteState> map : ImmutableList.of(bgpBest, underlayBest)) {
      for (Map.Entry<String, SymbolicRouteState> entry : map.entrySet()) {
        if (!entry.getKey().startsWith(head)) {
          continue;
        }
        SymbolicRouteState r = entry.getValue();
        if (!r.isReachableCandidate()) {
          continue;
        }
        AbstractRoute concrete = toConcreteBatfishRoute(r, dev);
        if (matchesGenerationPolicy(pol, concrete)) {
          return true;
        }
      }
    }
    // Also inspect untargeted background routes in baseSnapshot's concrete Main RIB so conditional
    // default-originate finds contributors even when the contributor prefix was not targeted.
    Map<String, GenericRib<AnnotatedRoute<AbstractRoute>>> devRibs =
        snap.getDataPlane().getRibs().get(dev);
    GenericRib<AnnotatedRoute<AbstractRoute>> rib = devRibs == null ? null : devRibs.get(vrf);
    if (rib != null) {
      for (AbstractRoute baseRoute : rib.getRoutes()) {
        if (simulatedPrefixes.contains(baseRoute.getNetwork())) {
          continue;
        }
        if (matchesGenerationPolicy(pol, baseRoute)) {
          return true;
        }
      }
    }
    return false;
  }

  private static boolean matchesGenerationPolicy(RoutingPolicy pol, AbstractRoute candidate) {
    Bgpv4Route.Builder dummyOut =
        Bgpv4Route.testBuilder()
            .setNetwork(candidate.getNetwork())
            .setOriginType(OriginType.IGP)
            .setOriginatorIp(Ip.ZERO)
            .setProtocol(RoutingProtocol.BGP)
            .setReceivedFromIp(Ip.ZERO)
            .setNextHopIp(Route.UNSET_ROUTE_NEXT_HOP_IP);
    return pol.process(candidate, dummyOut, Environment.Direction.OUT);
  }

  private static boolean hasListOverlay(
      String owner, Set<String> policyKeys, SymbolicRepairPlan plan) {
    for (String pk : policyKeys) {
      String[] parts = pk.split("\\|", 3);
      if (parts.length == 3
          && "prefix_list".equals(parts[1])
          && plan.hasPrefixListOverlay(owner, parts[2])) {
        return true;
      }
      if (parts.length == 3
          && "community_list".equals(parts[1])
          && plan.hasCommunityListOverlay(owner, parts[2])) {
        return true;
      }
    }
    return false;
  }

  private static SymbolicRouteState applySymbolicExportTransfer(
      SymbolicRouteState in,
      EffectiveBgpEdge e,
      @Nullable SymbolicEdgeDirective dir,
      SymbolicRepairPlan plan,
      Map<String, Set<StandardCommunity>> matchedCommsByEdge,
      Set<String> edgeOverwroteMed,
      Set<String> edgeOverwroteLp,
      Prefix prefix) {
    RoutingProtocol wireProto = e.isIbgp ? RoutingProtocol.IBGP : RoutingProtocol.BGP;
    SymbolicRouteState.Builder b =
        in.toBuilder()
            .setProtocol(wireProto)
            .setAdminDistance(SymInt.concrete(SymbolicRouteState.defaultAdminDistance(wireProto)))
            .setPresence(Presence.PRESENT)
            .setSymbolic(true)
            .setBackingConcreteRoute(null);
    if (!e.isIbgp) {
      b.setLocalPref(SymInt.concrete(100L)).setNextHopIp(e.senderLocalIp);
    } else if ((e.nextHopSelf || needsLocalNextHopIp(in.getNextHopIp(), in.getNextHopPeer()))
        && e.senderLocalIp != null) {
      b.setNextHopIp(e.senderLocalIp);
    }
    for (String pk : e.exportPolicyKeys) {
      if (plan.isLocalizedTarget(pk)) {
        b.addProvenanceTarget(pk);
      }
    }
    String ek = SymbolicRepairPlan.edgeKey(e.vrf, e.sender, e.receiver, prefix);
    applyDirectiveKnobs(b, in, e, dir, true, edgeOverwroteMed, edgeOverwroteLp, ek);
    if (matchedCommsByEdge != null && dir != null && !dir.addedCommunities.isEmpty()) {
      matchedCommsByEdge.computeIfAbsent(ek, k -> new TreeSet<>()).addAll(dir.addedCommunities);
    }
    return b.build();
  }

  private static SymbolicRouteState applySymbolicImportTransfer(
      SymbolicRouteState in,
      EffectiveBgpEdge e,
      @Nullable SymbolicEdgeDirective dir,
      SymbolicRepairPlan plan,
      Set<String> edgeOverwroteMed,
      Set<String> edgeOverwroteLp,
      Prefix prefix) {
    SymbolicRouteState.Builder b =
        in.toBuilder()
            .setPresence(Presence.PRESENT)
            .setSymbolic(true)
            .setBackingConcreteRoute(null);
    for (String pk : e.importPolicyKeys) {
      if (plan.isLocalizedTarget(pk)) {
        b.addProvenanceTarget(pk);
      }
    }
    String ek = SymbolicRepairPlan.edgeKey(e.vrf, e.sender, e.receiver, prefix);
    applyDirectiveKnobs(b, in, e, dir, false, edgeOverwroteMed, edgeOverwroteLp, ek);
    return b.build();
  }

  private static void applyDirectiveKnobs(
      SymbolicRouteState.Builder b,
      SymbolicRouteState in,
      EffectiveBgpEdge e,
      @Nullable SymbolicEdgeDirective dir,
      boolean isExport,
      @Nullable Set<String> edgeOverwroteMed,
      @Nullable Set<String> edgeOverwroteLp,
      String ek) {
    if (dir == null || dir.action != EdgeAction.SYMBOLIC_TUNE) {
      return;
    }
    String tag = (isExport ? "exp_" : "imp_") + e.sender + "_" + e.receiver;
    if (dir.minLocalPref != null && dir.maxLocalPref != null && (!isExport || e.isIbgp)) {
      b.setLocalPref(SymInt.symbolicVar("lp_" + tag, dir.minLocalPref, dir.maxLocalPref));
      if (edgeOverwroteLp != null) {
        edgeOverwroteLp.add(ek);
      }
    }
    if (dir.minPrependDelta != null && dir.maxPrependDelta != null) {
      b.setAsPathLen(
          in.getAsPathLen()
              .add(SymInt.symbolicVar("prep_" + tag, dir.minPrependDelta, dir.maxPrependDelta)));
    }
    if (dir.minMed != null && dir.maxMed != null) {
      b.setMed(SymInt.symbolicVar("med_" + tag, dir.minMed, dir.maxMed));
      if (edgeOverwroteMed != null) {
        edgeOverwroteMed.add(ek);
      }
    }
    if (dir.communitiesSymbolic) {
      b.setCommunitiesSymbolic(true);
    }
    for (StandardCommunity c : dir.addedCommunities) {
      b.addConcreteCommunity(c);
      b.addRequiredCommunity(c);
    }
    for (StandardCommunity c : dir.removedCommunities) {
      b.addForbiddenCommunity(c);
    }
  }

  private static SymbolicRouteState applyConcreteExportTransfer(
      Configuration sCfg,
      EffectiveBgpEdge e,
      Bgpv4Route concrete,
      Map<String, Set<StandardCommunity>> matchedCommsByEdge,
      Map<String, Set<StandardCommunity>> excludedCommsByEdge,
      Set<String> exactCommunityGuardEdges,
      Set<String> edgeOverwroteMed,
      Set<String> edgeOverwroteLp,
      Prefix prefix) {
    Bgpv4Route.Builder prep =
        concrete.toBuilder()
            .setProtocol(e.isIbgp ? RoutingProtocol.IBGP : RoutingProtocol.BGP)
            .setAdmin(e.isIbgp ? 200 : 20)
            .setReceivedFromIp(e.senderLocalIp == null ? Ip.ZERO : e.senderLocalIp);
    if (!e.isIbgp) {
      prep.setLocalPreference(100L)
          .setNextHopIp(e.senderLocalIp == null ? concrete.getNextHopIp() : e.senderLocalIp);
    } else if ((e.nextHopSelf || isUnsetNextHopIp(concrete.getNextHopIp()))
        && e.senderLocalIp != null) {
      prep.setNextHopIp(e.senderLocalIp);
    }
    ClauseTrace tr =
        PolicySliceInspector.traceRouteMap(
            sCfg, e.exportRm, prep.build(), e.receiver, "export", Environment.Direction.OUT);
    recordClauseCommunityPathConditions(
        sCfg,
        tr,
        concrete.getStandardCommunities(),
        matchedCommsByEdge,
        excludedCommsByEdge,
        exactCommunityGuardEdges,
        e);
    recordConcreteMatchedClauseOverwrites(
        sCfg, tr, edgeOverwroteMed, edgeOverwroteLp, e, prefix);
    if (!tr.accepted || tr.outputRoute == null) {
      return SymbolicRouteState.absent(prefix);
    }
    Bgpv4Route out = tr.outputRoute.toBuilder().setAdmin(e.isIbgp ? 200 : 20).build();
    if (!e.isIbgp && e.senderAsn != null) {
      List<AsSet> sets = new ArrayList<>();
      sets.add(AsSet.of(e.senderAsn));
      sets.addAll(out.getAsPath().getAsSets());
      out =
          out.toBuilder()
              .setAsPath(AsPath.of(sets))
              .setProtocol(RoutingProtocol.BGP)
              .setAdmin(20)
              .build();
      if (e.receiverAsn != null
          && PolicySliceInspector.containsAsn(out.getAsPath(), e.receiverAsn)) {
        return SymbolicRouteState.absent(prefix);
      }
    }
    SymbolicRouteState state = SymbolicRouteState.fromConcreteRoute(out, e.sender, e.sender);
    if (e.isIbgp
        && concrete.getProtocol() == RoutingProtocol.BGP
        && concrete.getClusterList().isEmpty()) {
      state = state.toBuilder().setOriginatorId(null).build();
    }
    return state;
  }

  private static SymbolicRouteState applyConcreteImportTransfer(
      Configuration rCfg,
      EffectiveBgpEdge e,
      Bgpv4Route transmitted,
      @Nullable Ip wireOriginatorId,
      Map<String, Set<StandardCommunity>> matchedCommsByEdge,
      Map<String, Set<StandardCommunity>> excludedCommsByEdge,
      Set<String> exactCommunityGuardEdges,
      Set<String> edgeOverwroteMed,
      Set<String> edgeOverwroteLp,
      Prefix prefix) {
    ClauseTrace tr =
        PolicySliceInspector.traceRouteMap(
            rCfg, e.importRm, transmitted, e.sender, "import", Environment.Direction.IN);
    recordClauseCommunityPathConditions(
        rCfg,
        tr,
        transmitted.getStandardCommunities(),
        matchedCommsByEdge,
        excludedCommsByEdge,
        exactCommunityGuardEdges,
        e);
    recordConcreteMatchedClauseOverwrites(
        rCfg, tr, edgeOverwroteMed, edgeOverwroteLp, e, prefix);
    if (!tr.accepted || tr.outputRoute == null) {
      return SymbolicRouteState.absent(prefix);
    }
    SymbolicRouteState state =
        SymbolicRouteState.fromConcreteRoute(tr.outputRoute, e.sender, e.sender);
    if (wireOriginatorId == null) {
      state = state.toBuilder().setOriginatorId(null).build();
    }
    return state;
  }

  private static void recordConcreteMatchedClauseOverwrites(
      Configuration ownerCfg,
      ClauseTrace trace,
      Set<String> edgeOverwroteMed,
      Set<String> edgeOverwroteLp,
      EffectiveBgpEdge e,
      Prefix prefix) {
    if (!trace.accepted || trace.policyName == null || trace.matchedSeq == null) {
      return;
    }
    RoutingPolicy pol = ownerCfg.getRoutingPolicies().get(trace.policyName);
    if (pol == null) {
      return;
    }
    String ek = SymbolicRepairPlan.edgeKey(e.vrf, e.sender, e.receiver, prefix);
    for (ClauseView cv : PolicyEditApplier.extractClauses(pol)) {
      if (cv.seq == trace.matchedSeq) {
        if (cv.med != null) {
          edgeOverwroteMed.add(ek);
        }
        if (cv.localPref != null) {
          edgeOverwroteLp.add(ek);
        }
      }
    }
  }

  private static void recordClauseCommunityPathConditions(
      Configuration ownerCfg,
      ClauseTrace trace,
      Set<StandardCommunity> inputComms,
      Map<String, Set<StandardCommunity>> matchedCommsByEdge,
      Map<String, Set<StandardCommunity>> excludedCommsByEdge,
      Set<String> exactCommunityGuardEdges,
      EffectiveBgpEdge e) {
    String ek = SymbolicRepairPlan.edgeKey(e.vrf, e.sender, e.receiver, trace.prefix);
    SortedSet<StandardCommunity> posComms =
        CommunityPathConditionExtractor.extractPositiveMatchedCommunities(
            ownerCfg, trace, inputComms);
    if (!posComms.isEmpty()) {
      matchedCommsByEdge.computeIfAbsent(ek, k -> new TreeSet<>()).addAll(posComms);
    }
    SortedSet<StandardCommunity> negComms =
        CommunityPathConditionExtractor.extractNegativeBypassedCommunities(
            ownerCfg, trace, inputComms);
    if (!negComms.isEmpty()) {
      excludedCommsByEdge.computeIfAbsent(ek, k -> new TreeSet<>()).addAll(negComms);
    }
    if (CommunityPathConditionExtractor.hasUnenumerableBypassedCommunityGuard(ownerCfg, trace)) {
      exactCommunityGuardEdges.add(ek);
    }
  }

  private static final class BypassedClauseRecord {
    final EffectiveClause clause;
    final LineAction effAction;
    final Set<StandardCommunity> excludedCommunities;
    final boolean requiresExactCommunityGuard;

    BypassedClauseRecord(
        EffectiveClause clause,
        LineAction effAction,
        Set<StandardCommunity> excludedCommunities,
        boolean requiresExactCommunityGuard) {
      this.clause = clause;
      this.effAction = effAction;
      this.excludedCommunities = excludedCommunities;
      this.requiresExactCommunityGuard = requiresExactCommunityGuard;
    }
  }

  private static SymbolicRouteState applyPolicyWithOverlay(
      @Nullable Configuration ownerCfg,
      @Nullable String rmName,
      SymbolicRouteState in,
      EffectiveBgpEdge e,
      boolean isExport,
      @Nullable SymbolicEdgeDirective dir,
      SymbolicRepairPlan plan,
      @Nullable Map<String, Set<StandardCommunity>> matchedCommsByEdge,
      @Nullable Map<String, Set<StandardCommunity>> excludedCommsByEdge,
      @Nullable Set<String> exactCommunityGuardEdges,
      @Nullable Set<String> edgeOverwroteMed,
      @Nullable Set<String> edgeOverwroteLp,
      Prefix prefix) {
    String ek = SymbolicRepairPlan.edgeKey(e.vrf, e.sender, e.receiver, prefix);
    SymbolicRouteState base = in;
    if (isExport) {
      RoutingProtocol wireProto = e.isIbgp ? RoutingProtocol.IBGP : RoutingProtocol.BGP;
      SymbolicRouteState.Builder prep =
          in.toBuilder()
              .setProtocol(wireProto)
              .setAdminDistance(SymInt.concrete(SymbolicRouteState.defaultAdminDistance(wireProto)))
              .setBackingConcreteRoute(null);
      if (!e.isIbgp) {
        prep.setLocalPref(SymInt.concrete(100L)).setNextHopIp(e.senderLocalIp);
      } else if ((e.nextHopSelf || needsLocalNextHopIp(in.getNextHopIp(), in.getNextHopPeer()))
          && e.senderLocalIp != null) {
        prep.setNextHopIp(e.senderLocalIp);
      }
      base = prep.build();
    }
    if (ownerCfg == null || rmName == null) {
      return base;
    }
    String owner = ownerCfg.getHostname();
    if (plan.isPrefixPrependedPermit(owner, rmName, prefix)) {
      SymbolicRouteState.Builder out =
          base.toBuilder().setSymbolic(true).setBackingConcreteRoute(null);
      applyDirectiveKnobs(out, base, e, dir, isExport, edgeOverwroteMed, edgeOverwroteLp, ek);
      return out.build();
    }

    // Build unified ordered clauses from either a newly created synthetic route-map OR an existing
    // Batfish RoutingPolicy merged with any inserted clauses (matching PolicyEditApplier where an
    // inserted clause at an existing seq replaces the base clause at that seq).
    Map<Integer, EffectiveClause> clausesBySeq = new TreeMap<>();
    boolean isSyntheticRm = plan.hasSyntheticRouteMap(owner, rmName);
    if (isSyntheticRm) {
      for (SyntheticClause sc : plan.getSyntheticRouteMapClauses(owner, rmName)) {
        clausesBySeq.put(sc.seq, new EffectiveClause(sc));
      }
    } else {
      RoutingPolicy policy = ownerCfg.getRoutingPolicies().get(rmName);
      if (policy == null) {
        return SymbolicRouteState.absent(prefix);
      }
      for (ClauseView cv : PolicyEditApplier.extractClauses(policy)) {
        clausesBySeq.put(cv.seq, new EffectiveClause(cv));
      }
      for (SyntheticClause sc : plan.getInsertedClauses(owner, rmName)) {
        clausesBySeq.put(sc.seq, new EffectiveClause(sc));
      }
    }
    List<EffectiveClause> clauses = new ArrayList<>(clausesBySeq.values());

    Set<StandardCommunity> availableComms = new TreeSet<>(base.getConcreteCommunities());
    availableComms.addAll(base.getRequiredCommunities());
    availableComms.removeAll(base.getForbiddenCommunities());
    AsPath baseAsPath = base.toBatfishAsPath();

    List<BypassedClauseRecord> bypassed = new ArrayList<>();
    for (EffectiveClause cv : clauses) {
      if (plan.isClauseSkipped(owner, rmName, cv.seq)) {
        continue;
      }
      Map<String, String> rebinds = plan.getReboundObjects(owner, rmName, cv.seq);
      Set<StandardCommunity> matchedInClause = new TreeSet<>();
      boolean clauseMatched;
      if (cv.guardExpr != null) {
        clauseMatched =
            evalClauseGuardExpr(
                cv.guardExpr,
                ownerCfg,
                owner,
                rebinds,
                prefix,
                baseAsPath,
                base,
                availableComms,
                plan,
                matchedInClause);
      } else {
        clauseMatched =
            evalSyntheticClauseGuard(
                cv,
                ownerCfg,
                owner,
                rebinds,
                prefix,
                baseAsPath,
                base,
                availableComms,
                plan,
                matchedInClause);
      }
      LineAction effAction =
          plan.isClauseFlipped(owner, rmName, cv.seq)
              ? (cv.action == LineAction.PERMIT ? LineAction.DENY : LineAction.PERMIT)
              : cv.action;
      if (!clauseMatched) {
        boolean[] requiresExact = new boolean[] {false};
        Set<StandardCommunity> negComms =
            extractOverlayClauseExcludedCommunities(
                cv, ownerCfg, owner, rebinds, prefix, availableComms, plan, requiresExact);
        if (!negComms.isEmpty() || requiresExact[0]) {
          bypassed.add(new BypassedClauseRecord(cv, effAction, negComms, requiresExact[0]));
        }
        continue;
      }
      if (clauseMatched) {
        recordBypassedOverlayExclusions(
            bypassed,
            cv,
            effAction,
            owner,
            rmName,
            plan,
            excludedCommsByEdge,
            exactCommunityGuardEdges,
            SymbolicRepairPlan.edgeKey(e.vrf, e.sender, e.receiver, prefix));
        if (matchedCommsByEdge != null && !matchedInClause.isEmpty()) {
          matchedCommsByEdge
              .computeIfAbsent(
                  SymbolicRepairPlan.edgeKey(e.vrf, e.sender, e.receiver, prefix),
                  k -> new TreeSet<>())
              .addAll(matchedInClause);
        }
        if (effAction == LineAction.DENY) {
          return SymbolicRouteState.absent(prefix);
        }
        SymbolicRouteState.Builder out = base.toBuilder().setBackingConcreteRoute(null);
        if (isSyntheticRm) {
          out.setSymbolic(true);
        }
        Map<String, String> attrOv = plan.getClauseAttributeOverrides(owner, rmName, cv.seq);
        if (!attrOv.isEmpty()) {
          out.setSymbolic(true);
        }
        String prepOv = attrOv.get("aspathprepend");
        if (prepOv == null) {
          prepOv = attrOv.get("as_path_prepend");
        }
        if (prepOv != null) {
          String trimmed = prepOv.trim();
          if (!trimmed.isEmpty()) {
            String[] toks = trimmed.split("[,\\s]+");
            out.setAsPathLen(base.getAsPathLen().addConstant(toks.length));
            for (int i = toks.length - 1; i >= 0; i--) {
              out.prependAsPathAsn(Long.parseLong(toks[i]));
            }
          }
        } else if (!cv.prependAsns.isEmpty()) {
          out.setAsPathLen(base.getAsPathLen().addConstant(cv.prependAsns.size()));
          for (int i = cv.prependAsns.size() - 1; i >= 0; i--) {
            out.prependAsPathAsn(cv.prependAsns.get(i));
          }
        }
        String lpOv = attrOv.getOrDefault("localpref", attrOv.get("local_pref"));
        if (lpOv != null && !lpOv.isEmpty()) {
          out.setLocalPref(SymInt.concrete(Long.parseLong(lpOv)));
          if (edgeOverwroteLp != null) {
            edgeOverwroteLp.add(ek);
          }
        } else if (cv.localPref != null) {
          out.setLocalPref(SymInt.concrete(cv.localPref));
          if (edgeOverwroteLp != null) {
            edgeOverwroteLp.add(ek);
          }
        }
        String medOv = attrOv.getOrDefault("med", attrOv.get("metric"));
        if (medOv != null && !medOv.isEmpty()) {
          out.setMed(SymInt.concrete(Long.parseLong(medOv)));
          if (edgeOverwroteMed != null) {
            edgeOverwroteMed.add(ek);
          }
        } else if (cv.med != null) {
          out.setMed(SymInt.concrete(cv.med));
          if (edgeOverwroteMed != null) {
            edgeOverwroteMed.add(ek);
          }
        }
        applyClauseCommunityActions(ownerCfg, owner, cv, attrOv, availableComms, plan, out);
        applyDirectiveKnobs(out, base, e, dir, isExport, edgeOverwroteMed, edgeOverwroteLp, ek);
        return out.build();
      }
    }
    recordBypassedOverlayExclusions(
        bypassed,
        null,
        LineAction.DENY,
        owner,
        rmName,
        plan,
        excludedCommsByEdge,
        exactCommunityGuardEdges,
        SymbolicRepairPlan.edgeKey(e.vrf, e.sender, e.receiver, prefix));
    return SymbolicRouteState.absent(prefix);
  }

  private static Set<StandardCommunity> extractOverlayClauseExcludedCommunities(
      EffectiveClause cv,
      Configuration ownerCfg,
      String owner,
      Map<String, String> rebinds,
      Prefix prefix,
      Set<StandardCommunity> availableComms,
      SymbolicRepairPlan plan,
      boolean[] requiresExactOut) {
    Set<StandardCommunity> out = new TreeSet<>();
    if (cv.communityLists.isEmpty()) {
      return out;
    }
    // In IOS route-maps, multiple prefix-lists on a single match line are disjunctive; the clause
    // is statically dead for this prefix only when NONE of its prefix-lists match.
    if (!cv.prefixLists.isEmpty() && !(cv.guardExpr instanceof Disjunction)) {
      boolean anyPlMatched = false;
      for (String rawPl : cv.prefixLists) {
        String effPl = rebinds.getOrDefault(rawPl, rawPl);
        if (matchPrefixListOverlay(ownerCfg, owner, effPl, prefix, plan)) {
          anyPlMatched = true;
          break;
        }
      }
      if (!anyPlMatched) {
        return out;
      }
    }
    for (String rawCl : cv.communityLists) {
      String effCl = rebinds.getOrDefault(rawCl, rawCl);
      if (matchCommunityListOverlay(
          ownerCfg, owner, effCl, availableComms, false, plan, new TreeSet<>())) {
        continue;
      }
      CommunityList cl = ownerCfg.getCommunityLists().get(effCl);
      Set<StandardCommunity> extras = plan.getExtraCommunityListEntries(owner, effCl);
      out.addAll(
          CommunityPathConditionExtractor.extractTriggeringCommunitiesToExclude(
              cl, availableComms, extras));
      if (CommunityPathConditionExtractor.hasUnenumerablePermittingLine(cl)) {
        requiresExactOut[0] = true;
      }
    }
    return out;
  }

  private static void recordBypassedOverlayExclusions(
      List<BypassedClauseRecord> bypassed,
      @Nullable EffectiveClause matchedClause,
      LineAction matchedAction,
      String owner,
      String rmName,
      SymbolicRepairPlan plan,
      @Nullable Map<String, Set<StandardCommunity>> excludedCommsByEdge,
      @Nullable Set<String> exactCommunityGuardEdges,
      String edgeKey) {
    if (bypassed.isEmpty()) {
      return;
    }
    for (BypassedClauseRecord rec : bypassed) {
      if (matchedClause != null
          && matchedAction == LineAction.PERMIT
          && rec.effAction == LineAction.PERMIT
          && hasSameEffectiveClauseMutations(rec.clause, matchedClause, owner, rmName, plan)) {
        continue;
      }
      if (excludedCommsByEdge != null && !rec.excludedCommunities.isEmpty()) {
        excludedCommsByEdge
            .computeIfAbsent(edgeKey, k -> new TreeSet<>())
            .addAll(rec.excludedCommunities);
      }
      if (exactCommunityGuardEdges != null && rec.requiresExactCommunityGuard) {
        exactCommunityGuardEdges.add(edgeKey);
      }
    }
  }

  private static boolean hasSameEffectiveClauseMutations(
      EffectiveClause a, EffectiveClause b, String owner, String rmName, SymbolicRepairPlan plan) {
    Map<String, String> ovA = plan.getClauseAttributeOverrides(owner, rmName, a.seq);
    Map<String, String> ovB = plan.getClauseAttributeOverrides(owner, rmName, b.seq);
    if (!ovA.equals(ovB)) {
      return false;
    }
    return a.prependAsns.equals(b.prependAsns)
        && Objects.equals(a.localPref, b.localPref)
        && Objects.equals(a.med, b.med)
        && a.setCommunities.equals(b.setCommunities)
        && a.addCommunities.equals(b.addCommunities)
        && a.deleteCommunities.equals(b.deleteCommunities)
        && a.deleteCommunityLists.equals(b.deleteCommunityLists)
        && a.deleteAllCommunities == b.deleteAllCommunities;
  }

  private static boolean evalClauseGuardExpr(
      BooleanExpr expr,
      Configuration ownerCfg,
      String owner,
      Map<String, String> rebinds,
      Prefix prefix,
      AsPath baseAsPath,
      SymbolicRouteState base,
      Set<StandardCommunity> availableComms,
      SymbolicRepairPlan plan,
      Set<StandardCommunity> matchedInClause) {
    if (expr.equals(BooleanExprs.TRUE)) {
      return true;
    }
    if (expr.equals(BooleanExprs.FALSE)) {
      return false;
    }
    if (expr instanceof Conjunction) {
      for (BooleanExpr c : ((Conjunction) expr).getConjuncts()) {
        if (!evalClauseGuardExpr(
            c,
            ownerCfg,
            owner,
            rebinds,
            prefix,
            baseAsPath,
            base,
            availableComms,
            plan,
            matchedInClause)) {
          return false;
        }
      }
      return true;
    }
    if (expr instanceof Disjunction) {
      for (BooleanExpr d : ((Disjunction) expr).getDisjuncts()) {
        if (evalClauseGuardExpr(
            d,
            ownerCfg,
            owner,
            rebinds,
            prefix,
            baseAsPath,
            base,
            availableComms,
            plan,
            matchedInClause)) {
          return true;
        }
      }
      return false;
    }
    if (expr instanceof Not) {
      return !evalClauseGuardExpr(
          ((Not) expr).getExpr(),
          ownerCfg,
          owner,
          rebinds,
          prefix,
          baseAsPath,
          base,
          availableComms,
          plan,
          new TreeSet<>());
    }
    if (expr instanceof WithEnvironmentExpr) {
      return evalClauseGuardExpr(
          ((WithEnvironmentExpr) expr).getExpr(),
          ownerCfg,
          owner,
          rebinds,
          prefix,
          baseAsPath,
          base,
          availableComms,
          plan,
          matchedInClause);
    }
    if (expr instanceof MatchPrefixSet) {
      MatchPrefixSet mps = (MatchPrefixSet) expr;
      if (mps.getPrefixSet() instanceof NamedPrefixSet) {
        String rawPl = ((NamedPrefixSet) mps.getPrefixSet()).getName();
        return matchPrefixListOverlay(
            ownerCfg, owner, rebinds.getOrDefault(rawPl, rawPl), prefix, plan);
      }
      Environment env = buildPolicyProbeEnv(ownerCfg, prefix, baseAsPath, base, availableComms);
      return expr.evaluate(env).getBooleanValue();
    }
    if (expr instanceof MatchCommunitySet) {
      MatchCommunitySet mcs = (MatchCommunitySet) expr;
      if (mcs.getExpr() instanceof NamedCommunitySet) {
        String rawCl = ((NamedCommunitySet) mcs.getExpr()).getName();
        return matchCommunityListOverlay(
            ownerCfg,
            owner,
            rebinds.getOrDefault(rawCl, rawCl),
            availableComms,
            base.isCommunitiesSymbolic(),
            plan,
            matchedInClause);
      }
      Environment env = buildPolicyProbeEnv(ownerCfg, prefix, baseAsPath, base, availableComms);
      return expr.evaluate(env).getBooleanValue();
    }
    if (expr instanceof MatchAsPath) {
      AsPathSetExpr apExpr = ((MatchAsPath) expr).getExpr();
      if (apExpr instanceof NamedAsPathSet) {
        String rawApl = ((NamedAsPathSet) apExpr).getName();
        String effApl = rebinds.getOrDefault(rawApl, rawApl);
        AsPathAccessList list = ownerCfg.getAsPathAccessLists().get(effApl);
        return list != null && list.permits(baseAsPath);
      }
      if (apExpr != null) {
        Environment env = buildPolicyProbeEnv(ownerCfg, prefix, baseAsPath, base, availableComms);
        return apExpr.matches(env);
      }
      return false;
    }
    Environment env = buildPolicyProbeEnv(ownerCfg, prefix, baseAsPath, base, availableComms);
    return expr.evaluate(env).getBooleanValue();
  }

  private static boolean evalSyntheticClauseGuard(
      EffectiveClause cv,
      Configuration ownerCfg,
      String owner,
      Map<String, String> rebinds,
      Prefix prefix,
      AsPath baseAsPath,
      SymbolicRouteState base,
      Set<StandardCommunity> availableComms,
      SymbolicRepairPlan plan,
      Set<StandardCommunity> matchedInClause) {
    if (!cv.prefixLists.isEmpty()) {
      boolean anyPl = false;
      for (String rawPl : cv.prefixLists) {
        if (matchPrefixListOverlay(
            ownerCfg, owner, rebinds.getOrDefault(rawPl, rawPl), prefix, plan)) {
          anyPl = true;
          break;
        }
      }
      if (!anyPl) {
        return false;
      }
    }
    if (!cv.asPathLists.isEmpty()) {
      boolean anyApl = false;
      for (String rawApl : cv.asPathLists) {
        String effApl = rebinds.getOrDefault(rawApl, rawApl);
        AsPathAccessList list = ownerCfg.getAsPathAccessLists().get(effApl);
        if (list != null && list.permits(baseAsPath)) {
          anyApl = true;
          break;
        }
      }
      if (!anyApl) {
        return false;
      }
    }
    if (!cv.communityLists.isEmpty()) {
      boolean anyCl = false;
      for (String rawCl : cv.communityLists) {
        if (matchCommunityListOverlay(
            ownerCfg,
            owner,
            rebinds.getOrDefault(rawCl, rawCl),
            availableComms,
            base.isCommunitiesSymbolic(),
            plan,
            matchedInClause)) {
          anyCl = true;
        }
      }
      if (!anyCl) {
        return false;
      }
    }
    return true;
  }

  private static boolean matchPrefixListOverlay(
      Configuration ownerCfg, String owner, String effPl, Prefix prefix, SymbolicRepairPlan plan) {
    List<RouteFilterLine> effectiveLines = new ArrayList<>();
    if (plan.hasSyntheticPrefixList(owner, effPl)) {
      effectiveLines.addAll(plan.getSyntheticPrefixListLines(owner, effPl));
    } else {
      RouteFilterList baseRfl = ownerCfg.getRouteFilterLists().get(effPl);
      if (baseRfl != null) {
        effectiveLines.addAll(baseRfl.getLines());
      }
      effectiveLines.addAll(plan.getAddedPrefixListLines(owner, effPl));
    }
    for (RouteFilterLine line : effectiveLines) {
      if (line.getIpWildcard().toPrefix().containsPrefix(prefix)
          && line.getLengthRange().includes(prefix.getPrefixLength())) {
        return line.getAction() == LineAction.PERMIT;
      }
    }
    return false;
  }

  private static boolean matchCommunityListOverlay(
      Configuration ownerCfg,
      String owner,
      String effCl,
      Set<StandardCommunity> availableComms,
      boolean communitiesSymbolic,
      SymbolicRepairPlan plan,
      Set<StandardCommunity> matchedInClause) {
    CommunityList cl = ownerCfg.getCommunityLists().get(effCl);
    boolean syntheticOnly = plan.hasSyntheticCommunityList(owner, effCl);
    List<SymbolicCommunityLine> overlayLines =
        syntheticOnly
            ? plan.getSyntheticCommunityListLines(owner, effCl)
            : plan.getAddedCommunityListLines(owner, effCl);
    Set<org.batfish.datamodel.bgp.community.Community> candidateSet = new HashSet<>(availableComms);
    if (!syntheticOnly && cl != null) {
      for (org.batfish.datamodel.CommunityListLine line : cl.getLines()) {
        if (line.getMatchCondition().matchCommunities(null, candidateSet)) {
          if (line.getAction() == LineAction.PERMIT) {
            CommunityPathConditionExtractor.extractPositiveLineWitnesses(
                line.getMatchCondition(), availableComms, matchedInClause);
            return true;
          }
          return communitiesSymbolic;
        }
      }
    }
    for (SymbolicCommunityLine ovLine : overlayLines) {
      if (availableComms.contains(ovLine.community)) {
        if (ovLine.action == LineAction.PERMIT) {
          matchedInClause.add(ovLine.community);
          return true;
        }
        return communitiesSymbolic;
      }
    }
    return communitiesSymbolic;
  }

  private static Environment buildPolicyProbeEnv(
      Configuration ownerCfg,
      Prefix prefix,
      AsPath baseAsPath,
      SymbolicRouteState base,
      Set<StandardCommunity> availableComms) {
    Bgpv4Route probe =
        Bgpv4Route.testBuilder()
            .setNetwork(prefix)
            .setOriginType(base.getOriginType())
            .setOriginatorIp(Ip.ZERO)
            .setProtocol(RoutingProtocol.BGP)
            .setReceivedFromIp(Ip.ZERO)
            .setNextHopIp(Ip.ZERO)
            .setAsPath(baseAsPath)
            .setLocalPreference(base.getLocalPref().getConstant())
            .setMetric(base.getMed().getConstant())
            .setCommunities(availableComms)
            .build();
    return Environment.builder(ownerCfg)
        .setOriginalRoute(probe)
        .setDirection(Environment.Direction.OUT)
        .build();
  }

  private static void applyClauseCommunityActions(
      Configuration ownerCfg,
      String owner,
      EffectiveClause cv,
      Map<String, String> attrOv,
      Set<StandardCommunity> availableComms,
      SymbolicRepairPlan plan,
      SymbolicRouteState.Builder out) {
    Set<StandardCommunity> nextComms = new TreeSet<>(availableComms);
    boolean mutated = false;
    if (cv.deleteAllCommunities
        || "true".equalsIgnoreCase(attrOv.get("deleteallcommunities"))
        || "none".equalsIgnoreCase(attrOv.get("setcommunity"))) {
      nextComms.clear();
      mutated = true;
    }
    String setCommOv = attrOv.get("setcommunity");
    if (setCommOv != null && !setCommOv.isEmpty() && !"none".equalsIgnoreCase(setCommOv)) {
      nextComms.clear();
      for (String s : setCommOv.split(",")) {
        if (!s.trim().isEmpty()) {
          nextComms.add(StandardCommunity.parse(s.trim()));
        }
      }
      mutated = true;
    } else if (!cv.setCommunities.isEmpty()) {
      nextComms.clear();
      for (String s : cv.setCommunities) {
        nextComms.add(StandardCommunity.parse(s));
      }
      mutated = true;
    }
    for (String s : cv.addCommunities) {
      nextComms.add(StandardCommunity.parse(s));
      mutated = true;
    }
    String addCommOv = attrOv.get("addcommunity");
    if (addCommOv != null && !addCommOv.isEmpty()) {
      for (String s : addCommOv.split(",")) {
        if (!s.trim().isEmpty()) {
          nextComms.add(StandardCommunity.parse(s.trim()));
        }
      }
      mutated = true;
    }
    for (String s : cv.deleteCommunities) {
      StandardCommunity c = StandardCommunity.parse(s);
      nextComms.remove(c);
      out.addForbiddenCommunity(c);
      mutated = true;
    }
    String delCommOv = attrOv.get("deletecommunity");
    if (delCommOv != null && !delCommOv.isEmpty()) {
      for (String s : delCommOv.split(",")) {
        if (!s.trim().isEmpty()) {
          StandardCommunity c = StandardCommunity.parse(s.trim());
          nextComms.remove(c);
          out.addForbiddenCommunity(c);
        }
      }
      mutated = true;
    }
    List<String> delLists = new ArrayList<>(cv.deleteCommunityLists);
    String delClOv = attrOv.get("deletecommunitylist");
    if (delClOv != null && !delClOv.isEmpty()) {
      for (String tok : delClOv.split(",")) {
        if (!tok.trim().isEmpty()) {
          delLists.add(tok.trim());
        }
      }
    }
    for (String clName : delLists) {
      CommunityList cl = ownerCfg.getCommunityLists().get(clName);
      boolean syntheticOnly = plan.hasSyntheticCommunityList(owner, clName);
      List<StandardCommunity> toRemove = new ArrayList<>();
      for (StandardCommunity c : nextComms) {
        if (plan.isCommunityAddedToCommunityList(owner, clName, c)
            || (!syntheticOnly
                && cl != null
                && cl.matchCommunities(null, Collections.singleton(c)))) {
          toRemove.add(c);
        }
      }
      for (StandardCommunity c : toRemove) {
        nextComms.remove(c);
        out.addForbiddenCommunity(c);
        mutated = true;
      }
    }
    if (mutated) {
      out.setConcreteCommunities(nextComms);
    }
  }

  @Nullable
  private static SymbolicRouteState resolveUnderlayLpm(
      String device, String vrf, Ip ip, Map<String, SymbolicRouteState> underlayBest) {
    SymbolicRouteState best = null;
    int bestLen = -1;
    String prefixHead = device + "|" + vrf + "|";
    for (Map.Entry<String, SymbolicRouteState> e : underlayBest.entrySet()) {
      if (!e.getKey().startsWith(prefixHead)) {
        continue;
      }
      SymbolicRouteState r = e.getValue();
      if (!r.isReachableCandidate()) {
        continue;
      }
      if (r.getPrefix().containsIp(ip) && r.getPrefix().getPrefixLength() > bestLen) {
        best = r;
        bestLen = r.getPrefix().getPrefixLength();
      }
    }
    return best;
  }

  @Nullable
  private static SymbolicRouteState selectNodeBest(
      @Nullable SymbolicRouteState underlayCand,
      @Nullable SymbolicRouteState localBgpCand,
      Map<String, SymbolicRouteState> peerCands,
      @Nullable NodeSelectionDirective sel,
      boolean multipathEbgp,
      boolean multipathIbgp,
      boolean bgpLocalized,
      @Nullable SortedSet<String> outSelectedPeers,
      @Nullable List<SymbolicRouteState> outWinners) {
    if (sel != null && sel.mode == SelectionMode.REQUIRE_ABSENT) {
      // Check whether any unblocked route exists; if so keep it so isolation violation is caught.
      List<SymbolicRouteState> all = collectAllCandidates(underlayCand, localBgpCand, peerCands);
      if (all.isEmpty()) {
        return null;
      }
      return pickDeterministicBest(all, multipathEbgp, multipathIbgp, outSelectedPeers, outWinners);
    }

    if (sel != null && sel.mode == SelectionMode.PREFER_PEERS && !sel.preferredPeers.isEmpty()) {
      List<SymbolicRouteState> chosen = new ArrayList<>();
      for (String p : sel.preferredPeers) {
        SymbolicRouteState c = peerCands.get(p);
        if (c != null && c.isReachableCandidate()) {
          chosen.add(c);
        }
      }
      if (!chosen.isEmpty()) {
        boolean ecmpAllowed =
            chosen.size() <= 1
                || isMultipathAllowedForRoutes(chosen, multipathEbgp, multipathIbgp, bgpLocalized);
        if (ecmpAllowed) {
          if (outSelectedPeers != null) {
            for (SymbolicRouteState c : chosen) {
              if (c.getNextHopPeer() != null) {
                outSelectedPeers.add(c.getNextHopPeer());
              }
            }
          }
          if (outWinners != null) {
            outWinners.addAll(chosen);
          }
          return chosen.get(0);
        }
      }
    }

    List<SymbolicRouteState> all = collectAllCandidates(underlayCand, localBgpCand, peerCands);
    if (sel != null && !sel.forbiddenPeers.isEmpty()) {
      List<SymbolicRouteState> filtered = new ArrayList<>();
      for (SymbolicRouteState c : all) {
        if (c.getNextHopPeer() == null || !sel.forbiddenPeers.contains(c.getNextHopPeer())) {
          filtered.add(c);
        }
      }
      if (!filtered.isEmpty()) {
        all = filtered;
      }
    }
    if (all.isEmpty()) {
      return null;
    }
    return pickDeterministicBest(all, multipathEbgp, multipathIbgp, outSelectedPeers, outWinners);
  }

  private static boolean isMultipathAllowedForRoutes(
      List<SymbolicRouteState> routes,
      boolean multipathEbgp,
      boolean multipathIbgp,
      boolean bgpLocalized) {
    if (bgpLocalized) {
      return true;
    }
    boolean hasEbgp = false;
    boolean hasIbgp = false;
    for (SymbolicRouteState r : routes) {
      if (r.getProtocol() == RoutingProtocol.BGP) {
        hasEbgp = true;
      } else if (r.getProtocol() == RoutingProtocol.IBGP) {
        hasIbgp = true;
      }
    }
    if (hasEbgp && hasIbgp) {
      return multipathEbgp && multipathIbgp;
    }
    if (hasEbgp) {
      return multipathEbgp;
    }
    if (hasIbgp) {
      return multipathIbgp;
    }
    return true;
  }

  private static List<SymbolicRouteState> collectAllCandidates(
      @Nullable SymbolicRouteState underlayCand,
      @Nullable SymbolicRouteState localBgpCand,
      Map<String, SymbolicRouteState> peerCands) {
    List<SymbolicRouteState> all = new ArrayList<>();
    if (underlayCand != null && underlayCand.isReachableCandidate()) {
      all.add(underlayCand);
    }
    if (localBgpCand != null && localBgpCand.isReachableCandidate()) {
      all.add(localBgpCand);
    }
    for (SymbolicRouteState c : peerCands.values()) {
      if (c.isReachableCandidate()) {
        all.add(c);
      }
    }
    return all;
  }

  @Nullable
  private static SymbolicRouteState pickDeterministicBest(
      List<SymbolicRouteState> candidates,
      boolean multipathEbgp,
      boolean multipathIbgp,
      @Nullable SortedSet<String> outPeers,
      @Nullable List<SymbolicRouteState> outWinners) {
    if (candidates.isEmpty()) {
      return null;
    }
    List<SymbolicRouteState> winners = new ArrayList<>();
    for (SymbolicRouteState cand : candidates) {
      boolean dominated = false;
      for (SymbolicRouteState other : candidates) {
        if (cand == other) {
          continue;
        }
        if (SymbolicRouteState.comparePreferenceDeterministic(
                other, cand, multipathEbgp, multipathIbgp)
            < 0) {
          dominated = true;
          break;
        }
      }
      if (!dominated) {
        winners.add(cand);
      }
    }
    if (winners.isEmpty()) {
      winners.add(candidates.get(0));
    }
    if (outPeers != null) {
      for (SymbolicRouteState w : winners) {
        if (w.getNextHopPeer() != null) {
          outPeers.add(w.getNextHopPeer());
        }
      }
    }
    if (outWinners != null) {
      outWinners.addAll(winners);
    }
    return winners.get(0);
  }

  private static void auditNodeSelectionFeasibility(
      String dev,
      String vrf,
      Prefix prefix,
      NodeSelectionDirective sel,
      boolean multipathEbgp,
      boolean multipathIbgp,
      boolean bgpLocalized,
      @Nullable SymbolicRouteState underlayCand,
      @Nullable SymbolicRouteState localBgpCand,
      Map<String, SymbolicRouteState> peerCands,
      @Nullable SymbolicRouteState converged,
      List<String> ibgpUnresolvable,
      List<SymbolicConstraint> intentNumericGoals,
      List<String> conflicts) {
    if (sel.mode == SelectionMode.REQUIRE_ABSENT) {
      if (sel.ribAbsenceRequired && converged != null && converged.isReachableCandidate()) {
        conflicts.add(
            "Isolation infeasible on "
                + dev
                + "|"
                + vrf
                + " for "
                + prefix
                + ": unblocked "
                + converged.getProtocol()
                + " route via "
                + converged.getNextHopPeer());
      }
      return;
    }
    if (sel.mode == SelectionMode.REQUIRE_PRESENT) {
      if (converged == null || !converged.isReachableCandidate()) {
        if (!ibgpUnresolvable.isEmpty()) {
          conflicts.addAll(ibgpUnresolvable);
        } else {
          conflicts.add(
              "Reachability infeasible on "
                  + dev
                  + "|"
                  + vrf
                  + " for "
                  + prefix
                  + ": no usable route after symbolic propagation");
        }
      }
      return;
    }
    if (sel.mode == SelectionMode.PREFER_PEERS) {
      List<SymbolicConstraint> combinedNumericGoals = new ArrayList<>(sel.attributeConstraints);
      combinedNumericGoals.addAll(intentNumericGoals);
      List<SymbolicRouteState> all = collectAllCandidates(underlayCand, localBgpCand, peerCands);
      List<SymbolicRouteState> chosenList = new ArrayList<>();
      for (String pref : sel.preferredPeers) {
        SymbolicRouteState chosen = peerCands.get(pref);
        if (chosen == null || !chosen.isReachableCandidate()) {
          if (!ibgpUnresolvable.isEmpty()) {
            conflicts.addAll(ibgpUnresolvable);
          }
          conflicts.add(
              "Preferred peer "
                  + pref
                  + " has no usable route on "
                  + dev
                  + "|"
                  + vrf
                  + " for "
                  + prefix);
          continue;
        }
        SymbolicRouteState narrowedChosen =
            narrowRouteByNumericGoals(chosen, combinedNumericGoals);
        if (narrowedChosen == null) {
          conflicts.add(
              "Numeric goal constraints on "
                  + dev
                  + "|"
                  + vrf
                  + " for "
                  + prefix
                  + " have no joint witness on preferred peer "
                  + pref);
          continue;
        }
        chosenList.add(narrowedChosen);
        for (SymbolicRouteState comp : all) {
          if (comp == chosen) {
            continue;
          }
          boolean compIsPreferred =
              comp.getNextHopPeer() != null && sel.preferredPeers.contains(comp.getNextHopPeer());
          SymbolicRouteState effectiveComp =
              compIsPreferred ? narrowRouteByNumericGoals(comp, combinedNumericGoals) : comp;
          if (effectiveComp == null) {
            conflicts.add(
                "ECMP tie infeasible on "
                    + dev
                    + "|"
                    + vrf
                    + " for "
                    + prefix
                    + " between "
                    + pref
                    + " and "
                    + comp.getNextHopPeer());
            continue;
          }
          if (!compIsPreferred && !SymbolicRouteState.canWinOrTie(narrowedChosen, comp, false)) {
            conflicts.add(
                "Preferred peer "
                    + pref
                    + " on "
                    + dev
                    + "|"
                    + vrf
                    + " for "
                    + prefix
                    + " cannot beat competitor "
                    + comp.getNextHopPeer()
                    + " ("
                    + comp
                    + ")");
          } else if (compIsPreferred
              && !SymbolicRouteState.canWinOrTie(narrowedChosen, effectiveComp, true)) {
            conflicts.add(
                "ECMP tie infeasible on "
                    + dev
                    + "|"
                    + vrf
                    + " for "
                    + prefix
                    + " between "
                    + pref
                    + " and "
                    + comp.getNextHopPeer());
          }
        }
      }
      if (sel.preferredPeers.size() > 1
          && chosenList.size() > 1
          && !isMultipathAllowedForRoutes(chosenList, multipathEbgp, multipathIbgp, bgpLocalized)) {
        conflicts.add(
            "ECMP infeasible on fixed single-path BGP process "
                + dev
                + "|"
                + vrf
                + " for "
                + prefix
                + " across peers "
                + sel.preferredPeers);
      }
    }
  }

  /**
   * Intersects {@code route}'s numeric {@link SymInt} domains with all constant numeric goal
   * constraints so preference dominance and exact/bounded numeric goals must share one witness.
   * Returns {@code null} if any field's intersected domain becomes empty.
   */
  @Nullable
  private static SymbolicRouteState narrowRouteByNumericGoals(
      SymbolicRouteState route, List<SymbolicConstraint> goals) {
    if (goals.isEmpty()) {
      return route;
    }
    Map<RouteField, List<SymbolicConstraint>> byField = new LinkedHashMap<>();
    for (SymbolicConstraint g : goals) {
      if (g.getLhs().getStage() == ObservationStage.BEST_ROUTE
          && isNumericBestRouteField(g.getLhs().getField())
          && g.getRhs().getKind() == ConstraintValue.Kind.LONG) {
        byField.computeIfAbsent(g.getLhs().getField(), k -> new ArrayList<>()).add(g);
      }
    }
    if (byField.isEmpty()) {
      return route;
    }
    SymbolicRouteState.Builder b = route.toBuilder();
    boolean changed = false;
    for (Map.Entry<RouteField, List<SymbolicConstraint>> e : byField.entrySet()) {
      RouteField f = e.getKey();
      SymInt base = extractNumericField(route, f);
      if (base == null) {
        return null;
      }
      if (!isJointNumericGroupSatisfiable(base, e.getValue())) {
        return null;
      }
      long lo = base.getMinValue();
      long hi = base.getMaxValue();
      for (SymbolicConstraint c : e.getValue()) {
        Long v = c.getRhs().getLongValue();
        if (v == null) {
          continue;
        }
        switch (c.getOp()) {
          case EQ:
            lo = Math.max(lo, v);
            hi = Math.min(hi, v);
            break;
          case GE:
            lo = Math.max(lo, v);
            break;
          case GT:
            lo = Math.max(lo, v == Long.MAX_VALUE ? Long.MAX_VALUE : v + 1L);
            break;
          case LE:
            hi = Math.min(hi, v);
            break;
          case LT:
            hi = Math.min(hi, v == Long.MIN_VALUE ? Long.MIN_VALUE : v - 1L);
            break;
          default:
            break;
        }
      }
      if (lo > hi) {
        return null;
      }
      SymInt narrowed = base.clampBounds(lo, hi);
      if (!narrowed.equals(base)) {
        changed = true;
        switch (f) {
          case LOCAL_PREF:
            b.setLocalPref(narrowed);
            break;
          case AS_PATH_LEN:
            b.setAsPathLen(narrowed);
            break;
          case MED:
            b.setMed(narrowed);
            break;
          case METRIC:
            if (route.isBgpProtocol()) {
              b.setMed(narrowed);
            } else {
              b.setIgpMetric(narrowed);
            }
            break;
          case ADMIN_DISTANCE:
            b.setAdminDistance(narrowed);
            break;
          default:
            break;
        }
      }
    }
    return changed ? b.build() : route;
  }

  // ==================== Phase 3: Data-Plane Forwarding & ACLs ====================

  private static Map<String, Map<String, SortedSet<String>>> buildSymbolicForwardingGraphs(
      SimulationSnapshot snap,
      SymbolicRepairPlan plan,
      Set<String> activeVrfs,
      Set<Prefix> targetPrefixes,
      Map<String, SymbolicRouteState> convergedRoutes,
      Map<String, SortedSet<String>> selectedNextHops,
      Map<String, Map<String, SymbolicRouteState>> importedByNode,
      Map<String, SymbolicRouteState> underlayBest,
      Map<String, SortedSet<String>> underlayNextHops,
      List<ForwardingRow> permittedForwardingRows,
      List<ForwardingRow> aclBlockedRows,
      List<String> conflicts) {
    Map<String, Map<String, SortedSet<String>>> graphs = new LinkedHashMap<>();
    for (String vrf : activeVrfs) {
      for (Prefix p : targetPrefixes) {
        String gk = vrf + "|" + p;
        Map<String, SortedSet<String>> adj = new TreeMap<>();
        for (String dev : snap.getConfigurations().keySet()) {
          String nk = SymbolicRepairPlan.nodeKey(dev, vrf, p);
          SymbolicRouteState best = convergedRoutes.get(nk);
          if (best == null || !best.isReachableCandidate()) {
            continue;
          }
          if (best.getProtocol() == RoutingProtocol.CONNECTED
              || best.getProtocol() == RoutingProtocol.LOCAL) {
            adj.computeIfAbsent(dev, k -> new TreeSet<>());
            permittedForwardingRows.add(new ForwardingRow(dev, vrf, p, "accepted", null, null));
            continue;
          }
          SortedSet<String> logicalPeers = selectedNextHops.getOrDefault(nk, new TreeSet<>());
          Map<String, Set<Ip>> hopNextHopIps = new LinkedHashMap<>();
          Map<String, SymbolicRouteState> peerCands =
              importedByNode.getOrDefault(nk, Collections.emptyMap());
          // For iBGP routes (including multi-peer iBGP ECMP), resolve EACH co-selected peer's
          // NEXT_HOP IP through the underlay instead of only the single representative `best`.
          boolean resolvedViaNextHopIp = false;
          if (best.getProtocol() == RoutingProtocol.IBGP) {
            List<Ip> nextHopIps = new ArrayList<>();
            for (String lp : logicalPeers) {
              SymbolicRouteState peerRoute = peerCands.get(lp);
              if (peerRoute != null && peerRoute.getNextHopIp() != null) {
                nextHopIps.add(peerRoute.getNextHopIp());
              }
            }
            if (nextHopIps.isEmpty() && best.getNextHopIp() != null) {
              nextHopIps.add(best.getNextHopIp());
            }
            for (Ip nhIp : nextHopIps) {
              SymbolicRouteState uNh = resolveUnderlayLpm(dev, vrf, nhIp, underlayBest);
              if (uNh == null) {
                continue;
              }
              if (uNh.getProtocol() == RoutingProtocol.CONNECTED) {
                String directPeer = resolvePeerForIp(snap, dev, vrf, nhIp);
                if (directPeer != null) {
                  hopNextHopIps.computeIfAbsent(directPeer, k -> new LinkedHashSet<>()).add(nhIp);
                  resolvedViaNextHopIp = true;
                }
              } else {
                SortedSet<String> uPeers =
                    underlayNextHops.get(SymbolicRepairPlan.nodeKey(dev, vrf, uNh.getPrefix()));
                if (uPeers != null && !uPeers.isEmpty()) {
                  for (String up : uPeers) {
                    hopNextHopIps.computeIfAbsent(up, k -> new LinkedHashSet<>());
                  }
                  resolvedViaNextHopIp = true;
                }
              }
            }
          }
          if (!resolvedViaNextHopIp) {
            for (String lp : logicalPeers) {
              SymbolicRouteState peerRoute = peerCands.get(lp);
              Ip candNhIp = peerRoute != null ? peerRoute.getNextHopIp() : best.getNextHopIp();
              if (hasDirectL3Edge(snap, dev, lp, vrf)) {
                Set<Ip> ips = hopNextHopIps.computeIfAbsent(lp, k -> new LinkedHashSet<>());
                if (candNhIp != null && !Ip.AUTO.equals(candNhIp) && !Ip.ZERO.equals(candNhIp)) {
                  ips.add(candNhIp);
                }
              } else if (candNhIp != null) {
                SymbolicRouteState uNh = resolveUnderlayLpm(dev, vrf, candNhIp, underlayBest);
                if (uNh != null) {
                  SortedSet<String> uPeers =
                      underlayNextHops.get(SymbolicRepairPlan.nodeKey(dev, vrf, uNh.getPrefix()));
                  if (uPeers != null) {
                    for (String up : uPeers) {
                      hopNextHopIps.computeIfAbsent(up, k -> new LinkedHashSet<>());
                    }
                  }
                }
              }
            }
          }
          SortedSet<String> permittedHops = new TreeSet<>();
          for (Map.Entry<String, Set<Ip>> he : hopNextHopIps.entrySet()) {
            String hop = he.getKey();
            if (isHopPermittedByAcl(
                snap,
                plan,
                dev,
                hop,
                he.getValue(),
                vrf,
                p,
                permittedForwardingRows,
                aclBlockedRows,
                conflicts)) {
              permittedHops.add(hop);
            }
          }
          adj.put(dev, permittedHops);
        }
        graphs.put(gk, adj);
      }
    }
    return graphs;
  }

  private static boolean isHopPermittedByAcl(
      SimulationSnapshot snap,
      SymbolicRepairPlan plan,
      String src,
      String dst,
      Set<Ip> selectedNextHopIps,
      String vrf,
      Prefix prefix,
      List<ForwardingRow> permittedForwardingRows,
      List<ForwardingRow> aclBlockedRows,
      List<String> conflicts) {
    Configuration srcCfg = snap.getConfigurations().get(src);
    Configuration dstCfg = snap.getConfigurations().get(dst);
    if (srcCfg == null || dstCfg == null) {
      return false;
    }
    List<Edge> allEdges = new ArrayList<>();
    List<Edge> ipMatchedEdges = new ArrayList<>();
    for (Edge e : snap.getLayer3Topology().getEdges()) {
      if (!e.getNode1().equals(src) || !e.getNode2().equals(dst)) {
        continue;
      }
      Interface outIface = srcCfg.getAllInterfaces().get(e.getInt1());
      Interface inIface = dstCfg.getAllInterfaces().get(e.getInt2());
      if (outIface == null
          || inIface == null
          || !outIface.getActive()
          || !inIface.getActive()
          || !vrf.equals(vrfNameOf(outIface))) {
        continue;
      }
      allEdges.add(e);
      if (!selectedNextHopIps.isEmpty() && interfaceHasAnyIp(inIface, selectedNextHopIps)) {
        ipMatchedEdges.add(e);
      }
    }
    // When the selected route pins a specific peer interface IP on a parallel-link pair, evaluate
    // ONLY the selected physical link(s) so an unselected parallel link cannot bypass the ACL.
    List<Edge> activeEdges = ipMatchedEdges.isEmpty() ? allEdges : ipMatchedEdges;
    boolean anyPermitted = false;
    for (Edge e : activeEdges) {
      Interface outIface = srcCfg.getAllInterfaces().get(e.getInt1());
      Interface inIface = dstCfg.getAllInterfaces().get(e.getInt2());
      boolean outOk =
          evaluateInterfaceAcl(
              snap, srcCfg, outIface, outIface.getOutgoingFilter(), "out", vrf, prefix, plan,
              conflicts);
      boolean inOk =
          evaluateInterfaceAcl(
              snap, dstCfg, inIface, inIface.getIncomingFilter(), "in", vrf, prefix, plan,
              conflicts);
      Ip remoteIp =
          inIface.getConcreteAddress() == null ? null : inIface.getConcreteAddress().getIp();
      if (outOk && inOk) {
        anyPermitted = true;
        permittedForwardingRows.add(
            new ForwardingRow(src, vrf, prefix, "forwarded", outIface.getName(), remoteIp));
      } else {
        if (!outOk) {
          aclBlockedRows.add(
              new ForwardingRow(
                  src, vrf, prefix, "forwarded_blocked_out_acl", outIface.getName(), remoteIp));
        }
        if (!inOk) {
          aclBlockedRows.add(
              new ForwardingRow(
                  src, vrf, prefix, "forwarded_blocked_in_acl", outIface.getName(), remoteIp));
        }
      }
    }
    return anyPermitted;
  }

  private static boolean interfaceHasAnyIp(Interface iface, Set<Ip> targetIps) {
    for (ConcreteInterfaceAddress addr : iface.getAllConcreteAddresses()) {
      if (targetIps.contains(addr.getIp())) {
        return true;
      }
    }
    return false;
  }

  private static boolean evaluateInterfaceAcl(
      SimulationSnapshot snap,
      Configuration cfg,
      Interface iface,
      @Nullable IpAccessList baseAcl,
      String direction,
      String vrf,
      Prefix prefix,
      SymbolicRepairPlan plan,
      List<String> conflicts) {
    String dev = cfg.getHostname();
    Boolean ov = plan.getAclOverride(dev, vrf, iface.getName(), prefix);
    if (ov != null) {
      return ov;
    }

    // Resolve effective ACL name with interface attach/detach overlays.
    String effAclName;
    if (plan.hasIfaceAclBinding(dev, iface.getName(), direction)) {
      String bound = plan.getIfaceAclBinding(dev, iface.getName(), direction);
      if (bound == null || bound.isEmpty()) {
        return true;
      }
      effAclName = bound;
    } else if (baseAcl != null) {
      effAclName = baseAcl.getName();
    } else {
      return true;
    }

    // If fine-grained line-level ACL overlays exist, materialize a virtual overlaid IpAccessList
    // in memory (without mutating cfg) and filter with real Batfish ACL semantics (L3 + L4).
    boolean hasLineEdits = plan.hasAclLineEdits(dev, effAclName);
    IpAccessList resolvedAcl;
    Map<String, IpAccessList> aclsMap = cfg.getIpAccessLists();
    if (hasLineEdits) {
      resolvedAcl =
          buildOverlaidAcl(cfg, effAclName, plan.getAclLineEdits(dev, effAclName), conflicts);
      if (resolvedAcl == null) {
        return false;
      }
      Map<String, IpAccessList> copy = new LinkedHashMap<>(cfg.getIpAccessLists());
      copy.put(effAclName, resolvedAcl);
      aclsMap = copy;
    } else {
      // Pure coarse symbolic localization when no line-level edits or explicit interface bindings
      // were supplied (never let an outbound attach/detach free an untouched inbound ACL).
      boolean hasExplicitBinding = plan.hasAnyIfaceAclBinding(dev, iface.getName());
      if (plan.isLocalizedTarget(PolicySliceInspector.configKey(dev, "acl", effAclName))
          || (!hasExplicitBinding
              && plan.isLocalizedTarget(
                  PolicySliceInspector.configKey(dev, "iface_acl", iface.getName())))) {
        return true;
      }
      resolvedAcl = cfg.getIpAccessLists().get(effAclName);
      if (resolvedAcl == null) {
        return true;
      }
    }

    SymbolicFlowSpec spec = plan.getFlowSpec(prefix);
    if (spec != null) {
      Flow flow = buildAclProbeFlow(cfg, iface, prefix, null, spec);
      return resolvedAcl.filter(flow, iface.getName(), aclsMap, cfg.getIpSpaces()).getAction()
          == LineAction.PERMIT;
    }
    List<Ip> probes =
        BatfishSimulationAdapter.collectPrefixAclProbes(
            prefix, resolvedAcl, cfg.getIpSpaces(), snap.getIpOwners());
    for (Ip dstIp : probes) {
      Flow flow = buildAclProbeFlow(cfg, iface, prefix, dstIp, null);
      if (resolvedAcl.filter(flow, iface.getName(), aclsMap, cfg.getIpSpaces()).getAction()
          == LineAction.PERMIT) {
        return true;
      }
    }
    return false;
  }

  @Nullable
  private static IpAccessList buildOverlaidAcl(
      Configuration cfg, String aclName, List<SymbolicAclLineEdit> edits, List<String> conflicts) {
    IpAccessList existing = cfg.getIpAccessLists().get(aclName);
    List<AclLine> lines =
        existing == null ? new ArrayList<>() : new ArrayList<>(existing.getLines());
    for (SymbolicAclLineEdit edit : edits) {
      switch (edit.op) {
        case CREATE:
          if (existing == null) {
            lines.clear();
          }
          break;
        case ADD:
          {
            AclLineMatchExpr match =
                AclEditApplier.buildMatchExpr(
                    edit.srcPrefix, edit.dstPrefix, edit.ipProtocol, edit.srcPort, edit.dstPort);
            LineAction act = edit.action == null ? LineAction.PERMIT : edit.action;
            String name =
                edit.lineName != null ? edit.lineName : ("sym_" + act + "_" + lines.size());
            ExprAclLine line =
                ExprAclLine.builder().setAction(act).setMatchCondition(match).setName(name).build();
            if (edit.index != null) {
              if (edit.index < 0 || edit.index > lines.size()) {
                conflicts.add(
                    "Out-of-bounds ACL ADD index "
                        + edit.index
                        + " for "
                        + cfg.getHostname()
                        + "|"
                        + aclName
                        + " (size "
                        + lines.size()
                        + ")");
                return null;
              }
              lines.add(edit.index, line);
            } else {
              lines.add(line);
            }
            break;
          }
        case DELETE:
          if (edit.index == null || edit.index < 0 || edit.index >= lines.size()) {
            conflicts.add(
                "Out-of-bounds ACL DELETE index "
                    + edit.index
                    + " for "
                    + cfg.getHostname()
                    + "|"
                    + aclName
                    + " (size "
                    + lines.size()
                    + ")");
            return null;
          }
          lines.remove(edit.index.intValue());
          break;
        case FLIP:
          if (edit.index == null
              || edit.index < 0
              || edit.index >= lines.size()
              || !(lines.get(edit.index) instanceof ExprAclLine)) {
            conflicts.add(
                "Out-of-bounds or non-ExprAclLine ACL FLIP index "
                    + edit.index
                    + " for "
                    + cfg.getHostname()
                    + "|"
                    + aclName
                    + " (size "
                    + lines.size()
                    + ")");
            return null;
          }
          ExprAclLine cur = (ExprAclLine) lines.get(edit.index);
          LineAction flipped =
              cur.getAction() == LineAction.PERMIT ? LineAction.DENY : LineAction.PERMIT;
          lines.set(
              edit.index,
              ExprAclLine.builder()
                  .setAction(flipped)
                  .setMatchCondition(cur.getMatchCondition())
                  .setName(cur.getName())
                  .build());
          break;
        default:
          break;
      }
    }
    return IpAccessList.builder().setName(aclName).setLines(lines).build();
  }

  private static Flow buildAclProbeFlow(
      Configuration cfg,
      Interface iface,
      Prefix prefix,
      @Nullable Ip explicitDstIp,
      @Nullable SymbolicFlowSpec spec) {
    Ip srcIp =
        spec != null && spec.srcIp != null
            ? spec.srcIp
            : (iface.getConcreteAddress() == null ? Ip.ZERO : iface.getConcreteAddress().getIp());
    Ip dstIp =
        explicitDstIp != null
            ? explicitDstIp
            : (prefix.getPrefixLength() == 32
                ? prefix.getStartIp()
                : Ip.create(prefix.getStartIp().asLong() + 1L));
    Flow.Builder fb =
        Flow.builder()
            .setIngressNode(cfg.getHostname())
            .setIngressInterface(iface.getName())
            .setSrcIp(srcIp)
            .setDstIp(dstIp);
    if (spec != null) {
      if (spec.ipProtocol != null) {
        fb.setIpProtocol(spec.ipProtocol);
        if (spec.ipProtocol == IpProtocol.ICMP) {
          fb.setIcmpType(spec.icmpType != null ? spec.icmpType : 8);
          fb.setIcmpCode(spec.icmpCode != null ? spec.icmpCode : 0);
        }
      }
      if (spec.srcPort != null) {
        fb.setSrcPort(spec.srcPort);
      }
      if (spec.dstPort != null) {
        fb.setDstPort(spec.dstPort);
      }
    }
    return fb.build();
  }

  private static boolean evaluateIntentSymbolic(
      NetworkIntent intent,
      SimulationSnapshot snap,
      Map<String, SymbolicRouteState> convergedRoutes,
      Map<String, SortedSet<String>> selectedNextHops,
      Map<String, Map<String, SortedSet<String>>> forwardingByVrfPrefix,
      List<ForwardingRow> permittedForwardingRows,
      List<ForwardingRow> aclBlockedRows,
      Set<String> generatedOriginators,
      Set<Prefix> simulatedPrefixes,
      ConstraintEvaluator baseEval) {
    Map<String, List<SymbolicConstraint>> numericByRouteField = new LinkedHashMap<>();
    for (SymbolicConstraint g : intent.getGoalConstraints()) {
      for (Prefix p : g.getLhs().getTarget().getMembers()) {
        if (!simulatedPrefixes.contains(p)) {
          if (!baseEval.evaluate(g)) {
            return false;
          }
          continue;
        }
        if (!evaluateConstraintOnPrefix(
            g,
            p,
            snap,
            convergedRoutes,
            selectedNextHops,
            forwardingByVrfPrefix,
            permittedForwardingRows,
            aclBlockedRows,
            generatedOriginators,
            simulatedPrefixes,
            baseEval)) {
          return false;
        }
        if (isNumericBestRouteField(g.getLhs().getField())
            && g.getRhs().getKind() == ConstraintValue.Kind.LONG) {
          String fk =
              SymbolicRepairPlan.nodeKey(g.getLhs().getDevice(), g.getLhs().getVrf(), p)
                  + "|"
                  + g.getLhs().getField().name();
          numericByRouteField.computeIfAbsent(fk, k -> new ArrayList<>()).add(g);
        }
      }
    }
    // Joint satisfiability check across multiple numeric constraints on the same route field
    // (e.g. LOCAL_PREF <= 120 AND LOCAL_PREF >= 180 must share at least one concrete witness).
    for (Map.Entry<String, List<SymbolicConstraint>> entry : numericByRouteField.entrySet()) {
      List<SymbolicConstraint> group = entry.getValue();
      if (group.size() <= 1) {
        continue;
      }
      SymbolicConstraint first = group.get(0);
      Prefix p = first.getLhs().getTarget().getMembers().iterator().next();
      String nk =
          SymbolicRepairPlan.nodeKey(first.getLhs().getDevice(), first.getLhs().getVrf(), p);
      SymbolicRouteState route = convergedRoutes.get(nk);
      if (route == null || !route.isReachableCandidate()) {
        return false;
      }
      SymInt sym = extractNumericField(route, first.getLhs().getField());
      if (sym == null || !isJointNumericGroupSatisfiable(sym, group)) {
        return false;
      }
    }
    return true;
  }

  private static boolean isNumericBestRouteField(RouteField field) {
    return field == RouteField.LOCAL_PREF
        || field == RouteField.AS_PATH_LEN
        || field == RouteField.MED
        || field == RouteField.METRIC
        || field == RouteField.ADMIN_DISTANCE;
  }

  @Nullable
  private static SymInt extractNumericField(SymbolicRouteState route, RouteField field) {
    switch (field) {
      case LOCAL_PREF:
        return route.isBgpProtocol() ? route.getLocalPref() : null;
      case AS_PATH_LEN:
        return route.isBgpProtocol() ? route.getAsPathLen() : null;
      case MED:
        return route.isBgpProtocol() ? route.getMed() : null;
      case METRIC:
        return route.isBgpProtocol() ? route.getMed() : route.getIgpMetric();
      case ADMIN_DISTANCE:
        return route.getAdminDistance();
      default:
        return null;
    }
  }

  private static boolean isJointNumericGroupSatisfiable(
      SymInt domain, List<SymbolicConstraint> constraints) {
    long lo = domain.getMinValue();
    long hi = domain.getMaxValue();
    Set<Long> excluded = new HashSet<>();
    for (SymbolicConstraint c : constraints) {
      Long v = c.getRhs().getLongValue();
      if (v == null) {
        continue;
      }
      switch (c.getOp()) {
        case EQ:
          lo = Math.max(lo, v);
          hi = Math.min(hi, v);
          break;
        case LE:
          hi = Math.min(hi, v);
          break;
        case LT:
          if (v == Long.MIN_VALUE) {
            return false;
          }
          hi = Math.min(hi, v - 1L);
          break;
        case GE:
          lo = Math.max(lo, v);
          break;
        case GT:
          if (v == Long.MAX_VALUE) {
            return false;
          }
          lo = Math.max(lo, v + 1L);
          break;
        case NE:
          excluded.add(v);
          break;
        default:
          break;
      }
      if (lo > hi) {
        return false;
      }
    }
    // Check if there exists at least one witness in [lo, hi] \ excluded matching domain parity.
    long limit = Math.min(hi, lo + excluded.size() + 4L);
    for (long cand = lo; cand <= limit; cand++) {
      if (!excluded.contains(cand) && domain.canEqual(SymInt.concrete(cand))) {
        return true;
      }
      if (cand == Long.MAX_VALUE) {
        break;
      }
    }
    if (limit < hi) {
      return domain.clampBounds(lo, hi).getMinValue() <= hi;
    }
    return false;
  }

  private static boolean evaluateConstraintOnPrefix(
      SymbolicConstraint c,
      Prefix p,
      SimulationSnapshot snap,
      Map<String, SymbolicRouteState> convergedRoutes,
      Map<String, SortedSet<String>> selectedNextHops,
      Map<String, Map<String, SortedSet<String>>> forwardingByVrfPrefix,
      List<ForwardingRow> permittedForwardingRows,
      List<ForwardingRow> aclBlockedRows,
      Set<String> generatedOriginators,
      Set<Prefix> simulatedPrefixes,
      ConstraintEvaluator baseEval) {
    String dev = c.getLhs().getDevice();
    String vrf = c.getLhs().getVrf();
    String nk = SymbolicRepairPlan.nodeKey(dev, vrf, p);
    SymbolicRouteState route = convergedRoutes.get(nk);
    Map<String, SortedSet<String>> fwd =
        forwardingByVrfPrefix.getOrDefault(vrf + "|" + p, Collections.emptyMap());
    RouteField field = c.getLhs().getField();
    ConstraintOp op = c.getOp();
    ConstraintValue rhs = c.getRhs();

    switch (field) {
      case PRESENT:
        {
          boolean present =
              c.getLhs().getStage() == ObservationStage.FORWARDING
                  ? canReachDestination(
                      dev, vrf, p, snap, convergedRoutes, fwd, generatedOriginators)
                  : (route != null && route.isReachableCandidate());
          return (op == ConstraintOp.EQ) == (present == Boolean.TRUE.equals(rhs.getBoolValue()));
        }
      case DATA_PLANE_PERMITTED:
        {
          String qual = c.getLhs().getQualifier();
          boolean permitted =
              (qual == null || qual.isEmpty())
                  ? isDataPlanePermittedSymbolic(
                      dev, vrf, p, null, snap, permittedForwardingRows, aclBlockedRows)
                  : isDataPlanePermittedSymbolic(
                      dev, vrf, p, qual, snap, permittedForwardingRows, aclBlockedRows);
          return (op == ConstraintOp.EQ) == (permitted == Boolean.TRUE.equals(rhs.getBoolValue()));
        }
      case NEXT_HOPS:
        {
          if (c.getLhs().getStage() == ObservationStage.FORWARDING
              && !canReachDestination(
                  dev, vrf, p, snap, convergedRoutes, fwd, generatedOriginators)) {
            return false;
          }
          SortedSet<String> nhs =
              c.getLhs().getStage() == ObservationStage.FORWARDING
                  ? fwd.getOrDefault(dev, new TreeSet<>())
                  : selectedNextHops.getOrDefault(nk, new TreeSet<>());
          if (op == ConstraintOp.CONTAINS && rhs.getKind() == ConstraintValue.Kind.STRING) {
            return nhs.contains(rhs.getStringValue());
          }
          if (op == ConstraintOp.NOT_CONTAINS && rhs.getKind() == ConstraintValue.Kind.STRING) {
            return !nhs.contains(rhs.getStringValue());
          }
          if (op == ConstraintOp.EQ && rhs.getKind() == ConstraintValue.Kind.STRING_SET) {
            return nhs.equals(rhs.getStringSet());
          }
          if (op == ConstraintOp.NE && rhs.getKind() == ConstraintValue.Kind.STRING_SET) {
            return !nhs.equals(rhs.getStringSet());
          }
          if (op == ConstraintOp.CONTAINS_ALL && rhs.getKind() == ConstraintValue.Kind.STRING_SET) {
            return nhs.containsAll(rhs.getStringSet());
          }
          if (op == ConstraintOp.DISJOINT_FROM
              && rhs.getKind() == ConstraintValue.Kind.STRING_SET) {
            return Collections.disjoint(nhs, rhs.getStringSet());
          }
          return false;
        }
      case NEXT_HOP_COUNT:
        {
          if (c.getLhs().getStage() == ObservationStage.FORWARDING
              && !canReachDestination(
                  dev, vrf, p, snap, convergedRoutes, fwd, generatedOriginators)) {
            return false;
          }
          SortedSet<String> nhs =
              c.getLhs().getStage() == ObservationStage.FORWARDING
                  ? fwd.getOrDefault(dev, new TreeSet<>())
                  : selectedNextHops.getOrDefault(nk, new TreeSet<>());
          return compareSymIntAgainstValue(
              SymInt.concrete(nhs.size()),
              op,
              rhs,
              p,
              convergedRoutes,
              simulatedPrefixes,
              baseEval);
        }
      case WAYPOINT_ALL_PATHS:
        {
          String wp = c.getLhs().getQualifier();
          boolean allPass =
              wp != null
                  && allForwardingPathsTraverse(
                      dev, wp, vrf, p, snap, convergedRoutes, fwd, generatedOriginators);
          return (op == ConstraintOp.EQ) == (allPass == Boolean.TRUE.equals(rhs.getBoolValue()));
        }
      case LOAD_BALANCING_MATCH:
        {
          int k = Integer.parseInt(requireNonNull(c.getLhs().getQualifier(), "k").trim());
          boolean reachable =
              canReachDestination(dev, vrf, p, snap, convergedRoutes, fwd, generatedOriginators);
          SortedSet<String> nhs =
              fwd.getOrDefault(dev, selectedNextHops.getOrDefault(nk, new TreeSet<>()));
          boolean match = reachable && nhs.size() == k;
          return (op == ConstraintOp.EQ) == (match == Boolean.TRUE.equals(rhs.getBoolValue()));
        }
      case PROTOCOL:
        return route != null
            && route.isReachableCandidate()
            && ((op == ConstraintOp.EQ) == (route.getProtocol() == rhs.getProtocolValue()));
      case LOCAL_PREF:
        return route != null
            && route.isReachableCandidate()
            && route.isBgpProtocol()
            && compareSymIntAgainstValue(
                route.getLocalPref(), op, rhs, p, convergedRoutes, simulatedPrefixes, baseEval);
      case AS_PATH_LEN:
        return route != null
            && route.isReachableCandidate()
            && route.isBgpProtocol()
            && compareSymIntAgainstValue(
                route.getAsPathLen(), op, rhs, p, convergedRoutes, simulatedPrefixes, baseEval);
      case MED:
        return route != null
            && route.isReachableCandidate()
            && route.isBgpProtocol()
            && compareSymIntAgainstValue(
                route.getMed(), op, rhs, p, convergedRoutes, simulatedPrefixes, baseEval);
      case METRIC:
        return route != null
            && route.isReachableCandidate()
            && compareSymIntAgainstValue(
                route.isBgpProtocol() ? route.getMed() : route.getIgpMetric(),
                op,
                rhs,
                p,
                convergedRoutes,
                simulatedPrefixes,
                baseEval);
      case ADMIN_DISTANCE:
        return route != null
            && route.isReachableCandidate()
            && compareSymIntAgainstValue(
                route.getAdminDistance(),
                op,
                rhs,
                p,
                convergedRoutes,
                simulatedPrefixes,
                baseEval);
      case NEXT_HOP_IP:
        {
          if (route == null || !route.isReachableCandidate()) {
            return false;
          }
          Ip nh = route.getNextHopIp();
          if (nh == null || Ip.AUTO.equals(nh)) {
            return false;
          }
          return (op == ConstraintOp.EQ) == nh.equals(rhs.getIpValue());
        }
      case LEARNED_FROM_IBGP:
        {
          if (route == null || !route.isReachableCandidate()) {
            return false;
          }
          boolean isIbgp = route.getProtocol() == RoutingProtocol.IBGP;
          return (op == ConstraintOp.EQ) == (isIbgp == Boolean.TRUE.equals(rhs.getBoolValue()));
        }
      case ROUTE_SUBTYPE:
        {
          if (route == null || !route.isReachableCandidate()) {
            return false;
          }
          return (op == ConstraintOp.EQ)
              == route.getProtocol().protocolName().equals(rhs.getStringValue());
        }
      case TAG:
        {
          if (route == null || !route.isReachableCandidate()) {
            return false;
          }
          long tag =
              route.getBackingConcreteRoute() != null
                  ? route.getBackingConcreteRoute().getTag()
                  : Route.UNSET_ROUTE_TAG;
          return compareSymIntAgainstValue(
              SymInt.concrete(tag), op, rhs, p, convergedRoutes, simulatedPrefixes, baseEval);
        }
      case COMMUNITIES:
        return evaluateSymbolicCommunities(route, op, rhs);
      default:
        return false;
    }
  }

  private static boolean isDataPlanePermittedSymbolic(
      String dev,
      String vrf,
      Prefix p,
      @Nullable String qualifier,
      SimulationSnapshot snap,
      List<ForwardingRow> permittedRows,
      List<ForwardingRow> blockedRows) {
    boolean matchedAny = false;
    for (ForwardingRow row : blockedRows) {
      if (rowMatchesScope(row, dev, vrf, p, qualifier, snap)) {
        return false;
      }
    }
    for (ForwardingRow row : permittedRows) {
      if (rowMatchesScope(row, dev, vrf, p, qualifier, snap)) {
        matchedAny = true;
      }
    }
    return matchedAny;
  }

  private static boolean rowMatchesScope(
      ForwardingRow row,
      String dev,
      String vrf,
      Prefix p,
      @Nullable String qualifier,
      SimulationSnapshot snap) {
    if (!dev.equals(row.getNode()) || !vrf.equals(row.getVrf()) || !p.equals(row.getPrefix())) {
      return false;
    }
    if (qualifier == null || qualifier.isEmpty()) {
      return true;
    }
    if (qualifier.equals(row.getNextHopInterface())) {
      return true;
    }
    if (row.getNextHopIp() != null) {
      Set<String> owners = snap.getIpOwners().get(row.getNextHopIp());
      if (owners != null && owners.contains(qualifier)) {
        return true;
      }
    }
    if (row.getNextHopInterface() != null) {
      for (Edge e : snap.getLayer3Topology().getEdges()) {
        if (dev.equals(e.getNode1())
            && row.getNextHopInterface().equals(e.getInt1())
            && qualifier.equals(e.getNode2())) {
          return true;
        }
      }
    }
    return false;
  }

  private static boolean evaluateSymbolicCommunities(
      @Nullable SymbolicRouteState route, ConstraintOp op, ConstraintValue rhs) {
    if (route == null || !route.isReachableCandidate() || !route.isBgpProtocol()) {
      return false;
    }
    Set<StandardCommunity> effective = new TreeSet<>(route.getConcreteCommunities());
    effective.addAll(route.getRequiredCommunities());
    effective.removeAll(route.getForbiddenCommunities());
    boolean sym = route.isCommunitiesSymbolic();

    switch (op) {
      case CONTAINS:
        {
          StandardCommunity target = rhs.getCommunityValue();
          if (target == null) {
            return false;
          }
          return effective.contains(target)
              || (sym && !route.getForbiddenCommunities().contains(target));
        }
      case NOT_CONTAINS:
        {
          StandardCommunity target = rhs.getCommunityValue();
          if (target == null) {
            return false;
          }
          if (route.getRequiredCommunities().contains(target)) {
            return false;
          }
          return sym
              ? !route.getRequiredCommunities().contains(target)
              : !effective.contains(target);
        }
      case CONTAINS_ALL:
        {
          Set<StandardCommunity> needed = rhs.getCommunitySet();
          if (needed == null) {
            return false;
          }
          for (StandardCommunity c : needed) {
            if (!effective.contains(c) && (!sym || route.getForbiddenCommunities().contains(c))) {
              return false;
            }
          }
          return true;
        }
      case DISJOINT_FROM:
        {
          Set<StandardCommunity> banned = rhs.getCommunitySet();
          if (banned == null) {
            return false;
          }
          return sym
              ? Collections.disjoint(route.getRequiredCommunities(), banned)
              : Collections.disjoint(effective, banned);
        }
      case EQ:
        {
          Set<StandardCommunity> exact = rhs.getCommunitySet();
          if (exact == null) {
            return false;
          }
          if (!sym) {
            return effective.equals(exact);
          }
          return exact.containsAll(route.getRequiredCommunities())
              && Collections.disjoint(exact, route.getForbiddenCommunities());
        }
      case NE:
        {
          Set<StandardCommunity> exact = rhs.getCommunitySet();
          if (exact == null) {
            return false;
          }
          return sym || !effective.equals(exact);
        }
      default:
        return false;
    }
  }

  private static boolean compareSymIntAgainstValue(
      SymInt lhs,
      ConstraintOp op,
      ConstraintValue rhsVal,
      Prefix p,
      Map<String, SymbolicRouteState> convergedRoutes,
      Set<Prefix> simulatedPrefixes,
      ConstraintEvaluator baseEval) {
    SymInt rhs;
    if (rhsVal.getKind() == ConstraintValue.Kind.LONG && rhsVal.getLongValue() != null) {
      rhs = SymInt.concrete(rhsVal.getLongValue());
    } else if (rhsVal.getKind() == ConstraintValue.Kind.RELATIVE_REF
        && rhsVal.getRefPoint() != null) {
      ObservationPoint ref = rhsVal.getRefPoint();
      Prefix refPrefix =
          ref.getTarget().contains(p) ? p : ref.getTarget().getRepresentative();
      SymInt baseRef;
      if (simulatedPrefixes.contains(refPrefix)) {
        SymbolicRouteState refRoute =
            convergedRoutes.get(
                SymbolicRepairPlan.nodeKey(ref.getDevice(), ref.getVrf(), refPrefix));
        if (refRoute == null || !refRoute.isReachableCandidate()) {
          return false;
        }
        baseRef = extractNumericField(refRoute, ref.getField());
      } else {
        Long baseVal = baseEval.readNumericField(ref, refPrefix);
        baseRef = baseVal == null ? null : SymInt.concrete(baseVal);
      }
      if (baseRef == null) {
        return false;
      }
      rhs = baseRef.addConstant(rhsVal.getOffset());
    } else {
      return false;
    }
    switch (op) {
      case EQ:
        return lhs.canEqual(rhs);
      case NE:
        return lhs.compareDomain(rhs) != SymInt.Order.DEFINITELY_EQUAL;
      case LT:
        return lhs.canBeLessThan(rhs);
      case LE:
        return lhs.canBeLessThan(rhs) || lhs.canEqual(rhs);
      case GT:
        return lhs.canBeGreaterThan(rhs);
      case GE:
        return lhs.canBeGreaterThan(rhs) || lhs.canEqual(rhs);
      default:
        return true;
    }
  }

  private static boolean canReachDestination(
      String start,
      String vrf,
      Prefix p,
      SimulationSnapshot snap,
      Map<String, SymbolicRouteState> convergedRoutes,
      Map<String, SortedSet<String>> fwd,
      Set<String> generatedOriginators) {
    Set<String> visited = new HashSet<>();
    Deque<String> q = new ArrayDeque<>();
    q.add(start);
    visited.add(start);
    while (!q.isEmpty()) {
      String cur = q.poll();
      String curKey = SymbolicRepairPlan.nodeKey(cur, vrf, p);
      if (generatedOriginators.contains(curKey)) {
        return true;
      }
      SymbolicRouteState r = convergedRoutes.get(curKey);
      if (r != null
          && r.isReachableCandidate()
          && (r.getProtocol() == RoutingProtocol.CONNECTED
              || r.getProtocol() == RoutingProtocol.LOCAL
              || isLocalOriginator(snap, cur, vrf, p, r))) {
        return true;
      }
      for (String nxt : fwd.getOrDefault(cur, new TreeSet<>())) {
        if (visited.add(nxt)) {
          q.add(nxt);
        }
      }
    }
    return false;
  }

  private static boolean allForwardingPathsTraverse(
      String start,
      String waypoint,
      String vrf,
      Prefix p,
      SimulationSnapshot snap,
      Map<String, SymbolicRouteState> convergedRoutes,
      Map<String, SortedSet<String>> fwd,
      Set<String> generatedOriginators) {
    if (!canReachDestination(start, vrf, p, snap, convergedRoutes, fwd, generatedOriginators)) {
      return false;
    }
    return dfsAllPathsHitWaypoint(
        start,
        waypoint,
        false,
        vrf,
        p,
        snap,
        convergedRoutes,
        fwd,
        generatedOriginators,
        new HashSet<>());
  }

  private static boolean dfsAllPathsHitWaypoint(
      String cur,
      String waypoint,
      boolean seenWp,
      String vrf,
      Prefix p,
      SimulationSnapshot snap,
      Map<String, SymbolicRouteState> convergedRoutes,
      Map<String, SortedSet<String>> fwd,
      Set<String> generatedOriginators,
      Set<String> onStack) {
    boolean nowSeen = seenWp || cur.equals(waypoint);
    String curKey = SymbolicRepairPlan.nodeKey(cur, vrf, p);
    if (generatedOriginators.contains(curKey)) {
      return nowSeen;
    }
    SymbolicRouteState r = convergedRoutes.get(curKey);
    if (r != null
        && r.isReachableCandidate()
        && (r.getProtocol() == RoutingProtocol.CONNECTED
            || r.getProtocol() == RoutingProtocol.LOCAL
            || isLocalOriginator(snap, cur, vrf, p, r))) {
      return nowSeen;
    }
    SortedSet<String> nexts = fwd.getOrDefault(cur, new TreeSet<>());
    if (nexts.isEmpty() || !onStack.add(cur)) {
      return false;
    }
    boolean ok = true;
    for (String nxt : nexts) {
      if (!dfsAllPathsHitWaypoint(
          nxt,
          waypoint,
          nowSeen,
          vrf,
          p,
          snap,
          convergedRoutes,
          fwd,
          generatedOriginators,
          onStack)) {
        ok = false;
        break;
      }
    }
    onStack.remove(cur);
    return ok;
  }

  private static boolean isLocalOriginator(
      SimulationSnapshot snap, String dev, String vrf, Prefix p, SymbolicRouteState r) {
    if (dev.equals(r.getOriginatorDevice()) && r.getNextHopPeer() == null) {
      return true;
    }
    Configuration cfg = snap.getConfigurations().get(dev);
    if (cfg == null) {
      return false;
    }
    for (Interface iface : cfg.getAllInterfaces().values()) {
      if (!iface.getActive() || !vrf.equals(vrfNameOf(iface))) {
        continue;
      }
      for (ConcreteInterfaceAddress addr : iface.getAllConcreteAddresses()) {
        if (addr.getPrefix().equals(p)) {
          return true;
        }
      }
    }
    return false;
  }

  // ==================== BGP Transport, Overlay Scope & Witness Narrowing ====================

  private static Map<String, List<EffectiveBgpEdge>> filterEstablishedBgpEdges(
      SimulationSnapshot snap,
      SymbolicRepairPlan plan,
      Map<String, List<EffectiveBgpEdge>> candidateByVrf,
      Map<String, SymbolicRouteState> underlayBest,
      Map<String, SortedSet<String>> underlayNextHops,
      List<String> conflicts) {
    boolean noUnderlayChanges =
        plan.getSymbolicIgpOverrides().isEmpty()
            && plan.getSymbolicOriginations().isEmpty()
            && plan.getSymbolicRedistributions().isEmpty();
    boolean baseTopologyUntouched =
        noUnderlayChanges
            && (plan.hasFlowSpecs()
                || (plan.getIfaceAclBindings().isEmpty()
                    && !plan.hasAnyAclLineEdits()
                    && plan.getAclOverrides().isEmpty()));
    Map<String, List<EffectiveBgpEdge>> out = new LinkedHashMap<>();
    for (Map.Entry<String, List<EffectiveBgpEdge>> entry : candidateByVrf.entrySet()) {
      List<EffectiveBgpEdge> kept = new ArrayList<>();
      for (EffectiveBgpEdge e : entry.getValue()) {
        if (e.fromBaseTopology && baseTopologyUntouched) {
          kept.add(e);
          continue;
        }
        if (isBgpSessionTransportEstablished(
            snap, plan, e, underlayBest, underlayNextHops, conflicts)) {
          kept.add(e);
        }
      }
      out.put(entry.getKey(), kept);
    }
    return out;
  }

  private static boolean isBgpSessionTransportEstablished(
      SimulationSnapshot snap,
      SymbolicRepairPlan plan,
      EffectiveBgpEdge e,
      Map<String, SymbolicRouteState> underlayBest,
      Map<String, SortedSet<String>> underlayNextHops,
      List<String> conflicts) {
    if (e.senderLocalIp == null || e.receiverLocalIp == null) {
      return false;
    }
    boolean sToRInit =
        canReachBgpTransport(
            snap,
            plan,
            e.vrf,
            e.sender,
            e.receiver,
            e.senderLocalIp,
            e.receiverLocalIp,
            49152,
            179,
            underlayBest,
            underlayNextHops,
            conflicts);
    boolean rToSResp =
        sToRInit
            && canReachBgpTransport(
                snap,
                plan,
                e.vrf,
                e.receiver,
                e.sender,
                e.receiverLocalIp,
                e.senderLocalIp,
                179,
                49152,
                underlayBest,
                underlayNextHops,
                conflicts);
    if (sToRInit && rToSResp) {
      return true;
    }
    boolean rToSInit =
        canReachBgpTransport(
            snap,
            plan,
            e.vrf,
            e.receiver,
            e.sender,
            e.receiverLocalIp,
            e.senderLocalIp,
            49152,
            179,
            underlayBest,
            underlayNextHops,
            conflicts);
    boolean sToRResp =
        rToSInit
            && canReachBgpTransport(
                snap,
                plan,
                e.vrf,
                e.sender,
                e.receiver,
                e.senderLocalIp,
                e.receiverLocalIp,
                179,
                49152,
                underlayBest,
                underlayNextHops,
                conflicts);
    return rToSInit && sToRResp;
  }

  private static boolean canReachBgpTransport(
      SimulationSnapshot snap,
      SymbolicRepairPlan plan,
      String vrf,
      String srcDev,
      String dstDev,
      Ip srcIp,
      Ip dstIp,
      int srcPort,
      int dstPort,
      Map<String, SymbolicRouteState> underlayBest,
      Map<String, SortedSet<String>> underlayNextHops,
      List<String> conflicts) {
    if (srcDev.equals(dstDev)) {
      return true;
    }
    Deque<String> queue = new ArrayDeque<>();
    Set<String> visited = new HashSet<>();
    queue.add(srcDev);
    visited.add(srcDev);
    while (!queue.isEmpty()) {
      String cur = queue.poll();
      SymbolicRouteState uNh = resolveUnderlayLpm(cur, vrf, dstIp, underlayBest);
      if (uNh == null || !uNh.isReachableCandidate()) {
        continue;
      }
      Set<String> nextHops = new LinkedHashSet<>();
      Set<Ip> nextHopIps = new LinkedHashSet<>();
      if (uNh.getProtocol() == RoutingProtocol.CONNECTED) {
        if (cur.equals(dstDev)) {
          return true;
        }
        String directPeer = resolvePeerForIp(snap, cur, vrf, dstIp);
        if (directPeer != null) {
          nextHops.add(directPeer);
          nextHopIps.add(dstIp);
        } else if (hasDirectL3Edge(snap, cur, dstDev, vrf)
            && snap.getIpOwners().getOrDefault(dstIp, Collections.emptySet()).contains(dstDev)) {
          nextHops.add(dstDev);
          nextHopIps.add(dstIp);
        }
      } else {
        SortedSet<String> uPeers =
            underlayNextHops.get(SymbolicRepairPlan.nodeKey(cur, vrf, uNh.getPrefix()));
        if (uPeers != null && !uPeers.isEmpty()) {
          nextHops.addAll(uPeers);
        } else if (uNh.getNextHopIp() != null) {
          String directPeer = resolvePeerForIp(snap, cur, vrf, uNh.getNextHopIp());
          if (directPeer != null) {
            nextHops.add(directPeer);
          }
        }
        if (uNh.getNextHopIp() != null
            && !Ip.AUTO.equals(uNh.getNextHopIp())
            && !Ip.ZERO.equals(uNh.getNextHopIp())) {
          nextHopIps.add(uNh.getNextHopIp());
        }
      }
      for (String nxt : nextHops) {
        if (!isTransportFlowPermittedOnLink(
            snap, plan, cur, nxt, nextHopIps, vrf, srcIp, dstIp, srcPort, dstPort, conflicts)) {
          continue;
        }
        if (nxt.equals(dstDev)) {
          return true;
        }
        if (visited.add(nxt)) {
          queue.add(nxt);
        }
      }
    }
    return false;
  }

  private static boolean isTransportFlowPermittedOnLink(
      SimulationSnapshot snap,
      SymbolicRepairPlan plan,
      String src,
      String dst,
      Set<Ip> selectedNextHopIps,
      String vrf,
      Ip srcIp,
      Ip dstIp,
      int srcPort,
      int dstPort,
      List<String> conflicts) {
    Configuration srcCfg = snap.getConfigurations().get(src);
    Configuration dstCfg = snap.getConfigurations().get(dst);
    if (srcCfg == null || dstCfg == null) {
      return false;
    }
    List<Edge> allEdges = new ArrayList<>();
    List<Edge> ipMatched = new ArrayList<>();
    for (Edge e : snap.getLayer3Topology().getEdges()) {
      if (!e.getNode1().equals(src) || !e.getNode2().equals(dst)) {
        continue;
      }
      Interface outIface = srcCfg.getAllInterfaces().get(e.getInt1());
      Interface inIface = dstCfg.getAllInterfaces().get(e.getInt2());
      if (outIface == null
          || inIface == null
          || !outIface.getActive()
          || !inIface.getActive()
          || !vrf.equals(vrfNameOf(outIface))) {
        continue;
      }
      allEdges.add(e);
      if (!selectedNextHopIps.isEmpty() && interfaceHasAnyIp(inIface, selectedNextHopIps)) {
        ipMatched.add(e);
      }
    }
    List<Edge> activeEdges = ipMatched.isEmpty() ? allEdges : ipMatched;
    for (Edge e : activeEdges) {
      Interface outIface = srcCfg.getAllInterfaces().get(e.getInt1());
      Interface inIface = dstCfg.getAllInterfaces().get(e.getInt2());
      Flow outFlow =
          Flow.builder()
              .setIngressNode(src)
              .setIngressInterface(outIface.getName())
              .setSrcIp(srcIp)
              .setDstIp(dstIp)
              .setIpProtocol(IpProtocol.TCP)
              .setSrcPort(srcPort)
              .setDstPort(dstPort)
              .build();
      Flow inFlow =
          Flow.builder()
              .setIngressNode(dst)
              .setIngressInterface(inIface.getName())
              .setSrcIp(srcIp)
              .setDstIp(dstIp)
              .setIpProtocol(IpProtocol.TCP)
              .setSrcPort(srcPort)
              .setDstPort(dstPort)
              .build();
      boolean outOk =
          evaluateInterfaceAclOnFlow(
              srcCfg, outIface, outIface.getOutgoingFilter(), "out", outFlow, plan, conflicts);
      boolean inOk =
          evaluateInterfaceAclOnFlow(
              dstCfg, inIface, inIface.getIncomingFilter(), "in", inFlow, plan, conflicts);
      if (outOk && inOk) {
        return true;
      }
    }
    return false;
  }

  private static boolean evaluateInterfaceAclOnFlow(
      Configuration cfg,
      Interface iface,
      @Nullable IpAccessList baseAcl,
      String direction,
      Flow flow,
      SymbolicRepairPlan plan,
      List<String> conflicts) {
    String dev = cfg.getHostname();
    String effAclName;
    if (plan.hasIfaceAclBinding(dev, iface.getName(), direction)) {
      String bound = plan.getIfaceAclBinding(dev, iface.getName(), direction);
      if (bound == null || bound.isEmpty()) {
        return true;
      }
      effAclName = bound;
    } else if (baseAcl != null) {
      effAclName = baseAcl.getName();
    } else {
      return true;
    }
    Map<String, IpAccessList> aclsMap = cfg.getIpAccessLists();
    IpAccessList resolvedAcl;
    if (plan.hasAclLineEdits(dev, effAclName)) {
      resolvedAcl =
          buildOverlaidAcl(cfg, effAclName, plan.getAclLineEdits(dev, effAclName), conflicts);
      if (resolvedAcl == null) {
        return false;
      }
      Map<String, IpAccessList> copy = new LinkedHashMap<>(cfg.getIpAccessLists());
      copy.put(effAclName, resolvedAcl);
      aclsMap = copy;
    } else {
      resolvedAcl = cfg.getIpAccessLists().get(effAclName);
      if (resolvedAcl == null) {
        return true;
      }
    }
    return resolvedAcl.filter(flow, iface.getName(), aclsMap, cfg.getIpSpaces()).getAction()
        == LineAction.PERMIT;
  }

  private static Set<Prefix> collectRefreshedUnderlayPrefixes(
      SimulationSnapshot snap,
      SymbolicRepairPlan plan,
      Set<String> activeVrfs,
      Set<Prefix> targetPrefixes,
      Set<Prefix> underlayPrefixes,
      Map<String, SymbolicRouteState> underlayBest,
      Map<String, Set<Prefix>> underlayDepsByNode,
      ConstraintEvaluator baseEval) {
    Set<Prefix> refreshed = new TreeSet<>();
    for (Set<Prefix> deps : underlayDepsByNode.values()) {
      for (Prefix dep : deps) {
        if (!targetPrefixes.contains(dep)) {
          refreshed.add(dep);
        }
      }
    }
    boolean hasUnderlayOrAclChanges =
        !plan.getSymbolicIgpOverrides().isEmpty()
            || !plan.getSymbolicOriginations().isEmpty()
            || !plan.getSymbolicRedistributions().isEmpty()
            || !plan.getIfaceAclBindings().isEmpty()
            || plan.hasAnyAclLineEdits()
            || !plan.getAclOverrides().isEmpty();
    for (Prefix u : underlayPrefixes) {
      if (targetPrefixes.contains(u) || refreshed.contains(u)) {
        continue;
      }
      for (String vrf : activeVrfs) {
        for (String dev : snap.getConfigurations().keySet()) {
          SymbolicRouteState st = underlayBest.get(SymbolicRepairPlan.nodeKey(dev, vrf, u));
          if (st != null && st.isSymbolic()) {
            refreshed.add(u);
            break;
          }
          if (hasUnderlayOrAclChanges) {
            AbstractRoute baseRoute = baseEval.findOverallBestRoute(dev, vrf, u);
            boolean baseIsUnderlay =
                baseRoute != null
                    && baseRoute.getProtocol() != RoutingProtocol.BGP
                    && baseRoute.getProtocol() != RoutingProtocol.IBGP;
            if ((st != null) != baseIsUnderlay) {
              refreshed.add(u);
              break;
            }
            if (st != null
                && baseRoute != null
                && (st.getProtocol() != baseRoute.getProtocol()
                    || (st.getIgpMetric().isConcrete()
                        && st.getIgpMetric().getConstant() != baseRoute.getMetric()))) {
              refreshed.add(u);
              break;
            }
          }
        }
        if (refreshed.contains(u)) {
          break;
        }
      }
    }
    return refreshed;
  }

  private static Map<String, List<SymbolicConstraint>> collectSatisfiedNumericGoalsByNode(
      List<NetworkIntent> allIntents,
      Set<NetworkIntent> violatedSet,
      List<NetworkIntent> satisfiedViolated,
      List<NetworkIntent> regressedIntact,
      SymbolicRepairPlan plan) {
    Set<NetworkIntent> regressedSet = new HashSet<>(regressedIntact);
    List<NetworkIntent> activeSatisfied = new ArrayList<>(satisfiedViolated);
    for (NetworkIntent intent : allIntents) {
      if (!violatedSet.contains(intent) && !regressedSet.contains(intent)) {
        activeSatisfied.add(intent);
      }
    }
    Map<String, List<SymbolicConstraint>> byNode = new LinkedHashMap<>();
    for (NetworkIntent intent : activeSatisfied) {
      for (SymbolicConstraint g : intent.getGoalConstraints()) {
        if (g.getLhs().getStage() == ObservationStage.BEST_ROUTE
            && isNumericBestRouteField(g.getLhs().getField())
            && g.getRhs().getKind() == ConstraintValue.Kind.LONG) {
          for (Prefix mp : g.getLhs().getTarget().getMembers()) {
            String nk = SymbolicRepairPlan.nodeKey(g.getLhs().getDevice(), g.getLhs().getVrf(), mp);
            byNode.computeIfAbsent(nk, k -> new ArrayList<>()).add(g);
          }
        }
      }
    }
    for (Map.Entry<String, NodeSelectionDirective> e : plan.getNodeSelections().entrySet()) {
      for (SymbolicConstraint c : e.getValue().attributeConstraints) {
        if (c.getLhs().getStage() == ObservationStage.BEST_ROUTE
            && isNumericBestRouteField(c.getLhs().getField())
            && c.getRhs().getKind() == ConstraintValue.Kind.LONG) {
          byNode.computeIfAbsent(e.getKey(), k -> new ArrayList<>()).add(c);
        }
      }
    }
    return byNode;
  }

  private static Map<String, List<SymbolicRouteState>> narrowOverlayRouteLists(
      Map<String, List<SymbolicRouteState>> allWinners,
      Map<String, List<SymbolicConstraint>> satisfiedNumericByNode) {
    Map<String, List<SymbolicRouteState>> out = new TreeMap<>();
    for (Map.Entry<String, List<SymbolicRouteState>> entry : allWinners.entrySet()) {
      String nk = entry.getKey();
      List<SymbolicRouteState> list = entry.getValue();
      if (list.isEmpty()) {
        continue;
      }
      List<SymbolicConstraint> goals =
          satisfiedNumericByNode.getOrDefault(nk, Collections.emptyList());
      List<SymbolicRouteState> narrowed = new ArrayList<>(list.size());
      for (SymbolicRouteState st : list) {
        SymbolicRouteState n = goals.isEmpty() ? st : narrowRouteByNumericGoals(st, goals);
        narrowed.add(n != null ? n : st);
      }
      // If multiple co-selected BGP routes form an ECMP tie, intersect their symbolic BGP
      // preference domains (LOCAL_PREF, AS_PATH_LEN, MED) so materialized witnesses truly tie.
      if (narrowed.size() > 1) {
        narrowed = intersectEcmpBgpWitnessDomains(narrowed);
      }
      out.put(nk, narrowed);
    }
    return out;
  }

  private static List<SymbolicRouteState> intersectEcmpBgpWitnessDomains(
      List<SymbolicRouteState> routes) {
    boolean allBgp = true;
    for (SymbolicRouteState r : routes) {
      if (!r.isBgpProtocol()) {
        allBgp = false;
        break;
      }
    }
    if (!allBgp) {
      return routes;
    }
    long lpLo = Long.MIN_VALUE;
    long lpHi = Long.MAX_VALUE;
    long asLo = Long.MIN_VALUE;
    long asHi = Long.MAX_VALUE;
    long medLo = Long.MIN_VALUE;
    long medHi = Long.MAX_VALUE;
    for (SymbolicRouteState r : routes) {
      lpLo = Math.max(lpLo, r.getLocalPref().getMinValue());
      lpHi = Math.min(lpHi, r.getLocalPref().getMaxValue());
      asLo = Math.max(asLo, r.getAsPathLen().getMinValue());
      asHi = Math.min(asHi, r.getAsPathLen().getMaxValue());
      medLo = Math.max(medLo, r.getMed().getMinValue());
      medHi = Math.min(medHi, r.getMed().getMaxValue());
    }
    List<SymbolicRouteState> tied = new ArrayList<>(routes.size());
    for (SymbolicRouteState r : routes) {
      SymbolicRouteState.Builder b = r.toBuilder();
      boolean changed = false;
      if (lpLo <= lpHi && !r.getLocalPref().isConcrete()) {
        b.setLocalPref(
            lpLo == lpHi ? SymInt.concrete(lpLo) : SymInt.symbolicVar("ecmp_lp", lpLo, lpHi));
        changed = true;
      }
      if (asLo <= asHi && !r.getAsPathLen().isConcrete()) {
        b.setAsPathLen(
            asLo == asHi ? SymInt.concrete(asLo) : SymInt.symbolicVar("ecmp_as", asLo, asHi));
        changed = true;
      }
      if (medLo <= medHi && !r.getMed().isConcrete()) {
        b.setMed(
            medLo == medHi ? SymInt.concrete(medLo) : SymInt.symbolicVar("ecmp_med", medLo, medHi));
        changed = true;
      }
      tied.add(changed ? b.build() : r);
    }
    return tied;
  }

  // ==================== Helpers ====================

  private static boolean anyTargetLocalized(Set<String> keys, SymbolicRepairPlan plan) {
    for (String k : keys) {
      if (plan.isLocalizedTarget(k)) {
        return true;
      }
    }
    return false;
  }

  private static boolean hasDirectL3Edge(
      SimulationSnapshot snap, String src, String dst, String vrf) {
    Configuration c1 = snap.getConfigurations().get(src);
    if (c1 == null) {
      return false;
    }
    for (Edge e : snap.getLayer3Topology().getEdges()) {
      if (e.getNode1().equals(src) && e.getNode2().equals(dst)) {
        Interface i1 = c1.getAllInterfaces().get(e.getInt1());
        if (i1 != null && i1.getActive() && vrf.equals(vrfNameOf(i1))) {
          return true;
        }
      }
    }
    return false;
  }

  @Nullable
  private static String resolvePeerForIp(
      SimulationSnapshot snap, String dev, String vrf, @Nullable Ip targetIp) {
    if (targetIp == null || Ip.AUTO.equals(targetIp)) {
      return null;
    }
    Configuration cfg = snap.getConfigurations().get(dev);
    if (cfg == null) {
      return null;
    }
    for (Edge e : snap.getLayer3Topology().getEdges()) {
      if (!e.getNode1().equals(dev)) {
        continue;
      }
      Interface local = cfg.getAllInterfaces().get(e.getInt1());
      if (local == null || !local.getActive() || !vrf.equals(vrfNameOf(local))) {
        continue;
      }
      Configuration remoteCfg = snap.getConfigurations().get(e.getNode2());
      Interface remote = remoteCfg == null ? null : remoteCfg.getAllInterfaces().get(e.getInt2());
      if (remote != null
          && remote.getConcreteAddress() != null
          && targetIp.equals(remote.getConcreteAddress().getIp())) {
        return e.getNode2();
      }
    }
    return null;
  }

  private static boolean hasNextHopSelf(Configuration cfg, @Nullable String exportPolicyName) {
    if (exportPolicyName == null) {
      return false;
    }
    RoutingPolicy policy = cfg.getRoutingPolicies().get(exportPolicyName);
    return policy != null && containsSetNextHopSelf(policy.getStatements());
  }

  private static boolean containsSetNextHopSelf(List<Statement> stmts) {
    for (Statement s : stmts) {
      if (s instanceof SetNextHop && ((SetNextHop) s).getExpr() instanceof SelfNextHop) {
        return true;
      }
      if (s instanceof If && containsSetNextHopSelf(((If) s).getTrueStatements())) {
        return true;
      }
    }
    return false;
  }

  private static boolean isUnsetNextHopIp(@Nullable Ip nhIp) {
    return nhIp == null
        || Route.UNSET_ROUTE_NEXT_HOP_IP.equals(nhIp)
        || Ip.AUTO.equals(nhIp)
        || Ip.ZERO.equals(nhIp);
  }

  private static boolean needsLocalNextHopIp(@Nullable Ip nhIp, @Nullable String nhPeer) {
    return nhPeer == null || isUnsetNextHopIp(nhIp);
  }

  private static String vrfNameOf(Interface iface) {
    return iface.getVrfName() == null ? Configuration.DEFAULT_VRF_NAME : iface.getVrfName();
  }
}
