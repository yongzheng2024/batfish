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
import org.batfish.datamodel.RouteFilterList;
import org.batfish.datamodel.RoutingProtocol;
import org.batfish.datamodel.StaticRoute;
import org.batfish.datamodel.Vrf;
import org.batfish.datamodel.acl.AclLineMatchExpr;
import org.batfish.datamodel.bgp.community.StandardCommunity;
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
import org.batfish.starloom.model.PrefixTarget;
import org.batfish.starloom.model.SymbolicConstraint;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintOp;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintValue;
import org.batfish.starloom.model.SymbolicConstraint.ObservationPoint;
import org.batfish.starloom.model.SymbolicConstraint.ObservationStage;
import org.batfish.starloom.model.SymbolicConstraint.RouteField;
import org.batfish.starloom.reactive.ConstraintEvaluator;
import org.batfish.starloom.reactive.ContractSynthesizer;
import org.batfish.starloom.sim.BatfishSimulationAdapter.SimulationSnapshot;
import org.batfish.starloom.sim.ForwardingGraph;
import org.batfish.starloom.sim.PolicySliceInspector;
import org.batfish.starloom.sim.PolicySliceInspector.CheckedCommunityList;
import org.batfish.starloom.sim.PolicySliceInspector.ClauseTrace;
import org.batfish.starloom.sim.PolicySliceInspector.ConfigUsage;
import org.batfish.starloom.sym.SymbolicRepairPlan.EdgeAction;
import org.batfish.starloom.sym.SymbolicRepairPlan.NodeSelectionDirective;
import org.batfish.starloom.sym.SymbolicRepairPlan.SelectionMode;
import org.batfish.starloom.sym.SymbolicRepairPlan.SymbolicAclLineEdit;
import org.batfish.starloom.sym.SymbolicRepairPlan.SymbolicBgpSession;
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
        List<NetworkIntent> regressedIntactIntents) {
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

    EffectiveIgpLink(
        String vrf,
        String from,
        String to,
        RoutingProtocol protocol,
        SymInt cost,
        boolean localized) {
      this.vrf = vrf;
      this.from = from;
      this.to = to;
      this.protocol = protocol;
      this.cost = cost;
      this.localized = localized;
    }
  }

  private static final class MutableContract {
    final String device;
    final String vrf;
    final Set<String> repairedObjects = new TreeSet<>();
    final Set<Prefix> repairPrefixes = new TreeSet<>();
    final Set<Prefix> protectedPrefixes = new TreeSet<>();
    final Set<SymbolicConstraint> assumptions = new LinkedHashSet<>();
    final Set<SymbolicConstraint> guarantees = new LinkedHashSet<>();

    MutableContract(String device, String vrf) {
      this.device = device;
      this.vrf = vrf;
    }

    DeviceContract build() {
      return new DeviceContract(
          device, vrf, repairPrefixes, protectedPrefixes, repairedObjects, assumptions, guarantees);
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

    // Phase 1 & 2: Cross-protocol fixed-point between Underlay (Connected/Static/OSPF E1&E2/IS-IS)
    // and BGP (eBGP/iBGP/RR/default-originate/redistribution). Converges in 1 pass when no
    // cross-protocol redistribution exists, and dynamically iterates across alternating domains.
    Map<String, SymbolicRouteState> underlayBest = new TreeMap<>();
    Map<String, SortedSet<String>> underlayNextHops = new TreeMap<>();
    Map<String, SymbolicRouteState> convergedRoutes = new TreeMap<>();
    Map<String, SymbolicRouteState> bgpBest = new TreeMap<>();
    Map<String, SymbolicRouteState> edgeRoutes = new TreeMap<>();
    Map<String, SortedSet<String>> selectedNextHops = new TreeMap<>();
    Map<String, Map<String, SymbolicRouteState>> importedByNode = new LinkedHashMap<>();
    Map<String, Set<Prefix>> underlayDepsByNode = new LinkedHashMap<>();
    Map<String, Set<StandardCommunity>> matchedCommsByEdge = new LinkedHashMap<>();
    Map<String, Set<StandardCommunity>> excludedCommsByEdge = new LinkedHashMap<>();
    Map<String, Long> edgeAsDeltaByEdge = new LinkedHashMap<>();
    Set<String> ibgpEdgeKeys = new HashSet<>();
    Set<String> edgeOverwroteMed = new HashSet<>();
    Set<String> edgeOverwroteLp = new HashSet<>();
    Map<String, List<String>> ibgpUnresolvableByNode = new LinkedHashMap<>();
    Set<String> generatedOriginators = new HashSet<>();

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

      convergedRoutes.clear();
      convergedRoutes.putAll(underlayBest);
      selectedNextHops.clear();
      selectedNextHops.putAll(underlayNextHops);
      importedByNode.clear();
      underlayDepsByNode.clear();
      matchedCommsByEdge.clear();
      excludedCommsByEdge.clear();
      edgeAsDeltaByEdge.clear();
      ibgpEdgeKeys.clear();
      edgeOverwroteMed.clear();
      edgeOverwroteLp.clear();
      ibgpUnresolvableByNode.clear();
      generatedOriginators.clear();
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
          bgpEdgesByVrf,
          underlayBest,
          underlayNextHops,
          bgpBest,
          convergedRoutes,
          edgeRoutes,
          selectedNextHops,
          importedByNode,
          underlayDepsByNode,
          matchedCommsByEdge,
          excludedCommsByEdge,
          edgeAsDeltaByEdge,
          ibgpEdgeKeys,
          edgeOverwroteMed,
          edgeOverwroteLp,
          ibgpUnresolvableByNode,
          generatedOriginators,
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
    Map<String, Map<String, SortedSet<String>>> forwardingByVrfPrefix =
        buildSymbolicForwardingGraphs(
            baseSnapshot,
            plan,
            activeVrfs,
            targetPrefixes,
            convergedRoutes,
            selectedNextHops,
            importedByNode,
            underlayBest,
            underlayNextHops,
            conflicts);

    ConstraintEvaluator baseEval = new ConstraintEvaluator(baseSnapshot);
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

    // Phase 4: 3-Tier DeviceContract synthesis, compositional discharge closure, shared-object
    // slice overlaps, Kahn DAG check, and formal logical entailment verification.
    Map<String, MutableContract> builders = new TreeMap<>();
    seedLocalizedTargetsOnContracts(builders, baseSnapshot, baseInspector, plan);
    synthesizeTargetContracts(
        builders,
        baseSnapshot,
        violatedIntents,
        convergedRoutes,
        selectedNextHops,
        importedByNode,
        underlayDepsByNode,
        matchedCommsByEdge,
        excludedCommsByEdge,
        edgeAsDeltaByEdge,
        ibgpEdgeKeys,
        bgpEdgesByVrf,
        forwardingByVrfPrefix,
        generatedOriginators);
    injectTier2FixedPropagationGuardrails(
        builders,
        baseSnapshot,
        baseInspector,
        plan,
        allIntents,
        violatedSet,
        targetPrefixes,
        convergedRoutes,
        selectedNextHops,
        bgpEdgesByVrf,
        forwardingByVrfPrefix,
        matchedCommsByEdge,
        excludedCommsByEdge,
        baseEval);
    closeCompositionalGuarantees(
        builders,
        baseSnapshot,
        convergedRoutes,
        selectedNextHops,
        edgeAsDeltaByEdge,
        ibgpEdgeKeys,
        edgeOverwroteMed,
        edgeOverwroteLp,
        bgpEdgesByVrf,
        forwardingByVrfPrefix,
        generatedOriginators);

    Map<String, DeviceContract> built = new TreeMap<>();
    for (Map.Entry<String, MutableContract> e : builders.entrySet()) {
      built.put(e.getKey(), e.getValue().build());
    }
    Map<String, SortedSet<String>> overlaps = computeSharedOverlaps(plan, baseInspector);
    List<String> cycleErrors = verifyDependencyGraphAcyclic(built);
    boolean acyclic = cycleErrors.isEmpty();
    conflicts.addAll(cycleErrors);
    List<String> dischargeErrors = ContractSynthesizer.verifyCompositionalDischarge(built);
    conflicts.addAll(dischargeErrors);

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
        regressedIntact);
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
        rProc != null && rProc.getRouterId() != null
            ? rProc.getRouterId()
            : inferPeerLocalIp(snap, vrf, receiver, sender, isIbgp);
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
          links.add(
              new EffectiveIgpLink(
                  vrf1, e.getNode1(), e.getNode2(), RoutingProtocol.OSPF, symCost, loc));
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
          links.add(
              new EffectiveIgpLink(
                  vrf1, e.getNode1(), e.getNode2(), RoutingProtocol.ISIS_L2, symCost, loc));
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
      for (Configuration cfg : snap.getConfigurations().values()) {
        String dev = cfg.getHostname();
        for (Interface iface : cfg.getAllInterfaces().values()) {
          if (!iface.getActive() || !vrf.equals(vrfNameOf(iface))) {
            continue;
          }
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
              SymInt newIgpMetric = adv.getIgpMetric().add(link.cost);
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
      Map<String, SymbolicRouteState> overallBest,
      Map<String, SymbolicRouteState> edgeRoutes,
      Map<String, SortedSet<String>> selectedNextHops,
      Map<String, Map<String, SymbolicRouteState>> importedByNode,
      Map<String, Set<Prefix>> underlayDepsByNode,
      Map<String, Set<StandardCommunity>> matchedCommsByEdge,
      Map<String, Set<StandardCommunity>> excludedCommsByEdge,
      Map<String, Long> edgeAsDeltaByEdge,
      Set<String> ibgpEdgeKeys,
      Set<String> edgeOverwroteMed,
      Set<String> edgeOverwroteLp,
      Map<String, List<String>> ibgpUnresolvableByNode,
      Set<String> generatedOriginators,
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

            SymbolicRouteState newBgp =
                selectNodeBest(
                    null,
                    localBgpOrigin.get(nk),
                    peerCands,
                    plan.getNodeSelection(dev, vrf, p),
                    mpEbgp,
                    mpIbgp,
                    bgpLocalized,
                    null);
            SortedSet<String> newNhs = new TreeSet<>();
            SymbolicRouteState newOverall =
                selectNodeBest(
                    underlayBest.get(nk),
                    localBgpOrigin.get(nk),
                    peerCands,
                    plan.getNodeSelection(dev, vrf, p),
                    mpEbgp,
                    mpIbgp,
                    bgpLocalized,
                    newNhs);
            if (newOverall != null
                && !newOverall.isBgpProtocol()
                && underlayNextHops.containsKey(nk)) {
              newNhs.clear();
              newNhs.addAll(underlayNextHops.get(nk));
            }

            if (newBgp == null) {
              if (prevBgp != null) {
                bgpBest.remove(nk);
                changed = true;
              }
            } else if (!newBgp.equals(prevBgp)) {
              bgpBest.put(nk, newBgp);
              changed = true;
            }
            if (newOverall == null) {
              if (prevOverall != null) {
                overallBest.remove(nk);
                selectedNextHops.remove(nk);
                changed = true;
              }
            } else if (!newOverall.equals(prevOverall) || !newNhs.equals(prevNhs)) {
              overallBest.put(nk, newOverall);
              selectedNextHops.put(nk, newNhs);
              changed = true;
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
        cfg, rmName, in, dummy, false, null, plan, null, null, null, null, prefix);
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
                || hasListOverlay(e.sender, e.exportPolicyKeys, plan, prefix));
    boolean importOverlay =
        e.importRm != null
            && (plan.hasClauseOverlay(e.receiver, e.importRm)
                || hasListOverlay(e.receiver, e.importPolicyKeys, plan, prefix));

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
      String owner, Set<String> policyKeys, SymbolicRepairPlan plan, Prefix prefix) {
    for (String pk : policyKeys) {
      String[] parts = pk.split("\\|", 3);
      if (parts.length == 3
          && "prefix_list".equals(parts[1])
          && (plan.isPrefixAddedToPrefixList(owner, parts[2], prefix)
              || plan.hasSyntheticPrefixList(owner, parts[2]))) {
        return true;
      }
      if (parts.length == 3
          && "community_list".equals(parts[1])
          && plan.hasSyntheticCommunityList(owner, parts[2])) {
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
        sCfg, tr, concrete.getStandardCommunities(), matchedCommsByEdge, excludedCommsByEdge, e);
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
      Set<String> edgeOverwroteMed,
      Set<String> edgeOverwroteLp,
      Prefix prefix) {
    ClauseTrace tr =
        PolicySliceInspector.traceRouteMap(
            rCfg, e.importRm, transmitted, e.sender, "import", Environment.Direction.IN);
    recordClauseCommunityPathConditions(
        rCfg, tr, transmitted.getStandardCommunities(), matchedCommsByEdge, excludedCommsByEdge, e);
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
      EffectiveBgpEdge e) {
    String ek = SymbolicRepairPlan.edgeKey(e.vrf, e.sender, e.receiver, trace.prefix);
    // 1. Positive community guards on the matched clause (both PERMIT and explicit DENY clauses).
    if (trace.matchedSeq != null && !inputComms.isEmpty()) {
      for (CheckedCommunityList ccl : trace.checkedCommunityLists) {
        if (!ccl.matched || ccl.seq != trace.matchedSeq) {
          continue;
        }
        CommunityList cl = ownerCfg.getCommunityLists().get(ccl.name);
        if (cl == null) {
          continue;
        }
        for (StandardCommunity comm : inputComms) {
          if (cl.matchCommunities(null, Collections.singleton(comm))) {
            matchedCommsByEdge.computeIfAbsent(ek, k -> new TreeSet<>()).add(comm);
          }
        }
      }
    }
    // 2. Negative community guards from earlier bypassed clauses (path-condition completeness).
    SortedSet<StandardCommunity> negComms =
        ContractSynthesizer.extractNegativeBypassedCommunities(ownerCfg, trace, inputComms);
    if (!negComms.isEmpty()) {
      excludedCommsByEdge.computeIfAbsent(ek, k -> new TreeSet<>()).addAll(negComms);
    }
  }

  private static final class BypassedClauseRecord {
    final EffectiveClause clause;
    final LineAction effAction;
    final Set<StandardCommunity> excludedCommunities;

    BypassedClauseRecord(
        EffectiveClause clause,
        LineAction effAction,
        Set<StandardCommunity> excludedCommunities) {
      this.clause = clause;
      this.effAction = effAction;
      this.excludedCommunities = excludedCommunities;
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
        Set<StandardCommunity> negComms =
            extractOverlayClauseExcludedCommunities(
                cv, ownerCfg, owner, rebinds, prefix, availableComms, plan);
        if (!negComms.isEmpty()) {
          bypassed.add(new BypassedClauseRecord(cv, effAction, negComms));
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
      SymbolicRepairPlan plan) {
    Set<StandardCommunity> out = new TreeSet<>();
    if (cv.communityLists.isEmpty()) {
      return out;
    }
    // If prefix-list check in a conjunction fails statically for this fixed prefix, clause is dead.
    if (!cv.prefixLists.isEmpty() && !(cv.guardExpr instanceof Disjunction)) {
      for (String rawPl : cv.prefixLists) {
        String effPl = rebinds.getOrDefault(rawPl, rawPl);
        if (!matchPrefixListOverlay(ownerCfg, owner, effPl, prefix, plan)) {
          return out;
        }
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
          ContractSynthesizer.extractTriggeringCommunitiesToExclude(cl, availableComms, extras));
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
      String edgeKey) {
    if (excludedCommsByEdge == null || bypassed.isEmpty()) {
      return;
    }
    for (BypassedClauseRecord rec : bypassed) {
      if (matchedClause != null
          && matchedAction == LineAction.PERMIT
          && rec.effAction == LineAction.PERMIT
          && hasSameEffectiveClauseMutations(rec.clause, matchedClause, owner, rmName, plan)) {
        continue;
      }
      excludedCommsByEdge
          .computeIfAbsent(edgeKey, k -> new TreeSet<>())
          .addAll(rec.excludedCommunities);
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
    if (plan.isPrefixAddedToPrefixList(owner, effPl, prefix)) {
      return true;
    }
    if (plan.hasSyntheticPrefixList(owner, effPl)) {
      return false;
    }
    RouteFilterList rfl = ownerCfg.getRouteFilterLists().get(effPl);
    return rfl != null && rfl.permits(prefix);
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
    boolean found = false;
    for (StandardCommunity c : availableComms) {
      if (plan.isCommunityAddedToCommunityList(owner, effCl, c)
          || (!syntheticOnly
              && cl != null
              && cl.matchCommunities(null, Collections.singleton(c)))) {
        matchedInClause.add(c);
        found = true;
      }
    }
    return found || communitiesSymbolic;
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
      @Nullable SortedSet<String> outSelectedPeers) {
    if (sel != null && sel.mode == SelectionMode.REQUIRE_ABSENT) {
      // Check whether any unblocked route exists; if so keep it so isolation violation is caught.
      List<SymbolicRouteState> all = collectAllCandidates(underlayCand, localBgpCand, peerCands);
      if (all.isEmpty()) {
        return null;
      }
      return pickDeterministicBest(all, multipathEbgp, multipathIbgp, outSelectedPeers);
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
    if (sel != null && sel.requiredProtocol != null) {
      List<SymbolicRouteState> protoMatched = new ArrayList<>();
      for (SymbolicRouteState c : all) {
        if (c.getProtocol() == sel.requiredProtocol) {
          protoMatched.add(c);
        }
      }
      if (!protoMatched.isEmpty()) {
        all = protoMatched;
      }
    }
    if (all.isEmpty()) {
      return null;
    }
    return pickDeterministicBest(all, multipathEbgp, multipathIbgp, outSelectedPeers);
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
      @Nullable SortedSet<String> outPeers) {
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
      List<String> conflicts) {
    if (sel.mode == SelectionMode.REQUIRE_ABSENT) {
      if (converged != null && converged.isReachableCandidate()) {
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
        chosenList.add(chosen);
        for (SymbolicRouteState comp : all) {
          if (comp == chosen) {
            continue;
          }
          boolean compIsPreferred =
              comp.getNextHopPeer() != null && sel.preferredPeers.contains(comp.getNextHopPeer());
          if (!compIsPreferred && !SymbolicRouteState.canWinOrTie(chosen, comp, false)) {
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
          } else if (compIsPreferred && !SymbolicRouteState.canWinOrTie(chosen, comp, true)) {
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
            continue;
          }
          SortedSet<String> logicalPeers = selectedNextHops.getOrDefault(nk, new TreeSet<>());
          SortedSet<String> physicalHops = new TreeSet<>();
          // For iBGP routes (including multi-peer iBGP ECMP), resolve EACH co-selected peer's
          // NEXT_HOP IP through the underlay instead of only the single representative `best`.
          boolean resolvedViaNextHopIp = false;
          if (best.getProtocol() == RoutingProtocol.IBGP) {
            Map<String, SymbolicRouteState> peerCands =
                importedByNode.getOrDefault(nk, Collections.emptyMap());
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
                  physicalHops.add(directPeer);
                  resolvedViaNextHopIp = true;
                }
              } else {
                SortedSet<String> uPeers =
                    underlayNextHops.get(SymbolicRepairPlan.nodeKey(dev, vrf, uNh.getPrefix()));
                if (uPeers != null && !uPeers.isEmpty()) {
                  physicalHops.addAll(uPeers);
                  resolvedViaNextHopIp = true;
                }
              }
            }
          }
          if (!resolvedViaNextHopIp) {
            for (String lp : logicalPeers) {
              if (hasDirectL3Edge(snap, dev, lp, vrf)) {
                physicalHops.add(lp);
              } else if (best.getNextHopIp() != null) {
                SymbolicRouteState uNh =
                    resolveUnderlayLpm(dev, vrf, best.getNextHopIp(), underlayBest);
                if (uNh != null) {
                  SortedSet<String> uPeers =
                      underlayNextHops.get(SymbolicRepairPlan.nodeKey(dev, vrf, uNh.getPrefix()));
                  if (uPeers != null) {
                    physicalHops.addAll(uPeers);
                  }
                }
              }
            }
          }
          SortedSet<String> permittedHops = new TreeSet<>();
          for (String hop : physicalHops) {
            if (isHopPermittedByAcl(snap, plan, dev, hop, vrf, p, conflicts)) {
              permittedHops.add(hop);
            } else {
              NodeSelectionDirective sel = plan.getNodeSelection(dev, vrf, p);
              if (sel != null
                  && (sel.mode == SelectionMode.REQUIRE_PRESENT
                      || sel.mode == SelectionMode.PREFER_PEERS)) {
                conflicts.add(
                    "Data-plane ACL blocks hop "
                        + dev
                        + " -> "
                        + hop
                        + " in VRF "
                        + vrf
                        + " for "
                        + p);
              }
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
      String vrf,
      Prefix prefix,
      List<String> conflicts) {
    Configuration srcCfg = snap.getConfigurations().get(src);
    Configuration dstCfg = snap.getConfigurations().get(dst);
    if (srcCfg == null || dstCfg == null) {
      return false;
    }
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
      boolean outOk =
          evaluateInterfaceAcl(
              srcCfg, outIface, outIface.getOutgoingFilter(), "out", vrf, prefix, plan, conflicts);
      boolean inOk =
          evaluateInterfaceAcl(
              dstCfg, inIface, inIface.getIncomingFilter(), "in", vrf, prefix, plan, conflicts);
      if (outOk && inOk) {
        return true;
      }
    }
    return false;
  }

  private static boolean evaluateInterfaceAcl(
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

    Flow flow = buildAclProbeFlow(cfg, iface, prefix, plan.getFlowSpec(prefix));
    return resolvedAcl.filter(flow, iface.getName(), aclsMap, cfg.getIpSpaces()).getAction()
        == LineAction.PERMIT;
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
      Configuration cfg, Interface iface, Prefix prefix, @Nullable SymbolicFlowSpec spec) {
    Ip srcIp =
        spec != null && spec.srcIp != null
            ? spec.srcIp
            : (iface.getConcreteAddress() == null ? Ip.ZERO : iface.getConcreteAddress().getIp());
    Ip dstIp =
        prefix.getPrefixLength() == 32
            ? prefix.getStartIp()
            : Ip.create(prefix.getStartIp().asLong() + 1L);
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
            generatedOriginators)) {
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
        return route.getLocalPref();
      case AS_PATH_LEN:
        return route.getAsPathLen();
      case MED:
        return route.getMed();
      case METRIC:
        return route.getIgpMetric();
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
      Set<String> generatedOriginators) {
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
          boolean permitted =
              canReachDestination(dev, vrf, p, snap, convergedRoutes, fwd, generatedOriginators);
          return (op == ConstraintOp.EQ) == (permitted == Boolean.TRUE.equals(rhs.getBoolValue()));
        }
      case NEXT_HOPS:
        {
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
          if (op == ConstraintOp.CONTAINS_ALL && rhs.getKind() == ConstraintValue.Kind.STRING_SET) {
            return nhs.containsAll(rhs.getStringSet());
          }
          if (op == ConstraintOp.DISJOINT_FROM
              && rhs.getKind() == ConstraintValue.Kind.STRING_SET) {
            return Collections.disjoint(nhs, rhs.getStringSet());
          }
          return true;
        }
      case NEXT_HOP_COUNT:
        {
          SortedSet<String> nhs =
              c.getLhs().getStage() == ObservationStage.FORWARDING
                  ? fwd.getOrDefault(dev, new TreeSet<>())
                  : selectedNextHops.getOrDefault(nk, new TreeSet<>());
          return compareSymIntAgainstValue(
              SymInt.concrete(nhs.size()), op, rhs, p, convergedRoutes);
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
          SortedSet<String> nhs =
              fwd.getOrDefault(dev, selectedNextHops.getOrDefault(nk, new TreeSet<>()));
          boolean match = nhs.size() == k;
          return (op == ConstraintOp.EQ) == (match == Boolean.TRUE.equals(rhs.getBoolValue()));
        }
      case PROTOCOL:
        return route != null
            && route.isReachableCandidate()
            && ((op == ConstraintOp.EQ) == (route.getProtocol() == rhs.getProtocolValue()));
      case LOCAL_PREF:
        return route != null
            && route.isReachableCandidate()
            && compareSymIntAgainstValue(route.getLocalPref(), op, rhs, p, convergedRoutes);
      case AS_PATH_LEN:
        return route != null
            && route.isReachableCandidate()
            && compareSymIntAgainstValue(route.getAsPathLen(), op, rhs, p, convergedRoutes);
      case MED:
        return route != null
            && route.isReachableCandidate()
            && compareSymIntAgainstValue(route.getMed(), op, rhs, p, convergedRoutes);
      case METRIC:
        return route != null
            && route.isReachableCandidate()
            && compareSymIntAgainstValue(route.getIgpMetric(), op, rhs, p, convergedRoutes);
      case ADMIN_DISTANCE:
        return route != null
            && route.isReachableCandidate()
            && compareSymIntAgainstValue(route.getAdminDistance(), op, rhs, p, convergedRoutes);
      case COMMUNITIES:
        if (route == null || !route.isReachableCandidate()) {
          return false;
        }
        StandardCommunity targetComm = rhs.getCommunityValue();
        boolean hasComm =
            route.getConcreteCommunities().contains(targetComm)
                || route.getRequiredCommunities().contains(targetComm)
                || route.isCommunitiesSymbolic();
        return op == ConstraintOp.CONTAINS
            ? hasComm
            : !route.getConcreteCommunities().contains(targetComm);
      default:
        return route != null && route.isReachableCandidate();
    }
  }

  private static boolean compareSymIntAgainstValue(
      SymInt lhs,
      ConstraintOp op,
      ConstraintValue rhsVal,
      Prefix p,
      Map<String, SymbolicRouteState> convergedRoutes) {
    SymInt rhs;
    if (rhsVal.getKind() == ConstraintValue.Kind.LONG && rhsVal.getLongValue() != null) {
      rhs = SymInt.concrete(rhsVal.getLongValue());
    } else if (rhsVal.getKind() == ConstraintValue.Kind.RELATIVE_REF
        && rhsVal.getRefPoint() != null) {
      ObservationPoint ref = rhsVal.getRefPoint();
      SymbolicRouteState refRoute =
          convergedRoutes.get(SymbolicRepairPlan.nodeKey(ref.getDevice(), ref.getVrf(), p));
      if (refRoute == null || !refRoute.isReachableCandidate()) {
        return false;
      }
      SymInt baseRef = extractNumericField(refRoute, ref.getField());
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

  // ==================== Phase 4: 3-Tier Contracts & Kahn DAG ====================

  private static void seedLocalizedTargetsOnContracts(
      Map<String, MutableContract> builders,
      SimulationSnapshot snap,
      PolicySliceInspector inspector,
      SymbolicRepairPlan plan) {
    for (String target : plan.getLocalizedTargets()) {
      String[] parts = target.split("\\|", 3);
      if (parts.length < 2) {
        continue;
      }
      String dev = parts[0];
      Configuration cfg = snap.getConfigurations().get(dev);
      if (cfg == null) {
        continue;
      }
      Set<String> vrfs = new TreeSet<>();
      if (parts.length == 3
          && ("bgp".equals(parts[1])
              || "ospf".equals(parts[1])
              || "isis".equals(parts[1])
              || "static".equals(parts[1]))
          && cfg.getVrfs().containsKey(parts[2])) {
        vrfs.add(parts[2]);
      } else {
        for (String binding : inspector.getPolicyBindingsForConfig(target)) {
          String[] bp = binding.split("\\|", 4);
          if (bp.length >= 2 && cfg.getVrfs().containsKey(bp[1])) {
            vrfs.add(bp[1]);
          }
        }
        if (vrfs.isEmpty() && parts.length == 3 && "route_map".equals(parts[1])) {
          // Resolve VRF for newly created route-maps from SymbolicRepairPlan peer attachments.
          String rmName = parts[2];
          for (Map.Entry<String, String> att : plan.getAttachedPeerPolicies().entrySet()) {
            if (!rmName.equals(att.getValue())) {
              continue;
            }
            String[] ap = att.getKey().split("\\|", 4);
            if (ap.length == 4 && dev.equals(ap[1]) && cfg.getVrfs().containsKey(ap[0])) {
              vrfs.add(ap[0]);
            }
          }
        }
        if (vrfs.isEmpty() && parts.length == 3 && "iface_acl".equals(parts[1])) {
          Interface ifc = cfg.getAllInterfaces().get(parts[2]);
          if (ifc != null && cfg.getVrfs().containsKey(vrfNameOf(ifc))) {
            vrfs.add(vrfNameOf(ifc));
          }
        }
        if (vrfs.isEmpty() && parts.length == 3 && "acl".equals(parts[1])) {
          String aclName = parts[2];
          for (Map.Entry<String, String> ab : plan.getIfaceAclBindings().entrySet()) {
            if (!aclName.equals(ab.getValue())) {
              continue;
            }
            String[] ap = ab.getKey().split("\\|", 3);
            if (ap.length == 3 && dev.equals(ap[0])) {
              Interface ifc = cfg.getAllInterfaces().get(ap[1]);
              if (ifc != null && cfg.getVrfs().containsKey(vrfNameOf(ifc))) {
                vrfs.add(vrfNameOf(ifc));
              }
            }
          }
        }
        if (vrfs.isEmpty()) {
          for (String slice : inspector.getAffectedConsumerSlicesForConfig(target)) {
            int sep = slice.indexOf('|');
            if (sep > 0) {
              String v = slice.substring(sep + 1);
              if (cfg.getVrfs().containsKey(v)) {
                vrfs.add(v);
              }
            }
          }
        }
      }
      if (vrfs.isEmpty()) {
        vrfs.add(Configuration.DEFAULT_VRF_NAME);
      }
      for (String vrf : vrfs) {
        getOrCreate(builders, dev, vrf).repairedObjects.add(target);
      }
    }
  }

  private static void synthesizeTargetContracts(
      Map<String, MutableContract> builders,
      SimulationSnapshot snap,
      List<NetworkIntent> violatedIntents,
      Map<String, SymbolicRouteState> convergedRoutes,
      Map<String, SortedSet<String>> selectedNextHops,
      Map<String, Map<String, SymbolicRouteState>> importedByNode,
      Map<String, Set<Prefix>> underlayDepsByNode,
      Map<String, Set<StandardCommunity>> matchedCommsByEdge,
      Map<String, Set<StandardCommunity>> excludedCommsByEdge,
      Map<String, Long> edgeAsDeltaByEdge,
      Set<String> ibgpEdgeKeys,
      Map<String, List<EffectiveBgpEdge>> bgpEdgesByVrf,
      Map<String, Map<String, SortedSet<String>>> forwardingByVrfPrefix,
      Set<String> generatedOriginators) {
    Deque<String[]> worklist = new ArrayDeque<>();
    Set<String> visited = new HashSet<>();

    for (NetworkIntent intent : violatedIntents) {
      MutableContract mc = getOrCreate(builders, intent.getDevice(), intent.getVrf());
      mc.repairPrefixes.addAll(intent.getTarget().getMembers());
      mc.guarantees.addAll(intent.getGoalConstraints());
      for (Prefix p : intent.getTarget().getMembers()) {
        String key = intent.getDevice() + "|" + intent.getVrf() + "|" + p;
        if (visited.add(key)) {
          worklist.add(new String[] {intent.getDevice(), intent.getVrf(), p.toString()});
        }
      }
    }

    while (!worklist.isEmpty()) {
      String[] item = worklist.poll();
      String dev = item[0];
      String vrf = item[1];
      Prefix p = Prefix.parse(item[2]);
      String nk = SymbolicRepairPlan.nodeKey(dev, vrf, p);
      MutableContract mc = getOrCreate(builders, dev, vrf);
      mc.repairPrefixes.add(p);

      SymbolicRouteState best = convergedRoutes.get(nk);
      Map<String, SortedSet<String>> fwd =
          forwardingByVrfPrefix.getOrDefault(vrf + "|" + p, Collections.emptyMap());
      if (best == null || !best.isReachableCandidate()) {
        mc.guarantees.add(
            new SymbolicConstraint(
                ObservationPoint.bestRoute(vrf, dev, PrefixTarget.of(p), RouteField.PRESENT),
                ConstraintOp.EQ,
                ConstraintValue.ofBool(false)));
        // Soundness for denied/isolated routes: emit matched DENY community guards and negative
        // community path conditions for any peer filtered by an export/import community clause.
        for (EffectiveBgpEdge e : bgpEdgesByVrf.getOrDefault(vrf, Collections.emptyList())) {
          if (!dev.equals(e.receiver) || isDownstreamInForwarding(e.sender, dev, fwd)) {
            continue;
          }
          String peerNk = SymbolicRepairPlan.nodeKey(e.sender, vrf, p);
          SymbolicRouteState peerInstalled = convergedRoutes.get(peerNk);
          emitEdgeMatchedCommunitiesIfPresent(
              builders, mc, vrf, e.sender, dev, p, peerInstalled, matchedCommsByEdge);
          emitEdgeExcludedCommunities(
              builders, mc, vrf, e.sender, dev, p, peerInstalled, excludedCommsByEdge);
        }
        continue;
      }

      mc.guarantees.add(
          new SymbolicConstraint(
              ObservationPoint.bestRoute(vrf, dev, PrefixTarget.of(p), RouteField.PRESENT),
              ConstraintOp.EQ,
              ConstraintValue.ofBool(true)));

      if (best.getProtocol() == RoutingProtocol.CONNECTED
          || best.getProtocol() == RoutingProtocol.LOCAL
          || best.getProtocol() == RoutingProtocol.STATIC
          || isLocalOriginator(snap, dev, vrf, p, best)) {
        mc.guarantees.add(
            new SymbolicConstraint(
                ObservationPoint.bestRoute(vrf, dev, PrefixTarget.of(p), RouteField.PROTOCOL),
                ConstraintOp.EQ,
                ConstraintValue.ofProtocol(best.getProtocol())));
        continue;
      }

      // Close underlay recursive next-hop prerequisites on dev.
      for (Prefix nhPfx : underlayDepsByNode.getOrDefault(nk, Collections.emptySet())) {
        mc.guarantees.add(
            new SymbolicConstraint(
                ObservationPoint.bestRoute(vrf, dev, PrefixTarget.of(nhPfx), RouteField.PRESENT),
                ConstraintOp.EQ,
                ConstraintValue.ofBool(true)));
        String nhKey = dev + "|" + vrf + "|" + nhPfx;
        if (visited.add(nhKey)) {
          worklist.add(new String[] {dev, vrf, nhPfx.toString()});
        }
      }

      SortedSet<String> nhs = selectedNextHops.getOrDefault(nk, new TreeSet<>());
      Map<String, SymbolicRouteState> peerCands =
          importedByNode.getOrDefault(nk, Collections.emptyMap());

      // Also emit matched DENY community guards and negative bypassed-clause community exclusions
      // for any filtered/denied non-downstream BGP peer edge.
      for (EffectiveBgpEdge e : bgpEdgesByVrf.getOrDefault(vrf, Collections.emptyList())) {
        if (!dev.equals(e.receiver)
            || peerCands.containsKey(e.sender)
            || isDownstreamInForwarding(e.sender, dev, fwd)) {
          continue;
        }
        SymbolicRouteState peerInstalled =
            convergedRoutes.get(SymbolicRepairPlan.nodeKey(e.sender, vrf, p));
        emitEdgeMatchedCommunitiesIfPresent(
            builders, mc, vrf, e.sender, dev, p, peerInstalled, matchedCommsByEdge);
        emitEdgeExcludedCommunities(
            builders, mc, vrf, e.sender, dev, p, peerInstalled, excludedCommsByEdge);
      }

      for (String peer : nhs) {
        if (isDownstreamInForwarding(peer, dev, fwd)) {
          continue;
        }
        String peerNk = SymbolicRepairPlan.nodeKey(peer, vrf, p);
        SymbolicRouteState peerInstalled = convergedRoutes.get(peerNk);
        boolean peerOnlyGenerated =
            generatedOriginators.contains(peerNk)
                && (peerInstalled == null || !peerInstalled.isReachableCandidate());
        MutableContract peerMc = getOrCreate(builders, peer, vrf);
        peerMc.repairPrefixes.add(p);
        if (!peerOnlyGenerated) {
          SymbolicConstraint peerPresent =
              new SymbolicConstraint(
                  ObservationPoint.bestRoute(vrf, peer, PrefixTarget.of(p), RouteField.PRESENT),
                  ConstraintOp.EQ,
                  ConstraintValue.ofBool(true));
          mc.assumptions.add(peerPresent);
          peerMc.guarantees.add(peerPresent);
        }

        // Record matched (CONTAINS) and bypassed-clause negative (NOT_CONTAINS) community
        // dependencies from peer -> dev ONLY when peer's installed best route is BGP.
        emitEdgeMatchedCommunities(
            peerMc, mc, vrf, peer, dev, p, peerInstalled, matchedCommsByEdge);
        emitEdgeExcludedCommunities(
            builders, mc, vrf, peer, dev, p, peerInstalled, excludedCommsByEdge);

        // Emit exact minimal relative preference assumptions against competing peers (including
        // edge AS-path prepend offset) and exact ECMP tie equations across co-selected peers.
        SymbolicRouteState chosenRoute = peerCands.get(peer);
        if (chosenRoute != null && chosenRoute.isBgpProtocol()) {
          String peerEk = SymbolicRepairPlan.edgeKey(vrf, peer, dev, p);
          long peerDelta = edgeAsDeltaByEdge.getOrDefault(peerEk, 1L);
          boolean peerIsIbgp = ibgpEdgeKeys.contains(peerEk);
          for (Map.Entry<String, SymbolicRouteState> comp : peerCands.entrySet()) {
            String compPeer = comp.getKey();
            if (isDownstreamInForwarding(compPeer, dev, fwd)) {
              continue;
            }
            SymbolicRouteState compRoute = comp.getValue();
            if (!compRoute.isBgpProtocol()) {
              continue;
            }
            SymbolicRouteState compInstalled =
                convergedRoutes.get(SymbolicRepairPlan.nodeKey(compPeer, vrf, p));
            MutableContract compMc = getOrCreate(builders, compPeer, vrf);
            emitEdgeMatchedCommunities(
                compMc, mc, vrf, compPeer, dev, p, compInstalled, matchedCommsByEdge);
            emitEdgeExcludedCommunities(
                builders, mc, vrf, compPeer, dev, p, compInstalled, excludedCommsByEdge);
            if (peerInstalled == null
                || !peerInstalled.isBgpProtocol()
                || compInstalled == null
                || !compInstalled.isBgpProtocol()) {
              continue;
            }
            String compEk = SymbolicRepairPlan.edgeKey(vrf, compPeer, dev, p);
            long compDelta = edgeAsDeltaByEdge.getOrDefault(compEk, 1L);
            boolean bothIbgp = peerIsIbgp && ibgpEdgeKeys.contains(compEk);
            if (nhs.contains(compPeer)) {
              // ECMP co-winner: emit exact AS-path offset equality, and (when MED/LOCAL_PREF
              // genuinely propagate across iBGP edges under RFC 4271 / Batfish export rules)
              // exact MED and LOCAL_PREF equalities once per pair.
              if (peer.compareTo(compPeer) < 0) {
                mc.assumptions.add(
                    new SymbolicConstraint(
                        ObservationPoint.bestRoute(
                            vrf, compPeer, PrefixTarget.of(p), RouteField.AS_PATH_LEN),
                        ConstraintOp.EQ,
                        ConstraintValue.relativeRef(
                            ObservationPoint.bestRoute(
                                vrf, peer, PrefixTarget.of(p), RouteField.AS_PATH_LEN),
                            peerDelta - compDelta)));
                boolean compIsIbgp = ibgpEdgeKeys.contains(compEk);
                if (bothIbgp) {
                  long peerMedDelta =
                      chosenRoute.getMed().getConstant() - peerInstalled.getMed().getConstant();
                  long compMedDelta =
                      compRoute.getMed().getConstant() - compInstalled.getMed().getConstant();
                  mc.assumptions.add(
                      new SymbolicConstraint(
                          ObservationPoint.bestRoute(
                              vrf, compPeer, PrefixTarget.of(p), RouteField.MED),
                          ConstraintOp.EQ,
                          ConstraintValue.relativeRef(
                              ObservationPoint.bestRoute(
                                  vrf, peer, PrefixTarget.of(p), RouteField.MED),
                              peerMedDelta - compMedDelta)));
                  long peerLpDelta =
                      chosenRoute.getLocalPref().getConstant()
                          - peerInstalled.getLocalPref().getConstant();
                  long compLpDelta =
                      compRoute.getLocalPref().getConstant()
                          - compInstalled.getLocalPref().getConstant();
                  mc.assumptions.add(
                      new SymbolicConstraint(
                          ObservationPoint.bestRoute(
                              vrf, compPeer, PrefixTarget.of(p), RouteField.LOCAL_PREF),
                          ConstraintOp.EQ,
                          ConstraintValue.relativeRef(
                              ObservationPoint.bestRoute(
                                  vrf, peer, PrefixTarget.of(p), RouteField.LOCAL_PREF),
                              peerLpDelta - compLpDelta)));
                } else if (peerIsIbgp && !compIsIbgp && chosenRoute.getMed().isConcrete()) {
                  long peerMedDelta =
                      chosenRoute.getMed().getConstant() - peerInstalled.getMed().getConstant();
                  mc.assumptions.add(
                      new SymbolicConstraint(
                          ObservationPoint.bestRoute(
                              vrf, peer, PrefixTarget.of(p), RouteField.MED),
                          ConstraintOp.EQ,
                          ConstraintValue.ofLong(
                              compRoute.getMed().getConstant() - peerMedDelta)));
                } else if (!peerIsIbgp && compIsIbgp && compRoute.getMed().isConcrete()) {
                  long compMedDelta =
                      compRoute.getMed().getConstant() - compInstalled.getMed().getConstant();
                  mc.assumptions.add(
                      new SymbolicConstraint(
                          ObservationPoint.bestRoute(
                              vrf, compPeer, PrefixTarget.of(p), RouteField.MED),
                          ConstraintOp.EQ,
                          ConstraintValue.ofLong(
                              chosenRoute.getMed().getConstant() - compMedDelta)));
                }
              }
              continue;
            }
            SymInt.Order lpOrd = chosenRoute.getLocalPref().compareDomain(compRoute.getLocalPref());
            if (lpOrd == SymInt.Order.DEFINITELY_GREATER
                || !chosenRoute.getLocalPref().isConcrete()) {
              if (bothIbgp || !chosenRoute.getLocalPref().isConcrete()) {
                long lpOffset =
                    bothIbgp
                        ? (compRoute.getLocalPref().getConstant()
                                - compInstalled.getLocalPref().getConstant())
                            - (chosenRoute.getLocalPref().getConstant()
                                - peerInstalled.getLocalPref().getConstant())
                        : 0L;
                mc.assumptions.add(
                    new SymbolicConstraint(
                        ObservationPoint.bestRoute(
                            vrf, peer, PrefixTarget.of(p), RouteField.LOCAL_PREF),
                        ConstraintOp.GE,
                        ConstraintValue.relativeRef(
                            ObservationPoint.bestRoute(
                                vrf, compPeer, PrefixTarget.of(p), RouteField.LOCAL_PREF),
                            lpOffset)));
              }
            } else {
              if (bothIbgp) {
                long peerLpDelta =
                    chosenRoute.getLocalPref().getConstant()
                        - peerInstalled.getLocalPref().getConstant();
                long compLpDelta =
                    compRoute.getLocalPref().getConstant()
                        - compInstalled.getLocalPref().getConstant();
                mc.assumptions.add(
                    new SymbolicConstraint(
                        ObservationPoint.bestRoute(
                            vrf, peer, PrefixTarget.of(p), RouteField.LOCAL_PREF),
                        ConstraintOp.GE,
                        ConstraintValue.relativeRef(
                            ObservationPoint.bestRoute(
                                vrf, compPeer, PrefixTarget.of(p), RouteField.LOCAL_PREF),
                            compLpDelta - peerLpDelta)));
              }
              long chosenAs = chosenRoute.getAsPathLen().getConstant();
              long compAs = compRoute.getAsPathLen().getConstant();
              ConstraintOp asOp = chosenAs < compAs ? ConstraintOp.LT : ConstraintOp.LE;
              mc.assumptions.add(
                  new SymbolicConstraint(
                      ObservationPoint.bestRoute(
                          vrf, peer, PrefixTarget.of(p), RouteField.AS_PATH_LEN),
                      asOp,
                      ConstraintValue.relativeRef(
                          ObservationPoint.bestRoute(
                              vrf, compPeer, PrefixTarget.of(p), RouteField.AS_PATH_LEN),
                          compDelta - peerDelta)));
            }
            // Do NOT enqueue non-winning competitor `compPeer` into the full preference worklist:
            // `closeCompositionalGuarantees` discharges `compPeer`'s required attribute bounds back
            // to `compPeer`'s chosen upstream without creating symmetric diamond cycles (e.g.,
            // r1 <-> r3 when both siblings learn from r2 and peer with each other).
          }
        }

        if (!peerOnlyGenerated) {
          String pKey = peer + "|" + vrf + "|" + p;
          if (visited.add(pKey)) {
            worklist.add(new String[] {peer, vrf, p.toString()});
          }
        }
      }
    }
  }

  private static void emitEdgeMatchedCommunities(
      MutableContract peerMc,
      MutableContract consumerMc,
      String vrf,
      String peer,
      String dev,
      Prefix p,
      @Nullable SymbolicRouteState peerInstalled,
      Map<String, Set<StandardCommunity>> matchedCommsByEdge) {
    if (peerInstalled == null || !peerInstalled.isBgpProtocol()) {
      return;
    }
    for (StandardCommunity comm :
        matchedCommsByEdge.getOrDefault(
            SymbolicRepairPlan.edgeKey(vrf, peer, dev, p), Collections.emptySet())) {
      if (peerInstalled.getConcreteCommunities().contains(comm)
          || peerInstalled.getRequiredCommunities().contains(comm)
          || peerInstalled.isCommunitiesSymbolic()) {
        SymbolicConstraint commC =
            new SymbolicConstraint(
                ObservationPoint.bestRoute(vrf, peer, PrefixTarget.of(p), RouteField.COMMUNITIES),
                ConstraintOp.CONTAINS,
                ConstraintValue.ofCommunity(comm));
        consumerMc.assumptions.add(commC);
        peerMc.guarantees.add(commC);
      }
    }
  }

  private static void emitEdgeMatchedCommunitiesIfPresent(
      Map<String, MutableContract> builders,
      MutableContract consumerMc,
      String vrf,
      String peer,
      String dev,
      Prefix p,
      @Nullable SymbolicRouteState peerInstalled,
      Map<String, Set<StandardCommunity>> matchedCommsByEdge) {
    if (peerInstalled == null || !peerInstalled.isBgpProtocol()) {
      return;
    }
    Set<StandardCommunity> matched =
        matchedCommsByEdge.getOrDefault(
            SymbolicRepairPlan.edgeKey(vrf, peer, dev, p), Collections.emptySet());
    if (matched.isEmpty()) {
      return;
    }
    MutableContract peerMc = getOrCreate(builders, peer, vrf);
    boolean added = false;
    for (StandardCommunity comm : matched) {
      if (peerInstalled.getConcreteCommunities().contains(comm)
          || peerInstalled.getRequiredCommunities().contains(comm)
          || peerInstalled.isCommunitiesSymbolic()) {
        SymbolicConstraint commC =
            new SymbolicConstraint(
                ObservationPoint.bestRoute(vrf, peer, PrefixTarget.of(p), RouteField.COMMUNITIES),
                ConstraintOp.CONTAINS,
                ConstraintValue.ofCommunity(comm));
        consumerMc.assumptions.add(commC);
        peerMc.guarantees.add(commC);
        added = true;
      }
    }
    if (added && !peerMc.repairPrefixes.contains(p)) {
      peerMc.protectedPrefixes.add(p);
    }
  }

  private static void emitEdgeExcludedCommunities(
      Map<String, MutableContract> builders,
      MutableContract consumerMc,
      String vrf,
      String peer,
      String dev,
      Prefix p,
      @Nullable SymbolicRouteState peerInstalled,
      Map<String, Set<StandardCommunity>> excludedCommsByEdge) {
    if (peerInstalled == null || !peerInstalled.isBgpProtocol()) {
      return;
    }
    Set<StandardCommunity> excluded =
        excludedCommsByEdge.getOrDefault(
            SymbolicRepairPlan.edgeKey(vrf, peer, dev, p), Collections.emptySet());
    if (excluded.isEmpty()) {
      return;
    }
    MutableContract peerMc = getOrCreate(builders, peer, vrf);
    for (StandardCommunity comm : excluded) {
      if (peerInstalled.getConcreteCommunities().contains(comm)
          || peerInstalled.getRequiredCommunities().contains(comm)) {
        continue;
      }
      SymbolicConstraint notComm =
          new SymbolicConstraint(
              ObservationPoint.bestRoute(vrf, peer, PrefixTarget.of(p), RouteField.COMMUNITIES),
              ConstraintOp.NOT_CONTAINS,
              ConstraintValue.ofCommunity(comm));
      consumerMc.assumptions.add(notComm);
      peerMc.guarantees.add(notComm);
      if (!peerMc.repairPrefixes.contains(p)) {
        peerMc.protectedPrefixes.add(p);
      }
    }
  }

  private static final class TransferLink {
    final String parentKey;
    final String parentDev;
    final String vrf;
    final Prefix prefix;
    final RouteField field;
    final long delta;

    TransferLink(
        String parentKey,
        String parentDev,
        String vrf,
        Prefix prefix,
        RouteField field,
        long delta) {
      this.parentKey = parentKey;
      this.parentDev = parentDev;
      this.vrf = vrf;
      this.prefix = prefix;
      this.field = field;
      this.delta = delta;
    }
  }

  private static final class RootChain {
    final String key;
    final String dev;
    final String vrf;
    final Prefix prefix;
    final RouteField field;
    final long shift;

    RootChain(
        String key, String dev, String vrf, Prefix prefix, RouteField field, long shift) {
      this.key = key;
      this.dev = dev;
      this.vrf = vrf;
      this.prefix = prefix;
      this.field = field;
      this.shift = shift;
    }
  }

  /**
   * Compositional discharge closure ensuring {@code AND_{u in Pred(R)} G_u => A_R} for every
   * synthesized {@link DeviceContract} while keeping shared-ancestor parameters fully symbolic:
   *
   * <ol>
   *   <li>Phase A emits symbolic affine transfer guarantees ({@code G_u: u.field == w.field + d})
   *       up to BGP/IGP roots so diamond/chain relations discharge universally for all {@code k}
   *       without pinning constants on shared roots.
   *   <li>Phase B closes unary and community assumptions/guarantees upstream to route originators.
   *   <li>Phase C runs {@link ContractSynthesizer#verifyCompositionalDischarge} and, ONLY when
   *       genuinely independent roots remain un-discharged, tightens those root boundaries using
   *       their converged {@link SymInt} domains {@code [minValue, maxValue]}.
   * </ol>
   */
  private static void closeCompositionalGuarantees(
      Map<String, MutableContract> builders,
      SimulationSnapshot snap,
      Map<String, SymbolicRouteState> convergedRoutes,
      Map<String, SortedSet<String>> selectedNextHops,
      Map<String, Long> edgeAsDeltaByEdge,
      Set<String> ibgpEdgeKeys,
      Set<String> edgeOverwroteMed,
      Set<String> edgeOverwroteLp,
      Map<String, List<EffectiveBgpEdge>> bgpEdgesByVrf,
      Map<String, Map<String, SortedSet<String>>> forwardingByVrfPrefix,
      Set<String> generatedOriginators) {
    // Phase A: Symbolic affine / difference-bound transfer closure for RELATIVE_REF assumptions.
    Map<String, TransferLink> transferParents =
        emitSymbolicAffineTransfers(
            builders,
            snap,
            convergedRoutes,
            selectedNextHops,
            ibgpEdgeKeys,
            edgeOverwroteMed,
            edgeOverwroteLp,
            forwardingByVrfPrefix,
            generatedOriginators);

    // Phase B: Fixed-point discharge for unary and community constraints.
    runUnaryAndCommunityClosure(
        builders,
        snap,
        convergedRoutes,
        selectedNextHops,
        edgeAsDeltaByEdge,
        ibgpEdgeKeys,
        bgpEdgesByVrf,
        forwardingByVrfPrefix,
        generatedOriginators);

    // Phase C: Check symbolic affine discharge; tighten ONLY un-discharged independent roots
    // using their converged SymInt domains (never falling back to baseEval).
    Map<String, DeviceContract> interim = new TreeMap<>();
    for (Map.Entry<String, MutableContract> e : builders.entrySet()) {
      interim.put(e.getKey(), e.getValue().build());
    }
    if (ContractSynthesizer.verifyCompositionalDischarge(interim).isEmpty()) {
      return;
    }

    boolean addedRootBounds = false;
    for (MutableContract mc : new ArrayList<>(builders.values())) {
      for (SymbolicConstraint a : new ArrayList<>(mc.assumptions)) {
        if (a.getRhs().getKind() != ConstraintValue.Kind.RELATIVE_REF
            || a.getRhs().getRefPoint() == null) {
          continue;
        }
        ObservationPoint lhs = a.getLhs();
        ObservationPoint ref = a.getRhs().getRefPoint();
        long offset = a.getRhs().getOffset();
        for (Prefix m : lhs.getTarget().getMembers()) {
          Prefix refP = ref.getTarget().contains(m) ? m : ref.getTarget().getRepresentative();
          RootChain r1 =
              resolveSymbolicRoot(
                  lhs.getDevice(), lhs.getVrf(), m, lhs.getField(), transferParents);
          RootChain r2 =
              resolveSymbolicRoot(
                  ref.getDevice(), ref.getVrf(), refP, ref.getField(), transferParents);
          if (r1.key.equals(r2.key)) {
            continue;
          }
          SymInt s1 = readConvergedSymInt(r1.dev, r1.vrf, r1.prefix, r1.field, convergedRoutes);
          SymInt s2 = readConvergedSymInt(r2.dev, r2.vrf, r2.prefix, r2.field, convergedRoutes);
          if (s1 == null || s2 == null) {
            continue;
          }
          if (tightenIndependentRootPair(
              builders,
              r1,
              s1,
              a.getOp(),
              r2,
              s2,
              offset,
              mc.repairPrefixes.contains(m),
              mc.repairPrefixes.contains(refP))) {
            addedRootBounds = true;
          }
        }
      }
    }

    if (addedRootBounds) {
      runUnaryAndCommunityClosure(
          builders,
          snap,
          convergedRoutes,
          selectedNextHops,
          edgeAsDeltaByEdge,
          ibgpEdgeKeys,
          bgpEdgesByVrf,
          forwardingByVrfPrefix,
          generatedOriginators);
    }
  }

  private static Map<String, TransferLink> emitSymbolicAffineTransfers(
      Map<String, MutableContract> builders,
      SimulationSnapshot snap,
      Map<String, SymbolicRouteState> convergedRoutes,
      Map<String, SortedSet<String>> selectedNextHops,
      Set<String> ibgpEdgeKeys,
      Set<String> edgeOverwroteMed,
      Set<String> edgeOverwroteLp,
      Map<String, Map<String, SortedSet<String>>> forwardingByVrfPrefix,
      Set<String> generatedOriginators) {
    Map<String, TransferLink> transferParents = new LinkedHashMap<>();
    Deque<Object[]> queue = new ArrayDeque<>();
    Set<String> seen = new HashSet<>();

    for (MutableContract mc : new ArrayList<>(builders.values())) {
      for (SymbolicConstraint a : new ArrayList<>(mc.assumptions)) {
        if (a.getRhs().getKind() != ConstraintValue.Kind.RELATIVE_REF
            || a.getRhs().getRefPoint() == null) {
          continue;
        }
        ObservationPoint lhs = a.getLhs();
        ObservationPoint ref = a.getRhs().getRefPoint();
        for (Prefix m : lhs.getTarget().getMembers()) {
          Prefix refP = ref.getTarget().contains(m) ? m : ref.getTarget().getRepresentative();
          String k1 = numericClosureKey(lhs.getDevice(), lhs.getVrf(), m, lhs.getField());
          if (seen.add(k1)) {
            queue.add(
                new Object[] {
                  lhs.getDevice(), lhs.getVrf(), m, lhs.getField(), mc.repairPrefixes.contains(m)
                });
          }
          String k2 = numericClosureKey(ref.getDevice(), ref.getVrf(), refP, ref.getField());
          if (seen.add(k2)) {
            queue.add(
                new Object[] {
                  ref.getDevice(),
                  ref.getVrf(),
                  refP,
                  ref.getField(),
                  mc.repairPrefixes.contains(refP)
                });
          }
        }
      }
    }

    while (!queue.isEmpty()) {
      Object[] item = queue.poll();
      String dev = (String) item[0];
      String vrf = (String) item[1];
      Prefix p = (Prefix) item[2];
      RouteField field = (RouteField) item[3];
      boolean asRepair = (Boolean) item[4];

      String nk = SymbolicRepairPlan.nodeKey(dev, vrf, p);
      SymbolicRouteState best = convergedRoutes.get(nk);
      if (best == null || !best.isReachableCandidate()) {
        continue;
      }
      MutableContract uMc = getOrCreate(builders, dev, vrf);
      recordContractPrefix(uMc, p, asRepair);
      uMc.guarantees.add(
          new SymbolicConstraint(
              ObservationPoint.bestRoute(vrf, dev, PrefixTarget.of(p), RouteField.PRESENT),
              ConstraintOp.EQ,
              ConstraintValue.ofBool(true)));
      if (isLocalOriginator(snap, dev, vrf, p, best)) {
        continue;
      }

      Map<String, SortedSet<String>> fwd =
          forwardingByVrfPrefix.getOrDefault(vrf + "|" + p, Collections.emptyMap());
      boolean emittedTransfer = false;
      for (String up : selectedNextHops.getOrDefault(nk, new TreeSet<>())) {
        if (emittedTransfer || isDownstreamInForwarding(up, dev, fwd)) {
          continue;
        }
        String upNk = SymbolicRepairPlan.nodeKey(up, vrf, p);
        SymbolicRouteState upBest = convergedRoutes.get(upNk);
        if (upBest == null || !upBest.isReachableCandidate()) {
          continue;
        }
        DeltaRange deltaRange =
            symbolicTransferDeltaRange(
                best,
                upBest,
                field,
                ibgpEdgeKeys,
                edgeOverwroteMed,
                edgeOverwroteLp,
                vrf,
                up,
                dev,
                p);
        if (deltaRange == null) {
          continue;
        }
        MutableContract upMc = getOrCreate(builders, up, vrf);
        recordContractPrefix(upMc, p, asRepair);
        if (!generatedOriginators.contains(upNk) || upBest.isReachableCandidate()) {
          SymbolicConstraint upPres =
              new SymbolicConstraint(
                  ObservationPoint.bestRoute(vrf, up, PrefixTarget.of(p), RouteField.PRESENT),
                  ConstraintOp.EQ,
                  ConstraintValue.ofBool(true));
          uMc.assumptions.add(upPres);
          upMc.guarantees.add(upPres);
        }
        ObservationPoint devPt = ObservationPoint.bestRoute(vrf, dev, PrefixTarget.of(p), field);
        ObservationPoint upPt = ObservationPoint.bestRoute(vrf, up, PrefixTarget.of(p), field);
        if (deltaRange.min == deltaRange.max) {
          uMc.guarantees.add(
              new SymbolicConstraint(
                  devPt, ConstraintOp.EQ, ConstraintValue.relativeRef(upPt, deltaRange.min)));
          String uKey = numericClosureKey(dev, vrf, p, field);
          String upKey = numericClosureKey(up, vrf, p, field);
          transferParents.put(uKey, new TransferLink(upKey, up, vrf, p, field, deltaRange.min));
        } else {
          // Bounded symbolic delta (e.g., symbolic prepend range [dMin, dMax]): emit two-sided
          // Difference Logic guarantees `w + dMin <= u <= w + dMax`.
          uMc.guarantees.add(
              new SymbolicConstraint(
                  devPt, ConstraintOp.GE, ConstraintValue.relativeRef(upPt, deltaRange.min)));
          uMc.guarantees.add(
              new SymbolicConstraint(
                  devPt, ConstraintOp.LE, ConstraintValue.relativeRef(upPt, deltaRange.max)));
        }
        String upKey = numericClosureKey(up, vrf, p, field);
        if (seen.add(upKey)) {
          queue.add(new Object[] {up, vrf, p, field, asRepair});
        }
        emittedTransfer = true;
      }
    }
    return transferParents;
  }

  private static final class DeltaRange {
    final long min;
    final long max;

    DeltaRange(long min, long max) {
      this.min = min;
      this.max = max;
    }
  }

  /**
   * Computes the exact or bounded symbolic transfer delta range {@code [min, max]} for {@code
   * child.field - parent.field} along an accepted hop, using exact per-(edge, prefix) matched
   * clause overwrite tracking (not whole-route-map over-approximation).
   */
  @Nullable
  private static DeltaRange symbolicTransferDeltaRange(
      SymbolicRouteState child,
      SymbolicRouteState parent,
      RouteField field,
      Set<String> ibgpEdgeKeys,
      Set<String> edgeOverwroteMed,
      Set<String> edgeOverwroteLp,
      String vrf,
      String parentDev,
      String childDev,
      Prefix p) {
    SymInt cVal = extractNumericField(child, field);
    SymInt pVal = extractNumericField(parent, field);
    if (cVal == null || pVal == null) {
      return null;
    }
    String ek = SymbolicRepairPlan.edgeKey(vrf, parentDev, childDev, p);
    if (field == RouteField.AS_PATH_LEN) {
      if (!child.isBgpProtocol() || !parent.isBgpProtocol()) {
        return null;
      }
      if (cVal.getTerms().equals(pVal.getTerms())) {
        long d = cVal.getConstant() - pVal.getConstant();
        return new DeltaRange(d, d);
      }
      if (containsAllParentTerms(cVal, pVal)) {
        long[] r = cVal.diffRange(pVal);
        return new DeltaRange(r[0], r[1]);
      }
      return null;
    }
    if (field == RouteField.METRIC && !child.isBgpProtocol() && !parent.isBgpProtocol()) {
      if (cVal.getTerms().equals(pVal.getTerms())) {
        long d = cVal.getConstant() - pVal.getConstant();
        return new DeltaRange(d, d);
      }
      if (containsAllParentTerms(cVal, pVal)) {
        long[] r = cVal.diffRange(pVal);
        return new DeltaRange(r[0], r[1]);
      }
      return null;
    }
    // Under RFC 4271 / Batfish export rules, MED and LOCAL_PREF transfer transitively only across
    // iBGP sessions whose matched export/import clauses for (edge, prefix) did not overwrite them.
    if (field == RouteField.MED
        && child.isBgpProtocol()
        && parent.isBgpProtocol()
        && ibgpEdgeKeys.contains(ek)
        && !edgeOverwroteMed.contains(ek)
        && cVal.getTerms().equals(pVal.getTerms())) {
      long d = cVal.getConstant() - pVal.getConstant();
      return new DeltaRange(d, d);
    }
    if (field == RouteField.LOCAL_PREF
        && child.isBgpProtocol()
        && parent.isBgpProtocol()
        && ibgpEdgeKeys.contains(ek)
        && !edgeOverwroteLp.contains(ek)
        && cVal.getTerms().equals(pVal.getTerms())) {
      long d = cVal.getConstant() - pVal.getConstant();
      return new DeltaRange(d, d);
    }
    return null;
  }

  private static boolean containsAllParentTerms(SymInt child, SymInt parent) {
    for (Map.Entry<String, Long> e : parent.getTerms().entrySet()) {
      if (!Objects.equals(child.getTerms().get(e.getKey()), e.getValue())) {
        return false;
      }
    }
    return true;
  }

  private static void runUnaryAndCommunityClosure(
      Map<String, MutableContract> builders,
      SimulationSnapshot snap,
      Map<String, SymbolicRouteState> convergedRoutes,
      Map<String, SortedSet<String>> selectedNextHops,
      Map<String, Long> edgeAsDeltaByEdge,
      Set<String> ibgpEdgeKeys,
      Map<String, List<EffectiveBgpEdge>> bgpEdgesByVrf,
      Map<String, Map<String, SortedSet<String>>> forwardingByVrfPrefix,
      Set<String> generatedOriginators) {
    int maxPasses = Math.max(12, snap.getConfigurations().size() * 4);
    for (int pass = 0; pass < maxPasses; pass++) {
      boolean changed = false;

      // 1. Discharge every non-RELATIVE_REF assumption into its provider contract.
      for (MutableContract mc : new ArrayList<>(builders.values())) {
        for (SymbolicConstraint a : new ArrayList<>(mc.assumptions)) {
          if (a.getRhs().getKind() == ConstraintValue.Kind.RELATIVE_REF) {
            continue;
          }
          ObservationPoint lhs = a.getLhs();
          if (!lhs.getDevice().equals(mc.device) || !lhs.getVrf().equals(mc.vrf)) {
            MutableContract prov = getOrCreate(builders, lhs.getDevice(), lhs.getVrf());
            if (prov.guarantees.add(a)) {
              changed = true;
            }
            for (Prefix m : lhs.getTarget().getMembers()) {
              recordContractPrefix(prov, m, mc.repairPrefixes.contains(m));
            }
          }
        }
      }

      // 2. Transitively close unary numeric & community guarantees upstream across BGP hops.
      for (MutableContract mc : new ArrayList<>(builders.values())) {
        for (SymbolicConstraint g : new ArrayList<>(mc.guarantees)) {
          ObservationPoint lhs = g.getLhs();
          if (lhs.getStage() != ObservationStage.BEST_ROUTE
              || !lhs.getDevice().equals(mc.device)
              || !lhs.getVrf().equals(mc.vrf)
              || g.getRhs().getKind() == ConstraintValue.Kind.RELATIVE_REF) {
            continue;
          }
          for (Prefix p : lhs.getTarget().getMembers()) {
            String nk = SymbolicRepairPlan.nodeKey(mc.device, mc.vrf, p);
            SymbolicRouteState best = convergedRoutes.get(nk);
            if (best == null
                || !best.isReachableCandidate()
                || isLocalOriginator(snap, mc.device, mc.vrf, p, best)) {
              continue;
            }
            Map<String, SortedSet<String>> fwd =
                forwardingByVrfPrefix.getOrDefault(mc.vrf + "|" + p, Collections.emptyMap());
            for (String up : selectedNextHops.getOrDefault(nk, new TreeSet<>())) {
              if (isDownstreamInForwarding(up, mc.device, fwd)) {
                continue;
              }
              String upNk = SymbolicRepairPlan.nodeKey(up, mc.vrf, p);
              SymbolicRouteState upBest = convergedRoutes.get(upNk);
              if (upBest == null || !upBest.isReachableCandidate()) {
                continue;
              }
              MutableContract upMc = getOrCreate(builders, up, mc.vrf);
              recordContractPrefix(upMc, p, mc.repairPrefixes.contains(p));
              if (!generatedOriginators.contains(upNk) || upBest.isReachableCandidate()) {
                SymbolicConstraint upPres =
                    new SymbolicConstraint(
                        ObservationPoint.bestRoute(
                            mc.vrf, up, PrefixTarget.of(p), RouteField.PRESENT),
                        ConstraintOp.EQ,
                        ConstraintValue.ofBool(true));
                if (mc.assumptions.add(upPres)) {
                  changed = true;
                }
                if (upMc.guarantees.add(upPres)) {
                  changed = true;
                }
              }
              if (!upBest.isBgpProtocol()) {
                continue;
              }
              String ek = SymbolicRepairPlan.edgeKey(mc.vrf, up, mc.device, p);
              if (lhs.getField() == RouteField.AS_PATH_LEN
                  && g.getRhs().getKind() == ConstraintValue.Kind.LONG
                  && g.getRhs().getLongValue() != null) {
                long delta = edgeAsDeltaByEdge.getOrDefault(ek, 1L);
                long req = Math.max(0L, g.getRhs().getLongValue() - delta);
                long actualUp = upBest.getAsPathLen().getConstant();
                if (numericSatisfies(actualUp, g.getOp(), req)) {
                  SymbolicConstraint upAs =
                      new SymbolicConstraint(
                          ObservationPoint.bestRoute(
                              mc.vrf, up, PrefixTarget.of(p), RouteField.AS_PATH_LEN),
                          g.getOp(),
                          ConstraintValue.ofLong(req));
                  if (mc.assumptions.add(upAs)) {
                    changed = true;
                  }
                  if (upMc.guarantees.add(upAs)) {
                    changed = true;
                  }
                }
              } else if (lhs.getField() == RouteField.MED
                  && ibgpEdgeKeys.contains(ek)
                  && g.getRhs().getKind() == ConstraintValue.Kind.LONG
                  && g.getRhs().getLongValue() != null) {
                long req = g.getRhs().getLongValue();
                long actualUp = upBest.getMed().getConstant();
                if (numericSatisfies(actualUp, g.getOp(), req)
                    && best.getMed().getConstant() == actualUp) {
                  SymbolicConstraint upMed =
                      new SymbolicConstraint(
                          ObservationPoint.bestRoute(
                              mc.vrf, up, PrefixTarget.of(p), RouteField.MED),
                          g.getOp(),
                          ConstraintValue.ofLong(req));
                  if (mc.assumptions.add(upMed)) {
                    changed = true;
                  }
                  if (upMc.guarantees.add(upMed)) {
                    changed = true;
                  }
                }
              } else if (lhs.getField() == RouteField.LOCAL_PREF
                  && ibgpEdgeKeys.contains(ek)
                  && g.getRhs().getKind() == ConstraintValue.Kind.LONG
                  && g.getRhs().getLongValue() != null) {
                long req = g.getRhs().getLongValue();
                long actualUp = upBest.getLocalPref().getConstant();
                if (numericSatisfies(actualUp, g.getOp(), req)
                    && best.getLocalPref().getConstant() == actualUp) {
                  SymbolicConstraint upLp =
                      new SymbolicConstraint(
                          ObservationPoint.bestRoute(
                              mc.vrf, up, PrefixTarget.of(p), RouteField.LOCAL_PREF),
                          g.getOp(),
                          ConstraintValue.ofLong(req));
                  if (mc.assumptions.add(upLp)) {
                    changed = true;
                  }
                  if (upMc.guarantees.add(upLp)) {
                    changed = true;
                  }
                }
              } else if (lhs.getField() == RouteField.COMMUNITIES
                  && g.getRhs().getCommunityValue() != null) {
                StandardCommunity cVal = g.getRhs().getCommunityValue();
                if (g.getOp() == ConstraintOp.CONTAINS
                    && (upBest.getConcreteCommunities().contains(cVal)
                        || upBest.getRequiredCommunities().contains(cVal))) {
                  SymbolicConstraint upC =
                      new SymbolicConstraint(
                          ObservationPoint.bestRoute(
                              mc.vrf, up, PrefixTarget.of(p), RouteField.COMMUNITIES),
                          ConstraintOp.CONTAINS,
                          ConstraintValue.ofCommunity(cVal));
                  if (mc.assumptions.add(upC)) {
                    changed = true;
                  }
                  if (upMc.guarantees.add(upC)) {
                    changed = true;
                  }
                } else if (g.getOp() == ConstraintOp.NOT_CONTAINS
                    && !upBest.getConcreteCommunities().contains(cVal)
                    && !upBest.getRequiredCommunities().contains(cVal)
                    && !edgeStripsCommunity(snap, bgpEdgesByVrf, mc.vrf, up, mc.device, cVal)) {
                  SymbolicConstraint upNotC =
                      new SymbolicConstraint(
                          ObservationPoint.bestRoute(
                              mc.vrf, up, PrefixTarget.of(p), RouteField.COMMUNITIES),
                          ConstraintOp.NOT_CONTAINS,
                          ConstraintValue.ofCommunity(cVal));
                  if (mc.assumptions.add(upNotC)) {
                    changed = true;
                  }
                  if (upMc.guarantees.add(upNotC)) {
                    changed = true;
                  }
                }
              }
            }
          }
        }
      }

      if (!changed) {
        break;
      }
    }
  }

  private static RootChain resolveSymbolicRoot(
      String dev,
      String vrf,
      Prefix p,
      RouteField field,
      Map<String, TransferLink> transferParents) {
    String curKey = numericClosureKey(dev, vrf, p, field);
    String curDev = dev;
    String curVrf = vrf;
    Prefix curP = p;
    RouteField curField = field;
    long shift = 0L;
    Set<String> seen = new HashSet<>();
    seen.add(curKey);
    while (transferParents.containsKey(curKey)) {
      TransferLink link = transferParents.get(curKey);
      if (!seen.add(link.parentKey)) {
        break;
      }
      shift += link.delta;
      curKey = link.parentKey;
      curDev = link.parentDev;
      curVrf = link.vrf;
      curP = link.prefix;
      curField = link.field;
    }
    return new RootChain(curKey, curDev, curVrf, curP, curField, shift);
  }

  private static boolean tightenIndependentRootPair(
      Map<String, MutableContract> builders,
      RootChain r1,
      SymInt s1,
      ConstraintOp op,
      RootChain r2,
      SymInt s2,
      long offset,
      boolean r1AsRepair,
      boolean r2AsRepair) {
    long b1;
    long b2;
    ConstraintOp op1;
    ConstraintOp op2;
    switch (op) {
      case EQ:
        op1 = ConstraintOp.EQ;
        op2 = ConstraintOp.EQ;
        b1 = s1.getConstant();
        b2 = s2.getConstant();
        break;
      case LT:
      case LE:
        op1 = ConstraintOp.LE;
        op2 = ConstraintOp.GE;
        if (numericSatisfies(
            s1.getMaxValue() + r1.shift, op, s2.getMinValue() + r2.shift + offset)) {
          b1 = s1.getMaxValue();
          b2 = s2.getMinValue();
        } else {
          // Widest sound separating threshold preserving witness satisfaction.
          long strictGap = op == ConstraintOp.LT ? 1L : 0L;
          b1 = s1.getConstant();
          long minRequiredB2 = b1 + r1.shift - r2.shift - offset + strictGap;
          b2 = Math.max(s2.getMinValue(), Math.min(s2.getConstant(), minRequiredB2));
        }
        break;
      case GT:
      case GE:
        op1 = ConstraintOp.GE;
        op2 = ConstraintOp.LE;
        if (numericSatisfies(
            s1.getMinValue() + r1.shift, op, s2.getMaxValue() + r2.shift + offset)) {
          b1 = s1.getMinValue();
          b2 = s2.getMaxValue();
        } else {
          long strictGap = op == ConstraintOp.GT ? 1L : 0L;
          b1 = s1.getConstant();
          long maxAllowedB2 = b1 + r1.shift - r2.shift - offset - strictGap;
          b2 = Math.min(s2.getMaxValue(), Math.max(s2.getConstant(), maxAllowedB2));
        }
        break;
      default:
        return false;
    }
    boolean added = false;
    MutableContract m1 = getOrCreate(builders, r1.dev, r1.vrf);
    recordContractPrefix(m1, r1.prefix, r1AsRepair);
    if (m1.guarantees.add(
        new SymbolicConstraint(
            ObservationPoint.bestRoute(r1.vrf, r1.dev, PrefixTarget.of(r1.prefix), r1.field),
            op1,
            ConstraintValue.ofLong(b1)))) {
      added = true;
    }
    if (m1.guarantees.add(
        new SymbolicConstraint(
            ObservationPoint.bestRoute(
                r1.vrf, r1.dev, PrefixTarget.of(r1.prefix), RouteField.PRESENT),
            ConstraintOp.EQ,
            ConstraintValue.ofBool(true)))) {
      added = true;
    }

    MutableContract m2 = getOrCreate(builders, r2.dev, r2.vrf);
    recordContractPrefix(m2, r2.prefix, r2AsRepair);
    if (m2.guarantees.add(
        new SymbolicConstraint(
            ObservationPoint.bestRoute(r2.vrf, r2.dev, PrefixTarget.of(r2.prefix), r2.field),
            op2,
            ConstraintValue.ofLong(b2)))) {
      added = true;
    }
    if (m2.guarantees.add(
        new SymbolicConstraint(
            ObservationPoint.bestRoute(
                r2.vrf, r2.dev, PrefixTarget.of(r2.prefix), RouteField.PRESENT),
            ConstraintOp.EQ,
            ConstraintValue.ofBool(true)))) {
      added = true;
    }
    return added;
  }

  private static String numericClosureKey(String dev, String vrf, Prefix p, RouteField field) {
    return dev + "|" + vrf + "|" + p + "|" + field.name();
  }

  @Nullable
  private static SymInt readConvergedSymInt(
      String dev,
      String vrf,
      Prefix p,
      RouteField field,
      Map<String, SymbolicRouteState> convergedRoutes) {
    SymbolicRouteState st = convergedRoutes.get(SymbolicRepairPlan.nodeKey(dev, vrf, p));
    if (st != null && st.isReachableCandidate()) {
      return extractNumericField(st, field);
    }
    return null;
  }

  private static void recordContractPrefix(MutableContract mc, Prefix p, boolean asRepair) {
    if (asRepair) {
      mc.repairPrefixes.add(p);
      mc.protectedPrefixes.remove(p);
    } else if (!mc.repairPrefixes.contains(p)) {
      mc.protectedPrefixes.add(p);
    }
  }

  private static boolean numericSatisfies(long actual, ConstraintOp op, long target) {
    switch (op) {
      case EQ:
        return actual == target;
      case LE:
        return actual <= target;
      case LT:
        return actual < target;
      case GE:
        return actual >= target;
      case GT:
        return actual > target;
      case NE:
        return actual != target;
      default:
        return false;
    }
  }

  private static boolean edgeStripsCommunity(
      SimulationSnapshot snap,
      Map<String, List<EffectiveBgpEdge>> bgpEdgesByVrf,
      String vrf,
      String sender,
      String receiver,
      StandardCommunity comm) {
    for (EffectiveBgpEdge e : bgpEdgesByVrf.getOrDefault(vrf, Collections.emptyList())) {
      if (!sender.equals(e.sender) || !receiver.equals(e.receiver)) {
        continue;
      }
      if (policyAlwaysStripsCommunity(snap.getConfigurations().get(sender), e.exportRm, comm)
          || policyAlwaysStripsCommunity(
              snap.getConfigurations().get(receiver), e.importRm, comm)) {
        return true;
      }
    }
    return false;
  }

  private static boolean policyAlwaysStripsCommunity(
      @Nullable Configuration cfg, @Nullable String rmName, StandardCommunity comm) {
    if (cfg == null || rmName == null) {
      return false;
    }
    RoutingPolicy pol = cfg.getRoutingPolicies().get(rmName);
    if (pol == null) {
      return false;
    }
    List<ClauseView> clauses = PolicyEditApplier.extractClauses(pol);
    if (clauses.isEmpty()) {
      return false;
    }
    boolean anyPermit = false;
    for (ClauseView cv : clauses) {
      if (cv.action != LineAction.PERMIT) {
        continue;
      }
      anyPermit = true;
      if (!ContractSynthesizer.clauseStripsCommunity(cfg, cv, comm)) {
        return false;
      }
    }
    return anyPermit;
  }

  private static void injectTier2FixedPropagationGuardrails(
      Map<String, MutableContract> builders,
      SimulationSnapshot snap,
      PolicySliceInspector baseInspector,
      SymbolicRepairPlan plan,
      List<NetworkIntent> allIntents,
      Set<NetworkIntent> violatedSet,
      Set<Prefix> targetPrefixes,
      Map<String, SymbolicRouteState> convergedRoutes,
      Map<String, SortedSet<String>> selectedNextHops,
      Map<String, List<EffectiveBgpEdge>> bgpEdgesByVrf,
      Map<String, Map<String, SortedSet<String>>> forwardingByVrfPrefix,
      Map<String, Set<StandardCommunity>> matchedCommsByEdge,
      Map<String, Set<StandardCommunity>> excludedCommsByEdge,
      ConstraintEvaluator baseEval) {
    Set<Prefix> intactPrefixes = new TreeSet<>();
    for (NetworkIntent intent : allIntents) {
      if (!violatedSet.contains(intent)) {
        intactPrefixes.addAll(intent.getTarget().getMembers());
      }
    }

    Map<String, Set<Prefix>> coupledBySlice = new LinkedHashMap<>();
    for (String target : plan.getLocalizedTargets()) {
      for (ConfigUsage usage : baseInspector.getUsagesForConfig(target)) {
        String cDev = usage.getConsumerDevice();
        if (!snap.getConfigurations().containsKey(cDev)) {
          continue;
        }
        String cKey = DeviceContract.contractKey(cDev, usage.vrf);
        coupledBySlice.computeIfAbsent(cKey, k -> new TreeSet<>()).add(usage.prefix);
        if (intactPrefixes.contains(usage.prefix)) {
          SymbolicConstraint bestPresent =
              new SymbolicConstraint(
                  ObservationPoint.bestRoute(
                      usage.vrf, cDev, PrefixTarget.of(usage.prefix), RouteField.PRESENT),
                  ConstraintOp.EQ,
                  ConstraintValue.ofBool(true));
          if (baseEval.evaluate(bestPresent)) {
            MutableContract cmc = getOrCreate(builders, cDev, usage.vrf);
            if (!cmc.repairPrefixes.contains(usage.prefix)) {
              cmc.protectedPrefixes.add(usage.prefix);
              cmc.guarantees.add(bestPresent);
            }
          }
        }
      }
      for (String sliceKey : baseInspector.getAffectedConsumerSlicesForConfig(target)) {
        coupledBySlice
            .computeIfAbsent(sliceKey, k -> new TreeSet<>())
            .addAll(baseInspector.getPrefixesForConfig(target));
      }
    }

    for (NetworkIntent intent : allIntents) {
      if (violatedSet.contains(intent)) {
        continue;
      }
      String key = DeviceContract.contractKey(intent.getDevice(), intent.getVrf());
      Set<Prefix> coupled = coupledBySlice.getOrDefault(key, Collections.emptySet());
      MutableContract mc = builders.get(key);
      boolean relevant = false;
      for (Prefix m : intent.getTarget().getMembers()) {
        if (coupled.contains(m)
            || (mc != null
                && (mc.repairPrefixes.contains(m) || mc.protectedPrefixes.contains(m)))) {
          relevant = true;
          break;
        }
      }
      if (!relevant) {
        continue;
      }
      if (mc == null) {
        mc = getOrCreate(builders, intent.getDevice(), intent.getVrf());
      }
      for (Prefix m : intent.getTarget().getMembers()) {
        if (!mc.repairPrefixes.contains(m)) {
          mc.protectedPrefixes.add(m);
        }
      }
      mc.guarantees.addAll(intent.getGoalConstraints());
    }

    // Tier-2 Fixed-Propagation backward closure: close every protected prefix back to its
    // concrete baseSnapshot originator so every protected A_R has a matching upstream G_u.
    Deque<String[]> t2Queue = new ArrayDeque<>();
    Set<String> t2Seen = new HashSet<>();
    for (MutableContract mc : new ArrayList<>(builders.values())) {
      for (Prefix p : mc.protectedPrefixes) {
        String key = mc.device + "|" + mc.vrf + "|" + p;
        if (t2Seen.add(key)) {
          t2Queue.add(new String[] {mc.device, mc.vrf, p.toString()});
        }
      }
    }
    while (!t2Queue.isEmpty()) {
      String[] item = t2Queue.poll();
      String dev = item[0];
      String vrf = item[1];
      Prefix p = Prefix.parse(item[2]);
      MutableContract mc = getOrCreate(builders, dev, vrf);
      if (targetPrefixes.contains(p)) {
        // Use the post-repair symbolic forwarding graph for simulated Tier-2 prefixes so we never
        // mix stale broken baseSnapshot paths with post-repair paths (preventing false cycles).
        String nk = SymbolicRepairPlan.nodeKey(dev, vrf, p);
        SymbolicRouteState best = convergedRoutes.get(nk);
        if (best == null || !best.isReachableCandidate()) {
          continue;
        }
        if (best.getProtocol() == RoutingProtocol.CONNECTED
            || best.getProtocol() == RoutingProtocol.LOCAL
            || best.getProtocol() == RoutingProtocol.STATIC
            || isLocalOriginator(snap, dev, vrf, p, best)) {
          mc.guarantees.add(
              new SymbolicConstraint(
                  ObservationPoint.bestRoute(vrf, dev, PrefixTarget.of(p), RouteField.PROTOCOL),
                  ConstraintOp.EQ,
                  ConstraintValue.ofProtocol(best.getProtocol())));
          continue;
        }
        Map<String, SortedSet<String>> fwd =
            forwardingByVrfPrefix.getOrDefault(vrf + "|" + p, Collections.emptyMap());
        SortedSet<String> chosenPeers = selectedNextHops.getOrDefault(nk, new TreeSet<>());
        for (EffectiveBgpEdge e : bgpEdgesByVrf.getOrDefault(vrf, Collections.emptyList())) {
          if (!dev.equals(e.receiver)
              || chosenPeers.contains(e.sender)
              || isDownstreamInForwarding(e.sender, dev, fwd)) {
            continue;
          }
          SymbolicRouteState peerBest =
              convergedRoutes.get(SymbolicRepairPlan.nodeKey(e.sender, vrf, p));
          emitEdgeMatchedCommunitiesIfPresent(
              builders, mc, vrf, e.sender, dev, p, peerBest, matchedCommsByEdge);
          emitEdgeExcludedCommunities(
              builders, mc, vrf, e.sender, dev, p, peerBest, excludedCommsByEdge);
        }
        for (String peer : chosenPeers) {
          if (isDownstreamInForwarding(peer, dev, fwd)) {
            continue;
          }
          SymbolicRouteState peerBest =
              convergedRoutes.get(SymbolicRepairPlan.nodeKey(peer, vrf, p));
          if (peerBest == null || !peerBest.isReachableCandidate()) {
            continue;
          }
          SymbolicConstraint peerPresent =
              new SymbolicConstraint(
                  ObservationPoint.bestRoute(vrf, peer, PrefixTarget.of(p), RouteField.PRESENT),
                  ConstraintOp.EQ,
                  ConstraintValue.ofBool(true));
          mc.assumptions.add(peerPresent);
          MutableContract peerMc = getOrCreate(builders, peer, vrf);
          if (!peerMc.repairPrefixes.contains(p)) {
            peerMc.protectedPrefixes.add(p);
          }
          peerMc.guarantees.add(peerPresent);
          emitEdgeMatchedCommunities(peerMc, mc, vrf, peer, dev, p, peerBest, matchedCommsByEdge);
          if (peerBest.isBgpProtocol()) {
            for (StandardCommunity excluded :
                excludedCommsByEdge.getOrDefault(
                    SymbolicRepairPlan.edgeKey(vrf, peer, dev, p), Collections.emptySet())) {
              if (!peerBest.getConcreteCommunities().contains(excluded)
                  && !peerBest.getRequiredCommunities().contains(excluded)) {
                SymbolicConstraint notC =
                    new SymbolicConstraint(
                        ObservationPoint.bestRoute(
                            vrf, peer, PrefixTarget.of(p), RouteField.COMMUNITIES),
                        ConstraintOp.NOT_CONTAINS,
                        ConstraintValue.ofCommunity(excluded));
                mc.assumptions.add(notC);
                peerMc.guarantees.add(notC);
              }
            }
          }
          String pk = peer + "|" + vrf + "|" + p;
          if (t2Seen.add(pk)) {
            t2Queue.add(new String[] {peer, vrf, p.toString()});
          }
        }
        continue;
      }
      ForwardingGraph fg = snap.getForwardingGraphs(vrf).get(p);
      if (fg == null) {
        continue;
      }
      Set<String> nexts = fg.getForwardedTargets(dev);
      if (nexts.isEmpty()) {
        SymbolicConstraint connG =
            new SymbolicConstraint(
                ObservationPoint.bestRoute(vrf, dev, PrefixTarget.of(p), RouteField.PROTOCOL),
                ConstraintOp.EQ,
                ConstraintValue.ofProtocol(RoutingProtocol.CONNECTED));
        if (baseEval.evaluate(connG)) {
          mc.guarantees.add(connG);
        }
        continue;
      }
      for (String peer : nexts) {
        SymbolicConstraint peerPresent =
            new SymbolicConstraint(
                ObservationPoint.bestRoute(vrf, peer, PrefixTarget.of(p), RouteField.PRESENT),
                ConstraintOp.EQ,
                ConstraintValue.ofBool(true));
        if (!baseEval.evaluate(peerPresent)) {
          continue;
        }
        mc.assumptions.add(peerPresent);
        MutableContract peerMc = getOrCreate(builders, peer, vrf);
        if (!peerMc.repairPrefixes.contains(p)) {
          peerMc.protectedPrefixes.add(p);
        }
        peerMc.guarantees.add(peerPresent);
        extractBaseMatchedCommunities(snap, baseInspector, mc, peerMc, vrf, peer, dev, p);
        String pk = peer + "|" + vrf + "|" + p;
        if (t2Seen.add(pk)) {
          t2Queue.add(new String[] {peer, vrf, p.toString()});
        }
      }
      // Also emit community guards (explicit DENY matches and bypassed earlier PERMIT clauses)
      // for non-downstream filtered BGP peers on non-target concrete Tier-2 prefixes.
      for (EffectiveBgpEdge e : bgpEdgesByVrf.getOrDefault(vrf, Collections.emptyList())) {
        if (!dev.equals(e.receiver)
            || nexts.contains(e.sender)
            || isDownstreamInConcreteForwarding(fg, e.sender, dev)) {
          continue;
        }
        if (extractBaseDeniedPeerCommunities(
            snap, baseInspector, builders, mc, vrf, e.sender, dev, p)) {
          String pk = e.sender + "|" + vrf + "|" + p;
          if (t2Seen.add(pk)) {
            t2Queue.add(new String[] {e.sender, vrf, p.toString()});
          }
        }
      }
    }
  }

  private static boolean isDownstreamInConcreteForwarding(
      ForwardingGraph fg, String candidateNeighbor, String consumerDevice) {
    Set<String> seen = new HashSet<>();
    Deque<String> q = new ArrayDeque<>();
    seen.add(candidateNeighbor);
    q.add(candidateNeighbor);
    while (!q.isEmpty()) {
      String cur = q.poll();
      for (String nxt : fg.getForwardedTargets(cur)) {
        if (consumerDevice.equals(nxt)) {
          return true;
        }
        if (seen.add(nxt)) {
          q.add(nxt);
        }
      }
    }
    return false;
  }

  private static boolean extractBaseDeniedPeerCommunities(
      SimulationSnapshot snap,
      PolicySliceInspector inspector,
      Map<String, MutableContract> builders,
      MutableContract consumer,
      String vrf,
      String peer,
      String dev,
      Prefix p) {
    Bgpv4Route peerBest = inspector.getBgpBest(vrf, peer, p);
    if (peerBest == null) {
      return false;
    }
    Set<StandardCommunity> peerComms = peerBest.getStandardCommunities();
    ClauseTrace[] traces =
        new ClauseTrace[] {
          inspector.getExportTrace(vrf, peer, dev, p), inspector.getImportTrace(vrf, dev, peer, p)
        };
    boolean added = false;
    for (ClauseTrace tr : traces) {
      if (tr == null || tr.accepted) {
        continue;
      }
      Configuration ownerCfg = snap.getConfigurations().get(tr.ownerDevice);
      if (ownerCfg == null) {
        continue;
      }
      if (tr.matchedSeq != null && !peerComms.isEmpty()) {
        for (CheckedCommunityList ccl : tr.checkedCommunityLists) {
          if (!ccl.matched || ccl.seq != tr.matchedSeq) {
            continue;
          }
          CommunityList cl = ownerCfg.getCommunityLists().get(ccl.name);
          if (cl == null) {
            continue;
          }
          for (StandardCommunity comm : peerComms) {
            if (cl.matchCommunities(null, Collections.singleton(comm))) {
              MutableContract provider = getOrCreate(builders, peer, vrf);
              if (!provider.repairPrefixes.contains(p)) {
                provider.protectedPrefixes.add(p);
              }
              SymbolicConstraint commC =
                  new SymbolicConstraint(
                      ObservationPoint.bestRoute(
                          vrf, peer, PrefixTarget.of(p), RouteField.COMMUNITIES),
                      ConstraintOp.CONTAINS,
                      ConstraintValue.ofCommunity(comm));
              consumer.assumptions.add(commC);
              provider.guarantees.add(commC);
              added = true;
            }
          }
        }
      }
      Set<StandardCommunity> traceInputComms =
          tr.inputRoute != null ? tr.inputRoute.getStandardCommunities() : peerComms;
      for (StandardCommunity excluded :
          ContractSynthesizer.extractNegativeBypassedCommunities(ownerCfg, tr, traceInputComms)) {
        if (!peerComms.contains(excluded)) {
          MutableContract provider = getOrCreate(builders, peer, vrf);
          if (!provider.repairPrefixes.contains(p)) {
            provider.protectedPrefixes.add(p);
          }
          SymbolicConstraint notCommC =
              new SymbolicConstraint(
                  ObservationPoint.bestRoute(
                      vrf, peer, PrefixTarget.of(p), RouteField.COMMUNITIES),
                  ConstraintOp.NOT_CONTAINS,
                  ConstraintValue.ofCommunity(excluded));
          consumer.assumptions.add(notCommC);
          provider.guarantees.add(notCommC);
          added = true;
        }
      }
    }
    return added;
  }

  private static void extractBaseMatchedCommunities(
      SimulationSnapshot snap,
      PolicySliceInspector inspector,
      MutableContract consumer,
      MutableContract provider,
      String vrf,
      String peer,
      String dev,
      Prefix p) {
    Bgpv4Route peerBest = inspector.getBgpBest(vrf, peer, p);
    if (peerBest == null) {
      return;
    }
    Set<StandardCommunity> peerComms = peerBest.getStandardCommunities();
    ClauseTrace[] traces =
        new ClauseTrace[] {
          inspector.getExportTrace(vrf, peer, dev, p), inspector.getImportTrace(vrf, dev, peer, p)
        };
    for (ClauseTrace tr : traces) {
      if (tr == null) {
        continue;
      }
      Configuration ownerCfg = snap.getConfigurations().get(tr.ownerDevice);
      if (ownerCfg == null) {
        continue;
      }
      if (tr.matchedSeq != null && !peerComms.isEmpty()) {
        for (CheckedCommunityList ccl : tr.checkedCommunityLists) {
          if (!ccl.matched || ccl.seq != tr.matchedSeq) {
            continue;
          }
          CommunityList cl = ownerCfg.getCommunityLists().get(ccl.name);
          if (cl == null) {
            continue;
          }
          for (StandardCommunity comm : peerComms) {
            if (cl.matchCommunities(null, Collections.singleton(comm))) {
              SymbolicConstraint commC =
                  new SymbolicConstraint(
                      ObservationPoint.bestRoute(
                          vrf, peer, PrefixTarget.of(p), RouteField.COMMUNITIES),
                      ConstraintOp.CONTAINS,
                      ConstraintValue.ofCommunity(comm));
              consumer.assumptions.add(commC);
              provider.guarantees.add(commC);
            }
          }
        }
      }
      Set<StandardCommunity> traceInputComms =
          tr.inputRoute != null ? tr.inputRoute.getStandardCommunities() : peerComms;
      for (StandardCommunity excluded :
          ContractSynthesizer.extractNegativeBypassedCommunities(ownerCfg, tr, traceInputComms)) {
        if (!peerComms.contains(excluded)) {
          SymbolicConstraint notCommC =
              new SymbolicConstraint(
                  ObservationPoint.bestRoute(vrf, peer, PrefixTarget.of(p), RouteField.COMMUNITIES),
                  ConstraintOp.NOT_CONTAINS,
                  ConstraintValue.ofCommunity(excluded));
          consumer.assumptions.add(notCommC);
          provider.guarantees.add(notCommC);
        }
      }
    }
  }

  private static Map<String, SortedSet<String>> computeSharedOverlaps(
      SymbolicRepairPlan plan, PolicySliceInspector baseInspector) {
    Map<String, SortedSet<String>> overlaps = new TreeMap<>();
    for (String target : plan.getLocalizedTargets()) {
      SortedSet<String> consumers = baseInspector.getAffectedConsumerSlicesForConfig(target);
      if (consumers.size() <= 1) {
        continue;
      }
      // Exclude a shared object only when THIS object's own bindings were split per-peer (never
      // let an unrelated edge's perPeerSplit hide overlap on a still-shared policy).
      if (isObjectSplitForConsumers(target, consumers, plan, baseInspector)) {
        continue;
      }
      overlaps.put(target, consumers);
    }
    return overlaps;
  }

  private static boolean isObjectSplitForConsumers(
      String target,
      SortedSet<String> consumers,
      SymbolicRepairPlan plan,
      PolicySliceInspector baseInspector) {
    String[] tp = target.split("\\|", 3);
    if (tp.length < 3) {
      return false;
    }
    String owner = tp[0];
    // If target has in-place clause overlays (e.g., inserted/flipped/skipped clauses directly on
    // target), it is still mutated in place rather than split onto a dedicated per-peer policy.
    if ("route_map".equals(tp[1]) && plan.hasClauseOverlay(owner, tp[2])) {
      return false;
    }
    SortedSet<String> bindings = baseInspector.getPolicyBindingsForConfig(target);
    if (bindings.isEmpty()) {
      return false;
    }
    boolean foundMatchingEdgeDirective = false;
    for (String binding : bindings) {
      String[] bp = binding.split("\\|", 4);
      if (bp.length != 4) {
        continue;
      }
      String vrf = bp[1];
      String peer = bp[2];
      String dir = bp[3];
      String sender = "export".equals(dir) ? owner : peer;
      String receiver = "export".equals(dir) ? peer : owner;
      for (Map.Entry<String, SymbolicEdgeDirective> ed : plan.getEdgeDirectives().entrySet()) {
        String[] ep = ed.getKey().split("\\|", 4);
        if (ep.length == 4 && vrf.equals(ep[0]) && sender.equals(ep[1]) && receiver.equals(ep[2])) {
          foundMatchingEdgeDirective = true;
          if (!ed.getValue().perPeerSplit) {
            return false;
          }
        }
      }
    }
    return foundMatchingEdgeDirective && consumers.size() > 1;
  }

  private static List<String> verifyDependencyGraphAcyclic(Map<String, DeviceContract> contracts) {
    Map<String, Set<String>> adj = new TreeMap<>();
    Map<String, Integer> inDegree = new TreeMap<>();

    for (DeviceContract c : contracts.values()) {
      for (SymbolicConstraint a : c.getAssumptions()) {
        ObservationPoint lhs = a.getLhs();
        for (Prefix p : lhs.getTarget().getMembers()) {
          String consumer = c.getDevice() + "|" + c.getVrf() + "|" + p;
          String provider = lhs.getDevice() + "|" + lhs.getVrf() + "|" + p;
          if (provider.equals(consumer)) {
            return Collections.singletonList(
                "Self-loop Assume-Guarantee dependency on " + consumer);
          }
          addDepEdge(provider, consumer, adj, inDegree);
        }
        // For relative assumptions (e.g., lhs(p1) < rhs(p2) + offset), BOTH p1 and p2 are
        // providers that consumer c depends on!
        if (a.getRhs().getKind() == ConstraintValue.Kind.RELATIVE_REF
            && a.getRhs().getRefPoint() != null) {
          ObservationPoint ref = a.getRhs().getRefPoint();
          for (Prefix p : ref.getTarget().getMembers()) {
            String consumer = c.getDevice() + "|" + c.getVrf() + "|" + p;
            String refProvider = ref.getDevice() + "|" + ref.getVrf() + "|" + p;
            if (refProvider.equals(consumer)) {
              return Collections.singletonList(
                  "Self-loop Assume-Guarantee dependency on " + consumer);
            }
            addDepEdge(refProvider, consumer, adj, inDegree);
          }
        }
      }
    }

    Deque<String> q = new ArrayDeque<>();
    for (Map.Entry<String, Integer> e : inDegree.entrySet()) {
      if (e.getValue() == 0) {
        q.add(e.getKey());
      }
    }
    int visited = 0;
    while (!q.isEmpty()) {
      String cur = q.poll();
      visited++;
      for (String nxt : adj.getOrDefault(cur, Collections.emptySet())) {
        int deg = inDegree.get(nxt) - 1;
        inDegree.put(nxt, deg);
        if (deg == 0) {
          q.add(nxt);
        }
      }
    }
    if (visited == inDegree.size()) {
      return Collections.emptyList();
    }
    List<String> cycleNodes = new ArrayList<>();
    for (Map.Entry<String, Integer> e : inDegree.entrySet()) {
      if (e.getValue() > 0) {
        cycleNodes.add(e.getKey());
      }
    }
    return Collections.singletonList(
        "Circular Assume-Guarantee dependency cycle detected among: " + cycleNodes);
  }

  // ==================== Helpers ====================

  private static void addDepEdge(
      String from, String to, Map<String, Set<String>> adj, Map<String, Integer> inDegree) {
    inDegree.putIfAbsent(from, 0);
    inDegree.putIfAbsent(to, 0);
    if (adj.computeIfAbsent(from, k -> new TreeSet<>()).add(to)) {
      inDegree.put(to, inDegree.get(to) + 1);
    }
  }

  private static boolean isDownstreamInForwarding(
      String candidate, String consumer, Map<String, SortedSet<String>> fwd) {
    Set<String> seen = new HashSet<>();
    Deque<String> q = new ArrayDeque<>();
    seen.add(candidate);
    q.add(candidate);
    while (!q.isEmpty()) {
      String cur = q.poll();
      for (String nxt : fwd.getOrDefault(cur, new TreeSet<>())) {
        if (consumer.equals(nxt)) {
          return true;
        }
        if (seen.add(nxt)) {
          q.add(nxt);
        }
      }
    }
    return false;
  }

  private static MutableContract getOrCreate(
      Map<String, MutableContract> builders, String dev, String vrf) {
    return builders.computeIfAbsent(
        DeviceContract.contractKey(dev, vrf), k -> new MutableContract(dev, vrf));
  }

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
