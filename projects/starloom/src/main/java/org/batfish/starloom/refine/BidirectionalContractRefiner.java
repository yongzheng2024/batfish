package org.batfish.starloom.refine;

import static java.util.Objects.requireNonNull;

import java.math.BigInteger;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Collections;
import java.util.Deque;
import java.util.HashSet;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Objects;
import java.util.Set;
import java.util.SortedSet;
import java.util.TreeMap;
import java.util.TreeSet;
import javax.annotation.Nonnull;
import javax.annotation.Nullable;
import org.batfish.datamodel.Bgpv4Route;
import org.batfish.datamodel.ConcreteInterfaceAddress;
import org.batfish.datamodel.Configuration;
import org.batfish.datamodel.Interface;
import org.batfish.datamodel.Prefix;
import org.batfish.datamodel.RoutingProtocol;
import org.batfish.datamodel.bgp.community.StandardCommunity;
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
import org.batfish.starloom.sim.BatfishSimulationAdapter.SimulationSnapshot;
import org.batfish.starloom.sim.ForwardingGraph;
import org.batfish.starloom.sim.PolicySliceInspector;
import org.batfish.starloom.sim.PolicySliceInspector.ClauseTrace;
import org.batfish.starloom.sim.PolicySliceInspector.ConfigUsage;
import org.batfish.starloom.sym.SymInt;
import org.batfish.starloom.sym.SymbolicRepairPlan;
import org.batfish.starloom.sym.SymbolicRepairPlan.SymbolicEdgeDirective;
import org.batfish.starloom.sym.SymbolicRouteState;

/**
 * Pillar 3: Bidirectional Assume-Guarantee Refinement engine.
 *
 * <p>Consumes a converged {@link SymbolicSimulationTrace} produced by Pillar 2 ({@link
 * org.batfish.starloom.sym.SelectiveSymbolicSimulator}) and computes per-device symbolic {@link
 * DeviceContract}s ({@code A_R => G_R}) that maximize each module's independent repair freedom
 * while formally guaranteeing global correctness:
 *
 * <ol>
 *   <li>Seeds localized targets and detects cross-slice shared-object overlaps;
 *   <li>Extracts minimal consumer assumptions {@code A_R} (reachability, relational selection/ECMP
 *       constraints, positive {@code PERMIT}/{@code DENY} and negative bypassed community guards);
 *   <li>Injects Tier-2 fixed-propagation guardrails for coupled intact prefixes;
 *   <li>Runs 3-phase bidirectional symbolic closure:
 *       <ul>
 *         <li>Phase A: exact and bounded-interval symbolic transfer laws ({@code u == w + d} or
 *             {@code w + dMin <= u <= w + dMax}) preserving free symbolic roots {@code k};
 *         <li>Phase B: fixed-point unary &amp; community compositional closure;
 *         <li>Phase C: QF_IDL {@link DifferenceLogicProver#verifyCompositionalDischarge} feedback
 *             oracle tightening ONLY genuinely independent roots using widest sound {@link SymInt}
 *             domain boundaries; and
 *       </ul>
 *   <li>Certifies strict DAG acyclicity and full compositional discharge via {@link
 *       DifferenceLogicProver}.
 * </ol>
 */
public final class BidirectionalContractRefiner {

  private BidirectionalContractRefiner() {}

  /** Lightweight BGP peer-edge metadata needed by Pillar 3 without coupling to simulator state. */
  public static final class BgpEdgeSummary {
    @Nonnull public final String vrf;
    @Nonnull public final String sender;
    @Nonnull public final String receiver;
    @Nullable public final String exportRm;
    @Nullable public final String importRm;

    public BgpEdgeSummary(
        @Nonnull String vrf,
        @Nonnull String sender,
        @Nonnull String receiver,
        @Nullable String exportRm,
        @Nullable String importRm) {
      this.vrf = requireNonNull(vrf, "vrf");
      this.sender = requireNonNull(sender, "sender");
      this.receiver = requireNonNull(receiver, "receiver");
      this.exportRm = exportRm;
      this.importRm = importRm;
    }
  }

  /** Optional extra contract seeds (e.g., Path A concrete DerivationStep metadata). */
  public static final class ContractSeeds {
    @Nonnull public final Map<String, Set<String>> repairedObjectsByContract;
    @Nonnull public final Map<String, Set<SymbolicConstraint>> guaranteesByContract;
    @Nonnull public final Map<String, Set<SymbolicConstraint>> assumptionsByContract;

    public ContractSeeds(
        @Nonnull Map<String, Set<String>> repairedObjectsByContract,
        @Nonnull Map<String, Set<SymbolicConstraint>> guaranteesByContract,
        @Nonnull Map<String, Set<SymbolicConstraint>> assumptionsByContract) {
      this.repairedObjectsByContract = repairedObjectsByContract;
      this.guaranteesByContract = guaranteesByContract;
      this.assumptionsByContract = assumptionsByContract;
    }
  }

  /** Converged Pillar 2 simulation trace handed off to Pillar 3 refinement. */
  public static final class SymbolicSimulationTrace {
    @Nonnull public final SimulationSnapshot baseSnapshot;
    @Nonnull public final PolicySliceInspector baseInspector;
    @Nonnull public final SymbolicRepairPlan plan;
    @Nonnull public final List<NetworkIntent> allIntents;
    @Nonnull public final List<NetworkIntent> violatedIntents;
    @Nonnull public final Set<NetworkIntent> violatedSet;
    @Nonnull public final Set<Prefix> targetPrefixes;
    @Nonnull public final Map<String, SymbolicRouteState> convergedRoutes;
    @Nonnull public final Map<String, SortedSet<String>> selectedNextHops;
    @Nonnull public final Map<String, Map<String, SymbolicRouteState>> importedByNode;
    @Nonnull public final Map<String, Set<Prefix>> underlayDepsByNode;
    @Nonnull public final Map<String, Set<StandardCommunity>> matchedCommsByEdge;
    @Nonnull public final Map<String, Set<StandardCommunity>> excludedCommsByEdge;
    @Nonnull public final Set<String> exactCommunityGuardEdges;
    @Nonnull public final Map<String, Long> edgeAsDeltaByEdge;
    @Nonnull public final Set<String> ibgpEdgeKeys;
    @Nonnull public final Set<String> edgeOverwroteMed;
    @Nonnull public final Set<String> edgeOverwroteLp;
    @Nonnull public final Map<String, List<BgpEdgeSummary>> bgpEdgesByVrf;
    @Nonnull public final Map<String, Map<String, SortedSet<String>>> forwardingByVrfPrefix;
    @Nonnull public final Set<String> generatedOriginators;
    @Nonnull public final ConstraintEvaluator baseEval;
    @Nullable public final ContractSeeds contractSeeds;

    public SymbolicSimulationTrace(
        @Nonnull SimulationSnapshot baseSnapshot,
        @Nonnull PolicySliceInspector baseInspector,
        @Nonnull SymbolicRepairPlan plan,
        @Nonnull List<NetworkIntent> allIntents,
        @Nonnull List<NetworkIntent> violatedIntents,
        @Nonnull Set<NetworkIntent> violatedSet,
        @Nonnull Set<Prefix> targetPrefixes,
        @Nonnull Map<String, SymbolicRouteState> convergedRoutes,
        @Nonnull Map<String, SortedSet<String>> selectedNextHops,
        @Nonnull Map<String, Map<String, SymbolicRouteState>> importedByNode,
        @Nonnull Map<String, Set<Prefix>> underlayDepsByNode,
        @Nonnull Map<String, Set<StandardCommunity>> matchedCommsByEdge,
        @Nonnull Map<String, Set<StandardCommunity>> excludedCommsByEdge,
        @Nonnull Map<String, Long> edgeAsDeltaByEdge,
        @Nonnull Set<String> ibgpEdgeKeys,
        @Nonnull Set<String> edgeOverwroteMed,
        @Nonnull Set<String> edgeOverwroteLp,
        @Nonnull Map<String, List<BgpEdgeSummary>> bgpEdgesByVrf,
        @Nonnull Map<String, Map<String, SortedSet<String>>> forwardingByVrfPrefix,
        @Nonnull Set<String> generatedOriginators,
        @Nonnull ConstraintEvaluator baseEval) {
      this(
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
          edgeAsDeltaByEdge,
          ibgpEdgeKeys,
          edgeOverwroteMed,
          edgeOverwroteLp,
          bgpEdgesByVrf,
          forwardingByVrfPrefix,
          generatedOriginators,
          baseEval,
          null);
    }

    public SymbolicSimulationTrace(
        @Nonnull SimulationSnapshot baseSnapshot,
        @Nonnull PolicySliceInspector baseInspector,
        @Nonnull SymbolicRepairPlan plan,
        @Nonnull List<NetworkIntent> allIntents,
        @Nonnull List<NetworkIntent> violatedIntents,
        @Nonnull Set<NetworkIntent> violatedSet,
        @Nonnull Set<Prefix> targetPrefixes,
        @Nonnull Map<String, SymbolicRouteState> convergedRoutes,
        @Nonnull Map<String, SortedSet<String>> selectedNextHops,
        @Nonnull Map<String, Map<String, SymbolicRouteState>> importedByNode,
        @Nonnull Map<String, Set<Prefix>> underlayDepsByNode,
        @Nonnull Map<String, Set<StandardCommunity>> matchedCommsByEdge,
        @Nonnull Map<String, Set<StandardCommunity>> excludedCommsByEdge,
        @Nonnull Map<String, Long> edgeAsDeltaByEdge,
        @Nonnull Set<String> ibgpEdgeKeys,
        @Nonnull Set<String> edgeOverwroteMed,
        @Nonnull Set<String> edgeOverwroteLp,
        @Nonnull Map<String, List<BgpEdgeSummary>> bgpEdgesByVrf,
        @Nonnull Map<String, Map<String, SortedSet<String>>> forwardingByVrfPrefix,
        @Nonnull Set<String> generatedOriginators,
        @Nonnull ConstraintEvaluator baseEval,
        @Nullable ContractSeeds contractSeeds) {
      this(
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
          Collections.emptySet(),
          edgeAsDeltaByEdge,
          ibgpEdgeKeys,
          edgeOverwroteMed,
          edgeOverwroteLp,
          bgpEdgesByVrf,
          forwardingByVrfPrefix,
          generatedOriginators,
          baseEval,
          contractSeeds);
    }

    public SymbolicSimulationTrace(
        @Nonnull SimulationSnapshot baseSnapshot,
        @Nonnull PolicySliceInspector baseInspector,
        @Nonnull SymbolicRepairPlan plan,
        @Nonnull List<NetworkIntent> allIntents,
        @Nonnull List<NetworkIntent> violatedIntents,
        @Nonnull Set<NetworkIntent> violatedSet,
        @Nonnull Set<Prefix> targetPrefixes,
        @Nonnull Map<String, SymbolicRouteState> convergedRoutes,
        @Nonnull Map<String, SortedSet<String>> selectedNextHops,
        @Nonnull Map<String, Map<String, SymbolicRouteState>> importedByNode,
        @Nonnull Map<String, Set<Prefix>> underlayDepsByNode,
        @Nonnull Map<String, Set<StandardCommunity>> matchedCommsByEdge,
        @Nonnull Map<String, Set<StandardCommunity>> excludedCommsByEdge,
        @Nonnull Set<String> exactCommunityGuardEdges,
        @Nonnull Map<String, Long> edgeAsDeltaByEdge,
        @Nonnull Set<String> ibgpEdgeKeys,
        @Nonnull Set<String> edgeOverwroteMed,
        @Nonnull Set<String> edgeOverwroteLp,
        @Nonnull Map<String, List<BgpEdgeSummary>> bgpEdgesByVrf,
        @Nonnull Map<String, Map<String, SortedSet<String>>> forwardingByVrfPrefix,
        @Nonnull Set<String> generatedOriginators,
        @Nonnull ConstraintEvaluator baseEval,
        @Nullable ContractSeeds contractSeeds) {
      this.baseSnapshot = requireNonNull(baseSnapshot, "baseSnapshot");
      this.baseInspector = requireNonNull(baseInspector, "baseInspector");
      this.plan = requireNonNull(plan, "plan");
      this.allIntents = requireNonNull(allIntents, "allIntents");
      this.violatedIntents = requireNonNull(violatedIntents, "violatedIntents");
      this.violatedSet = requireNonNull(violatedSet, "violatedSet");
      this.targetPrefixes = requireNonNull(targetPrefixes, "targetPrefixes");
      this.convergedRoutes = requireNonNull(convergedRoutes, "convergedRoutes");
      this.selectedNextHops = requireNonNull(selectedNextHops, "selectedNextHops");
      this.importedByNode = requireNonNull(importedByNode, "importedByNode");
      this.underlayDepsByNode = requireNonNull(underlayDepsByNode, "underlayDepsByNode");
      this.matchedCommsByEdge = requireNonNull(matchedCommsByEdge, "matchedCommsByEdge");
      this.excludedCommsByEdge = requireNonNull(excludedCommsByEdge, "excludedCommsByEdge");
      this.exactCommunityGuardEdges =
          requireNonNull(exactCommunityGuardEdges, "exactCommunityGuardEdges");
      this.edgeAsDeltaByEdge = requireNonNull(edgeAsDeltaByEdge, "edgeAsDeltaByEdge");
      this.ibgpEdgeKeys = requireNonNull(ibgpEdgeKeys, "ibgpEdgeKeys");
      this.edgeOverwroteMed = requireNonNull(edgeOverwroteMed, "edgeOverwroteMed");
      this.edgeOverwroteLp = requireNonNull(edgeOverwroteLp, "edgeOverwroteLp");
      this.bgpEdgesByVrf = requireNonNull(bgpEdgesByVrf, "bgpEdgesByVrf");
      this.forwardingByVrfPrefix = requireNonNull(forwardingByVrfPrefix, "forwardingByVrfPrefix");
      this.generatedOriginators = requireNonNull(generatedOriginators, "generatedOriginators");
      this.baseEval = requireNonNull(baseEval, "baseEval");
      this.contractSeeds = contractSeeds;
    }
  }

  /** Certified Pillar 3 output ready for single-device synthesis (SpecLoom). */
  public static final class RefinementResult {
    @Nonnull public final Map<String, DeviceContract> contracts;
    @Nonnull public final Map<String, SortedSet<String>> sharedObjectOverlaps;
    public final boolean acyclic;
    @Nonnull public final List<String> conflicts;

    public RefinementResult(
        @Nonnull Map<String, DeviceContract> contracts,
        @Nonnull Map<String, SortedSet<String>> sharedObjectOverlaps,
        boolean acyclic,
        @Nonnull List<String> conflicts) {
      this.contracts = contracts;
      this.sharedObjectOverlaps = sharedObjectOverlaps;
      this.acyclic = acyclic;
      this.conflicts = conflicts;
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

  private static final class TransferLink {
    final String parentKey;
    final String parentDev;
    final String vrf;
    final Prefix prefix;
    final RouteField field;
    final long minDelta;
    final long maxDelta;

    TransferLink(
        String parentKey,
        String parentDev,
        String vrf,
        Prefix prefix,
        RouteField field,
        long minDelta,
        long maxDelta) {
      this.parentKey = parentKey;
      this.parentDev = parentDev;
      this.vrf = vrf;
      this.prefix = prefix;
      this.field = field;
      this.minDelta = minDelta;
      this.maxDelta = maxDelta;
    }
  }

  private static final class RootChain {
    final String key;
    final String dev;
    final String vrf;
    final Prefix prefix;
    final RouteField field;
    final BigInteger minShift;
    final BigInteger maxShift;

    RootChain(
        String key,
        String dev,
        String vrf,
        Prefix prefix,
        RouteField field,
        BigInteger minShift,
        BigInteger maxShift) {
      this.key = key;
      this.dev = dev;
      this.vrf = vrf;
      this.prefix = prefix;
      this.field = field;
      this.minShift = minShift;
      this.maxShift = maxShift;
    }
  }

  private static final class DeltaRange {
    final long min;
    final long max;

    DeltaRange(long min, long max) {
      this.min = min;
      this.max = max;
    }
  }

  /** Executes Pillar 3 bidirectional Assume-Guarantee contract synthesis and QF_IDL refinement. */
  @Nonnull
  public static RefinementResult refine(@Nonnull SymbolicSimulationTrace trace) {
    requireNonNull(trace, "trace");
    Map<String, MutableContract> builders = new TreeMap<>();
    seedLocalizedTargetsOnContracts(builders, trace);
    synthesizeTargetContracts(builders, trace);
    injectTier2FixedPropagationGuardrails(builders, trace);
    closeCompositionalGuarantees(builders, trace);

    Map<String, DeviceContract> built = new TreeMap<>();
    for (Map.Entry<String, MutableContract> e : builders.entrySet()) {
      built.put(e.getKey(), e.getValue().build());
    }
    Map<String, SortedSet<String>> overlaps =
        computeSharedOverlaps(trace.plan, built, trace.baseInspector);
    List<String> cycleErrors = DifferenceLogicProver.verifyDependencyGraphAcyclic(built);
    boolean acyclic = cycleErrors.isEmpty();
    List<String> conflicts = new ArrayList<>(cycleErrors);
    conflicts.addAll(DifferenceLogicProver.verifyCompositionalDischarge(built));
    return new RefinementResult(built, overlaps, acyclic, conflicts);
  }

  private static void seedLocalizedTargetsOnContracts(
      Map<String, MutableContract> builders, SymbolicSimulationTrace trace) {
    SimulationSnapshot snap = trace.baseSnapshot;
    PolicySliceInspector inspector = trace.baseInspector;
    SymbolicRepairPlan plan = trace.plan;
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
    if (trace.contractSeeds != null) {
      for (Map.Entry<String, Set<String>> e :
          trace.contractSeeds.repairedObjectsByContract.entrySet()) {
        int sep = e.getKey().indexOf('|');
        if (sep > 0) {
          String dev = e.getKey().substring(0, sep);
          String vrf = e.getKey().substring(sep + 1);
          getOrCreate(builders, dev, vrf).repairedObjects.addAll(e.getValue());
        }
      }
    }
  }

  private static void synthesizeTargetContracts(
      Map<String, MutableContract> builders, SymbolicSimulationTrace trace) {
    Deque<String[]> worklist = new ArrayDeque<>();
    Set<String> visited = new HashSet<>();

    for (NetworkIntent intent : trace.violatedIntents) {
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

    if (trace.contractSeeds != null) {
      for (Map.Entry<String, Set<SymbolicConstraint>> e :
          trace.contractSeeds.guaranteesByContract.entrySet()) {
        int sep = e.getKey().indexOf('|');
        if (sep <= 0) {
          continue;
        }
        MutableContract mc =
            getOrCreate(builders, e.getKey().substring(0, sep), e.getKey().substring(sep + 1));
        for (SymbolicConstraint g : e.getValue()) {
          mc.guarantees.add(g);
          mc.repairPrefixes.addAll(g.getLhs().getTarget().getMembers());
          for (Prefix p : g.getLhs().getTarget().getMembers()) {
            String key = mc.device + "|" + mc.vrf + "|" + p;
            if (visited.add(key)) {
              worklist.add(new String[] {mc.device, mc.vrf, p.toString()});
            }
          }
        }
      }
      for (Map.Entry<String, Set<SymbolicConstraint>> e :
          trace.contractSeeds.assumptionsByContract.entrySet()) {
        int sep = e.getKey().indexOf('|');
        if (sep <= 0) {
          continue;
        }
        MutableContract mc =
            getOrCreate(builders, e.getKey().substring(0, sep), e.getKey().substring(sep + 1));
        for (SymbolicConstraint a : e.getValue()) {
          mc.assumptions.add(a);
          mc.repairPrefixes.addAll(a.getLhs().getTarget().getMembers());
          ObservationPoint lhs = a.getLhs();
          if (a.getRhs().getKind() != ConstraintValue.Kind.RELATIVE_REF
              && (!lhs.getDevice().equals(mc.device) || !lhs.getVrf().equals(mc.vrf))) {
            MutableContract prov = getOrCreate(builders, lhs.getDevice(), lhs.getVrf());
            prov.repairPrefixes.addAll(lhs.getTarget().getMembers());
            prov.guarantees.add(a);
          }
          for (Prefix p : lhs.getTarget().getMembers()) {
            String key = lhs.getDevice() + "|" + lhs.getVrf() + "|" + p;
            if (visited.add(key)) {
              worklist.add(new String[] {lhs.getDevice(), lhs.getVrf(), p.toString()});
            }
          }
          if (a.getRhs().getKind() == ConstraintValue.Kind.RELATIVE_REF
              && a.getRhs().getRefPoint() != null) {
            ObservationPoint ref = a.getRhs().getRefPoint();
            for (Prefix p : ref.getTarget().getMembers()) {
              String key = ref.getDevice() + "|" + ref.getVrf() + "|" + p;
              if (visited.add(key)) {
                worklist.add(new String[] {ref.getDevice(), ref.getVrf(), p.toString()});
              }
            }
          }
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

      SymbolicRouteState best = trace.convergedRoutes.get(nk);
      Map<String, SortedSet<String>> fwd =
          trace.forwardingByVrfPrefix.getOrDefault(vrf + "|" + p, Collections.emptyMap());
      if (best == null || !best.isReachableCandidate()) {
        mc.guarantees.add(
            new SymbolicConstraint(
                ObservationPoint.bestRoute(vrf, dev, PrefixTarget.of(p), RouteField.PRESENT),
                ConstraintOp.EQ,
                ConstraintValue.ofBool(false)));
        // Soundness for denied/isolated routes: emit matched DENY community guards, negative
        // bypassed community path conditions, and upstream absence guards when a non-downstream
        // peer also lacks the route (so starting origination upstream invalidates A_dev).
        for (BgpEdgeSummary e : trace.bgpEdgesByVrf.getOrDefault(vrf, Collections.emptyList())) {
          if (!dev.equals(e.receiver) || isDownstreamInForwarding(e.sender, dev, fwd)) {
            continue;
          }
          SymbolicRouteState peerInstalled =
              trace.convergedRoutes.get(SymbolicRepairPlan.nodeKey(e.sender, vrf, p));
          if (peerInstalled == null || !peerInstalled.isReachableCandidate()) {
            if (!wouldCreateAssumptionCycle(builders, e.sender, dev, vrf, p)) {
              SymbolicConstraint peerAbsent =
                  new SymbolicConstraint(
                      ObservationPoint.bestRoute(
                          vrf, e.sender, PrefixTarget.of(p), RouteField.PRESENT),
                      ConstraintOp.EQ,
                      ConstraintValue.ofBool(false));
              mc.assumptions.add(peerAbsent);
              MutableContract peerMc = getOrCreate(builders, e.sender, vrf);
              recordContractPrefix(peerMc, p, mc.repairPrefixes.contains(p));
              peerMc.guarantees.add(peerAbsent);
              String pk = e.sender + "|" + vrf + "|" + p;
              if (visited.add(pk)) {
                worklist.add(new String[] {e.sender, vrf, p.toString()});
              }
            }
            continue;
          }
          emitEdgeMatchedCommunitiesIfPresent(
              builders, mc, vrf, e.sender, dev, p, peerInstalled, trace.matchedCommsByEdge);
          emitEdgeExcludedCommunities(
              builders,
              mc,
              vrf,
              e.sender,
              dev,
              p,
              peerInstalled,
              trace.excludedCommsByEdge,
              trace.exactCommunityGuardEdges);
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
          || isLocalOriginator(trace.baseSnapshot, dev, vrf, p, best)) {
        mc.guarantees.add(
            new SymbolicConstraint(
                ObservationPoint.bestRoute(vrf, dev, PrefixTarget.of(p), RouteField.PROTOCOL),
                ConstraintOp.EQ,
                ConstraintValue.ofProtocol(best.getProtocol())));
        continue;
      }

      // Close underlay recursive next-hop prerequisites on dev.
      for (Prefix nhPfx : trace.underlayDepsByNode.getOrDefault(nk, Collections.emptySet())) {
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

      SortedSet<String> nhs = trace.selectedNextHops.getOrDefault(nk, new TreeSet<>());
      Map<String, SymbolicRouteState> peerCands =
          trace.importedByNode.getOrDefault(nk, Collections.emptyMap());

      // Emit matched DENY community guards and negative bypassed-clause exclusions for any
      // filtered/denied non-downstream BGP peer edge.
      for (BgpEdgeSummary e : trace.bgpEdgesByVrf.getOrDefault(vrf, Collections.emptyList())) {
        if (!dev.equals(e.receiver)
            || peerCands.containsKey(e.sender)
            || isDownstreamInForwarding(e.sender, dev, fwd)) {
          continue;
        }
        SymbolicRouteState peerInstalled =
            trace.convergedRoutes.get(SymbolicRepairPlan.nodeKey(e.sender, vrf, p));
        emitEdgeMatchedCommunitiesIfPresent(
            builders, mc, vrf, e.sender, dev, p, peerInstalled, trace.matchedCommsByEdge);
        emitEdgeExcludedCommunities(
            builders,
            mc,
            vrf,
            e.sender,
            dev,
            p,
            peerInstalled,
            trace.excludedCommsByEdge,
            trace.exactCommunityGuardEdges);
      }

      for (String peer : nhs) {
        if (isDownstreamInForwarding(peer, dev, fwd)) {
          continue;
        }
        String peerNk = SymbolicRepairPlan.nodeKey(peer, vrf, p);
        SymbolicRouteState peerInstalled = trace.convergedRoutes.get(peerNk);
        boolean peerOnlyGenerated =
            trace.generatedOriginators.contains(peerNk)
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

        emitEdgeMatchedCommunities(
            peerMc, mc, vrf, peer, dev, p, peerInstalled, trace.matchedCommsByEdge);
        emitEdgeExcludedCommunities(
            builders,
            mc,
            vrf,
            peer,
            dev,
            p,
            peerInstalled,
            trace.excludedCommsByEdge,
            trace.exactCommunityGuardEdges);

        emitPeerComparisonAssumptions(
            builders, mc, p, peer, peerInstalled, nhs, peerCands, fwd, trace);

        if (!peerOnlyGenerated) {
          String pKey = peer + "|" + vrf + "|" + p;
          if (visited.add(pKey)) {
            worklist.add(new String[] {peer, vrf, p.toString()});
          }
        }
      }
    }
  }

  private static void emitPeerComparisonAssumptions(
      Map<String, MutableContract> builders,
      MutableContract mc,
      Prefix p,
      String peer,
      @Nullable SymbolicRouteState peerInstalled,
      SortedSet<String> nhs,
      Map<String, SymbolicRouteState> peerCands,
      Map<String, SortedSet<String>> fwd,
      SymbolicSimulationTrace trace) {
    SymbolicRouteState chosenRoute = peerCands.get(peer);
    if (chosenRoute == null || !chosenRoute.isBgpProtocol()) {
      return;
    }
    String vrf = mc.vrf;
    String dev = mc.device;
    String peerEk = SymbolicRepairPlan.edgeKey(vrf, peer, dev, p);
    long peerDelta = trace.edgeAsDeltaByEdge.getOrDefault(peerEk, 1L);
    boolean peerIsIbgp = trace.ibgpEdgeKeys.contains(peerEk);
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
          trace.convergedRoutes.get(SymbolicRepairPlan.nodeKey(compPeer, vrf, p));
      MutableContract compMc = getOrCreate(builders, compPeer, vrf);
      emitEdgeMatchedCommunities(
          compMc, mc, vrf, compPeer, dev, p, compInstalled, trace.matchedCommsByEdge);
      emitEdgeExcludedCommunities(
          builders,
          mc,
          vrf,
          compPeer,
          dev,
          p,
          compInstalled,
          trace.excludedCommsByEdge,
          trace.exactCommunityGuardEdges);
      if (peerInstalled == null
          || !peerInstalled.isBgpProtocol()
          || compInstalled == null
          || !compInstalled.isBgpProtocol()) {
        continue;
      }
      String compEk = SymbolicRepairPlan.edgeKey(vrf, compPeer, dev, p);
      long compDelta = trace.edgeAsDeltaByEdge.getOrDefault(compEk, 1L);
      boolean compIsIbgp = trace.ibgpEdgeKeys.contains(compEk);
      boolean peerOverwroteMed = !peerIsIbgp || trace.edgeOverwroteMed.contains(peerEk);
      boolean compOverwroteMed = !compIsIbgp || trace.edgeOverwroteMed.contains(compEk);
      boolean peerOverwroteLp = !peerIsIbgp || trace.edgeOverwroteLp.contains(peerEk);
      boolean compOverwroteLp = !compIsIbgp || trace.edgeOverwroteLp.contains(compEk);
      if (nhs.contains(compPeer)) {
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
          // MED tie assumption (respecting per-edge overwrite semantics).
          if (!peerOverwroteMed && !compOverwroteMed) {
            long peerMedDelta =
                chosenRoute.getMed().getConstant() - peerInstalled.getMed().getConstant();
            long compMedDelta =
                compRoute.getMed().getConstant() - compInstalled.getMed().getConstant();
            mc.assumptions.add(
                new SymbolicConstraint(
                    ObservationPoint.bestRoute(vrf, compPeer, PrefixTarget.of(p), RouteField.MED),
                    ConstraintOp.EQ,
                    ConstraintValue.relativeRef(
                        ObservationPoint.bestRoute(vrf, peer, PrefixTarget.of(p), RouteField.MED),
                        peerMedDelta - compMedDelta)));
          } else if (peerOverwroteMed && !compOverwroteMed && chosenRoute.getMed().isConcrete()) {
            long compMedDelta =
                compRoute.getMed().getConstant() - compInstalled.getMed().getConstant();
            mc.assumptions.add(
                new SymbolicConstraint(
                    ObservationPoint.bestRoute(vrf, compPeer, PrefixTarget.of(p), RouteField.MED),
                    ConstraintOp.EQ,
                    ConstraintValue.ofLong(chosenRoute.getMed().getConstant() - compMedDelta)));
          } else if (!peerOverwroteMed && compOverwroteMed && compRoute.getMed().isConcrete()) {
            long peerMedDelta =
                chosenRoute.getMed().getConstant() - peerInstalled.getMed().getConstant();
            mc.assumptions.add(
                new SymbolicConstraint(
                    ObservationPoint.bestRoute(vrf, peer, PrefixTarget.of(p), RouteField.MED),
                    ConstraintOp.EQ,
                    ConstraintValue.ofLong(compRoute.getMed().getConstant() - peerMedDelta)));
          }
          // LOCAL_PREF tie assumption (respecting per-edge overwrite semantics).
          if (!peerOverwroteLp && !compOverwroteLp) {
            long peerLpDelta =
                chosenRoute.getLocalPref().getConstant()
                    - peerInstalled.getLocalPref().getConstant();
            long compLpDelta =
                compRoute.getLocalPref().getConstant() - compInstalled.getLocalPref().getConstant();
            mc.assumptions.add(
                new SymbolicConstraint(
                    ObservationPoint.bestRoute(
                        vrf, compPeer, PrefixTarget.of(p), RouteField.LOCAL_PREF),
                    ConstraintOp.EQ,
                    ConstraintValue.relativeRef(
                        ObservationPoint.bestRoute(
                            vrf, peer, PrefixTarget.of(p), RouteField.LOCAL_PREF),
                        peerLpDelta - compLpDelta)));
          } else if (peerOverwroteLp
              && !compOverwroteLp
              && chosenRoute.getLocalPref().isConcrete()) {
            long compLpDelta =
                compRoute.getLocalPref().getConstant() - compInstalled.getLocalPref().getConstant();
            mc.assumptions.add(
                new SymbolicConstraint(
                    ObservationPoint.bestRoute(
                        vrf, compPeer, PrefixTarget.of(p), RouteField.LOCAL_PREF),
                    ConstraintOp.EQ,
                    ConstraintValue.ofLong(
                        chosenRoute.getLocalPref().getConstant() - compLpDelta)));
          } else if (!peerOverwroteLp
              && compOverwroteLp
              && compRoute.getLocalPref().isConcrete()) {
            long peerLpDelta =
                chosenRoute.getLocalPref().getConstant()
                    - peerInstalled.getLocalPref().getConstant();
            mc.assumptions.add(
                new SymbolicConstraint(
                    ObservationPoint.bestRoute(
                        vrf, peer, PrefixTarget.of(p), RouteField.LOCAL_PREF),
                    ConstraintOp.EQ,
                    ConstraintValue.ofLong(compRoute.getLocalPref().getConstant() - peerLpDelta)));
          }
        }
        continue;
      }
      SymInt.Order lpOrd = chosenRoute.getLocalPref().compareDomain(compRoute.getLocalPref());
      if (lpOrd == SymInt.Order.DEFINITELY_GREATER || !chosenRoute.getLocalPref().isConcrete()) {
        if (!peerOverwroteLp && !compOverwroteLp) {
          long lpOffset =
              (compRoute.getLocalPref().getConstant() - compInstalled.getLocalPref().getConstant())
                  - (chosenRoute.getLocalPref().getConstant()
                      - peerInstalled.getLocalPref().getConstant());
          mc.assumptions.add(
              new SymbolicConstraint(
                  ObservationPoint.bestRoute(vrf, peer, PrefixTarget.of(p), RouteField.LOCAL_PREF),
                  ConstraintOp.GE,
                  ConstraintValue.relativeRef(
                      ObservationPoint.bestRoute(
                          vrf, compPeer, PrefixTarget.of(p), RouteField.LOCAL_PREF),
                      lpOffset)));
        } else if (peerOverwroteLp
            && !compOverwroteLp
            && chosenRoute.getLocalPref().isConcrete()) {
          long compLpDelta =
              compRoute.getLocalPref().getConstant() - compInstalled.getLocalPref().getConstant();
          mc.assumptions.add(
              new SymbolicConstraint(
                  ObservationPoint.bestRoute(
                      vrf, compPeer, PrefixTarget.of(p), RouteField.LOCAL_PREF),
                  lpOrd == SymInt.Order.DEFINITELY_GREATER ? ConstraintOp.LT : ConstraintOp.LE,
                  ConstraintValue.ofLong(chosenRoute.getLocalPref().getConstant() - compLpDelta)));
        } else if (!peerOverwroteLp && compOverwroteLp && compRoute.getLocalPref().isConcrete()) {
          long peerLpDelta =
              chosenRoute.getLocalPref().getConstant() - peerInstalled.getLocalPref().getConstant();
          mc.assumptions.add(
              new SymbolicConstraint(
                  ObservationPoint.bestRoute(vrf, peer, PrefixTarget.of(p), RouteField.LOCAL_PREF),
                  lpOrd == SymInt.Order.DEFINITELY_GREATER ? ConstraintOp.GT : ConstraintOp.GE,
                  ConstraintValue.ofLong(compRoute.getLocalPref().getConstant() - peerLpDelta)));
        } else if (!chosenRoute.getLocalPref().isConcrete()) {
          mc.assumptions.add(
              new SymbolicConstraint(
                  ObservationPoint.bestRoute(vrf, peer, PrefixTarget.of(p), RouteField.LOCAL_PREF),
                  ConstraintOp.GE,
                  ConstraintValue.relativeRef(
                      ObservationPoint.bestRoute(
                          vrf, compPeer, PrefixTarget.of(p), RouteField.LOCAL_PREF),
                      0L)));
        }
      } else {
        if (!peerOverwroteLp && !compOverwroteLp) {
          long peerLpDelta =
              chosenRoute.getLocalPref().getConstant() - peerInstalled.getLocalPref().getConstant();
          long compLpDelta =
              compRoute.getLocalPref().getConstant() - compInstalled.getLocalPref().getConstant();
          mc.assumptions.add(
              new SymbolicConstraint(
                  ObservationPoint.bestRoute(vrf, peer, PrefixTarget.of(p), RouteField.LOCAL_PREF),
                  ConstraintOp.GE,
                  ConstraintValue.relativeRef(
                      ObservationPoint.bestRoute(
                          vrf, compPeer, PrefixTarget.of(p), RouteField.LOCAL_PREF),
                      compLpDelta - peerLpDelta)));
        } else if (peerOverwroteLp
            && !compOverwroteLp
            && chosenRoute.getLocalPref().isConcrete()) {
          long compLpDelta =
              compRoute.getLocalPref().getConstant() - compInstalled.getLocalPref().getConstant();
          mc.assumptions.add(
              new SymbolicConstraint(
                  ObservationPoint.bestRoute(
                      vrf, compPeer, PrefixTarget.of(p), RouteField.LOCAL_PREF),
                  ConstraintOp.LE,
                  ConstraintValue.ofLong(chosenRoute.getLocalPref().getConstant() - compLpDelta)));
        } else if (!peerOverwroteLp && compOverwroteLp && compRoute.getLocalPref().isConcrete()) {
          long peerLpDelta =
              chosenRoute.getLocalPref().getConstant() - peerInstalled.getLocalPref().getConstant();
          mc.assumptions.add(
              new SymbolicConstraint(
                  ObservationPoint.bestRoute(vrf, peer, PrefixTarget.of(p), RouteField.LOCAL_PREF),
                  ConstraintOp.GE,
                  ConstraintValue.ofLong(compRoute.getLocalPref().getConstant() - peerLpDelta)));
        }
        long chosenAs = chosenRoute.getAsPathLen().getConstant();
        long compAs = compRoute.getAsPathLen().getConstant();
        ConstraintOp asOp = chosenAs < compAs ? ConstraintOp.LT : ConstraintOp.LE;
        mc.assumptions.add(
            new SymbolicConstraint(
                ObservationPoint.bestRoute(vrf, peer, PrefixTarget.of(p), RouteField.AS_PATH_LEN),
                asOp,
                ConstraintValue.relativeRef(
                    ObservationPoint.bestRoute(
                        vrf, compPeer, PrefixTarget.of(p), RouteField.AS_PATH_LEN),
                    compDelta - peerDelta)));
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
      Map<String, Set<StandardCommunity>> excludedCommsByEdge,
      Set<String> exactCommunityGuardEdges) {
    if (peerInstalled == null || !peerInstalled.isBgpProtocol()) {
      return;
    }
    String ek = SymbolicRepairPlan.edgeKey(vrf, peer, dev, p);
    Set<StandardCommunity> excluded =
        excludedCommsByEdge.getOrDefault(ek, Collections.emptySet());
    boolean requireExact = exactCommunityGuardEdges.contains(ek);
    if (excluded.isEmpty() && !requireExact) {
      return;
    }
    MutableContract peerMc = getOrCreate(builders, peer, vrf);
    if (requireExact && !peerInstalled.isCommunitiesSymbolic()) {
      SymbolicConstraint exactComms =
          new SymbolicConstraint(
              ObservationPoint.bestRoute(vrf, peer, PrefixTarget.of(p), RouteField.COMMUNITIES),
              ConstraintOp.EQ,
              ConstraintValue.ofCommunitySet(peerInstalled.getConcreteCommunities()));
      consumerMc.assumptions.add(exactComms);
      peerMc.guarantees.add(exactComms);
      if (!peerMc.repairPrefixes.contains(p)) {
        peerMc.protectedPrefixes.add(p);
      }
    }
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

  private static void closeCompositionalGuarantees(
      Map<String, MutableContract> builders, SymbolicSimulationTrace trace) {
    // Phase A: Exact and bounded-interval symbolic transfer closure for RELATIVE_REF assumptions.
    Map<String, TransferLink> transferParents = emitSymbolicAffineTransfers(builders, trace);

    // Phase B: Fixed-point discharge for unary and community constraints.
    runUnaryAndCommunityClosure(builders, trace);

    // Phase C: QF_IDL feedback oracle; tighten ONLY un-discharged independent roots using their
    // converged SymInt domains (never falling back to baseEval).
    Map<String, DeviceContract> interim = new TreeMap<>();
    for (Map.Entry<String, MutableContract> e : builders.entrySet()) {
      interim.put(e.getKey(), e.getValue().build());
    }
    if (DifferenceLogicProver.verifyCompositionalDischarge(interim).isEmpty()) {
      return;
    }

    boolean addedRootBounds = false;
    for (MutableContract mc : new ArrayList<>(builders.values())) {
      String consumerKey = DeviceContract.contractKey(mc.device, mc.vrf);
      for (SymbolicConstraint a : new ArrayList<>(mc.assumptions)) {
        if (a.getRhs().getKind() != ConstraintValue.Kind.RELATIVE_REF
            || a.getRhs().getRefPoint() == null) {
          continue;
        }
        if (DifferenceLogicProver.isRelativeAssumptionDischarged(interim, consumerKey, a)) {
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
          SymInt s1 =
              readConvergedSymInt(r1.dev, r1.vrf, r1.prefix, r1.field, trace.convergedRoutes);
          SymInt s2 =
              readConvergedSymInt(r2.dev, r2.vrf, r2.prefix, r2.field, trace.convergedRoutes);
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
            interim.put(
                DeviceContract.contractKey(r1.dev, r1.vrf),
                getOrCreate(builders, r1.dev, r1.vrf).build());
            interim.put(
                DeviceContract.contractKey(r2.dev, r2.vrf),
                getOrCreate(builders, r2.dev, r2.vrf).build());
          }
        }
      }
    }

    if (addedRootBounds) {
      runUnaryAndCommunityClosure(builders, trace);
    }
  }

  private static Map<String, TransferLink> emitSymbolicAffineTransfers(
      Map<String, MutableContract> builders, SymbolicSimulationTrace trace) {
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
          String k1 =
              DifferenceLogicProver.numericPointKey(
                  lhs.getDevice(), lhs.getVrf(), m, lhs.getField());
          if (seen.add(k1)) {
            queue.add(
                new Object[] {
                  lhs.getDevice(), lhs.getVrf(), m, lhs.getField(), mc.repairPrefixes.contains(m)
                });
          }
          String k2 =
              DifferenceLogicProver.numericPointKey(
                  ref.getDevice(), ref.getVrf(), refP, ref.getField());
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
      SymbolicRouteState best = trace.convergedRoutes.get(nk);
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
      if (isLocalOriginator(trace.baseSnapshot, dev, vrf, p, best)) {
        continue;
      }

      Map<String, SortedSet<String>> fwd =
          trace.forwardingByVrfPrefix.getOrDefault(vrf + "|" + p, Collections.emptyMap());
      boolean emittedTransfer = false;
      for (String up : trace.selectedNextHops.getOrDefault(nk, new TreeSet<>())) {
        if (emittedTransfer || isDownstreamInForwarding(up, dev, fwd)) {
          continue;
        }
        String upNk = SymbolicRepairPlan.nodeKey(up, vrf, p);
        SymbolicRouteState upBest = trace.convergedRoutes.get(upNk);
        if (upBest == null || !upBest.isReachableCandidate()) {
          continue;
        }
        DeltaRange deltaRange =
            symbolicTransferDeltaRange(best, upBest, field, trace, vrf, up, dev, p);
        if (deltaRange == null) {
          continue;
        }
        MutableContract upMc = getOrCreate(builders, up, vrf);
        recordContractPrefix(upMc, p, asRepair);
        if (!trace.generatedOriginators.contains(upNk) || upBest.isReachableCandidate()) {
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
        } else {
          uMc.guarantees.add(
              new SymbolicConstraint(
                  devPt, ConstraintOp.GE, ConstraintValue.relativeRef(upPt, deltaRange.min)));
          uMc.guarantees.add(
              new SymbolicConstraint(
                  devPt, ConstraintOp.LE, ConstraintValue.relativeRef(upPt, deltaRange.max)));
        }
        String uKey = DifferenceLogicProver.numericPointKey(dev, vrf, p, field);
        String upKey = DifferenceLogicProver.numericPointKey(up, vrf, p, field);
        transferParents.put(
            uKey, new TransferLink(upKey, up, vrf, p, field, deltaRange.min, deltaRange.max));
        if (seen.add(upKey)) {
          queue.add(new Object[] {up, vrf, p, field, asRepair});
        }
        emittedTransfer = true;
      }
    }
    return transferParents;
  }

  @Nullable
  private static DeltaRange symbolicTransferDeltaRange(
      SymbolicRouteState child,
      SymbolicRouteState parent,
      RouteField field,
      SymbolicSimulationTrace trace,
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
    if (field == RouteField.MED
        && child.isBgpProtocol()
        && parent.isBgpProtocol()
        && trace.ibgpEdgeKeys.contains(ek)
        && !trace.edgeOverwroteMed.contains(ek)
        && cVal.getTerms().equals(pVal.getTerms())) {
      long d = cVal.getConstant() - pVal.getConstant();
      return new DeltaRange(d, d);
    }
    if (field == RouteField.LOCAL_PREF
        && child.isBgpProtocol()
        && parent.isBgpProtocol()
        && trace.ibgpEdgeKeys.contains(ek)
        && !trace.edgeOverwroteLp.contains(ek)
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
      Map<String, MutableContract> builders, SymbolicSimulationTrace trace) {
    int maxPasses = Math.max(12, trace.baseSnapshot.getConfigurations().size() * 4);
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
            SymbolicRouteState best = trace.convergedRoutes.get(nk);
            Map<String, SortedSet<String>> fwd =
                trace.forwardingByVrfPrefix.getOrDefault(mc.vrf + "|" + p, Collections.emptyMap());
            if (best == null || !best.isReachableCandidate()) {
              if (lhs.getField() == RouteField.PRESENT
                  && g.getOp() == ConstraintOp.EQ
                  && Boolean.FALSE.equals(g.getRhs().getBoolValue())) {
                for (BgpEdgeSummary e :
                    trace.bgpEdgesByVrf.getOrDefault(mc.vrf, Collections.emptyList())) {
                  if (!mc.device.equals(e.receiver)
                      || isDownstreamInForwarding(e.sender, mc.device, fwd)) {
                    continue;
                  }
                  SymbolicRouteState peerSt =
                      trace.convergedRoutes.get(SymbolicRepairPlan.nodeKey(e.sender, mc.vrf, p));
                  if ((peerSt == null || !peerSt.isReachableCandidate())
                      && !wouldCreateAssumptionCycle(builders, e.sender, mc.device, mc.vrf, p)) {
                    SymbolicConstraint peerAbsent =
                        new SymbolicConstraint(
                            ObservationPoint.bestRoute(
                                mc.vrf, e.sender, PrefixTarget.of(p), RouteField.PRESENT),
                            ConstraintOp.EQ,
                            ConstraintValue.ofBool(false));
                    if (mc.assumptions.add(peerAbsent)) {
                      changed = true;
                    }
                    MutableContract peerMc = getOrCreate(builders, e.sender, mc.vrf);
                    recordContractPrefix(peerMc, p, mc.repairPrefixes.contains(p));
                    if (peerMc.guarantees.add(peerAbsent)) {
                      changed = true;
                    }
                  }
                }
              }
              continue;
            }
            if (isLocalOriginator(trace.baseSnapshot, mc.device, mc.vrf, p, best)) {
              continue;
            }
            for (String up : trace.selectedNextHops.getOrDefault(nk, new TreeSet<>())) {
              if (isDownstreamInForwarding(up, mc.device, fwd)) {
                continue;
              }
              String upNk = SymbolicRepairPlan.nodeKey(up, mc.vrf, p);
              SymbolicRouteState upBest = trace.convergedRoutes.get(upNk);
              if (upBest == null || !upBest.isReachableCandidate()) {
                continue;
              }
              MutableContract upMc = getOrCreate(builders, up, mc.vrf);
              recordContractPrefix(upMc, p, mc.repairPrefixes.contains(p));
              if (!trace.generatedOriginators.contains(upNk) || upBest.isReachableCandidate()) {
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
                if (lhs.getField() == RouteField.METRIC
                    && !best.isBgpProtocol()
                    && g.getRhs().getKind() == ConstraintValue.Kind.LONG
                    && g.getRhs().getLongValue() != null) {
                  DeltaRange deltaRange =
                      symbolicTransferDeltaRange(
                          best, upBest, RouteField.METRIC, trace, mc.vrf, up, mc.device, p);
                  if (deltaRange != null) {
                    ObservationPoint devPt =
                        ObservationPoint.bestRoute(
                            mc.vrf, mc.device, PrefixTarget.of(p), RouteField.METRIC);
                    ObservationPoint upPt =
                        ObservationPoint.bestRoute(
                            mc.vrf, up, PrefixTarget.of(p), RouteField.METRIC);
                    if (deltaRange.min == deltaRange.max) {
                      if (mc.guarantees.add(
                          new SymbolicConstraint(
                              devPt,
                              ConstraintOp.EQ,
                              ConstraintValue.relativeRef(upPt, deltaRange.min)))) {
                        changed = true;
                      }
                    } else {
                      if (mc.guarantees.add(
                          new SymbolicConstraint(
                              devPt,
                              ConstraintOp.GE,
                              ConstraintValue.relativeRef(upPt, deltaRange.min)))) {
                        changed = true;
                      }
                      if (mc.guarantees.add(
                          new SymbolicConstraint(
                              devPt,
                              ConstraintOp.LE,
                              ConstraintValue.relativeRef(upPt, deltaRange.max)))) {
                        changed = true;
                      }
                    }
                    if (upBest.getProtocol() == RoutingProtocol.CONNECTED
                        || upBest.getProtocol() == RoutingProtocol.LOCAL
                        || upBest.getProtocol() == RoutingProtocol.STATIC) {
                      SymbolicConstraint upProto =
                          new SymbolicConstraint(
                              ObservationPoint.bestRoute(
                                  mc.vrf, up, PrefixTarget.of(p), RouteField.PROTOCOL),
                              ConstraintOp.EQ,
                              ConstraintValue.ofProtocol(upBest.getProtocol()));
                      if (mc.assumptions.add(upProto)) {
                        changed = true;
                      }
                      if (upMc.guarantees.add(upProto)) {
                        changed = true;
                      }
                    } else {
                      BigInteger req =
                          requiredUpstreamBound(
                              BigInteger.valueOf(g.getRhs().getLongValue()),
                              g.getOp(),
                              deltaRange);
                      if (req != null
                          && fitsInSignedLong(req)
                          && symIntAlwaysSatisfies(upBest.getIgpMetric(), g.getOp(), req)) {
                        SymbolicConstraint upMet =
                            new SymbolicConstraint(
                                upPt, g.getOp(), ConstraintValue.ofLong(req.longValueExact()));
                        if (mc.assumptions.add(upMet)) {
                          changed = true;
                        }
                        if (upMc.guarantees.add(upMet)) {
                          changed = true;
                        }
                      }
                    }
                  }
                } else if (DifferenceLogicProver.isNumericRouteField(lhs.getField())
                    && best.isBgpProtocol()
                    && (upBest.getProtocol() == RoutingProtocol.CONNECTED
                        || upBest.getProtocol() == RoutingProtocol.LOCAL
                        || upBest.getProtocol() == RoutingProtocol.STATIC)) {
                  SymbolicConstraint upProto =
                      new SymbolicConstraint(
                          ObservationPoint.bestRoute(
                              mc.vrf, up, PrefixTarget.of(p), RouteField.PROTOCOL),
                          ConstraintOp.EQ,
                          ConstraintValue.ofProtocol(upBest.getProtocol()));
                  if (mc.assumptions.add(upProto)) {
                    changed = true;
                  }
                  if (upMc.guarantees.add(upProto)) {
                    changed = true;
                  }
                }
                continue;
              }
              String ek = SymbolicRepairPlan.edgeKey(mc.vrf, up, mc.device, p);
              if (lhs.getField() == RouteField.AS_PATH_LEN
                  && g.getRhs().getKind() == ConstraintValue.Kind.LONG
                  && g.getRhs().getLongValue() != null) {
                long delta = trace.edgeAsDeltaByEdge.getOrDefault(ek, 1L);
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
                  && trace.ibgpEdgeKeys.contains(ek)
                  && !trace.edgeOverwroteMed.contains(ek)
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
                  && trace.ibgpEdgeKeys.contains(ek)
                  && !trace.edgeOverwroteLp.contains(ek)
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
                    && !edgeStripsCommunity(
                        trace.baseSnapshot, trace.bgpEdgesByVrf, mc.vrf, up, mc.device, cVal)) {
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
    String curKey = DifferenceLogicProver.numericPointKey(dev, vrf, p, field);
    String curDev = dev;
    String curVrf = vrf;
    Prefix curP = p;
    RouteField curField = field;
    BigInteger minShift = BigInteger.ZERO;
    BigInteger maxShift = BigInteger.ZERO;
    Set<String> seen = new HashSet<>();
    seen.add(curKey);
    while (transferParents.containsKey(curKey)) {
      TransferLink link = transferParents.get(curKey);
      if (!seen.add(link.parentKey)) {
        break;
      }
      minShift = minShift.add(BigInteger.valueOf(link.minDelta));
      maxShift = maxShift.add(BigInteger.valueOf(link.maxDelta));
      curKey = link.parentKey;
      curDev = link.parentDev;
      curVrf = link.vrf;
      curP = link.prefix;
      curField = link.field;
    }
    return new RootChain(curKey, curDev, curVrf, curP, curField, minShift, maxShift);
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
    BigInteger[] dom1 = effectiveRootBounds(builders, r1, s1);
    BigInteger[] dom2 = effectiveRootBounds(builders, r2, s2);
    if (dom1 == null || dom2 == null) {
      return false;
    }
    BigInteger lo1 = dom1[0];
    BigInteger hi1 = dom1[1];
    BigInteger lo2 = dom2[0];
    BigInteger hi2 = dom2[1];
    BigInteger off = BigInteger.valueOf(offset);

    BigInteger b1;
    BigInteger b2;
    ConstraintOp op1;
    ConstraintOp op2;
    switch (op) {
      case EQ:
        if (!r1.minShift.equals(r1.maxShift) || !r2.minShift.equals(r2.maxShift)) {
          return false;
        }
        // Require v1 + d1 == v2 + d2 + offset  <=>  v1 - v2 == K, K = d2 + offset - d1.
        BigInteger eqShift = r2.minShift.add(off).subtract(r1.minShift);
        BigInteger interLo = lo1.max(lo2.add(eqShift));
        BigInteger interHi = hi1.min(hi2.add(eqShift));
        if (interLo.compareTo(interHi) > 0) {
          return false;
        }
        op1 = ConstraintOp.EQ;
        op2 = ConstraintOp.EQ;
        b1 = interLo;
        b2 = b1.subtract(eqShift);
        break;
      case LT:
      case LE:
        {
          BigInteger[] sep =
              computeUpperSeparation(lo1, hi1, r1.maxShift, lo2, hi2, r2.minShift, off,
                  op == ConstraintOp.LT ? BigInteger.ONE : BigInteger.ZERO);
          if (sep == null) {
            return false;
          }
          op1 = ConstraintOp.LE;
          op2 = ConstraintOp.GE;
          b1 = sep[0];
          b2 = sep[1];
          break;
        }
      case GT:
      case GE:
        {
          BigInteger[] sep =
              computeLowerSeparation(lo1, hi1, r1.minShift, lo2, hi2, r2.maxShift, off,
                  op == ConstraintOp.GT ? BigInteger.ONE : BigInteger.ZERO);
          if (sep == null) {
            return false;
          }
          op1 = ConstraintOp.GE;
          op2 = ConstraintOp.LE;
          b1 = sep[0];
          b2 = sep[1];
          break;
        }
      case NE:
        {
          BigInteger[] ltSep =
              computeUpperSeparation(
                  lo1, hi1, r1.maxShift, lo2, hi2, r2.minShift, off, BigInteger.ONE);
          BigInteger[] gtSep =
              computeLowerSeparation(
                  lo1, hi1, r1.minShift, lo2, hi2, r2.maxShift, off, BigInteger.ONE);
          if (ltSep == null && gtSep == null) {
            return false;
          }
          BigInteger ltArea =
              ltSep == null
                  ? BigInteger.valueOf(-1)
                  : ltSep[0]
                      .subtract(lo1)
                      .add(BigInteger.ONE)
                      .multiply(hi2.subtract(ltSep[1]).add(BigInteger.ONE));
          BigInteger gtArea =
              gtSep == null
                  ? BigInteger.valueOf(-1)
                  : hi1.subtract(gtSep[0])
                      .add(BigInteger.ONE)
                      .multiply(gtSep[1].subtract(lo2).add(BigInteger.ONE));
          if (ltArea.compareTo(gtArea) >= 0 && ltSep != null) {
            op1 = ConstraintOp.LE;
            op2 = ConstraintOp.GE;
            b1 = ltSep[0];
            b2 = ltSep[1];
          } else {
            op1 = ConstraintOp.GE;
            op2 = ConstraintOp.LE;
            b1 = gtSep[0];
            b2 = gtSep[1];
          }
          break;
        }
      default:
        return false;
    }
    if (!fitsInSignedLong(b1) || !fitsInSignedLong(b2)) {
      return false;
    }
    boolean added = false;
    MutableContract m1 = getOrCreate(builders, r1.dev, r1.vrf);
    recordContractPrefix(m1, r1.prefix, r1AsRepair);
    if (m1.guarantees.add(
        new SymbolicConstraint(
            ObservationPoint.bestRoute(r1.vrf, r1.dev, PrefixTarget.of(r1.prefix), r1.field),
            op1,
            ConstraintValue.ofLong(b1.longValueExact())))) {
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
            ConstraintValue.ofLong(b2.longValueExact())))) {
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

  /**
   * Computes {@code (b1, b2)} in {@code [lo1, hi1] x [lo2, hi2]} maximizing surviving witness area
   * such that {@code b1 + r1MaxShift <= b2 + r2MinShift + off - strictGap}.
   */
  @Nullable
  private static BigInteger[] computeUpperSeparation(
      BigInteger lo1,
      BigInteger hi1,
      BigInteger r1MaxShift,
      BigInteger lo2,
      BigInteger hi2,
      BigInteger r2MinShift,
      BigInteger off,
      BigInteger strictGap) {
    // Need b1 - b2 <= c where c = r2MinShift + off - r1MaxShift - strictGap.
    BigInteger c = r2MinShift.add(off).subtract(r1MaxShift).subtract(strictGap);
    if (lo1.compareTo(hi2.add(c)) > 0) {
      return null;
    }
    if (hi1.compareTo(lo2.add(c)) <= 0) {
      return new BigInteger[] {hi1, lo2};
    }
    BigInteger minB2 = lo2.max(lo1.subtract(c));
    BigInteger maxB2 = hi2.min(hi1.subtract(c));
    BigInteger targetB2 = hi2.add(lo1).subtract(c).divide(BigInteger.valueOf(2));
    BigInteger b2 = targetB2.max(minB2).min(maxB2);
    BigInteger b1 = hi1.min(b2.add(c));
    return new BigInteger[] {b1, b2};
  }

  /**
   * Computes {@code (b1, b2)} in {@code [lo1, hi1] x [lo2, hi2]} maximizing surviving witness area
   * such that {@code b1 + r1MinShift >= b2 + r2MaxShift + off + strictGap}.
   */
  @Nullable
  private static BigInteger[] computeLowerSeparation(
      BigInteger lo1,
      BigInteger hi1,
      BigInteger r1MinShift,
      BigInteger lo2,
      BigInteger hi2,
      BigInteger r2MaxShift,
      BigInteger off,
      BigInteger strictGap) {
    // Need b1 - b2 >= d where d = r2MaxShift + off + strictGap - r1MinShift.
    BigInteger d = r2MaxShift.add(off).add(strictGap).subtract(r1MinShift);
    if (hi1.compareTo(lo2.add(d)) < 0) {
      return null;
    }
    if (lo1.compareTo(hi2.add(d)) >= 0) {
      return new BigInteger[] {lo1, hi2};
    }
    BigInteger minB2 = lo2.max(lo1.subtract(d));
    BigInteger maxB2 = hi2.min(hi1.subtract(d));
    BigInteger targetB2 = lo2.add(hi1).subtract(d).divide(BigInteger.valueOf(2));
    BigInteger b2 = targetB2.max(minB2).min(maxB2);
    BigInteger b1 = lo1.max(b2.add(d));
    return new BigInteger[] {b1, b2};
  }

  @Nullable
  private static BigInteger[] effectiveRootBounds(
      Map<String, MutableContract> builders, RootChain root, SymInt sym) {
    BigInteger lo = BigInteger.valueOf(sym.getMinValue());
    BigInteger hi = BigInteger.valueOf(sym.getMaxValue());
    MutableContract mc = builders.get(DeviceContract.contractKey(root.dev, root.vrf));
    if (mc != null) {
      for (SymbolicConstraint g : mc.guarantees) {
        ObservationPoint lhs = g.getLhs();
        if (lhs.getStage() != ObservationStage.BEST_ROUTE
            || lhs.getField() != root.field
            || !lhs.getDevice().equals(root.dev)
            || !lhs.getVrf().equals(root.vrf)
            || !lhs.getTarget().contains(root.prefix)
            || g.getRhs().getKind() != ConstraintValue.Kind.LONG
            || g.getRhs().getLongValue() == null) {
          continue;
        }
        BigInteger val = BigInteger.valueOf(g.getRhs().getLongValue());
        switch (g.getOp()) {
          case EQ:
            lo = lo.max(val);
            hi = hi.min(val);
            break;
          case LE:
            hi = hi.min(val);
            break;
          case LT:
            hi = hi.min(val.subtract(BigInteger.ONE));
            break;
          case GE:
            lo = lo.max(val);
            break;
          case GT:
            lo = lo.max(val.add(BigInteger.ONE));
            break;
          default:
            break;
        }
      }
    }
    return lo.compareTo(hi) <= 0 ? new BigInteger[] {lo, hi} : null;
  }

  @Nullable
  private static BigInteger requiredUpstreamBound(
      BigInteger childTarget, ConstraintOp op, DeltaRange deltaRange) {
    switch (op) {
      case LE:
      case LT:
        return childTarget.subtract(BigInteger.valueOf(deltaRange.max));
      case GE:
      case GT:
        return childTarget.subtract(BigInteger.valueOf(deltaRange.min));
      case EQ:
        return deltaRange.min == deltaRange.max
            ? childTarget.subtract(BigInteger.valueOf(deltaRange.min))
            : null;
      default:
        return null;
    }
  }

  private static boolean symIntAlwaysSatisfies(SymInt sym, ConstraintOp op, BigInteger target) {
    BigInteger lo = BigInteger.valueOf(sym.getMinValue());
    BigInteger hi = BigInteger.valueOf(sym.getMaxValue());
    switch (op) {
      case EQ:
        return lo.equals(hi) && lo.equals(target);
      case LE:
        return hi.compareTo(target) <= 0;
      case LT:
        return hi.compareTo(target) < 0;
      case GE:
        return lo.compareTo(target) >= 0;
      case GT:
        return lo.compareTo(target) > 0;
      case NE:
        return hi.compareTo(target) < 0 || lo.compareTo(target) > 0;
      default:
        return false;
    }
  }

  private static boolean fitsInSignedLong(BigInteger value) {
    return value.compareTo(BigInteger.valueOf(Long.MIN_VALUE)) >= 0
        && value.compareTo(BigInteger.valueOf(Long.MAX_VALUE)) <= 0;
  }

  private static void injectTier2FixedPropagationGuardrails(
      Map<String, MutableContract> builders, SymbolicSimulationTrace trace) {
    SimulationSnapshot snap = trace.baseSnapshot;
    PolicySliceInspector baseInspector = trace.baseInspector;
    Set<Prefix> intactPrefixes = new TreeSet<>();
    for (NetworkIntent intent : trace.allIntents) {
      if (!trace.violatedSet.contains(intent)) {
        intactPrefixes.addAll(intent.getTarget().getMembers());
      }
    }

    Map<String, Set<Prefix>> coupledBySlice = new LinkedHashMap<>();
    for (String target : trace.plan.getLocalizedTargets()) {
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
          if (trace.baseEval.evaluate(bestPresent)) {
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

    for (NetworkIntent intent : trace.allIntents) {
      if (trace.violatedSet.contains(intent)) {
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
      if (trace.targetPrefixes.contains(p)) {
        String nk = SymbolicRepairPlan.nodeKey(dev, vrf, p);
        SymbolicRouteState best = trace.convergedRoutes.get(nk);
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
            trace.forwardingByVrfPrefix.getOrDefault(vrf + "|" + p, Collections.emptyMap());
        SortedSet<String> chosenPeers = trace.selectedNextHops.getOrDefault(nk, new TreeSet<>());
        // Preserve post-policy path comparisons when a guardrail constrains the next hops.
        // Reachability and waypointing can hold for different sets of equally good routes.
        boolean preserveNextHops =
            mc.guarantees.stream()
                .map(SymbolicConstraint::getLhs)
                .anyMatch(
                    lhs ->
                        lhs.getTarget().contains(p)
                            && (lhs.getField() == RouteField.LOAD_BALANCING_MATCH
                                || lhs.getField() == RouteField.NEXT_HOP_COUNT
                                || lhs.getField() == RouteField.NEXT_HOPS));
        for (BgpEdgeSummary e : trace.bgpEdgesByVrf.getOrDefault(vrf, Collections.emptyList())) {
          if (!dev.equals(e.receiver)
              || chosenPeers.contains(e.sender)
              || isDownstreamInForwarding(e.sender, dev, fwd)) {
            continue;
          }
          SymbolicRouteState peerBest =
              trace.convergedRoutes.get(SymbolicRepairPlan.nodeKey(e.sender, vrf, p));
          emitEdgeMatchedCommunitiesIfPresent(
              builders, mc, vrf, e.sender, dev, p, peerBest, trace.matchedCommsByEdge);
          emitEdgeExcludedCommunities(
              builders,
              mc,
              vrf,
              e.sender,
              dev,
              p,
              peerBest,
              trace.excludedCommsByEdge,
              trace.exactCommunityGuardEdges);
        }
        for (String peer : chosenPeers) {
          if (isDownstreamInForwarding(peer, dev, fwd)) {
            continue;
          }
          SymbolicRouteState peerBest =
              trace.convergedRoutes.get(SymbolicRepairPlan.nodeKey(peer, vrf, p));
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
          emitEdgeMatchedCommunities(
              peerMc, mc, vrf, peer, dev, p, peerBest, trace.matchedCommsByEdge);
          emitEdgeExcludedCommunities(
              builders,
              mc,
              vrf,
              peer,
              dev,
              p,
              peerBest,
              trace.excludedCommsByEdge,
              trace.exactCommunityGuardEdges);
          if (preserveNextHops) {
            emitPeerComparisonAssumptions(
                builders,
                mc,
                p,
                peer,
                peerBest,
                chosenPeers,
                trace.importedByNode.getOrDefault(nk, Collections.emptyMap()),
                fwd,
                trace);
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
        if (trace.baseEval.evaluate(connG)) {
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
        if (!trace.baseEval.evaluate(peerPresent)) {
          continue;
        }
        mc.assumptions.add(peerPresent);
        MutableContract peerMc = getOrCreate(builders, peer, vrf);
        if (!peerMc.repairPrefixes.contains(p)) {
          peerMc.protectedPrefixes.add(p);
        }
        peerMc.guarantees.add(peerPresent);
        extractBasePeerCommunityGuards(snap, baseInspector, builders, mc, vrf, peer, dev, p, false);
        String pk = peer + "|" + vrf + "|" + p;
        if (t2Seen.add(pk)) {
          t2Queue.add(new String[] {peer, vrf, p.toString()});
        }
      }
      for (BgpEdgeSummary e : trace.bgpEdgesByVrf.getOrDefault(vrf, Collections.emptyList())) {
        if (!dev.equals(e.receiver)
            || nexts.contains(e.sender)
            || isDownstreamInConcreteForwarding(fg, e.sender, dev)) {
          continue;
        }
        if (extractBasePeerCommunityGuards(
            snap, baseInspector, builders, mc, vrf, e.sender, dev, p, true)) {
          String pk = e.sender + "|" + vrf + "|" + p;
          if (t2Seen.add(pk)) {
            t2Queue.add(new String[] {e.sender, vrf, p.toString()});
          }
        }
      }
    }
  }

  private static boolean extractBasePeerCommunityGuards(
      SimulationSnapshot snap,
      PolicySliceInspector inspector,
      Map<String, MutableContract> builders,
      MutableContract consumer,
      String vrf,
      String peer,
      String dev,
      Prefix p,
      boolean onlyRejectedTraces) {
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
      if (tr == null || (onlyRejectedTraces && tr.accepted)) {
        continue;
      }
      Configuration ownerCfg = snap.getConfigurations().get(tr.ownerDevice);
      if (ownerCfg == null) {
        continue;
      }
      for (StandardCommunity comm :
          CommunityPathConditionExtractor.extractPositiveMatchedCommunities(
              ownerCfg, tr, peerComms)) {
        MutableContract provider = getOrCreate(builders, peer, vrf);
        if (!provider.repairPrefixes.contains(p)) {
          provider.protectedPrefixes.add(p);
        }
        SymbolicConstraint commC =
            new SymbolicConstraint(
                ObservationPoint.bestRoute(vrf, peer, PrefixTarget.of(p), RouteField.COMMUNITIES),
                ConstraintOp.CONTAINS,
                ConstraintValue.ofCommunity(comm));
        consumer.assumptions.add(commC);
        provider.guarantees.add(commC);
        added = true;
      }
      Set<StandardCommunity> traceInputComms =
          tr.inputRoute != null ? tr.inputRoute.getStandardCommunities() : peerComms;
      for (StandardCommunity excluded :
          CommunityPathConditionExtractor.extractNegativeBypassedCommunities(
              ownerCfg, tr, traceInputComms)) {
        if (!peerComms.contains(excluded)) {
          MutableContract provider = getOrCreate(builders, peer, vrf);
          if (!provider.repairPrefixes.contains(p)) {
            provider.protectedPrefixes.add(p);
          }
          SymbolicConstraint notCommC =
              new SymbolicConstraint(
                  ObservationPoint.bestRoute(vrf, peer, PrefixTarget.of(p), RouteField.COMMUNITIES),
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

  /**
   * Computes modified physical configuration objects whose 2-stage SpecLens consumer slices overlap
   * across two or more {@code consumerDevice|vrf} contracts (excluding per-peer split objects).
   */
  @Nonnull
  public static Map<String, SortedSet<String>> computeSharedOverlaps(
      @Nonnull SymbolicRepairPlan plan,
      @Nonnull Map<String, DeviceContract> contracts,
      @Nonnull PolicySliceInspector baseInspector) {
    Set<String> targets = new TreeSet<>(plan.getLocalizedTargets());
    for (DeviceContract c : contracts.values()) {
      for (String obj : c.getRepairedObjects()) {
        targets.add(obj.replace(':', '|'));
      }
    }
    Map<String, SortedSet<String>> overlaps = new TreeMap<>();
    for (String target : targets) {
      SortedSet<String> consumers = baseInspector.getAffectedConsumerSlicesForConfig(target);
      if (consumers.size() <= 1) {
        continue;
      }
      if (isObjectSplitForConsumers(target, consumers, plan, baseInspector)) {
        continue;
      }
      overlaps.put(target, consumers);
    }
    return overlaps;
  }

  private static boolean wouldCreateAssumptionCycle(
      Map<String, MutableContract> builders,
      String providerDev,
      String consumerDev,
      String vrf,
      Prefix prefix) {
    if (providerDev.equals(consumerDev)) {
      return true;
    }
    Set<String> seen = new HashSet<>();
    Deque<String> q = new ArrayDeque<>();
    seen.add(providerDev);
    q.add(providerDev);
    while (!q.isEmpty()) {
      String cur = q.poll();
      MutableContract curMc = builders.get(DeviceContract.contractKey(cur, vrf));
      if (curMc == null) {
        continue;
      }
      for (SymbolicConstraint a : curMc.assumptions) {
        if (!a.getLhs().getTarget().contains(prefix) || !vrf.equals(a.getLhs().getVrf())) {
          continue;
        }
        String dep = a.getLhs().getDevice();
        if (consumerDev.equals(dep)) {
          return true;
        }
        if (seen.add(dep)) {
          q.add(dep);
        }
      }
    }
    return false;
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

  private static boolean edgeStripsCommunity(
      SimulationSnapshot snap,
      Map<String, List<BgpEdgeSummary>> bgpEdgesByVrf,
      String vrf,
      String sender,
      String receiver,
      StandardCommunity comm) {
    for (BgpEdgeSummary e : bgpEdgesByVrf.getOrDefault(vrf, Collections.emptyList())) {
      if (!sender.equals(e.sender) || !receiver.equals(e.receiver)) {
        continue;
      }
      if (CommunityPathConditionExtractor.policyAlwaysStripsCommunity(
              snap.getConfigurations().get(sender), e.exportRm, comm)
          || CommunityPathConditionExtractor.policyAlwaysStripsCommunity(
              snap.getConfigurations().get(receiver), e.importRm, comm)) {
        return true;
      }
    }
    return false;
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

  private static void recordContractPrefix(MutableContract mc, Prefix p, boolean asRepair) {
    if (asRepair) {
      mc.repairPrefixes.add(p);
      mc.protectedPrefixes.remove(p);
    } else if (!mc.repairPrefixes.contains(p)) {
      mc.protectedPrefixes.add(p);
    }
  }

  private static MutableContract getOrCreate(
      Map<String, MutableContract> builders, String dev, String vrf) {
    return builders.computeIfAbsent(
        DeviceContract.contractKey(dev, vrf), k -> new MutableContract(dev, vrf));
  }

  private static String vrfNameOf(Interface iface) {
    return iface.getVrfName() == null ? Configuration.DEFAULT_VRF_NAME : iface.getVrfName();
  }
}
