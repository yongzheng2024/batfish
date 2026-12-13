package org.batfish.starloom.reactive;

import static java.util.Objects.requireNonNull;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableSortedMap;
import com.google.common.collect.ImmutableSortedSet;
import java.math.BigInteger;
import java.util.ArrayDeque;
import java.util.Collections;
import java.util.Deque;
import java.util.HashSet;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.SortedMap;
import java.util.SortedSet;
import java.util.TreeMap;
import java.util.TreeSet;
import javax.annotation.Nonnull;
import javax.annotation.Nullable;
import org.batfish.datamodel.AbstractRoute;
import org.batfish.datamodel.Bgpv4Route;
import org.batfish.datamodel.CommunityList;
import org.batfish.datamodel.Configuration;
import org.batfish.datamodel.Interface;
import org.batfish.datamodel.Ip;
import org.batfish.datamodel.Prefix;
import org.batfish.datamodel.RoutingProtocol;
import org.batfish.datamodel.bgp.community.StandardCommunity;
import org.batfish.starloom.edit.PolicyEditApplier.ClauseView;
import org.batfish.starloom.model.DeviceContract;
import org.batfish.starloom.model.NetworkIntent;
import org.batfish.starloom.model.PrefixTarget;
import org.batfish.starloom.model.ReactiveMessage.Option;
import org.batfish.starloom.model.StarLoomEdit;
import org.batfish.starloom.model.SymbolicConstraint;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintOp;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintValue;
import org.batfish.starloom.model.SymbolicConstraint.ObservationPoint;
import org.batfish.starloom.model.SymbolicConstraint.ObservationStage;
import org.batfish.starloom.model.SymbolicConstraint.RouteField;
import org.batfish.starloom.sim.BatfishSimulationAdapter.SimulationSnapshot;
import org.batfish.starloom.sim.ForwardingGraph;
import org.batfish.starloom.sim.PolicySliceInspector;
import org.batfish.starloom.sim.PolicySliceInspector.CheckedCommunityList;
import org.batfish.starloom.sim.PolicySliceInspector.ClauseTrace;
import org.batfish.starloom.sim.PolicySliceInspector.ConfigUsage;

/**
 * Pure-Java symbolic Assume-Guarantee contract aggregator and backward compositional closure
 * engine.
 *
 * <p>Given a verified repaired {@link SimulationSnapshot}, the winning derivation trace, and the
 * full intent set (violated + intact guardrails), {@link ContractSynthesizer} builds a self-closed
 * map of per-{@code (device, vrf)} {@link DeviceContract}s ({@code A_R => G_R}):
 *
 * <ol>
 *   <li>Filters derivation assumptions against the final converged snapshot so stale intermediate
 *       assumptions never leak into {@code A_R}.
 *   <li>Injects coupled {@code intact} protection prefixes and guarantees for every modified
 *       configuration object so downstream single-device synthesis preserves guardrails.
 *   <li>Recursively closes every neighbor assumption (including parameterized {@code RELATIVE_REF}
 *       constraints) upstream through transit transfer guarantees until reaching route originators.
 *   <li>Verifies every emitted assumption, guarantee, and cross-device compositional link against
 *       the repaired snapshot.
 * </ol>
 */
public final class ContractSynthesizer {

  /** One recorded reactive derivation step in a winning repair chain. */
  public static final class DerivationStep {
    private final int _round;
    @Nonnull private final String _triggerDevice;
    @Nonnull private final String _triggerVrf;
    @Nonnull private final Option _option;

    public DerivationStep(
        int round,
        @Nonnull String triggerDevice,
        @Nonnull String triggerVrf,
        @Nonnull Option option) {
      _round = round;
      _triggerDevice = requireNonNull(triggerDevice, "triggerDevice");
      _triggerVrf = requireNonNull(triggerVrf, "triggerVrf");
      _option = requireNonNull(option, "option");
    }

    public int getRound() {
      return _round;
    }

    @Nonnull
    public String getTriggerDevice() {
      return _triggerDevice;
    }

    @Nonnull
    public String getTriggerVrf() {
      return _triggerVrf;
    }

    @Nonnull
    public Option getOption() {
      return _option;
    }
  }

  /** Aggregated contracts together with their witness-check outcome on the repaired snapshot. */
  public static final class SynthesisResult {
    @Nonnull private final ImmutableSortedMap<String, DeviceContract> _contracts;
    private final boolean _allWitnessed;
    private final boolean _dependencyGraphAcyclic;
    @Nonnull private final ImmutableList<String> _witnessErrors;
    @Nonnull private final ImmutableSortedMap<String, SortedSet<String>> _sharedObjectSliceOverlaps;

    SynthesisResult(
        Map<String, DeviceContract> contracts,
        boolean allWitnessed,
        boolean dependencyGraphAcyclic,
        List<String> witnessErrors,
        Map<String, SortedSet<String>> sharedObjectSliceOverlaps) {
      _contracts = ImmutableSortedMap.copyOf(contracts);
      _allWitnessed = allWitnessed;
      _dependencyGraphAcyclic = dependencyGraphAcyclic;
      _witnessErrors = ImmutableList.copyOf(witnessErrors);
      Map<String, SortedSet<String>> frozen = new TreeMap<>();
      for (Map.Entry<String, SortedSet<String>> e : sharedObjectSliceOverlaps.entrySet()) {
        frozen.put(e.getKey(), ImmutableSortedSet.copyOf(e.getValue()));
      }
      _sharedObjectSliceOverlaps = ImmutableSortedMap.copyOf(frozen);
    }

    /** Contracts keyed by {@link DeviceContract#contractKey(String, String)}. */
    @Nonnull
    public SortedMap<String, DeviceContract> getContracts() {
      return _contracts;
    }

    /**
     * {@code true} iff every assumption, guarantee, cross-device link, and DAG acyclicity check
     * holds on {@code C'}.
     */
    public boolean isAllWitnessed() {
      return _allWitnessed;
    }

    /**
     * {@code true} iff the synthesized {@code (device, vrf, prefix)} Assume-Guarantee dependency
     * graph is strictly acyclic (no circular reasoning across devices).
     */
    public boolean isDependencyGraphAcyclic() {
      return _dependencyGraphAcyclic;
    }

    @Nonnull
    public List<String> getWitnessErrors() {
      return _witnessErrors;
    }

    /**
     * Maps each modified physical configuration object (e.g., {@code r2|route_map|RM_SHARED} or
     * {@code r2|prefix_list|PL_SHARED}) that is shared across two or more 2-stage consumer slices
     * ({@code consumerDevice|vrf}) to the sorted set of overlapping consumer slice keys.
     *
     * <p>Downstream single-device synthesis must synthesize objects appearing in this map jointly
     * against all listed consumer contracts (or split the object per consumer) so overlapping
     * 2-stage slices never silently overwrite each other.
     */
    @Nonnull
    public SortedMap<String, SortedSet<String>> getSharedObjectSliceOverlaps() {
      return _sharedObjectSliceOverlaps;
    }
  }

  private static final class MutableContract {
    final String device;
    final String vrf;
    final Set<Prefix> repairPrefixes = new TreeSet<>();
    final Set<Prefix> protectedPrefixes = new TreeSet<>();
    final Set<String> repairedObjects = new TreeSet<>();
    final Set<SymbolicConstraint> assumptions = new TreeSet<>();
    final Set<SymbolicConstraint> guarantees = new TreeSet<>();

    MutableContract(String device, String vrf) {
      this.device = device;
      this.vrf = vrf;
    }

    DeviceContract build() {
      return new DeviceContract(
          device, vrf, repairPrefixes, protectedPrefixes, repairedObjects, assumptions, guarantees);
    }
  }

  private static final class ClosureItem {
    final String device;
    final String vrf;
    final Prefix prefix;
    final RouteField field;
    final boolean isProtected;

    ClosureItem(String device, String vrf, Prefix prefix, RouteField field, boolean isProtected) {
      this.device = device;
      this.vrf = vrf;
      this.prefix = prefix;
      this.field = field;
      this.isProtected = isProtected;
    }

    String key() {
      return device
          + "|"
          + vrf
          + "|"
          + prefix
          + "|"
          + field.name()
          + "|"
          + (isProtected ? "P" : "R");
    }
  }

  private ContractSynthesizer() {}

  /**
   * Synthesizes and witness-checks per-device symbolic {@link DeviceContract}s for a verified
   * repaired snapshot.
   */
  @Nonnull
  public static SynthesisResult synthesize(
      @Nonnull SimulationSnapshot repairedSnapshot,
      @Nonnull PolicySliceInspector repairedInspector,
      @Nonnull List<NetworkIntent> allIntents,
      @Nonnull List<NetworkIntent> initiallyViolatedIntents,
      @Nonnull List<StarLoomEdit> appliedEdits,
      @Nonnull List<DerivationStep> derivationSteps) {
    requireNonNull(repairedSnapshot, "repairedSnapshot");
    requireNonNull(repairedInspector, "repairedInspector");
    requireNonNull(allIntents, "allIntents");
    requireNonNull(initiallyViolatedIntents, "initiallyViolatedIntents");
    requireNonNull(appliedEdits, "appliedEdits");
    requireNonNull(derivationSteps, "derivationSteps");

    ConstraintEvaluator eval = new ConstraintEvaluator(repairedSnapshot);
    Map<String, MutableContract> builders = new TreeMap<>();
    Set<NetworkIntent> violatedSet = new HashSet<>(initiallyViolatedIntents);

    // 1. Record touched objects from applied edits and writtenObjects metadata (supporting both
    // canonical '|' keys and legacy ':' keys, resolving the actual VRF(s) bound to each object).
    for (StarLoomEdit edit : appliedEdits) {
      String objKey = editObjectKey(edit);
      for (String vrf :
          resolveEditVrfs(edit, objKey, repairedSnapshot, repairedInspector, derivationSteps)) {
        MutableContract mc = getOrCreate(builders, edit.getDevice(), vrf);
        mc.repairedObjects.add(objKey);
      }
    }
    for (DerivationStep step : derivationSteps) {
      for (String written : step.getOption().getWrittenObjects()) {
        recordWrittenObject(builders, repairedSnapshot, written, step.getTriggerVrf());
      }
    }

    // 2. Seed guarantees from initially violated intents (now verified on repairedSnapshot).
    for (NetworkIntent intent : initiallyViolatedIntents) {
      MutableContract mc = getOrCreate(builders, intent.getDevice(), intent.getVrf());
      mc.repairPrefixes.addAll(intent.getTarget().getMembers());
      for (SymbolicConstraint g : intent.getGoalConstraints()) {
        if (eval.evaluate(g)) {
          mc.guarantees.add(g);
        }
      }
    }

    // 3. Seed guarantees & neighbor assumptions from each winning derivation step, filtering out
    // stale intermediate constraints that no longer hold on the final repaired snapshot.
    Deque<ClosureItem> worklist = new ArrayDeque<>();
    Set<String> visitedClosure = new HashSet<>();

    for (DerivationStep step : derivationSteps) {
      MutableContract consumer =
          getOrCreate(builders, step.getTriggerDevice(), step.getTriggerVrf());
      for (SymbolicConstraint p : step.getOption().getObserved()) {
        if (eval.evaluate(p)) {
          MutableContract owner =
              getOrCreate(builders, p.getLhs().getDevice(), p.getLhs().getVrf());
          owner.repairPrefixes.addAll(p.getLhs().getTarget().getMembers());
          owner.guarantees.add(p);
        }
      }
      for (SymbolicConstraint a : step.getOption().getAssume()) {
        if (!eval.evaluate(a)) {
          continue;
        }
        String lhsDev = a.getLhs().getDevice();
        if (lhsDev.equals(consumer.device)) {
          // Local prerequisite (e.g., underlay BEST_ROUTE on the same device) is a local guarantee
          // on consumer, NOT an external neighbor assumption.
          consumer.repairPrefixes.addAll(a.getLhs().getTarget().getMembers());
          consumer.guarantees.add(a);
          for (Prefix p : a.getLhs().getTarget().getMembers()) {
            enqueueClosure(
                worklist,
                visitedClosure,
                consumer.device,
                a.getLhs().getVrf(),
                p,
                a.getLhs().getField(),
                false);
          }
        } else if (a.getLhs().getStage() == ObservationStage.BEST_ROUTE) {
          // Causality projection onto converged C': discard stale exploratory REQUEST assumptions
          // from intermediate snapshots where the probed peer turned out to be downstream of
          // consumer in the final loop-free forwarding graph.
          if (referencesDownstreamPeer(a, consumer.device, repairedSnapshot)) {
            continue;
          }
          consumer.assumptions.add(a);
          consumer.repairPrefixes.addAll(a.getLhs().getTarget().getMembers());
          registerUpstreamFromAssumption(a, consumer.device, builders, worklist, visitedClosure);
        }
      }
    }

    // 4. For any repaired device/prefix with forwarding guarantees but no recorded neighbor
    // assumption (e.g., direct local fix, or after pruning stale downstream probes), seed minimal
    // neighbor BEST_ROUTE assumptions for active forwarding next-hops in converged C'.
    for (NetworkIntent intent : initiallyViolatedIntents) {
      MutableContract mc = getOrCreate(builders, intent.getDevice(), intent.getVrf());
      for (Prefix p : intent.getTarget().getMembers()) {
        if (!hasAssumptionForPrefix(mc, p)) {
          seedForwardingNeighborAssumptions(
              mc, p, false, repairedSnapshot, eval, builders, worklist, visitedClosure);
        }
      }
    }

    // 5. Inject coupled intact protection prefixes & guarantees for modified devices and close
    // neighbor assumptions for those coupled protected prefixes so single-device synthesis is
    // self-contained across the entire PrefixBundle.
    injectCoupledIntactGuardrails(
        builders,
        repairedSnapshot,
        repairedInspector,
        allIntents,
        violatedSet,
        eval,
        worklist,
        visitedClosure);

    // 6. Run backward compositional closure up to route originators.
    runBackwardClosure(
        builders, repairedSnapshot, repairedInspector, eval, worklist, visitedClosure);

    // 7. Extract matched community-list dependencies from ClauseTraces for all participating
    // devices across repaired and coupled protected prefixes, then finish any new upstream closure.
    extractPolicyCommunityAssumptions(
        builders, repairedSnapshot, repairedInspector, eval, worklist, visitedClosure);
    runBackwardClosure(
        builders, repairedSnapshot, repairedInspector, eval, worklist, visitedClosure);

    // 8. Build immutable contracts, compute cross-slice shared-object overlaps, and run full
    // witness, compositional coverage, and explicit DAG acyclicity checks.
    Map<String, DeviceContract> built = new TreeMap<>();
    for (Map.Entry<String, MutableContract> e : builders.entrySet()) {
      built.put(e.getKey(), e.getValue().build());
    }
    Map<String, SortedSet<String>> overlaps =
        computeSharedObjectSliceOverlaps(built, repairedInspector);
    List<String> witnessErrors = verifyContracts(built, eval);
    List<String> cycleErrors = verifyDependencyGraphAcyclic(built);
    boolean acyclic = cycleErrors.isEmpty();
    witnessErrors.addAll(cycleErrors);
    return new SynthesisResult(built, witnessErrors.isEmpty(), acyclic, witnessErrors, overlaps);
  }

  private static void registerUpstreamFromAssumption(
      SymbolicConstraint assumption,
      String consumerDevice,
      Map<String, MutableContract> builders,
      Deque<ClosureItem> worklist,
      Set<String> visitedClosure) {
    ObservationPoint lhs = assumption.getLhs();
    String lhsDev = lhs.getDevice();
    String lhsVrf = lhs.getVrf();

    if (assumption.getRhs().getKind() != ConstraintValue.Kind.RELATIVE_REF) {
      // Unary neighbor assumption: u directly guarantees this constraint in G_u.
      if (!lhsDev.equals(consumerDevice)) {
        MutableContract u = getOrCreate(builders, lhsDev, lhsVrf);
        u.repairPrefixes.addAll(lhs.getTarget().getMembers());
        u.guarantees.add(assumption);
        for (Prefix p : lhs.getTarget().getMembers()) {
          enqueueClosure(worklist, visitedClosure, lhsDev, lhsVrf, p, lhs.getField(), false);
        }
      }
      return;
    }

    // Relational cross-neighbor assumption (e.g., r2.best[P].AS_PATH_LEN ==
    // r3.best[P].AS_PATH_LEN):
    // neither sibling alone mentions the other; close BOTH u1 and u2 upstream via parameterized
    // transfer guarantees G_{u1}, G_{u2} up to their common or independent originators.
    ObservationPoint ref = assumption.getRhs().getRefPoint();
    if (!lhsDev.equals(consumerDevice)) {
      MutableContract u1 = getOrCreate(builders, lhsDev, lhsVrf);
      u1.repairPrefixes.addAll(lhs.getTarget().getMembers());
      for (Prefix p : lhs.getTarget().getMembers()) {
        enqueueClosure(worklist, visitedClosure, lhsDev, lhsVrf, p, lhs.getField(), false);
      }
    }
    if (ref != null && !ref.getDevice().equals(consumerDevice)) {
      MutableContract u2 = getOrCreate(builders, ref.getDevice(), ref.getVrf());
      u2.repairPrefixes.addAll(ref.getTarget().getMembers());
      for (Prefix p : ref.getTarget().getMembers()) {
        enqueueClosure(
            worklist, visitedClosure, ref.getDevice(), ref.getVrf(), p, ref.getField(), false);
      }
    }
  }

  private static void seedForwardingNeighborAssumptions(
      MutableContract consumer,
      Prefix prefix,
      boolean asProtected,
      SimulationSnapshot snap,
      ConstraintEvaluator eval,
      Map<String, MutableContract> builders,
      Deque<ClosureItem> worklist,
      Set<String> visitedClosure) {
    ForwardingGraph graph = snap.getForwardingGraphs(consumer.vrf).get(prefix);
    if (graph == null || !graph.getReachableNodes().contains(consumer.device)) {
      return;
    }
    for (String nh : graph.getForwardedTargets(consumer.device)) {
      if (nh.equals(consumer.device) || !snap.getConfigurations().containsKey(nh)) {
        continue;
      }
      SymbolicConstraint present =
          new SymbolicConstraint(
              ObservationPoint.bestRoute(
                  consumer.vrf, nh, PrefixTarget.of(prefix), RouteField.PRESENT),
              ConstraintOp.EQ,
              ConstraintValue.ofBool(true));
      if (eval.evaluate(present)) {
        consumer.assumptions.add(present);
        MutableContract u = getOrCreate(builders, nh, consumer.vrf);
        if (asProtected) {
          if (!u.repairPrefixes.contains(prefix)) {
            u.protectedPrefixes.add(prefix);
          }
        } else {
          u.repairPrefixes.add(prefix);
        }
        u.guarantees.add(present);
        enqueueClosure(
            worklist, visitedClosure, nh, consumer.vrf, prefix, RouteField.PRESENT, asProtected);
      }
    }
  }

  private static void injectCoupledIntactGuardrails(
      Map<String, MutableContract> builders,
      SimulationSnapshot snap,
      PolicySliceInspector inspector,
      List<NetworkIntent> allIntents,
      Set<NetworkIntent> violatedSet,
      ConstraintEvaluator eval,
      Deque<ClosureItem> worklist,
      Set<String> visitedClosure) {
    Set<Prefix> intactPrefixes = new TreeSet<>();
    for (NetworkIntent intent : allIntents) {
      if (!violatedSet.contains(intent)) {
        intactPrefixes.addAll(intent.getTarget().getMembers());
      }
    }

    Map<String, Set<Prefix>> coupledBySlice = new LinkedHashMap<>();
    List<MutableContract> initialBuilders = new java.util.ArrayList<>(builders.values());
    for (MutableContract mc : initialBuilders) {
      if (mc.repairedObjects.isEmpty()) {
        continue;
      }
      Set<Prefix> ownerCoupled =
          coupledBySlice.computeIfAbsent(
              DeviceContract.contractKey(mc.device, mc.vrf), k -> new TreeSet<>());
      for (String obj : mc.repairedObjects) {
        String pipeKey = obj.replace(':', '|');
        ownerCoupled.addAll(inspector.getPrefixesForConfig(obj));
        ownerCoupled.addAll(inspector.getPrefixesForConfig(pipeKey));

        // Cross-neighbor shared-object coupling: when a modified object on `mc.device` (e.g., a
        // shared export route-map, prefix-list, community-list, or interface ACL) is traversed by
        // sibling consumer slices `consumerDev|vrf`, register those consumer slices' coupled
        // prefixes so their intact guardrails are preserved and closed.
        for (ConfigUsage usage : inspector.getUsagesForConfig(pipeKey)) {
          String consumerDev = usage.getConsumerDevice();
          String consumerVrf = usage.vrf;
          if (!snap.getConfigurations().containsKey(consumerDev)) {
            continue;
          }
          String consumerKey = DeviceContract.contractKey(consumerDev, consumerVrf);
          coupledBySlice.computeIfAbsent(consumerKey, k -> new TreeSet<>()).add(usage.prefix);
          // If a sibling consumer acts as an active transit router for an intact prefix (carrying
          // a live best route for it), protect its best-route presence even when the intact intent
          // itself is declared further downstream.
          if (intactPrefixes.contains(usage.prefix)
              && eval.findOverallBestRoute(consumerDev, consumerVrf, usage.prefix) != null) {
            MutableContract consumerMc = getOrCreate(builders, consumerDev, consumerVrf);
            if (!consumerMc.repairPrefixes.contains(usage.prefix)) {
              consumerMc.protectedPrefixes.add(usage.prefix);
              SymbolicConstraint bestPresent =
                  new SymbolicConstraint(
                      ObservationPoint.bestRoute(
                          consumerVrf,
                          consumerDev,
                          PrefixTarget.of(usage.prefix),
                          RouteField.PRESENT),
                      ConstraintOp.EQ,
                      ConstraintValue.ofBool(true));
              if (eval.evaluate(bestPresent)) {
                consumerMc.guarantees.add(bestPresent);
              }
            }
          }
        }
        // Also map structurally attached sibling consumer slices to prefixes touching `pipeKey`,
        // so intact intents (including isolation intents where no route currently reaches the
        // sibling) are captured in the intent loop below without creating empty contracts.
        for (String sliceKey : inspector.getAffectedConsumerSlicesForConfig(pipeKey)) {
          int sep = sliceKey.indexOf('|');
          if (sep > 0) {
            String cDev = sliceKey.substring(0, sep);
            if (snap.getConfigurations().containsKey(cDev)) {
              coupledBySlice
                  .computeIfAbsent(sliceKey, k -> new TreeSet<>())
                  .addAll(inspector.getPrefixesForConfig(pipeKey));
            }
          }
        }
      }
      for (Prefix p : ownerCoupled) {
        if (!mc.repairPrefixes.contains(p)) {
          mc.protectedPrefixes.add(p);
          // Preserve best-route presence for coupled intact prefixes on modified transit routers.
          SymbolicConstraint bestPresent =
              new SymbolicConstraint(
                  ObservationPoint.bestRoute(
                      mc.vrf, mc.device, PrefixTarget.of(p), RouteField.PRESENT),
                  ConstraintOp.EQ,
                  ConstraintValue.ofBool(true));
          if (eval.evaluate(bestPresent)) {
            mc.guarantees.add(bestPresent);
          }
        }
      }
    }

    for (NetworkIntent intent : allIntents) {
      if (violatedSet.contains(intent)) {
        continue;
      }
      String key = DeviceContract.contractKey(intent.getDevice(), intent.getVrf());
      MutableContract mc = builders.get(key);
      Set<Prefix> coupled = coupledBySlice.getOrDefault(key, Collections.emptySet());
      if (mc == null && coupled.isEmpty()) {
        continue;
      }
      boolean touchesRelevant = false;
      for (Prefix member : intent.getTarget().getMembers()) {
        if (coupled.contains(member)
            || (mc != null
                && (mc.repairPrefixes.contains(member) || mc.protectedPrefixes.contains(member)))) {
          touchesRelevant = true;
          break;
        }
      }
      if (!touchesRelevant) {
        continue;
      }
      if (mc == null) {
        mc = getOrCreate(builders, intent.getDevice(), intent.getVrf());
      }
      for (Prefix member : intent.getTarget().getMembers()) {
        if (!mc.repairPrefixes.contains(member)) {
          mc.protectedPrefixes.add(member);
        }
      }
      for (SymbolicConstraint g : intent.getGoalConstraints()) {
        if (eval.evaluate(g)) {
          mc.guarantees.add(g);
        }
      }
    }

    // Seed neighbor BEST_ROUTE assumptions for coupled protected prefixes on every modified or
    // shared-object consumer device so the PrefixBundle (repaired + protected) is closed.
    List<MutableContract> snapshotContracts = new java.util.ArrayList<>(builders.values());
    for (MutableContract mc : snapshotContracts) {
      if (mc.protectedPrefixes.isEmpty()) {
        continue;
      }
      for (Prefix p : new java.util.ArrayList<>(mc.protectedPrefixes)) {
        if (eval.findOverallBestRoute(mc.device, mc.vrf, p) == null) {
          enqueueClosure(worklist, visitedClosure, mc.device, mc.vrf, p, RouteField.PRESENT, true);
        } else {
          seedForwardingNeighborAssumptions(
              mc, p, true, snap, eval, builders, worklist, visitedClosure);
        }
      }
    }
  }

  /**
   * Computes modified physical configuration objects whose 2-stage SpecLens consumer slices overlap
   * across two or more {@code consumerDevice|vrf} contracts.
   */
  private static Map<String, SortedSet<String>> computeSharedObjectSliceOverlaps(
      Map<String, DeviceContract> contracts, PolicySliceInspector inspector) {
    Map<String, SortedSet<String>> overlaps = new TreeMap<>();
    Set<String> modifiedObjects = new TreeSet<>();
    for (DeviceContract c : contracts.values()) {
      for (String obj : c.getRepairedObjects()) {
        modifiedObjects.add(obj.replace(':', '|'));
      }
    }
    for (String obj : modifiedObjects) {
      SortedSet<String> consumers = inspector.getAffectedConsumerSlicesForConfig(obj);
      if (consumers.size() > 1) {
        overlaps.put(obj, consumers);
      }
    }
    return overlaps;
  }

  /**
   * Extracts matched BGP community-list dependencies from {@link ClauseTrace}s on edges entering
   * each participating device, ensuring {@code A_R} explicitly records communities required for
   * route-map clauses to fire (e.g., {@code match community 500200}).
   */
  private static void extractPolicyCommunityAssumptions(
      Map<String, MutableContract> builders,
      SimulationSnapshot snap,
      PolicySliceInspector inspector,
      ConstraintEvaluator eval,
      Deque<ClosureItem> worklist,
      Set<String> visitedClosure) {
    List<MutableContract> snapshotContracts = new java.util.ArrayList<>(builders.values());
    for (MutableContract consumer : snapshotContracts) {
      // Collect peers already referenced as upstream providers for each prefix on consumer across
      // ALL VRFs (default and non-default).
      Map<Prefix, Set<String>> assumedPeersByPrefix = new LinkedHashMap<>();
      for (SymbolicConstraint a : consumer.assumptions) {
        String lhsDev = a.getLhs().getDevice();
        if (!lhsDev.equals(consumer.device)) {
          for (Prefix p : a.getLhs().getTarget().getMembers()) {
            assumedPeersByPrefix.computeIfAbsent(p, k -> new TreeSet<>()).add(lhsDev);
          }
        }
        if (a.getRhs().getKind() == ConstraintValue.Kind.RELATIVE_REF) {
          ObservationPoint ref = a.getRhs().getRefPoint();
          if (ref != null && !ref.getDevice().equals(consumer.device)) {
            for (Prefix p : ref.getTarget().getMembers()) {
              assumedPeersByPrefix.computeIfAbsent(p, k -> new TreeSet<>()).add(ref.getDevice());
            }
          }
        }
      }

      for (Map.Entry<Prefix, Set<String>> entry : assumedPeersByPrefix.entrySet()) {
        Prefix p = entry.getKey();
        boolean isProtected =
            consumer.protectedPrefixes.contains(p) && !consumer.repairPrefixes.contains(p);
        for (String peer : entry.getValue()) {
          extractMatchedCommunitiesFromTrace(
              consumer,
              peer,
              p,
              isProtected,
              inspector.getExportTrace(consumer.vrf, peer, consumer.device, p),
              snap,
              eval,
              builders,
              worklist,
              visitedClosure);
          extractMatchedCommunitiesFromTrace(
              consumer,
              peer,
              p,
              isProtected,
              inspector.getImportTrace(consumer.vrf, consumer.device, peer, p),
              snap,
              eval,
              builders,
              worklist,
              visitedClosure);
        }
      }
    }
  }

  private static void extractMatchedCommunitiesFromTrace(
      MutableContract consumer,
      String peer,
      Prefix prefix,
      boolean isProtected,
      @Nullable ClauseTrace trace,
      SimulationSnapshot snap,
      ConstraintEvaluator eval,
      Map<String, MutableContract> builders,
      Deque<ClosureItem> worklist,
      Set<String> visitedClosure) {
    if (trace == null || !trace.accepted || trace.matchedSeq == null) {
      return;
    }
    Configuration ownerCfg = snap.getConfigurations().get(trace.ownerDevice);
    if (ownerCfg == null) {
      return;
    }
    AbstractRoute peerBest = eval.findOverallBestRoute(peer, consumer.vrf, prefix);
    if (!(peerBest instanceof Bgpv4Route)) {
      return;
    }
    Set<StandardCommunity> peerComms = ((Bgpv4Route) peerBest).getStandardCommunities();
    if (peerComms.isEmpty()) {
      return;
    }
    for (CheckedCommunityList ccl : trace.checkedCommunityLists) {
      if (!ccl.matched || ccl.seq != trace.matchedSeq) {
        continue;
      }
      CommunityList cl = ownerCfg.getCommunityLists().get(ccl.name);
      if (cl == null) {
        continue;
      }
      for (StandardCommunity comm : peerComms) {
        if (!cl.matchCommunities(null, Collections.singleton(comm))) {
          continue;
        }
        SymbolicConstraint commAssume =
            new SymbolicConstraint(
                ObservationPoint.bestRoute(
                    consumer.vrf, peer, PrefixTarget.of(prefix), RouteField.COMMUNITIES),
                ConstraintOp.CONTAINS,
                ConstraintValue.ofCommunity(comm));
        if (eval.evaluate(commAssume)) {
          consumer.assumptions.add(commAssume);
          MutableContract peerContract = getOrCreate(builders, peer, consumer.vrf);
          peerContract.guarantees.add(commAssume);
          enqueueClosure(
              worklist,
              visitedClosure,
              peer,
              consumer.vrf,
              prefix,
              RouteField.COMMUNITIES,
              isProtected);
        }
      }
    }
  }

  private static void runBackwardClosure(
      Map<String, MutableContract> builders,
      SimulationSnapshot snap,
      PolicySliceInspector inspector,
      ConstraintEvaluator eval,
      Deque<ClosureItem> worklist,
      Set<String> visitedClosure) {
    while (!worklist.isEmpty()) {
      ClosureItem item = worklist.poll();
      MutableContract mc = getOrCreate(builders, item.device, item.vrf);
      AbstractRoute best = eval.findOverallBestRoute(item.device, item.vrf, item.prefix);

      if (best == null) {
        SymbolicConstraint absent =
            new SymbolicConstraint(
                ObservationPoint.bestRoute(
                    item.vrf, item.device, PrefixTarget.of(item.prefix), RouteField.PRESENT),
                ConstraintOp.EQ,
                ConstraintValue.ofBool(false));
        if (eval.evaluate(absent)) {
          mc.guarantees.add(absent);
        }
        // Soundness of absent transit guarantees: if device has active BGP peers that also lack
        // item.prefix (and are not downstream consumers already depending on device for
        // item.prefix), require those peers' absence in A_device and close upstream so starting
        // origination upstream invalidates A_device rather than silently breaking G_device.
        for (String peer : inspector.getActivePeerDevices(item.vrf, item.device)) {
          if (eval.findOverallBestRoute(peer, item.vrf, item.prefix) != null) {
            continue;
          }
          if (wouldCreateAssumptionCycle(builders, peer, item.device, item.vrf, item.prefix)) {
            continue;
          }
          SymbolicConstraint peerAbsent =
              new SymbolicConstraint(
                  ObservationPoint.bestRoute(
                      item.vrf, peer, PrefixTarget.of(item.prefix), RouteField.PRESENT),
                  ConstraintOp.EQ,
                  ConstraintValue.ofBool(false));
          if (eval.evaluate(peerAbsent)) {
            mc.assumptions.add(peerAbsent);
            MutableContract peerContract = getOrCreate(builders, peer, item.vrf);
            recordPrefixPolarity(peerContract, item.prefix, item.isProtected);
            peerContract.guarantees.add(peerAbsent);
            enqueueClosure(
                worklist,
                visitedClosure,
                peer,
                item.vrf,
                item.prefix,
                RouteField.PRESENT,
                item.isProtected);
          }
        }
        continue;
      }

      // Always guarantee route presence on u when a route exists.
      SymbolicConstraint present =
          new SymbolicConstraint(
              ObservationPoint.bestRoute(
                  item.vrf, item.device, PrefixTarget.of(item.prefix), RouteField.PRESENT),
              ConstraintOp.EQ,
              ConstraintValue.ofBool(true));
      if (eval.evaluate(present)) {
        mc.guarantees.add(present);
      }

      RoutingProtocol proto = best.getProtocol();
      if (proto == RoutingProtocol.CONNECTED
          || proto == RoutingProtocol.LOCAL
          || proto == RoutingProtocol.STATIC) {
        SymbolicConstraint protoConstraint =
            new SymbolicConstraint(
                ObservationPoint.bestRoute(
                    item.vrf, item.device, PrefixTarget.of(item.prefix), RouteField.PROTOCOL),
                ConstraintOp.EQ,
                ConstraintValue.ofProtocol(proto));
        if (eval.evaluate(protoConstraint)) {
          mc.guarantees.add(protoConstraint);
        }
        continue;
      }

      // Find upstream provider device that supplies `best` to `item.device`.
      String upstream = findUpstreamProvider(item.device, item.vrf, item.prefix, best, snap);
      if (upstream == null || upstream.equals(item.device)) {
        // Fallback: concrete value guarantee when upstream cannot be resolved in topology.
        addConcreteNumericGuaranteeIfApplicable(mc, item, eval);
        continue;
      }

      // Assume upstream has a route for prefix and propagate upstream closure preserving polarity.
      SymbolicConstraint upPresent =
          new SymbolicConstraint(
              ObservationPoint.bestRoute(
                  item.vrf, upstream, PrefixTarget.of(item.prefix), RouteField.PRESENT),
              ConstraintOp.EQ,
              ConstraintValue.ofBool(true));
      if (eval.evaluate(upPresent)) {
        mc.assumptions.add(upPresent);
        MutableContract upContract = getOrCreate(builders, upstream, item.vrf);
        recordPrefixPolarity(upContract, item.prefix, item.isProtected);
        upContract.guarantees.add(upPresent);
        enqueueClosure(
            worklist,
            visitedClosure,
            upstream,
            item.vrf,
            item.prefix,
            RouteField.PRESENT,
            item.isProtected);
      }

      // Propagate guaranteed community membership upstream whenever the upstream provider also
      // carries that community (stops cleanly at the device that originally tagged the community).
      if (item.field == RouteField.COMMUNITIES) {
        List<SymbolicConstraint> commGuarantees = new java.util.ArrayList<>();
        for (SymbolicConstraint g : mc.guarantees) {
          if (g.getLhs().getStage() == ObservationStage.BEST_ROUTE
              && g.getLhs().getField() == RouteField.COMMUNITIES
              && g.getOp() == ConstraintOp.CONTAINS
              && g.getLhs().getTarget().contains(item.prefix)
              && g.getRhs().getCommunityValue() != null) {
            commGuarantees.add(g);
          }
        }
        for (SymbolicConstraint g : commGuarantees) {
          SymbolicConstraint upComm =
              new SymbolicConstraint(
                  ObservationPoint.bestRoute(
                      item.vrf, upstream, PrefixTarget.of(item.prefix), RouteField.COMMUNITIES),
                  ConstraintOp.CONTAINS,
                  ConstraintValue.ofCommunity(g.getRhs().getCommunityValue()));
          if (eval.evaluate(upComm)) {
            mc.assumptions.add(upComm);
            MutableContract upContract = getOrCreate(builders, upstream, item.vrf);
            recordPrefixPolarity(upContract, item.prefix, item.isProtected);
            upContract.guarantees.add(upComm);
            enqueueClosure(
                worklist,
                visitedClosure,
                upstream,
                item.vrf,
                item.prefix,
                RouteField.COMMUNITIES,
                item.isProtected);
          }
        }
      }

      // Emit sound numeric guarantee: use parameterized RELATIVE_REF ONLY when the protocol and
      // edge policies genuinely preserve/add to the upstream attribute; use concrete constant
      // guarantees when the protocol resets or the policy overwrites to a fixed value.
      if (isTransferNumericField(item.field)) {
        ObservationPoint selfPt =
            ObservationPoint.bestRoute(
                item.vrf, item.device, PrefixTarget.of(item.prefix), item.field);
        ObservationPoint upPt =
            ObservationPoint.bestRoute(
                item.vrf, upstream, PrefixTarget.of(item.prefix), item.field);
        Long selfVal = eval.readNumericField(selfPt, item.prefix);
        Long upVal = eval.readNumericField(upPt, item.prefix);
        boolean additiveTransfer = isGenuineAdditiveTransfer(item, best, upstream, snap, inspector);
        if (additiveTransfer && selfVal != null && upVal != null) {
          BigInteger diff = BigInteger.valueOf(selfVal).subtract(BigInteger.valueOf(upVal));
          if (diff.compareTo(BigInteger.valueOf(Long.MIN_VALUE)) >= 0
              && diff.compareTo(BigInteger.valueOf(Long.MAX_VALUE)) <= 0) {
            SymbolicConstraint transfer =
                new SymbolicConstraint(
                    selfPt, ConstraintOp.EQ, ConstraintValue.relativeRef(upPt, diff.longValue()));
            if (eval.evaluate(transfer)) {
              mc.guarantees.add(transfer);
              enqueueClosure(
                  worklist,
                  visitedClosure,
                  upstream,
                  item.vrf,
                  item.prefix,
                  item.field,
                  item.isProtected);
            }
          }
        } else if (selfVal != null) {
          SymbolicConstraint exact =
              new SymbolicConstraint(selfPt, ConstraintOp.EQ, ConstraintValue.ofLong(selfVal));
          if (eval.evaluate(exact)) {
            mc.guarantees.add(exact);
          }
          // When upstream is a non-BGP originator (e.g., CONNECTED), also tie to its protocol.
          if (upVal == null) {
            AbstractRoute upBest = eval.findOverallBestRoute(upstream, item.vrf, item.prefix);
            if (upBest != null) {
              SymbolicConstraint upProto =
                  new SymbolicConstraint(
                      ObservationPoint.bestRoute(
                          item.vrf, upstream, PrefixTarget.of(item.prefix), RouteField.PROTOCOL),
                      ConstraintOp.EQ,
                      ConstraintValue.ofProtocol(upBest.getProtocol()));
              if (eval.evaluate(upProto)) {
                mc.assumptions.add(upProto);
                MutableContract upContract = getOrCreate(builders, upstream, item.vrf);
                recordPrefixPolarity(upContract, item.prefix, item.isProtected);
                upContract.guarantees.add(upProto);
              }
            }
          }
        }
      }
    }
  }

  /**
   * Returns {@code true} iff {@code item.field} is genuinely transformed additively (or preserved
   * without reset/overwrite) from {@code upstream} to {@code item.device} under RFC protocol rules
   * and matched export/import policies.
   */
  private static boolean isGenuineAdditiveTransfer(
      ClosureItem item,
      AbstractRoute best,
      String upstream,
      SimulationSnapshot snap,
      PolicySliceInspector inspector) {
    RoutingProtocol proto = best.getProtocol();
    if (item.field == RouteField.AS_PATH_LEN) {
      return proto == RoutingProtocol.BGP || proto == RoutingProtocol.IBGP;
    }
    if (item.field == RouteField.METRIC
        && proto != RoutingProtocol.BGP
        && proto != RoutingProtocol.IBGP) {
      // IGP (OSPF/IS-IS) path metric is genuinely additive along link costs.
      return true;
    }
    // Across eBGP, RFC 4271 never transfers upstream LOCAL_PREF or transit MED/METRIC.
    if (proto == RoutingProtocol.BGP) {
      return false;
    }
    if (proto == RoutingProtocol.IBGP) {
      ClauseTrace exp = inspector.getExportTrace(item.vrf, upstream, item.device, item.prefix);
      ClauseTrace imp = inspector.getImportTrace(item.vrf, item.device, upstream, item.prefix);
      ClauseView expCv = resolveClauseView(snap, upstream, exp);
      ClauseView impCv = resolveClauseView(snap, item.device, imp);
      if (item.field == RouteField.LOCAL_PREF) {
        return (expCv == null || expCv.localPref == null)
            && (impCv == null || impCv.localPref == null);
      }
      if (item.field == RouteField.MED || item.field == RouteField.METRIC) {
        return (expCv == null || expCv.med == null) && (impCv == null || impCv.med == null);
      }
    }
    return false;
  }

  @Nullable
  private static ClauseView resolveClauseView(
      SimulationSnapshot snap, String owner, @Nullable ClauseTrace trace) {
    if (trace == null || trace.policyName == null || trace.matchedSeq == null) {
      return null;
    }
    Configuration cfg = snap.getConfigurations().get(owner);
    if (cfg == null) {
      return null;
    }
    org.batfish.datamodel.routing_policy.RoutingPolicy pol =
        cfg.getRoutingPolicies().get(trace.policyName);
    if (pol == null) {
      return null;
    }
    for (ClauseView cv : org.batfish.starloom.edit.PolicyEditApplier.extractClauses(pol)) {
      if (cv.seq == trace.matchedSeq) {
        return cv;
      }
    }
    return null;
  }

  private static void recordPrefixPolarity(
      MutableContract contract, Prefix prefix, boolean isProtected) {
    if (isProtected) {
      if (!contract.repairPrefixes.contains(prefix)) {
        contract.protectedPrefixes.add(prefix);
      }
    } else {
      contract.repairPrefixes.add(prefix);
    }
  }

  private static boolean wouldCreateAssumptionCycle(
      Map<String, MutableContract> builders,
      String candidateProvider,
      String consumerDevice,
      String vrf,
      Prefix prefix) {
    // Check if candidateProvider already transitively assumes consumerDevice for (vrf, prefix).
    Set<String> seen = new HashSet<>();
    Deque<String> q = new ArrayDeque<>();
    seen.add(candidateProvider);
    q.add(candidateProvider);
    while (!q.isEmpty()) {
      String cur = q.poll();
      MutableContract curMc = builders.get(DeviceContract.contractKey(cur, vrf));
      if (curMc == null) {
        continue;
      }
      for (SymbolicConstraint a : curMc.assumptions) {
        if (!a.getLhs().getTarget().contains(prefix)) {
          continue;
        }
        String dep = a.getLhs().getDevice();
        if (consumerDevice.equals(dep)) {
          return true;
        }
        if (seen.add(dep)) {
          q.add(dep);
        }
      }
    }
    return false;
  }

  private static void addConcreteNumericGuaranteeIfApplicable(
      MutableContract mc, ClosureItem item, ConstraintEvaluator eval) {
    if (!isTransferNumericField(item.field)) {
      return;
    }
    ObservationPoint pt =
        ObservationPoint.bestRoute(item.vrf, item.device, PrefixTarget.of(item.prefix), item.field);
    Long val = eval.readNumericField(pt, item.prefix);
    if (val != null) {
      SymbolicConstraint c =
          new SymbolicConstraint(pt, ConstraintOp.EQ, ConstraintValue.ofLong(val));
      if (eval.evaluate(c)) {
        mc.guarantees.add(c);
      }
    }
  }

  @Nullable
  private static String findUpstreamProvider(
      String device, String vrf, Prefix prefix, AbstractRoute best, SimulationSnapshot snap) {
    Map<Ip, Set<String>> ipOwners = snap.getIpOwners();
    if (best instanceof Bgpv4Route) {
      Bgpv4Route bgp = (Bgpv4Route) best;
      Ip recvIp = bgp.getReceivedFromIp();
      if (recvIp != null && !Ip.ZERO.equals(recvIp) && !Ip.AUTO.equals(recvIp)) {
        for (String owner : ipOwners.getOrDefault(recvIp, Collections.emptySet())) {
          if (!owner.equals(device)) {
            return owner;
          }
        }
      }
    }
    Ip nhIp = best.getNextHopIp();
    if (nhIp != null && !Ip.ZERO.equals(nhIp) && !Ip.AUTO.equals(nhIp)) {
      for (String owner : ipOwners.getOrDefault(nhIp, Collections.emptySet())) {
        if (!owner.equals(device)) {
          return owner;
        }
      }
    }
    ForwardingGraph graph = snap.getForwardingGraphs(vrf).get(prefix);
    if (graph != null) {
      for (String nh : graph.getForwardedTargets(device)) {
        if (!nh.equals(device) && snap.getConfigurations().containsKey(nh)) {
          return nh;
        }
      }
    }
    return null;
  }

  private static boolean isTransferNumericField(RouteField field) {
    return field == RouteField.AS_PATH_LEN
        || field == RouteField.MED
        || field == RouteField.LOCAL_PREF
        || field == RouteField.METRIC;
  }

  private static void enqueueClosure(
      Deque<ClosureItem> worklist,
      Set<String> visited,
      String device,
      String vrf,
      Prefix prefix,
      RouteField field,
      boolean isProtected) {
    ClosureItem item = new ClosureItem(device, vrf, prefix, field, isProtected);
    if (visited.add(item.key())) {
      worklist.add(item);
    }
  }

  /**
   * Verifies every assumption, guarantee, and compositional neighbor provider link against {@code
   * eval}.
   */
  public static List<String> verifyContracts(
      @Nonnull Map<String, DeviceContract> contracts, @Nonnull ConstraintEvaluator eval) {
    List<String> errors = new java.util.ArrayList<>();
    for (DeviceContract c : contracts.values()) {
      for (SymbolicConstraint a : c.getAssumptions()) {
        if (!eval.evaluate(a)) {
          errors.add("Unwitnessed assumption on " + c.getContractKey() + ": " + a.canonicalKey());
        }
        // Compositional coverage check: referenced neighbor must provide matching guarantee.
        String lhsDev = a.getLhs().getDevice();
        if (!lhsDev.equals(c.getDevice()) || !a.getLhs().getVrf().equals(c.getVrf())) {
          String nbrKey = DeviceContract.contractKey(lhsDev, a.getLhs().getVrf());
          DeviceContract nbr = contracts.get(nbrKey);
          if (nbr == null || nbr.getGuarantees().isEmpty()) {
            errors.add(
                "Missing compositional provider contract " + nbrKey + " for " + a.canonicalKey());
          } else if (a.getRhs().getKind() != ConstraintValue.Kind.RELATIVE_REF) {
            if (!nbr.getGuarantees().contains(a)) {
              errors.add(
                  "Provider " + nbrKey + " does not explicitly guarantee " + a.canonicalKey());
            }
          } else if (!providerCoversNumericPoint(nbr, a.getLhs())) {
            errors.add(
                "Provider "
                    + nbrKey
                    + " does not guarantee numeric field "
                    + a.getLhs().getField()
                    + " for "
                    + a.canonicalKey());
          }
        }
        if (a.getRhs().getKind() == ConstraintValue.Kind.RELATIVE_REF) {
          ObservationPoint ref = a.getRhs().getRefPoint();
          if (ref != null
              && (!ref.getDevice().equals(c.getDevice()) || !ref.getVrf().equals(c.getVrf()))) {
            String refKey = DeviceContract.contractKey(ref.getDevice(), ref.getVrf());
            DeviceContract nbr = contracts.get(refKey);
            if (nbr == null || nbr.getGuarantees().isEmpty()) {
              errors.add(
                  "Missing compositional ref-provider contract "
                      + refKey
                      + " for "
                      + a.canonicalKey());
            } else if (!providerCoversNumericPoint(nbr, ref)) {
              errors.add(
                  "Ref-provider "
                      + refKey
                      + " does not guarantee numeric field "
                      + ref.getField()
                      + " for "
                      + a.canonicalKey());
            }
          }
        }
      }
      for (SymbolicConstraint g : c.getGuarantees()) {
        if (!eval.evaluate(g)) {
          errors.add("Unwitnessed guarantee on " + c.getContractKey() + ": " + g.canonicalKey());
        }
      }
    }
    return errors;
  }

  private static boolean providerCoversNumericPoint(DeviceContract nbr, ObservationPoint pt) {
    for (Prefix member : pt.getTarget().getMembers()) {
      boolean covered = false;
      for (SymbolicConstraint g : nbr.getGuarantees()) {
        if (g.getLhs().getStage() == ObservationStage.BEST_ROUTE
            && g.getLhs().getDevice().equals(pt.getDevice())
            && g.getLhs().getVrf().equals(pt.getVrf())
            && g.getLhs().getField() == pt.getField()
            && g.getLhs().getTarget().contains(member)) {
          covered = true;
          break;
        }
      }
      if (!covered) {
        return false;
      }
    }
    return true;
  }

  /**
   * Verifies via Kahn topological sort that the synthesized {@code (device, vrf, prefix)}
   * Assume-Guarantee dependency graph is strictly acyclic across both assumptions and cross-prefix
   * {@code RELATIVE_REF} transfer guarantees (catching self-loops, same-device cross-VRF cycles,
   * and unanchored cross-prefix cycles).
   */
  @Nonnull
  public static List<String> verifyDependencyGraphAcyclic(
      @Nonnull Map<String, DeviceContract> contracts) {
    Map<String, Set<String>> adj = new TreeMap<>();
    Map<String, Integer> inDegree = new TreeMap<>();

    for (DeviceContract c : contracts.values()) {
      for (SymbolicConstraint a : c.getAssumptions()) {
        String lhsDev = a.getLhs().getDevice();
        String lhsVrf = a.getLhs().getVrf();
        for (Prefix p : a.getLhs().getTarget().getMembers()) {
          String consumerNode = depNode(c.getDevice(), c.getVrf(), p);
          inDegree.putIfAbsent(consumerNode, 0);
          String providerNode = depNode(lhsDev, lhsVrf, p);
          // Add edge even when providerNode == consumerNode (self-loop) or same-device cross-VRF.
          addDepEdge(providerNode, consumerNode, adj, inDegree);
          if (a.getRhs().getKind() == ConstraintValue.Kind.RELATIVE_REF) {
            ObservationPoint ref = a.getRhs().getRefPoint();
            if (ref != null) {
              for (Prefix rp : ref.getTarget().getMembers()) {
                String refProviderNode = depNode(ref.getDevice(), ref.getVrf(), rp);
                addDepEdge(refProviderNode, consumerNode, adj, inDegree);
              }
            }
          }
        }
      }
      // Also capture cross-prefix / cross-device transfer dependencies declared in guarantees.
      for (SymbolicConstraint g : c.getGuarantees()) {
        if (g.getRhs().getKind() == ConstraintValue.Kind.RELATIVE_REF) {
          ObservationPoint ref = g.getRhs().getRefPoint();
          if (ref != null) {
            for (Prefix p : g.getLhs().getTarget().getMembers()) {
              String targetNode = depNode(g.getLhs().getDevice(), g.getLhs().getVrf(), p);
              for (Prefix rp : ref.getTarget().getMembers()) {
                String refNode = depNode(ref.getDevice(), ref.getVrf(), rp);
                addDepEdge(refNode, targetNode, adj, inDegree);
              }
            }
          }
        }
      }
    }

    Deque<String> ready = new ArrayDeque<>();
    for (Map.Entry<String, Integer> e : inDegree.entrySet()) {
      if (e.getValue() == 0) {
        ready.add(e.getKey());
      }
    }
    int visited = 0;
    while (!ready.isEmpty()) {
      String u = ready.poll();
      visited++;
      for (String v : adj.getOrDefault(u, Collections.emptySet())) {
        int nextDeg = inDegree.get(v) - 1;
        inDegree.put(v, nextDeg);
        if (nextDeg == 0) {
          ready.add(v);
        }
      }
    }

    if (visited == inDegree.size()) {
      return new java.util.ArrayList<>();
    }
    List<String> cycleNodes = new java.util.ArrayList<>();
    for (Map.Entry<String, Integer> e : inDegree.entrySet()) {
      if (e.getValue() > 0) {
        cycleNodes.add(e.getKey());
      }
    }
    return new java.util.ArrayList<>(
        Collections.singletonList(
            "Circular Assume-Guarantee dependency cycle detected among: " + cycleNodes));
  }

  private static Set<String> resolveEditVrfs(
      StarLoomEdit edit,
      String objKey,
      SimulationSnapshot snap,
      PolicySliceInspector inspector,
      List<DerivationStep> derivationSteps) {
    String explicitVrf = edit.getParams().get("vrf");
    if (explicitVrf != null && !explicitVrf.trim().isEmpty()) {
      return Collections.singleton(explicitVrf.trim());
    }
    Configuration devCfg = snap.getConfigurations().get(edit.getDevice());
    Set<String> resolved = new TreeSet<>();
    String pipeKey = objKey.replace(':', '|');

    // 1. Resolve from structural policy / ACL bindings on the repaired snapshot.
    for (String binding : inspector.getPolicyBindingsForConfig(pipeKey)) {
      String[] parts = binding.split("\\|", 4);
      if (parts.length >= 2 && (devCfg == null || devCfg.getVrfs().containsKey(parts[1]))) {
        resolved.add(parts[1]);
      }
    }
    // 2. Resolve from affected consumer slices (for objects bound to cross-device consumers).
    if (resolved.isEmpty()) {
      for (String sliceKey : inspector.getAffectedConsumerSlicesForConfig(pipeKey)) {
        int sep = sliceKey.indexOf('|');
        if (sep > 0) {
          String vrf = sliceKey.substring(sep + 1);
          if (devCfg == null || devCfg.getVrfs().containsKey(vrf)) {
            resolved.add(vrf);
          }
        }
      }
    }
    // 3. Resolve from derivation steps that produced this edit or wrote objKey.
    for (DerivationStep step : derivationSteps) {
      boolean matchesStep = step.getOption().getEdits().contains(edit);
      if (!matchesStep) {
        for (String written : step.getOption().getWrittenObjects()) {
          if (pipeKey.equals(written.replace(':', '|'))) {
            matchesStep = true;
            break;
          }
        }
      }
      if (matchesStep && (devCfg == null || devCfg.getVrfs().containsKey(step.getTriggerVrf()))) {
        resolved.add(step.getTriggerVrf());
      }
    }
    // 4. Resolve from interface VRF for interface-scoped edits (ACL/IGP/interface).
    if (resolved.isEmpty() && devCfg != null) {
      String ifaceName = edit.getParams().get("interface");
      if (ifaceName == null) {
        ifaceName = edit.getTargetObject();
      }
      Interface iface = devCfg.getAllInterfaces().get(ifaceName);
      if (iface != null && iface.getVrfName() != null) {
        resolved.add(iface.getVrfName());
      }
    }
    if (resolved.isEmpty()) {
      resolved.add(Configuration.DEFAULT_VRF_NAME);
    }
    return resolved;
  }

  private static void recordWrittenObject(
      Map<String, MutableContract> builders,
      SimulationSnapshot snap,
      String written,
      String fallbackTriggerVrf) {
    // Support both canonical pipe-delimited (`dev|kind|obj`) and legacy colon-delimited
    // (`dev:kind:obj`) object identifiers.
    String[] parts = written.indexOf('|') > 0 ? written.split("\\|", 3) : written.split(":", 3);
    if (parts.length < 2 || parts[0].isEmpty()) {
      return;
    }
    String dev = parts[0];
    Configuration devCfg = snap.getConfigurations().get(dev);
    if (devCfg == null) {
      return;
    }
    String kind = parts[1];
    String objName = parts.length >= 3 ? parts[2] : "";
    String targetVrf;
    if (("bgp".equals(kind) || "static".equals(kind)) && devCfg.getVrfs().containsKey(objName)) {
      targetVrf = objName;
    } else if (devCfg.getVrfs().containsKey(fallbackTriggerVrf)) {
      targetVrf = fallbackTriggerVrf;
    } else {
      targetVrf = Configuration.DEFAULT_VRF_NAME;
    }
    MutableContract mc = getOrCreate(builders, dev, targetVrf);
    mc.repairedObjects.add(written);
  }

  private static String depNode(String device, String vrf, Prefix prefix) {
    return device + "|" + vrf + "|" + prefix;
  }

  private static void addDepEdge(
      String from, String to, Map<String, Set<String>> adj, Map<String, Integer> inDegree) {
    inDegree.putIfAbsent(from, 0);
    inDegree.putIfAbsent(to, 0);
    if (adj.computeIfAbsent(from, k -> new TreeSet<>()).add(to)) {
      inDegree.put(to, inDegree.get(to) + 1);
    }
  }

  /**
   * Returns {@code true} if {@code assumption} references a neighbor {@code u} that forwards {@code
   * prefix} through {@code consumerDevice} in the converged snapshot (making {@code u} strictly
   * downstream of {@code consumerDevice}, which would introduce a circular Assume-Guarantee edge).
   */
  private static boolean hasAssumptionForPrefix(MutableContract mc, Prefix prefix) {
    for (SymbolicConstraint a : mc.assumptions) {
      if (a.getLhs().getTarget().contains(prefix)) {
        return true;
      }
    }
    return false;
  }

  private static boolean referencesDownstreamPeer(
      SymbolicConstraint assumption, String consumerDevice, SimulationSnapshot snap) {
    ObservationPoint lhs = assumption.getLhs();
    for (Prefix p : lhs.getTarget().getMembers()) {
      if (!lhs.getDevice().equals(consumerDevice)
          && isDownstreamInForwardingGraph(
              lhs.getDevice(), consumerDevice, lhs.getVrf(), p, snap)) {
        return true;
      }
    }
    if (assumption.getRhs().getKind() == ConstraintValue.Kind.RELATIVE_REF) {
      ObservationPoint ref = assumption.getRhs().getRefPoint();
      if (ref != null && !ref.getDevice().equals(consumerDevice)) {
        for (Prefix p : ref.getTarget().getMembers()) {
          if (isDownstreamInForwardingGraph(
              ref.getDevice(), consumerDevice, ref.getVrf(), p, snap)) {
            return true;
          }
        }
      }
    }
    return false;
  }

  private static boolean isDownstreamInForwardingGraph(
      String candidateNeighbor,
      String consumerDevice,
      String vrf,
      Prefix prefix,
      SimulationSnapshot snap) {
    ForwardingGraph graph = snap.getForwardingGraphs(vrf).get(prefix);
    if (graph == null) {
      return false;
    }
    // BFS forward from candidateNeighbor along forwarding edges; if it reaches consumerDevice,
    // candidateNeighbor is strictly downstream of consumerDevice for prefix.
    Set<String> seen = new HashSet<>();
    Deque<String> q = new ArrayDeque<>();
    seen.add(candidateNeighbor);
    q.add(candidateNeighbor);
    while (!q.isEmpty()) {
      String cur = q.poll();
      for (String nxt : graph.getForwardedTargets(cur)) {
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

  private static MutableContract getOrCreate(
      Map<String, MutableContract> builders, String device, String vrf) {
    String key = DeviceContract.contractKey(device, vrf);
    return builders.computeIfAbsent(key, k -> new MutableContract(device, vrf));
  }

  private static String editObjectKey(StarLoomEdit edit) {
    switch (edit.getKind()) {
      case CREATE_PREFIX_LIST:
      case ADD_PREFIX_LIST_ENTRY:
        return ReactiveContext.objectId(edit.getDevice(), "prefix_list", edit.getTargetObject());
      case CREATE_COMMUNITY_LIST:
      case ADD_COMMUNITY_LIST_ENTRY:
        return ReactiveContext.objectId(edit.getDevice(), "community_list", edit.getTargetObject());
      case CREATE_ROUTE_MAP:
      case ADD_RM_CLAUSE:
      case DELETE_RM_CLAUSE:
      case FLIP_RM_CLAUSE:
      case REBIND_RM_OBJECT:
      case SET_RM_ATTRIBUTE:
        return ReactiveContext.objectId(edit.getDevice(), "route_map", edit.getTargetObject());
      case CREATE_ACL:
      case ADD_ACL_LINE:
      case DELETE_ACL_LINE:
      case FLIP_ACL_LINE:
        return ReactiveContext.objectId(edit.getDevice(), "acl", edit.getTargetObject());
      case ATTACH_INTERFACE_ACL:
      case DETACH_INTERFACE_ACL:
        return ReactiveContext.objectId(edit.getDevice(), "iface_acl", edit.getTargetObject());
      case ADD_EBGP_PEER:
      case ADD_IBGP_PEER:
      case ATTACH_PEER_POLICY:
      case DETACH_PEER_POLICY:
        return ReactiveContext.objectId(edit.getDevice(), "bgp_peer", edit.getTargetObject());
      case ADD_BGP_NETWORK:
        return ReactiveContext.objectId(edit.getDevice(), "bgp_network", edit.getTargetObject());
      case ADD_STATIC_ROUTE:
      case DELETE_STATIC_ROUTE:
        return ReactiveContext.objectId(
            edit.getDevice(),
            "static",
            edit.getParams().getOrDefault("vrf", Configuration.DEFAULT_VRF_NAME));
      case SET_OSPF_COST:
      case SET_OSPF_PASSIVE:
        return ReactiveContext.objectId(edit.getDevice(), "ospf", edit.getTargetObject());
      case SET_ISIS_METRIC:
        return ReactiveContext.objectId(edit.getDevice(), "isis", edit.getTargetObject());
      default:
        return ReactiveContext.objectId(
            edit.getDevice(),
            edit.getKind().getDomain().name().toLowerCase(),
            edit.getTargetObject());
    }
  }
}
