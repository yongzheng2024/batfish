package org.batfish.starloom.core;

import static com.google.common.base.Preconditions.checkArgument;
import static java.util.Objects.requireNonNull;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableSortedSet;
import java.util.ArrayList;
import java.util.Collections;
import java.util.Comparator;
import java.util.HashMap;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.PriorityQueue;
import java.util.Set;
import java.util.SortedSet;
import java.util.TreeMap;
import java.util.TreeSet;
import javax.annotation.Nonnull;
import javax.annotation.Nullable;
import org.batfish.datamodel.Configuration;
import org.batfish.datamodel.Prefix;
import org.batfish.starloom.core.CertifiedContract.SynthesisBundle;
import org.batfish.starloom.core.LocalOption.NegotiationReply;
import org.batfish.starloom.core.LocalOption.ReplyStatus;
import org.batfish.starloom.core.ObservationRef.Field;
import org.batfish.starloom.core.SymbolicExpr.ConstantSource;
import org.batfish.starloom.core.SymbolicExpr.DeltaRequirement;
import org.batfish.starloom.core.SymbolicExpr.Op;
import org.batfish.starloom.core.SymbolicExpr.Value;
import org.batfish.starloom.core.SymbolicNegotiator.NegotiationRequest;
import org.batfish.starloom.core.SymbolicNegotiator.TraceEvent;
import org.batfish.starloom.core.SymbolicRouteSimulator.SimulationResult;
import org.batfish.starloom.core.TransferRouteDiff.CostTuple;
import org.batfish.starloom.model.NetworkIntent;
import org.batfish.starloom.model.SpecPredicate;
import org.batfish.starloom.reactive.TriggerLocalizer;
import org.batfish.starloom.reactive.TriggerLocalizer.DeviceTrigger;
import org.batfish.starloom.reactive.TriggerLocalizer.IntentEvaluator;
import org.batfish.starloom.reactive.TriggerLocalizer.LocalizationResult;
import org.batfish.starloom.sim.BatfishSimulationAdapter.SimulationSnapshot;
import org.batfish.starloom.sim.PolicySliceInspector;

/**
 * Pure-symbolic, zero-SMT, zero-{@code StarLoomEdit} StarLoom Stage 2/3 orchestration engine.
 *
 * <p>Executes the clean end-to-end loop:
 *
 * <ol>
 *   <li>{@link TriggerLocalizer} partitions intents into {@code intact} and {@code violated};
 *   <li>Extracts physically isolated {@link LocalDeviceView}s for every router;
 *   <li>Runs {@link SymbolicNegotiator} ({@code REQUEST / OFFER / REPLY}) to collect candidate
 *       {@link LocalOption}s and {@link ProofBundle}s;
 *   <li>Searches normalized {@link TransferRouteDiff} sets in monotonic lower-bound {@link
 *       CostTuple} order (with equal-cost blast-radius tie-breaking);
 *   <li>Evaluates candidates via unified pure-Java {@link SymbolicRouteSimulator};
 *   <li>Synthesizes &amp; certifies per-device symbolic {@link CertifiedContract}s ({@code A_R =>
 *       G_R}) via {@link DifferenceSolver} and independent FIB descending {@code rank} proof.
 * </ol>
 */
public final class SymbolicStarLoomEngine {

  private SymbolicStarLoomEngine() {}

  /** Search configuration for {@link SymbolicStarLoomEngine}. */
  public static final class Config {
    private final int _maxSupportWeight;
    private final int _maxSimulations;
    private final int _maxDepth;
    private final int _maxHopDepth;
    private final int _maxMessages;
    private final boolean _firstOptimalOnly;
    private final int _maxDiverseSolutions;

    public Config(
        int maxSupportWeight,
        int maxSimulations,
        int maxHopDepth,
        int maxMessages,
        boolean firstOptimalOnly) {
      this(maxSupportWeight, maxSimulations, 3, maxHopDepth, maxMessages, firstOptimalOnly, 1);
    }

    public Config(
        int maxSupportWeight,
        int maxSimulations,
        int maxDepth,
        int maxHopDepth,
        int maxMessages,
        boolean firstOptimalOnly) {
      this(maxSupportWeight, maxSimulations, maxDepth, maxHopDepth, maxMessages, firstOptimalOnly, 1);
    }

    public Config(
        int maxSupportWeight,
        int maxSimulations,
        int maxDepth,
        int maxHopDepth,
        int maxMessages,
        boolean firstOptimalOnly,
        int maxDiverseSolutions) {
      checkArgument(
          maxSupportWeight >= 0
              && maxSimulations > 0
              && maxDepth >= 1
              && maxDiverseSolutions >= 1);
      _maxSupportWeight = maxSupportWeight;
      _maxSimulations = maxSimulations;
      _maxDepth = maxDepth;
      _maxHopDepth = maxHopDepth;
      _maxMessages = maxMessages;
      _firstOptimalOnly = firstOptimalOnly;
      _maxDiverseSolutions = maxDiverseSolutions;
    }

    @Nonnull
    public static Config defaults() {
      return new Config(12, 80, 3, 4, 256, true, 1);
    }

    /** Returns a flexible Top-K config that explores up to {@code k} distinct repair-location contracts. */
    @Nonnull
    public static Config topKDiverse(int k) {
      return new Config(12, 120, 3, 4, 384, false, Math.max(1, k));
    }

    public int getMaxSupportWeight() {
      return _maxSupportWeight;
    }

    public int getMaxSimulations() {
      return _maxSimulations;
    }

    public int getMaxDepth() {
      return _maxDepth;
    }

    public int getMaxHopDepth() {
      return _maxHopDepth;
    }

    public int getMaxMessages() {
      return _maxMessages;
    }

    public boolean isFirstOptimalOnly() {
      return _firstOptimalOnly;
    }

    public int getMaxDiverseSolutions() {
      return _maxDiverseSolutions;
    }
  }

  /** One verified, certified pure-symbolic repair solution. */
  public static final class SymbolicSolution {
    @Nonnull private final ImmutableSortedSet<TransferRouteDiff> _diffs;
    @Nonnull private final CostTuple _cost;
    private final int _convergedRibDiffCount;
    @Nonnull private final SimulationResult _simulationResult;
    @Nonnull private final SynthesisBundle _contracts;

    SymbolicSolution(
        Set<TransferRouteDiff> diffs,
        CostTuple cost,
        int convergedRibDiffCount,
        SimulationResult simulationResult,
        SynthesisBundle contracts) {
      _diffs = ImmutableSortedSet.copyOf(diffs);
      _cost = requireNonNull(cost, "cost");
      _convergedRibDiffCount = convergedRibDiffCount;
      _simulationResult = requireNonNull(simulationResult, "simulationResult");
      _contracts = requireNonNull(contracts, "contracts");
    }

    @Nonnull
    public SortedSet<TransferRouteDiff> getDiffs() {
      return _diffs;
    }

    @Nonnull
    public CostTuple getCost() {
      return _cost;
    }

    public int getConvergedRibDiffCount() {
      return _convergedRibDiffCount;
    }

    @Nonnull
    public SimulationResult getSimulationResult() {
      return _simulationResult;
    }

    @Nonnull
    public SynthesisBundle getContracts() {
      return _contracts;
    }
  }

  /** Honest search termination classification (never claims optimality after truncation!). */
  public enum SearchTerminationStatus {
    OPTIMAL_WITHIN_DECLARED_SPACE,
    FEASIBLE_TRUNCATED,
    UNSUPPORTED,
    NO_SOLUTION_IN_SPACE,
    EXHAUSTED_BUDGET
  }

  /** Complete engine outcome including message traces, termination status, and statistics. */
  public static final class EngineResult {
    @Nonnull private final ImmutableList<SymbolicSolution> _solutions;
    private final int _simulationsRun;
    private final int _messagesDispatched;
    @Nonnull private final ImmutableList<TraceEvent> _messageTrace;
    @Nonnull private final SearchTerminationStatus _terminationStatus;
    @Nonnull private final ImmutableList<String> _diagnostics;

    EngineResult(
        List<SymbolicSolution> solutions,
        int simulationsRun,
        int messagesDispatched,
        List<TraceEvent> messageTrace) {
      this(
          solutions,
          simulationsRun,
          messagesDispatched,
          messageTrace,
          solutions.isEmpty()
              ? SearchTerminationStatus.NO_SOLUTION_IN_SPACE
              : SearchTerminationStatus.OPTIMAL_WITHIN_DECLARED_SPACE,
          ImmutableList.of());
    }

    EngineResult(
        List<SymbolicSolution> solutions,
        int simulationsRun,
        int messagesDispatched,
        List<TraceEvent> messageTrace,
        SearchTerminationStatus terminationStatus,
        List<String> diagnostics) {
      _solutions = ImmutableList.copyOf(solutions);
      _simulationsRun = simulationsRun;
      _messagesDispatched = messagesDispatched;
      _messageTrace = ImmutableList.copyOf(messageTrace);
      _terminationStatus = requireNonNull(terminationStatus, "terminationStatus");
      _diagnostics = ImmutableList.copyOf(diagnostics);
    }

    public boolean isSolved() {
      return !_solutions.isEmpty();
    }

    @Nonnull
    public SearchTerminationStatus getTerminationStatus() {
      return _terminationStatus;
    }

    @Nonnull
    public List<String> getDiagnostics() {
      return _diagnostics;
    }

    @Nullable
    public SymbolicSolution getBestSolution() {
      return _solutions.isEmpty() ? null : _solutions.get(0);
    }

    @Nonnull
    public List<SymbolicSolution> getSolutions() {
      return _solutions;
    }

    public int getSimulationsRun() {
      return _simulationsRun;
    }

    public int getMessagesDispatched() {
      return _messagesDispatched;
    }

    @Nonnull
    public List<TraceEvent> getMessageTrace() {
      return _messageTrace;
    }
  }

  private static final class CandidateNode {
    final SortedSet<TransferRouteDiff> diffs;
    final CostTuple cost;
    final int depth;
    final String key;

    CandidateNode(Set<TransferRouteDiff> diffs, int depth) {
      this.diffs = ImmutableSortedSet.copyOf(diffs);
      this.cost = TransferRouteDiff.computeCost(this.diffs);
      this.depth = depth;
      this.key = this.diffs.toString();
    }
  }

  /** Convenience entry point solving Cornetto-style {@link SpecPredicate}s (default VRF). */
  @Nonnull
  public static EngineResult solvePredicates(
      @Nonnull SimulationSnapshot baseSnapshot,
      @Nonnull List<SpecPredicate> predicates,
      @Nonnull Config config) {
    List<NetworkIntent> intents = new ArrayList<>(predicates.size());
    for (SpecPredicate p : predicates) {
      intents.add(NetworkIntent.fromSpecPredicate(p));
    }
    return solve(baseSnapshot, intents, config);
  }

  /** Solves {@code intents} purely symbolically with zero {@code StarLoomEdit}s and zero SMT. */
  @Nonnull
  public static EngineResult solve(
      @Nonnull SimulationSnapshot baseSnapshot,
      @Nonnull List<NetworkIntent> intents,
      @Nonnull Config config) {
    requireNonNull(baseSnapshot, "baseSnapshot");
    requireNonNull(intents, "intents");
    requireNonNull(config, "config");

    PolicySliceInspector baseInspector = new PolicySliceInspector(baseSnapshot);
    LocalizationResult baseLoc =
        TriggerLocalizer.localizeIntents(baseSnapshot, intents, IntentEvaluator.DEFAULT);

    if (baseLoc.isAllSatisfied()) {
      SimulationResult noopSim =
          SymbolicRouteSimulator.simulate(
              baseSnapshot, baseInspector, Collections.emptyList(), intents);
      if (!noopSim.isSupportedByCapabilityProfile()) {
        return new EngineResult(
            ImmutableList.of(),
            1,
            0,
            ImmutableList.of(),
            SearchTerminationStatus.UNSUPPORTED,
            noopSim.getCapabilityReport().getUnsupportedReasons());
      }
      if (noopSim.isFeasible()) {
        SynthesisBundle syn =
            CertifiedContract.synthesizeAndCertify(
                noopSim, Collections.emptyList(), intents, Collections.emptyList());
        if (syn.isFullyCertified()) {
          return new EngineResult(
              ImmutableList.of(
                  new SymbolicSolution(Collections.emptySet(), CostTuple.ZERO, 0, noopSim, syn)),
              1,
              0,
              ImmutableList.of(),
              SearchTerminationStatus.OPTIMAL_WITHIN_DECLARED_SPACE,
              ImmutableList.of());
        }
        // Never report NO_SOLUTION_IN_SPACE when a feasible witness exists but certification failed!
        SearchTerminationStatus failStatus =
            syn.getStatus() == CapabilityProfile.CertificationStatus.UNSUPPORTED
                ? SearchTerminationStatus.UNSUPPORTED
                : SearchTerminationStatus.EXHAUSTED_BUDGET;
        return new EngineResult(
            ImmutableList.of(),
            1,
            0,
            ImmutableList.of(),
            failStatus,
            syn.getCertificationErrors());
      }
      // Baseline localizer said all satisfied, but Clean Core semantics detected a real violation
      // (e.g. single-path BGP or unsupported assumption) -> fall through to search with noopSim's
      // actual remaining violations rather than falsely reporting zero-edit solved!
    }

    // 1. Extract physically isolated LocalDeviceViews for every router.
    Map<String, LocalDeviceView> viewsByDevice = new TreeMap<>();
    for (String dev : baseSnapshot.getConfigurations().keySet()) {
      viewsByDevice.put(
          dev,
          LocalDeviceView.extractForDevice(
              baseSnapshot,
              baseInspector,
              dev,
              baseLoc.getIntactIntents(),
              baseLoc.getViolatedIntents()));
    }

    // 2. Run strictly encapsulated REQUEST / OFFER / REPLY negotiation across all triggers.
    SymbolicNegotiator negotiator =
        new SymbolicNegotiator(viewsByDevice, config.getMaxHopDepth(), config.getMaxMessages());
    List<List<SortedSet<TransferRouteDiff>>> optionsPerTrigger = new ArrayList<>();
    Map<String, SortedSet<TransferRouteDiff>> singleDiffBundles = new LinkedHashMap<>();
    boolean truncatedByBudget = false;

    for (DeviceTrigger trigger : baseLoc.getTriggers()) {
      if (!Configuration.DEFAULT_VRF_NAME.equals(trigger.getVrf())) {
        continue;
      }
      List<SortedSet<TransferRouteDiff>> triggerBundles = new ArrayList<>();
      for (NetworkIntent intent : trigger.getViolatedIntents()) {
        List<DeltaRequirement> reqs = intentToDeltaRequirements(intent);
        if (reqs.isEmpty()) {
          continue;
        }
        // Group requirements by target prefix so multi-prefix intents dispatch cleanly per prefix!
        Map<Prefix, List<DeltaRequirement>> reqsByPrefix = new TreeMap<>();
        for (DeltaRequirement dr : reqs) {
          reqsByPrefix
              .computeIfAbsent(dr.getTarget().getPrefix(), k -> new ArrayList<>())
              .add(dr);
        }
        for (Map.Entry<Prefix, List<DeltaRequirement>> pre : reqsByPrefix.entrySet()) {
          NegotiationRequest req =
              new NegotiationRequest(
                  negotiator.nextQueryId(),
                  "engine_trigger",
                  trigger.getDevice(),
                  0,
                  pre.getKey(),
                  pre.getValue());
          NegotiationReply reply = negotiator.dispatchRequest(req);
          if (reply.getCoverage() == LocalOption.Coverage.PARTIAL
              && reply.getFailureReason() != LocalOption.FailureReason.CYCLE
              && reply.getFailureReason() != LocalOption.FailureReason.NO_WITNESS) {
            truncatedByBudget = true;
          }
          if (reply.getStatus() == ReplyStatus.OPTIONS) {
            List<SortedSet<TransferRouteDiff>> perIntentBundles = new ArrayList<>();
            for (LocalOption opt : reply.getOptions()) {
              ProofBundle pb =
                  negotiator.buildProofBundle(Collections.singletonList(opt.getOptionId()));
              if (!pb.validateBundleIntegrity().isEmpty()) {
                continue;
              }
              SortedSet<TransferRouteDiff> diffs = pb.collectAllDiffs();
              if (!diffs.isEmpty()) {
                perIntentBundles.add(diffs);
                singleDiffBundles.putIfAbsent(diffs.toString(), diffs);
              }
            }
            if (!perIntentBundles.isEmpty()) {
              optionsPerTrigger.add(perIntentBundles);
              triggerBundles.addAll(perIntentBundles);
            }
          }
        }
      }
      // Also enqueue pairwise combinations for multi-violation devices (e.g. r3 P1 + P2 in example2!).
      if (trigger.getViolatedIntents().size() > 1 && triggerBundles.size() > 1) {
        if (triggerBundles.size() > 12) {
          truncatedByBudget = true;
        }
        for (int i = 0; i < Math.min(triggerBundles.size(), 12); i++) {
          for (int j = i + 1; j < Math.min(triggerBundles.size(), 12); j++) {
            Set<TransferRouteDiff> merged = new TreeSet<>(triggerBundles.get(i));
            merged.addAll(triggerBundles.get(j));
            if (TransferRouteDiff.checkCompatibility(merged).isEmpty()) {
              SortedSet<TransferRouteDiff> frozen = ImmutableSortedSet.copyOf(merged);
              singleDiffBundles.putIfAbsent(frozen.toString(), frozen);
            }
          }
        }
      }
    }
    if (negotiator.wasTruncatedByBudgetOrCap()) {
      truncatedByBudget = true;
    }

    // 3. Best-First Search ordered strictly by monotonic lower-bound CostTuple, tracking shallowest
    //    arrival depth per normalized support branch so shallower paths are never pruned!
    PriorityQueue<CandidateNode> pq =
        new PriorityQueue<>(
            Comparator.comparing((CandidateNode n) -> n.cost)
                .thenComparingInt(n -> n.depth)
                .thenComparing(n -> n.key));
    Map<String, Integer> bestDepthByKey = new HashMap<>();

    for (SortedSet<TransferRouteDiff> bundle : singleDiffBundles.values()) {
      enqueueIfValid(bundle, 1, config, bestDepthByKey, pq);
    }
    // Enqueue disjoint-batch union of each trigger's cheapest option (fast-path for multi-faults).
    if (optionsPerTrigger.size() > 1) {
      Set<TransferRouteDiff> batch = new TreeSet<>();
      for (List<SortedSet<TransferRouteDiff>> group : optionsPerTrigger) {
        if (!group.isEmpty()) {
          batch.addAll(group.get(0));
        }
      }
      enqueueIfValid(batch, 1, config, bestDepthByKey, pq);
    }

    List<SymbolicSolution> solutions = new ArrayList<>();
    Set<String> seenLocationSignatures = new TreeSet<>();
    CostTuple bestCost = null;
    int simulationsRun = 0;
    int totalMessages = negotiator.getMessagesDispatched();
    List<TraceEvent> allTrace = new ArrayList<>(negotiator.getTrace());
    List<String> unsupportedDiagnostics = new ArrayList<>();

    // Precompute exact baseline forward wavefront once for O(|dirtyPrefixes|) candidate reuse!
    SimulationResult baselineWaveCache =
        SymbolicRouteSimulator.simulate(
            baseSnapshot, baseInspector, Collections.emptyList(), intents);

    while (!pq.isEmpty() && simulationsRun < config.getMaxSimulations()) {
      CandidateNode node = pq.poll();
      boolean needMoreDiverse =
          !config.isFirstOptimalOnly()
              && seenLocationSignatures.size() < config.getMaxDiverseSolutions();
      if (bestCost != null && node.cost.compareTo(bestCost) > 0 && !needMoreDiverse) {
        break;
      }

      SimulationResult sim =
          SymbolicRouteSimulator.simulate(
              baseSnapshot, baseInspector, node.diffs, intents, baselineWaveCache);
      simulationsRun++;
      if (!sim.isSupportedByCapabilityProfile() && unsupportedDiagnostics.isEmpty()) {
        unsupportedDiagnostics.addAll(sim.getCapabilityReport().getUnsupportedReasons());
      }

      if (sim.isFeasible()) {
        SynthesisBundle syn =
            CertifiedContract.synthesizeAndCertify(
                sim, node.diffs, intents, baseLoc.getViolatedIntents());
        if (syn.isFullyCertified()) {
          solutions.add(
              new SymbolicSolution(
                  node.diffs, node.cost, sim.getConvergedRibDiffCount(), sim, syn));
          Set<String> locObjs = new TreeSet<>();
          for (TransferRouteDiff d : node.diffs) {
            locObjs.add(d.getTarget().objectId());
          }
          seenLocationSignatures.add(locObjs.toString());
          if (bestCost == null || node.cost.compareTo(bestCost) < 0) {
            bestCost = node.cost;
          }
          // Even when firstOptimalOnly is enabled, keep draining equal-cost ties at bestCost so
          // the equal-cost lower blast-radius solution ALWAYS wins!
          continue;
        }
      }

      if (bestCost != null && !needMoreDiverse) {
        // Already found a solution at bestCost; do not expand deeper branches strictly above it.
        continue;
      }

      // 3a. Single-round multi-fault composition with already-discovered bundles.
      for (SortedSet<TransferRouteDiff> extra : singleDiffBundles.values()) {
        if (node.diffs.containsAll(extra)) {
          continue;
        }
        Set<TransferRouteDiff> merged = new TreeSet<>(node.diffs);
        merged.addAll(extra);
        enqueueIfValid(merged, node.depth + 1, config, bestDepthByKey, pq);
      }

      // 3b. True depth >= 2 cascading expansion: allow temporary violation increases (up to +2)
      //     during intermediate steps; if capped by +2 or message budget, flag honest truncation!
      if (node.depth < config.getMaxDepth() && !sim.getViolatedIntents().isEmpty()) {
        if (sim.getViolatedIntents().size() > baseLoc.getViolatedIntents().size() + 2) {
          truncatedByBudget = true;
          continue;
        }
        int remainingMsgs = config.getMaxMessages() - totalMessages;
        if (remainingMsgs <= 0) {
          truncatedByBudget = true;
          continue;
        }
        Map<String, LocalDeviceView> overlaidViews = new TreeMap<>();
        for (Map.Entry<String, LocalDeviceView> ve : viewsByDevice.entrySet()) {
          overlaidViews.put(
              ve.getKey(),
              LocalDeviceView.overlayFromSimulation(
                  ve.getValue(), sim, intents, sim.getViolatedIntents()));
        }
        SymbolicNegotiator cascadeNeg =
            new SymbolicNegotiator(overlaidViews, config.getMaxHopDepth(), remainingMsgs);
        for (NetworkIntent remViol : sim.getViolatedIntents()) {
          List<DeltaRequirement> reqs = intentToDeltaRequirements(remViol);
          if (reqs.isEmpty()) {
            continue;
          }
          Map<Prefix, List<DeltaRequirement>> reqsByPrefix = new TreeMap<>();
          for (DeltaRequirement dr : reqs) {
            reqsByPrefix
                .computeIfAbsent(dr.getTarget().getPrefix(), k -> new ArrayList<>())
                .add(dr);
          }
          for (Map.Entry<Prefix, List<DeltaRequirement>> pre : reqsByPrefix.entrySet()) {
            NegotiationRequest subReq =
                new NegotiationRequest(
                    cascadeNeg.nextQueryId(),
                    "cascade_d" + (node.depth + 1),
                    remViol.getDevice(),
                    0,
                    pre.getKey(),
                    pre.getValue());
            NegotiationReply subRep = cascadeNeg.dispatchRequest(subReq);
            if (subRep.getStatus() == ReplyStatus.OPTIONS) {
              for (LocalOption opt : subRep.getOptions()) {
                ProofBundle pb =
                    cascadeNeg.buildProofBundle(Collections.singletonList(opt.getOptionId()));
                if (!pb.validateBundleIntegrity().isEmpty()) {
                  continue;
                }
                SortedSet<TransferRouteDiff> newDiffs = pb.collectAllDiffs();
                if (newDiffs.isEmpty() || node.diffs.containsAll(newDiffs)) {
                  continue;
                }
                // Replace older witness on same SupportKey when re-solved, or merge cleanly!
                Set<TransferRouteDiff> combined = replaceOrMergeDiffs(node.diffs, newDiffs);
                enqueueIfValid(combined, node.depth + 1, config, bestDepthByKey, pq);
              }
            }
          }
        }
        if (cascadeNeg.wasTruncatedByBudgetOrCap()) {
          truncatedByBudget = true;
        }
        totalMessages += cascadeNeg.getMessagesDispatched();
        allTrace.addAll(cascadeNeg.getTrace());
      }
    }

    if (!pq.isEmpty() && simulationsRun >= config.getMaxSimulations()) {
      truncatedByBudget = true;
    }

    // Rank verified solutions by CostTuple, then minimal converged RIB blast radius!
    solutions.sort(
        Comparator.comparing(SymbolicSolution::getCost)
            .thenComparingInt(SymbolicSolution::getConvergedRibDiffCount)
            .thenComparing(s -> s.getDiffs().toString()));

    SearchTerminationStatus status;
    if (!solutions.isEmpty()) {
      status =
          truncatedByBudget
              ? SearchTerminationStatus.FEASIBLE_TRUNCATED
              : SearchTerminationStatus.OPTIMAL_WITHIN_DECLARED_SPACE;
    } else if (!unsupportedDiagnostics.isEmpty()) {
      status = SearchTerminationStatus.UNSUPPORTED;
    } else if (truncatedByBudget) {
      status = SearchTerminationStatus.EXHAUSTED_BUDGET;
    } else {
      status = SearchTerminationStatus.NO_SOLUTION_IN_SPACE;
    }

    return new EngineResult(
        solutions, simulationsRun, totalMessages, allTrace, status, unsupportedDiagnostics);
  }

  private static Set<TransferRouteDiff> replaceOrMergeDiffs(
      Set<TransferRouteDiff> base, Set<TransferRouteDiff> updates) {
    Map<TransferRouteDiff.SupportKey, TransferRouteDiff> bySupport = new TreeMap<>();
    for (TransferRouteDiff d : base) {
      bySupport.put(d.supportKey(), d);
    }
    for (TransferRouteDiff u : updates) {
      TransferRouteDiff existing = bySupport.get(u.supportKey());
      if (existing != null && existing.getOperation() == u.getOperation()) {
        // Try domain intersection first; if disjoint, allow parameter re-solve replacement!
        TransferRouteDiff.MergeResult mr =
            TransferRouteDiff.mergeAndNormalize(ImmutableList.of(existing, u));
        bySupport.put(
            u.supportKey(), mr.isCompatible() ? mr.getNormalizedDiffs().get(0) : u);
      } else {
        bySupport.put(u.supportKey(), u);
      }
    }
    return new TreeSet<>(bySupport.values());
  }

  private static void enqueueIfValid(
      Set<TransferRouteDiff> rawDiffs,
      int depth,
      Config config,
      Map<String, Integer> bestDepthByKey,
      PriorityQueue<CandidateNode> pq) {
    if (rawDiffs.isEmpty() || depth > config.getMaxDepth()) {
      return;
    }
    TransferRouteDiff.MergeResult merged = TransferRouteDiff.mergeAndNormalize(rawDiffs);
    if (!merged.isCompatible() || merged.getNormalizedDiffs().isEmpty()) {
      return;
    }
    CandidateNode node = new CandidateNode(new TreeSet<>(merged.getNormalizedDiffs()), depth);
    if (node.cost.getSupportWeight() > config.getMaxSupportWeight()) {
      return;
    }
    Integer prevDepth = bestDepthByKey.get(node.key);
    if (prevDepth == null || depth < prevDepth) {
      bestDepthByKey.put(node.key, depth);
      pq.add(node);
    }
  }

  private static List<DeltaRequirement> intentToDeltaRequirements(NetworkIntent intent) {
    SpecPredicate sp = intent.getSourcePredicate();
    String dev = intent.getDevice();
    List<DeltaRequirement> reqs = new ArrayList<>();
    if (sp == null) {
      // Translate generic NetworkIntent goalConstraints directly!
      for (org.batfish.starloom.model.SymbolicConstraint gc : intent.getGoalConstraints()) {
        String cDev = gc.getLhs().getDevice();
        for (Prefix p : gc.getLhs().getTarget().getMembers()) {
          ObservationRef ref = translateConstraintLhs(cDev, p, gc.getLhs());
          Op op = translateConstraintOp(gc.getOp());
          Value val = translateConstraintValue(gc.getRhs());
          if (ref != null && op != null && val != null) {
            reqs.add(DeltaRequirement.explicitValue(ref, op, val));
          }
        }
      }
      return reqs;
    }
    for (Prefix p : intent.getTarget().getMembers()) {
      boolean wantTrue = sp.expectedInRepaired();
      switch (sp.getType()) {
        case REACHABILITY:
          reqs.add(
              DeltaRequirement.explicitValue(
                  ObservationRef.forwarding(dev, p, Field.PRESENT),
                  Op.EQ,
                  Value.ofBool(wantTrue)));
          break;
        case ISOLATION:
          reqs.add(
              DeltaRequirement.explicitValue(
                  ObservationRef.forwarding(dev, p, Field.PRESENT),
                  Op.EQ,
                  Value.ofBool(!wantTrue)));
          break;
        case LOAD_BALANCING:
          int k = sp.getNumRoutes() != null ? sp.getNumRoutes() : 2;
          reqs.add(
              DeltaRequirement.explicitValue(
                  ObservationRef.forwarding(dev, p, Field.NEXT_HOP_COUNT),
                  wantTrue ? Op.EQ : Op.NE,
                  Value.ofLong(k, ConstantSource.USER_SPEC)));
          break;
        case WAYPOINTING:
          if (sp.getWaypoint() != null) {
            reqs.add(
                DeltaRequirement.explicitValue(
                    ObservationRef.waypoint(dev, p, sp.getWaypoint()),
                    Op.EQ,
                    Value.ofBool(wantTrue)));
          }
          break;
        default:
          break;
      }
    }
    return reqs;
  }

  @Nullable
  private static ObservationRef translateConstraintLhs(
      String dev, Prefix p, org.batfish.starloom.model.SymbolicConstraint.ObservationPoint lhs) {
    switch (lhs.getField()) {
      case PRESENT:
        return lhs.getStage() == org.batfish.starloom.model.SymbolicConstraint.ObservationStage.FORWARDING
            ? ObservationRef.forwarding(dev, p, Field.PRESENT)
            : ObservationRef.bestRoute(dev, p, Field.PRESENT);
      case LOCAL_PREF:
        return ObservationRef.bestRoute(dev, p, Field.LOCAL_PREF);
      case AS_PATH_LEN:
        return ObservationRef.bestRoute(dev, p, Field.AS_PATH_LEN);
      case MED:
        return ObservationRef.bestRoute(dev, p, Field.MED);
      case METRIC:
        return ObservationRef.bestRoute(dev, p, Field.METRIC);
      case NEXT_HOP_COUNT:
        return ObservationRef.forwarding(dev, p, Field.NEXT_HOP_COUNT);
      case WAYPOINT_ALL_PATHS:
        return lhs.getQualifier() != null ? ObservationRef.waypoint(dev, p, lhs.getQualifier()) : null;
      default:
        return null;
    }
  }

  @Nullable
  private static Op translateConstraintOp(
      org.batfish.starloom.model.SymbolicConstraint.ConstraintOp op) {
    switch (op) {
      case EQ:
        return Op.EQ;
      case NE:
        return Op.NE;
      case LT:
        return Op.LT;
      case LE:
        return Op.LE;
      case GT:
        return Op.GT;
      case GE:
        return Op.GE;
      case CONTAINS:
        return Op.CONTAINS;
      case NOT_CONTAINS:
        return Op.NOT_CONTAINS;
      default:
        return null;
    }
  }

  @Nullable
  private static Value translateConstraintValue(
      org.batfish.starloom.model.SymbolicConstraint.ConstraintValue rhs) {
    if (rhs.getBoolValue() != null) {
      return Value.ofBool(rhs.getBoolValue());
    }
    if (rhs.getLongValue() != null) {
      return Value.ofLong(rhs.getLongValue(), ConstantSource.USER_SPEC);
    }
    if (rhs.getCommunityValue() != null) {
      return Value.ofCommunity(rhs.getCommunityValue());
    }
    return null;
  }
}
