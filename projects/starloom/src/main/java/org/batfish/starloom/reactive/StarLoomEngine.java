package org.batfish.starloom.reactive;

import static com.google.common.base.Preconditions.checkArgument;
import static java.util.Objects.requireNonNull;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableSortedMap;
import java.io.IOException;
import java.util.ArrayList;
import java.util.Collections;
import java.util.Comparator;
import java.util.HashSet;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.PriorityQueue;
import java.util.Set;
import java.util.SortedMap;
import java.util.SortedSet;
import javax.annotation.Nonnull;
import javax.annotation.Nullable;
import org.batfish.datamodel.Prefix;
import org.batfish.starloom.model.DeviceContract;
import org.batfish.starloom.model.NetworkIntent;
import org.batfish.starloom.model.PrefixTarget;
import org.batfish.starloom.model.ReactiveMessage.MessageScope;
import org.batfish.starloom.model.ReactiveMessage.Option;
import org.batfish.starloom.model.ReactiveMessage.ReactiveQuery;
import org.batfish.starloom.model.ReactiveMessage.ReactiveReply;
import org.batfish.starloom.model.ReactiveMessage.ReplyStatus;
import org.batfish.starloom.model.SpecPredicate;
import org.batfish.starloom.model.StarLoomEdit;
import org.batfish.starloom.model.SymbolicConstraint;
import org.batfish.starloom.reactive.ContractSynthesizer.DerivationStep;
import org.batfish.starloom.reactive.ContractSynthesizer.SynthesisResult;
import org.batfish.starloom.reactive.ReactiveContext.ReactiveMode;
import org.batfish.starloom.reactive.ReactiveMessenger.MergeResult;
import org.batfish.starloom.reactive.ReactiveMessenger.SharedReplyCache;
import org.batfish.starloom.reactive.SimulationBackend.EvaluationOutcome;
import org.batfish.starloom.reactive.SimulationBackend.ExpansionState;
import org.batfish.starloom.reactive.SimulationBackend.SimulationMode;
import org.batfish.starloom.reactive.TriggerLocalizer.DeviceTrigger;
import org.batfish.starloom.reactive.TriggerLocalizer.IntentEvaluator;
import org.batfish.starloom.reactive.TriggerLocalizer.LocalizationResult;
import org.batfish.starloom.sim.BatfishSimulationAdapter.SimulationSnapshot;
import org.batfish.starloom.sim.PolicySliceInspector;
import org.batfish.starloom.sym.SelectiveSymbolicSimulator.SymbolicSimulationResult;

/**
 * Pure-Java StarLoom Stage 2 &lt;-&gt; Stage 3 closed-loop repair and symbolic Assume-Guarantee
 * contract synthesis engine.
 *
 * <p>Uses lazy best-first (Dijkstra) search over normalized net configuration diffs {@code Δ} from
 * baseline {@code C0}, enforcing monotonic edit costs via OCC conflict checking, non-early-pruning
 * multi-fault composition, pluggable {@link SimulationBackend} evaluation (defaulting to Path B
 * {@link SimulationMode#SELECTIVE_SYMBOLIC}, with Path A {@link SimulationMode#CONCRETE} and hybrid
 * {@link SimulationMode#SYMBOLIC_THEN_CONCRETE} also supported), and per-device symbolic {@link
 * DeviceContract} synthesis ({@code A_R => G_R}).
 */
public final class StarLoomEngine {

  /** Stopping policy once verified zero-violation solutions are discovered. */
  public enum SearchMode {
    /** Stop immediately upon popping the first verified optimal solution. */
    FIRST_OPTIMAL,
    /** Drain all queued candidates at the optimal cost to collect every optimal solution family. */
    ALL_OPTIMAL,
    /** Continue exploring up to {@code bestCost + costSlack} to collect alternative families. */
    WITH_COST_SLACK
  }

  /** Reason why {@link StarLoomEngine} terminated search. */
  public enum TerminationReason {
    ALREADY_SATISFIED,
    FIRST_OPTIMAL_FOUND,
    OPTIMAL_EXHAUSTED,
    SLACK_EXHAUSTED,
    MAX_SOLUTIONS_REACHED,
    MAX_SIMULATIONS_REACHED,
    SEARCH_SPACE_EXHAUSTED
  }

  /** Immutable configuration controlling search budgets, optimality mode, backend, and plugins. */
  public static final class EngineConfig {
    @Nonnull private final SearchMode _searchMode;
    @Nonnull private final SimulationMode _simulationMode;
    @Nullable private final SimulationBackend _customBackend;
    private final int _costSlack;
    private final int _maxCost;
    private final int _maxSimulations;
    private final int _maxDepth;
    private final int _maxSolutions;
    private final int _maxHopDepth;
    private final int _maxMessagesPerExpansion;
    private final boolean _enableDisjointBatching;
    @Nonnull private final ImmutableList<ReactiveRepairContributor> _contributors;
    @Nonnull private final IntentEvaluator _intentEvaluator;

    private EngineConfig(Builder b) {
      _searchMode = b._searchMode;
      _simulationMode = b._simulationMode;
      _customBackend = b._customBackend;
      _costSlack = b._costSlack;
      _maxCost = b._maxCost;
      _maxSimulations = b._maxSimulations;
      _maxDepth = b._maxDepth;
      _maxSolutions = b._maxSolutions;
      _maxHopDepth = b._maxHopDepth;
      _maxMessagesPerExpansion = b._maxMessagesPerExpansion;
      _enableDisjointBatching = b._enableDisjointBatching;
      _contributors = ImmutableList.copyOf(b._contributors);
      _intentEvaluator = b._intentEvaluator;
    }

    @Nonnull
    public static EngineConfig defaults() {
      return builder().build();
    }

    @Nonnull
    public static Builder builder() {
      return new Builder();
    }

    @Nonnull
    public SearchMode getSearchMode() {
      return _searchMode;
    }

    @Nonnull
    public SimulationMode getSimulationMode() {
      return _simulationMode;
    }

    @Nonnull
    public SimulationBackend resolveBackend() {
      return _customBackend != null ? _customBackend : SimulationBackend.forMode(_simulationMode);
    }

    public int getCostSlack() {
      return _costSlack;
    }

    public int getMaxCost() {
      return _maxCost;
    }

    public int getMaxSimulations() {
      return _maxSimulations;
    }

    public int getMaxDepth() {
      return _maxDepth;
    }

    public int getMaxSolutions() {
      return _maxSolutions;
    }

    public int getMaxHopDepth() {
      return _maxHopDepth;
    }

    public int getMaxMessagesPerExpansion() {
      return _maxMessagesPerExpansion;
    }

    public boolean isEnableDisjointBatching() {
      return _enableDisjointBatching;
    }

    @Nonnull
    public List<ReactiveRepairContributor> getContributors() {
      return _contributors;
    }

    @Nonnull
    public IntentEvaluator getIntentEvaluator() {
      return _intentEvaluator;
    }

    /** Fluent builder for {@link EngineConfig}. */
    public static final class Builder {
      private SearchMode _searchMode = SearchMode.ALL_OPTIMAL;
      private SimulationMode _simulationMode = SimulationMode.SELECTIVE_SYMBOLIC;
      @Nullable private SimulationBackend _customBackend;
      private int _costSlack = 0;
      private int _maxCost = 20;
      private int _maxSimulations = 120;
      private int _maxDepth = 6;
      private int _maxSolutions = 16;
      private int _maxHopDepth = 4;
      private int _maxMessagesPerExpansion = 128;
      private boolean _enableDisjointBatching = true;
      private List<ReactiveRepairContributor> _contributors =
          ReactiveDeviceHandler.defaultContributors();
      private IntentEvaluator _intentEvaluator = IntentEvaluator.DEFAULT;

      public Builder setSearchMode(@Nonnull SearchMode searchMode) {
        _searchMode = requireNonNull(searchMode, "searchMode");
        return this;
      }

      public Builder setSimulationMode(@Nonnull SimulationMode simulationMode) {
        _simulationMode = requireNonNull(simulationMode, "simulationMode");
        _customBackend = null;
        return this;
      }

      public Builder setSimulationBackend(@Nonnull SimulationBackend simulationBackend) {
        _customBackend = requireNonNull(simulationBackend, "simulationBackend");
        _simulationMode = simulationBackend.getMode();
        return this;
      }

      public Builder setCostSlack(int costSlack) {
        checkArgument(costSlack >= 0, "costSlack must be >= 0");
        _costSlack = costSlack;
        return this;
      }

      public Builder setMaxCost(int maxCost) {
        checkArgument(maxCost >= 0, "maxCost must be >= 0");
        _maxCost = maxCost;
        return this;
      }

      public Builder setMaxSimulations(int maxSimulations) {
        checkArgument(maxSimulations > 0, "maxSimulations must be > 0");
        _maxSimulations = maxSimulations;
        return this;
      }

      public Builder setMaxDepth(int maxDepth) {
        checkArgument(maxDepth >= 0, "maxDepth must be >= 0");
        _maxDepth = maxDepth;
        return this;
      }

      public Builder setMaxSolutions(int maxSolutions) {
        checkArgument(maxSolutions > 0, "maxSolutions must be > 0");
        _maxSolutions = maxSolutions;
        return this;
      }

      public Builder setMaxHopDepth(int maxHopDepth) {
        checkArgument(maxHopDepth >= 0, "maxHopDepth must be >= 0");
        _maxHopDepth = maxHopDepth;
        return this;
      }

      public Builder setMaxMessagesPerExpansion(int maxMessagesPerExpansion) {
        checkArgument(maxMessagesPerExpansion > 0, "maxMessagesPerExpansion must be > 0");
        _maxMessagesPerExpansion = maxMessagesPerExpansion;
        return this;
      }

      public Builder setEnableDisjointBatching(boolean enableDisjointBatching) {
        _enableDisjointBatching = enableDisjointBatching;
        return this;
      }

      public Builder setContributors(@Nonnull List<ReactiveRepairContributor> contributors) {
        requireNonNull(contributors, "contributors");
        checkArgument(!contributors.isEmpty(), "contributors must not be empty");
        _contributors = ImmutableList.copyOf(contributors);
        return this;
      }

      public Builder setIntentEvaluator(@Nonnull IntentEvaluator intentEvaluator) {
        _intentEvaluator = requireNonNull(intentEvaluator, "intentEvaluator");
        return this;
      }

      @Nonnull
      public EngineConfig build() {
        return new EngineConfig(this);
      }
    }
  }

  /** One verified repair solution together with its symbolic {@link DeviceContract}s. */
  public static final class RepairSolution {
    @Nonnull private final ImmutableList<StarLoomEdit> _normalizedEdits;
    private final int _totalCost;
    @Nonnull private final String _bundleKey;
    @Nullable private final SimulationSnapshot _repairedSnapshot;
    @Nonnull private final SimulationMode _simulationMode;
    @Nullable private final SymbolicSimulationResult _symbolicResult;
    @Nonnull private final ImmutableSortedMap<String, DeviceContract> _contracts;
    @Nonnull private final ImmutableList<DerivationStep> _derivationSteps;
    private final boolean _contractsWitnessed;
    @Nonnull private final ImmutableList<String> _contractWitnessErrors;
    @Nonnull private final ImmutableSortedMap<String, SortedSet<String>> _sharedObjectSliceOverlaps;
    private final boolean _dependencyGraphAcyclic;

    RepairSolution(
        List<StarLoomEdit> normalizedEdits,
        int totalCost,
        String bundleKey,
        @Nullable SimulationSnapshot repairedSnapshot,
        SimulationMode simulationMode,
        @Nullable SymbolicSimulationResult symbolicResult,
        Map<String, DeviceContract> contracts,
        List<DerivationStep> derivationSteps,
        boolean contractsWitnessed,
        List<String> contractWitnessErrors,
        Map<String, SortedSet<String>> sharedObjectSliceOverlaps,
        boolean dependencyGraphAcyclic) {
      _normalizedEdits = ImmutableList.copyOf(normalizedEdits);
      _totalCost = totalCost;
      _bundleKey = bundleKey;
      _repairedSnapshot = repairedSnapshot;
      _simulationMode = requireNonNull(simulationMode, "simulationMode");
      _symbolicResult = symbolicResult;
      _contracts = ImmutableSortedMap.copyOf(contracts);
      _derivationSteps = ImmutableList.copyOf(derivationSteps);
      _contractsWitnessed = contractsWitnessed;
      _contractWitnessErrors = ImmutableList.copyOf(contractWitnessErrors);
      _sharedObjectSliceOverlaps = ImmutableSortedMap.copyOf(sharedObjectSliceOverlaps);
      _dependencyGraphAcyclic = dependencyGraphAcyclic;
    }

    @Nonnull
    public List<StarLoomEdit> getNormalizedEdits() {
      return _normalizedEdits;
    }

    public int getTotalCost() {
      return _totalCost;
    }

    @Nonnull
    public String getBundleKey() {
      return _bundleKey;
    }

    /**
     * Concrete Batfish witness snapshot for this solution, or {@code null} when solved purely in
     * {@link SimulationMode#SELECTIVE_SYMBOLIC} mode without concrete materialization.
     */
    @Nullable
    public SimulationSnapshot getRepairedSnapshot() {
      return _repairedSnapshot;
    }

    @Nonnull
    public SimulationMode getSimulationMode() {
      return _simulationMode;
    }

    /**
     * Full selective symbolic simulation result when produced by {@link
     * SimulationMode#SELECTIVE_SYMBOLIC} or {@link SimulationMode#SYMBOLIC_THEN_CONCRETE}, or
     * {@code null} in {@link SimulationMode#CONCRETE} mode.
     */
    @Nullable
    public SymbolicSimulationResult getSymbolicResult() {
      return _symbolicResult;
    }

    /** Per-{@code (device|vrf)} symbolic Assume-Guarantee interfaces ({@code A_R => G_R}). */
    @Nonnull
    public SortedMap<String, DeviceContract> getContracts() {
      return _contracts;
    }

    @Nonnull
    public List<DerivationStep> getDerivationSteps() {
      return _derivationSteps;
    }

    public boolean isContractsWitnessed() {
      return _contractsWitnessed;
    }

    @Nonnull
    public List<String> getContractWitnessErrors() {
      return _contractWitnessErrors;
    }

    /**
     * Modified physical objects shared across two or more 2-stage consumer slices ({@code
     * consumerDevice|vrf}), flagging which downstream slices must be synthesized jointly (or split)
     * rather than independently.
     */
    @Nonnull
    public SortedMap<String, SortedSet<String>> getSharedObjectSliceOverlaps() {
      return _sharedObjectSliceOverlaps;
    }

    public boolean isDependencyGraphAcyclic() {
      return _dependencyGraphAcyclic;
    }
  }

  /** Complete search outcome returned by {@link StarLoomEngine}. */
  public static final class StarLoomResult {
    @Nonnull private final ImmutableList<RepairSolution> _solutions;
    private final boolean _provenOptimalInSearchSpace;
    @Nonnull private final TerminationReason _terminationReason;
    @Nonnull private final SimulationMode _simulationMode;
    private final int _simulationsRun;
    private final int _symbolicSimulationsRun;
    private final int _concreteSimulationsRun;
    private final int _statesExplored;
    @Nonnull private final ImmutableList<NetworkIntent> _initiallyViolatedIntents;
    @Nonnull private final ImmutableList<NetworkIntent> _initiallyIntactIntents;

    StarLoomResult(
        List<RepairSolution> solutions,
        boolean provenOptimalInSearchSpace,
        TerminationReason terminationReason,
        SimulationMode simulationMode,
        int simulationsRun,
        int symbolicSimulationsRun,
        int concreteSimulationsRun,
        int statesExplored,
        List<NetworkIntent> initiallyViolatedIntents,
        List<NetworkIntent> initiallyIntactIntents) {
      _solutions = ImmutableList.copyOf(solutions);
      _provenOptimalInSearchSpace = provenOptimalInSearchSpace;
      _terminationReason = terminationReason;
      _simulationMode = requireNonNull(simulationMode, "simulationMode");
      _simulationsRun = simulationsRun;
      _symbolicSimulationsRun = symbolicSimulationsRun;
      _concreteSimulationsRun = concreteSimulationsRun;
      _statesExplored = statesExplored;
      _initiallyViolatedIntents = ImmutableList.copyOf(initiallyViolatedIntents);
      _initiallyIntactIntents = ImmutableList.copyOf(initiallyIntactIntents);
    }

    public boolean isSolved() {
      return !_solutions.isEmpty();
    }

    @Nonnull
    public List<RepairSolution> getSolutions() {
      return _solutions;
    }

    @Nullable
    public RepairSolution getBestSolution() {
      return _solutions.isEmpty() ? null : _solutions.get(0);
    }

    public int getBestCost() {
      return _solutions.isEmpty() ? -1 : _solutions.get(0).getTotalCost();
    }

    /**
     * {@code true} iff at least one verified solution was found and no budget truncated any
     * potentially cheaper unexplored state in the search space.
     */
    public boolean isProvenOptimalInSearchSpace() {
      return _provenOptimalInSearchSpace;
    }

    @Nonnull
    public TerminationReason getTerminationReason() {
      return _terminationReason;
    }

    @Nonnull
    public SimulationMode getSimulationMode() {
      return _simulationMode;
    }

    public int getSimulationsRun() {
      return _simulationsRun;
    }

    public int getSymbolicSimulationsRun() {
      return _symbolicSimulationsRun;
    }

    public int getConcreteSimulationsRun() {
      return _concreteSimulationsRun;
    }

    public int getStatesExplored() {
      return _statesExplored;
    }

    @Nonnull
    public List<NetworkIntent> getInitiallyViolatedIntents() {
      return _initiallyViolatedIntents;
    }

    @Nonnull
    public List<NetworkIntent> getInitiallyIntactIntents() {
      return _initiallyIntactIntents;
    }
  }

  private static final class SearchNode {
    final ImmutableList<StarLoomEdit> edits;
    final int cost;
    final int depth;
    final String bundleKey;
    final ImmutableList<DerivationStep> steps;
    @Nullable final ExpansionState rootExpansion;
    final boolean pendingExpansion;

    SearchNode(
        List<StarLoomEdit> edits,
        int cost,
        int depth,
        String bundleKey,
        List<DerivationStep> steps,
        @Nullable ExpansionState rootExpansion,
        boolean pendingExpansion) {
      this.edits = ImmutableList.copyOf(edits);
      this.cost = cost;
      this.depth = depth;
      this.bundleKey = bundleKey;
      this.steps = ImmutableList.copyOf(steps);
      this.rootExpansion = rootExpansion;
      this.pendingExpansion = pendingExpansion;
    }
  }

  private static final Comparator<SearchNode> NODE_ORDER =
      Comparator.comparingInt((SearchNode n) -> n.cost)
          .thenComparingInt(n -> n.pendingExpansion ? 1 : 0)
          .thenComparingInt(n -> n.edits.size())
          .thenComparingInt(n -> n.depth)
          .thenComparing(n -> n.bundleKey);

  private static final class TriggerOptionPair {
    final DeviceTrigger trigger;
    final Option option;

    TriggerOptionPair(DeviceTrigger trigger, Option option) {
      this.trigger = trigger;
      this.option = option;
    }
  }

  private StarLoomEngine() {}

  /** Convenience entry point solving Cornetto-style {@link SpecPredicate}s. */
  @Nonnull
  public static StarLoomResult solvePredicates(
      @Nonnull SimulationSnapshot baseSnapshot,
      @Nonnull List<SpecPredicate> predicates,
      @Nonnull EngineConfig config)
      throws IOException {
    requireNonNull(predicates, "predicates");
    List<NetworkIntent> intents = new ArrayList<>(predicates.size());
    for (SpecPredicate p : predicates) {
      intents.add(NetworkIntent.fromSpecPredicate(p));
    }
    return solveIntents(baseSnapshot, intents, config);
  }

  /**
   * Property-agnostic closed-loop repair and symbolic Assume-Guarantee contract synthesis entry
   * point over arbitrary {@link NetworkIntent}s across any VRFs.
   */
  @Nonnull
  public static StarLoomResult solveIntents(
      @Nonnull SimulationSnapshot baseSnapshot,
      @Nonnull List<NetworkIntent> intents,
      @Nonnull EngineConfig config)
      throws IOException {
    requireNonNull(baseSnapshot, "baseSnapshot");
    requireNonNull(intents, "intents");
    requireNonNull(config, "config");

    SimulationBackend backend = config.resolveBackend();
    SimulationMode mode = backend.getMode();
    PolicySliceInspector baseInspector = new PolicySliceInspector(baseSnapshot);
    LocalizationResult baseLoc =
        TriggerLocalizer.localizeIntents(
            baseSnapshot, baseInspector, intents, config.getIntentEvaluator());

    if (baseLoc.isAllSatisfied()) {
      SynthesisResult emptySyn =
          ContractSynthesizer.synthesize(
              baseSnapshot,
              baseInspector,
              intents,
              Collections.emptyList(),
              Collections.emptyList(),
              Collections.emptyList());
      RepairSolution noop =
          new RepairSolution(
              Collections.emptyList(),
              0,
              StarLoomEdit.bundleKey(Collections.emptyList()),
              baseSnapshot,
              mode,
              null,
              emptySyn.getContracts(),
              Collections.emptyList(),
              emptySyn.isAllWitnessed(),
              emptySyn.getWitnessErrors(),
              emptySyn.getSharedObjectSliceOverlaps(),
              true);
      return new StarLoomResult(
          ImmutableList.of(noop),
          true,
          TerminationReason.ALREADY_SATISFIED,
          mode,
          0,
          0,
          0,
          1,
          baseLoc.getViolatedIntents(),
          baseLoc.getIntactIntents());
    }

    PriorityQueue<SearchNode> pq = new PriorityQueue<>(NODE_ORDER);
    Map<String, Integer> bestDepthByKey = new LinkedHashMap<>();
    Map<String, EvaluationOutcome> evaluationCache = new LinkedHashMap<>();
    Map<String, ExpansionState> expansionCache = new LinkedHashMap<>();
    Set<String> solvedKeys = new HashSet<>();
    String rootKey = StarLoomEdit.bundleKey(Collections.emptyList());
    ExpansionState rootExpansion = new ExpansionState(baseSnapshot, baseInspector, baseLoc, false);
    bestDepthByKey.put(rootKey, 0);
    expansionCache.put(rootKey, rootExpansion);
    pq.add(
        new SearchNode(
            Collections.emptyList(),
            0,
            0,
            rootKey,
            Collections.emptyList(),
            rootExpansion,
            false));

    List<RepairSolution> solutions = new ArrayList<>();
    Integer bestCost = null;
    Integer minTruncatedCost = null;
    int simulationsRun = 0;
    int symbolicSimulationsRun = 0;
    int concreteSimulationsRun = 0;
    int statesExplored = 0;
    TerminationReason terminationReason = TerminationReason.SEARCH_SPACE_EXHAUSTED;

    while (!pq.isEmpty()) {
      SearchNode next = pq.peek();
      if (bestCost != null) {
        long ceiling = costCeiling(bestCost, config);
        if ((long) next.cost > ceiling) {
          terminationReason =
              config.getSearchMode() == SearchMode.WITH_COST_SLACK
                  ? TerminationReason.SLACK_EXHAUSTED
                  : TerminationReason.OPTIMAL_EXHAUSTED;
          break;
        }
      }
      if (solutions.size() >= config.getMaxSolutions()) {
        minTruncatedCost = minNullable(minTruncatedCost, next.cost);
        terminationReason = TerminationReason.MAX_SOLUTIONS_REACHED;
        break;
      }

      SearchNode node = pq.poll();
      // Skip stale deeper duplicate if a shallower arrival to the exact same diff already exists,
      // or if this exact diff was already recorded as a verified solution.
      Integer bestKnownDepth = bestDepthByKey.get(node.bundleKey);
      if ((bestKnownDepth != null && node.depth > bestKnownDepth)
          || solvedKeys.contains(node.bundleKey)) {
        continue;
      }

      EvaluationOutcome outcome = null;
      if (!node.pendingExpansion) {
        if (node.rootExpansion == null) {
          outcome = evaluationCache.get(node.bundleKey);
          if (outcome == null) {
            if (simulationsRun >= config.getMaxSimulations()) {
              minTruncatedCost = minNullable(minTruncatedCost, node.cost);
              terminationReason = TerminationReason.MAX_SIMULATIONS_REACHED;
              break;
            }
            outcome =
                backend.evaluate(
                    baseSnapshot,
                    baseInspector,
                    intents,
                    baseLoc.getViolatedIntents(),
                    node.edits,
                    node.steps,
                    config.getIntentEvaluator());
            if (outcome.isInfeasibleEdit()) {
              // Skip infeasible edit combination without consuming a simulation budget.
              continue;
            }
            if (outcome.ranAnySimulation()) {
              simulationsRun++;
            }
            if (outcome.ranSymbolicSimulation()) {
              symbolicSimulationsRun++;
            }
            if (outcome.ranConcreteSimulation()) {
              concreteSimulationsRun++;
            }
            evaluationCache.put(node.bundleKey, outcome);
          }
        }
        statesExplored++;

        // Check full specification satisfaction on the backend's evaluation outcome.
        if (outcome != null && outcome.isSatisfied()) {
          solvedKeys.add(node.bundleKey);
          solutions.add(
              new RepairSolution(
                  node.edits,
                  node.cost,
                  node.bundleKey,
                  outcome.getConcreteSnapshot(),
                  mode,
                  outcome.getSymbolicResult(),
                  outcome.getContracts(),
                  node.steps,
                  outcome.isContractsWitnessed(),
                  outcome.getContractWitnessErrors(),
                  outcome.getSharedObjectSliceOverlaps(),
                  outcome.isDependencyGraphAcyclic()));
          if (bestCost == null || node.cost < bestCost) {
            bestCost = node.cost;
          }
          if (config.getSearchMode() == SearchMode.FIRST_OPTIMAL) {
            terminationReason = TerminationReason.FIRST_OPTIMAL_FOUND;
            break;
          }
          if (solutions.size() >= config.getMaxSolutions()) {
            if (!pq.isEmpty()) {
              minTruncatedCost = minNullable(minTruncatedCost, pq.peek().cost);
            }
            terminationReason = TerminationReason.MAX_SOLUTIONS_REACHED;
            break;
          }
          // Do not expand an already-satisfied state into higher-cost supersets.
          continue;
        }

        // Non-early-pruning expansion: even if node did not reduce violation count yet, schedule
        // expansion (within depth/cost budget) so multi-fault joint repairs compose cleanly.
        if (node.depth >= config.getMaxDepth()) {
          // Depth truncation could hide a zero-cost or low-cost deeper extension from this node.
          minTruncatedCost = minNullable(minTruncatedCost, node.cost);
          continue;
        }
        if (node.rootExpansion == null) {
          // Lazy expansion: defer backend.prepareExpansion() until all cheaper/equal-cost
          // candidate evaluations finish, avoiding wasted concrete simulations when a same-cost
          // sibling already solves the problem.
          pq.add(
              new SearchNode(
                  node.edits,
                  node.cost,
                  node.depth,
                  node.bundleKey,
                  node.steps,
                  null,
                  true));
          continue;
        }
      } else {
        outcome = evaluationCache.get(node.bundleKey);
      }

      ExpansionState expState = node.rootExpansion;
      if (expState == null) {
        expState = expansionCache.get(node.bundleKey);
        if (expState == null && outcome != null) {
          expState =
              backend.prepareExpansion(
                  baseSnapshot, intents, node.edits, outcome, config.getIntentEvaluator());
          if (expState == null) {
            continue;
          }
          if (expState.ranConcreteSimulation()) {
            concreteSimulationsRun++;
          }
          expansionCache.put(node.bundleKey, expState);
        }
      }
      if (expState == null) {
        continue;
      }

      ReactiveMode reactiveMode =
          mode == SimulationMode.SELECTIVE_SYMBOLIC
              ? ReactiveMode.ABSTRACT_BEHAVIORAL
              : ReactiveMode.CONCRETE_CLI;
      ReactiveContext ctx =
          new ReactiveContext(
              expState.getSnapshot(),
              expState.getInspector(),
              expState.getLocalization().getIntactIntents(),
              reactiveMode);
      ReactiveDeviceHandler handler =
          new ReactiveDeviceHandler(
              ctx,
              config.getContributors(),
              ReactiveDeviceHandler.DEFAULT_MAX_OPTIONS_PER_GOAL,
              ReactiveDeviceHandler.DEFAULT_MAX_COMBINED_OPTIONS);
      SharedReplyCache sharedReplyCache = new SharedReplyCache();

      List<TriggerOptionPair> bestPerTrigger = new ArrayList<>();
      boolean[] expansionHadCutoff = new boolean[] {false};
      for (DeviceTrigger trigger : expState.getLocalization().getTriggers()) {
        List<Option> triggerOptions =
            collectOptionsForTrigger(
                trigger, node.depth, handler, sharedReplyCache, config, expansionHadCutoff);
        if (triggerOptions.isEmpty()) {
          continue;
        }
        bestPerTrigger.add(new TriggerOptionPair(trigger, triggerOptions.get(0)));
        for (Option opt : triggerOptions) {
          Integer truncated =
              tryEnqueueChild(node, trigger, opt, bestCost, config, bestDepthByKey, pq);
          minTruncatedCost = minNullable(minTruncatedCost, truncated);
        }
      }
      if (expansionHadCutoff[0]) {
        // A recursive hop-depth or message-budget cutoff during this node's reactive dispatch
        // may have hidden a cheaper option extending node.
        minTruncatedCost = minNullable(minTruncatedCost, node.cost);
      }

      // Disjoint-batch fast-path: opportunistically merge min-cost options across multiple
      // independent triggers while retaining single-step edges for optimality.
      if (config.isEnableDisjointBatching() && bestPerTrigger.size() > 1) {
        Integer truncated =
            tryEnqueueDisjointBatch(node, bestPerTrigger, bestCost, config, bestDepthByKey, pq);
        minTruncatedCost = minNullable(minTruncatedCost, truncated);
      }
    }

    solutions.sort(
        Comparator.comparingInt(RepairSolution::getTotalCost)
            .thenComparingInt(s -> s.getNormalizedEdits().size())
            .thenComparing(RepairSolution::getBundleKey));

    boolean provenOptimal = false;
    if (bestCost != null) {
      boolean noCheaperQueued = pq.isEmpty() || pq.peek().cost >= bestCost;
      boolean noCheaperTruncated = minTruncatedCost == null || minTruncatedCost >= bestCost;
      provenOptimal = noCheaperQueued && noCheaperTruncated;
    }

    return new StarLoomResult(
        solutions,
        provenOptimal,
        terminationReason,
        mode,
        simulationsRun,
        symbolicSimulationsRun,
        concreteSimulationsRun,
        statesExplored,
        baseLoc.getViolatedIntents(),
        baseLoc.getIntactIntents());
  }

  private static long costCeiling(int bestCost, EngineConfig config) {
    return config.getSearchMode() == SearchMode.WITH_COST_SLACK
        ? (long) bestCost + (long) config.getCostSlack()
        : (long) bestCost;
  }

  private static List<Option> collectOptionsForTrigger(
      DeviceTrigger trigger,
      int depth,
      ReactiveDeviceHandler handler,
      SharedReplyCache sharedReplyCache,
      EngineConfig config,
      boolean[] expansionHadCutoff) {
    Map<String, Option> dedup = new LinkedHashMap<>();

    // 1. Dispatch combined trigger query covering all local goals on (device, vrf).
    dispatchAndCollect(
        trigger.getDevice(),
        trigger.getVrf(),
        trigger.getRepairPrefixes(),
        new ArrayList<>(trigger.getLocalGoals()),
        depth,
        "comb",
        handler,
        sharedReplyCache,
        config,
        dedup,
        expansionHadCutoff);

    // 2. When multiple violated intents coexist on the same trigger, also dispatch per-intent
    // queries so an UNSAT or cap-truncated sibling goal cannot deadlock solvable intents.
    if (trigger.getViolatedIntents().size() > 1) {
      Set<String> seenGoalSignatures = new HashSet<>();
      int idx = 0;
      for (NetworkIntent intent : trigger.getViolatedIntents()) {
        List<SymbolicConstraint> goals = new ArrayList<>(intent.getGoalConstraints());
        String sig = goals.toString();
        if (!seenGoalSignatures.add(sig)) {
          continue;
        }
        dispatchAndCollect(
            trigger.getDevice(),
            trigger.getVrf(),
            intent.getTarget().getMembers(),
            goals,
            depth,
            "ind" + (idx++),
            handler,
            sharedReplyCache,
            config,
            dedup,
            expansionHadCutoff);
      }
    }

    List<Option> ordered = new ArrayList<>(dedup.values());
    ordered.sort(
        Comparator.comparingInt(Option::getEditCost)
            .thenComparingInt(o -> o.getEdits().size())
            .thenComparing(o -> StarLoomEdit.bundleKey(o.getEdits())));
    return ordered;
  }

  private static void dispatchAndCollect(
      String device,
      String vrf,
      Set<Prefix> prefixes,
      List<SymbolicConstraint> goals,
      int depth,
      String branchSuffix,
      ReactiveDeviceHandler handler,
      SharedReplyCache sharedReplyCache,
      EngineConfig config,
      Map<String, Option> dedup,
      boolean[] expansionHadCutoff) {
    if (goals.isEmpty() || prefixes.isEmpty()) {
      return;
    }
    List<PrefixTarget> targets = new ArrayList<>(prefixes.size());
    for (Prefix p : prefixes) {
      targets.add(PrefixTarget.of(p));
    }
    String branchId = "d" + depth + "_" + device + "_" + vrf + "_" + branchSuffix;
    ReactiveMessenger messenger =
        new ReactiveMessenger(
            branchId,
            config.getMaxHopDepth(),
            config.getMaxMessagesPerExpansion(),
            handler,
            sharedReplyCache);
    ReactiveQuery req =
        ReactiveQuery.request(
            messenger.nextQueryId(),
            branchId,
            "engine_trigger",
            device,
            new MessageScope(vrf, "ipv4-unicast", targets),
            goals,
            0);
    ReactiveReply reply = messenger.dispatch(req);
    if (messenger.getDepthCutoffs() > 0 || messenger.getBudgetCutoffs() > 0) {
      expansionHadCutoff[0] = true;
    }
    if (reply.getStatus() == ReplyStatus.CONDITIONAL) {
      for (Option opt : reply.getOptions()) {
        if (opt.getEdits().isEmpty()) {
          continue;
        }
        String key = StarLoomEdit.bundleKey(opt.getEdits());
        dedup.putIfAbsent(key, opt);
      }
    }
  }

  @Nullable
  private static Integer tryEnqueueChild(
      SearchNode parent,
      DeviceTrigger trigger,
      Option opt,
      @Nullable Integer bestCost,
      EngineConfig config,
      Map<String, Integer> bestDepthByKey,
      PriorityQueue<SearchNode> pq) {
    Option parentEnvelope =
        new Option(
            "parent",
            Collections.emptyList(),
            Collections.emptyList(),
            parent.edits,
            Collections.emptyList(),
            Collections.emptyList(),
            Collections.emptyList());
    MergeResult merged = ReactiveMessenger.mergeOptions(ImmutableList.of(parentEnvelope, opt));
    if (!merged.isCompatible()) {
      return null;
    }
    List<StarLoomEdit> nextEdits = StarLoomEdit.normalize(merged.getMergedEdits());
    if (nextEdits.equals(parent.edits)) {
      return null;
    }
    int nextCost = StarLoomEdit.totalCost(nextEdits);
    if (nextCost < parent.cost) {
      return null;
    }
    if (nextCost > config.getMaxCost()) {
      return nextCost;
    }
    if (bestCost != null && (long) nextCost > costCeiling(bestCost, config)) {
      return null;
    }
    int nextDepth = parent.depth + 1;
    String key = StarLoomEdit.bundleKey(nextEdits);
    Integer prevDepth = bestDepthByKey.get(key);
    if (prevDepth != null && prevDepth <= nextDepth) {
      return null;
    }
    bestDepthByKey.put(key, nextDepth);
    List<DerivationStep> nextSteps = new ArrayList<>(parent.steps.size() + 1);
    nextSteps.addAll(parent.steps);
    nextSteps.add(new DerivationStep(nextDepth, trigger.getDevice(), trigger.getVrf(), opt));
    pq.add(new SearchNode(nextEdits, nextCost, nextDepth, key, nextSteps, null, false));
    return null;
  }

  @Nullable
  private static Integer tryEnqueueDisjointBatch(
      SearchNode parent,
      List<TriggerOptionPair> bestPerTrigger,
      @Nullable Integer bestCost,
      EngineConfig config,
      Map<String, Integer> bestDepthByKey,
      PriorityQueue<SearchNode> pq) {
    List<Option> toMerge = new ArrayList<>(bestPerTrigger.size() + 1);
    toMerge.add(
        new Option(
            "parent",
            Collections.emptyList(),
            Collections.emptyList(),
            parent.edits,
            Collections.emptyList(),
            Collections.emptyList(),
            Collections.emptyList()));
    for (TriggerOptionPair pair : bestPerTrigger) {
      toMerge.add(pair.option);
    }
    MergeResult merged = ReactiveMessenger.mergeOptions(toMerge);
    if (!merged.isCompatible()) {
      return null;
    }
    List<StarLoomEdit> nextEdits = StarLoomEdit.normalize(merged.getMergedEdits());
    if (nextEdits.equals(parent.edits)) {
      return null;
    }
    int nextCost = StarLoomEdit.totalCost(nextEdits);
    if (nextCost < parent.cost) {
      return null;
    }
    if (nextCost > config.getMaxCost()) {
      return nextCost;
    }
    if (bestCost != null && (long) nextCost > costCeiling(bestCost, config)) {
      return null;
    }
    int nextDepth = parent.depth + 1;
    String key = StarLoomEdit.bundleKey(nextEdits);
    Integer prevDepth = bestDepthByKey.get(key);
    if (prevDepth != null && prevDepth <= nextDepth) {
      return null;
    }
    bestDepthByKey.put(key, nextDepth);
    List<DerivationStep> nextSteps = new ArrayList<>(parent.steps.size() + bestPerTrigger.size());
    nextSteps.addAll(parent.steps);
    for (TriggerOptionPair pair : bestPerTrigger) {
      nextSteps.add(
          new DerivationStep(
              nextDepth, pair.trigger.getDevice(), pair.trigger.getVrf(), pair.option));
    }
    pq.add(new SearchNode(nextEdits, nextCost, nextDepth, key, nextSteps, null, false));
    return null;
  }

  @Nullable
  private static Integer minNullable(@Nullable Integer a, @Nullable Integer b) {
    if (a == null) {
      return b;
    }
    if (b == null) {
      return a;
    }
    return Math.min(a, b);
  }
}
