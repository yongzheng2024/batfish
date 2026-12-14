package org.batfish.starloom.reactive;

import static java.util.Objects.requireNonNull;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableSortedMap;
import com.google.common.collect.ImmutableSortedSet;
import java.io.IOException;
import java.util.Collections;
import java.util.List;
import java.util.Map;
import java.util.SortedMap;
import java.util.SortedSet;
import java.util.TreeMap;
import javax.annotation.Nonnull;
import javax.annotation.Nullable;
import org.batfish.starloom.model.DeviceContract;
import org.batfish.starloom.model.NetworkIntent;
import org.batfish.starloom.model.StarLoomEdit;
import org.batfish.starloom.reactive.ContractSynthesizer.DerivationStep;
import org.batfish.starloom.reactive.TriggerLocalizer.IntentEvaluator;
import org.batfish.starloom.reactive.TriggerLocalizer.LocalizationResult;
import org.batfish.starloom.sim.BatfishSimulationAdapter.SimulationSnapshot;
import org.batfish.starloom.sim.PolicySliceInspector;
import org.batfish.starloom.sym.SelectiveSymbolicSimulator.SymbolicSimulationResult;

/**
 * Pluggable simulation and contract-synthesis backend for {@link StarLoomEngine}.
 *
 * <p>Decouples StarLoom's best-first search and distributed {@code REQUEST / OFFER / REPLY}
 * orchestration from how candidate repair bundles are evaluated and turned into per-device symbolic
 * Assume-Guarantee interfaces ({@link DeviceContract}s):
 *
 * <ul>
 *   <li><b>Path B ({@link SimulationMode#SELECTIVE_SYMBOLIC}, default)</b>: {@link
 *       SelectiveSymbolicBackend} executes multi-protocol selective symbolic simulation directly on
 *       the unmodified baseline snapshot without materializing concrete patched snapshots.
 *   <li><b>Path A ({@link SimulationMode#CONCRETE})</b>: {@link ConcreteSimulationBackend}
 *       materializes concrete configurations, runs full in-memory Batfish IBDP simulation, and
 *       extracts contracts via {@link ContractSynthesizer}.
 *   <li><b>Hybrid ({@link SimulationMode#SYMBOLIC_THEN_CONCRETE})</b>: uses Path B for fast
 *       symbolic screening and wider symbolic {@code A_R => G_R} contracts, then performs a single
 *       concrete Batfish witness check on feasible solutions.
 * </ul>
 */
public interface SimulationBackend {

  /** Built-in simulation and contract-synthesis backend modes. */
  enum SimulationMode {
    /**
     * Default (Path B): selective multi-protocol symbolic simulation directly on {@code C0} +
     * reactive {@code SymbolicRepairPlan}, expanding depth {@code >= 2} cascades purely on
     * symbolic overlay state with zero concrete Batfish IBDP re-simulations while producing wider
     * symbolic {@link DeviceContract}s.
     */
    SELECTIVE_SYMBOLIC,
    /**
     * Path A: concrete Batfish configuration mutation, full IBDP re-simulation, and witness-based
     * {@link ContractSynthesizer} extraction on every evaluated candidate.
     */
    CONCRETE,
    /**
     * Hybrid: Path B drives search and produces the wider symbolic {@link DeviceContract}s, while
     * every symbolically feasible solution is additionally witnessed by one Batfish concrete pass.
     */
    SYMBOLIC_THEN_CONCRETE
  }

  /** Creates the built-in {@link SimulationBackend} for {@code mode}. */
  @Nonnull
  static SimulationBackend forMode(@Nonnull SimulationMode mode) {
    requireNonNull(mode, "mode");
    switch (mode) {
      case SELECTIVE_SYMBOLIC:
        return new SelectiveSymbolicBackend(false);
      case CONCRETE:
        return new ConcreteSimulationBackend();
      case SYMBOLIC_THEN_CONCRETE:
        return new SelectiveSymbolicBackend(true);
      default:
        throw new IllegalArgumentException("Unsupported simulation mode: " + mode);
    }
  }

  /** Mode advertised by this backend. */
  @Nonnull
  SimulationMode getMode();

  /**
   * Evaluates a normalized candidate edit bundle {@code normalizedEdits} (together with its
   * reactive {@code derivationSteps}) against {@code allIntents} and, when satisfied, synthesizes
   * per-device symbolic {@link DeviceContract}s.
   */
  @Nonnull
  EvaluationOutcome evaluate(
      @Nonnull SimulationSnapshot baseSnapshot,
      @Nonnull PolicySliceInspector baseInspector,
      @Nonnull List<NetworkIntent> allIntents,
      @Nonnull List<NetworkIntent> initiallyViolatedIntents,
      @Nonnull List<StarLoomEdit> normalizedEdits,
      @Nonnull List<DerivationStep> derivationSteps,
      @Nonnull IntentEvaluator intentEvaluator)
      throws IOException;

  /**
   * Prepares the intermediate reactive localization context needed to expand an unsatisfied
   * candidate to {@code depth + 1} (for cascading multi-fault repairs). Returns {@code null} if the
   * candidate's edits cannot be materialized into an expandable state.
   */
  @Nullable
  ExpansionState prepareExpansion(
      @Nonnull SimulationSnapshot baseSnapshot,
      @Nonnull List<NetworkIntent> allIntents,
      @Nonnull List<StarLoomEdit> normalizedEdits,
      @Nonnull EvaluationOutcome evaluation,
      @Nonnull IntentEvaluator intentEvaluator)
      throws IOException;

  /** Immutable evaluation outcome produced by a {@link SimulationBackend}. */
  final class EvaluationOutcome {
    private final boolean _satisfied;
    private final boolean _infeasibleEdit;
    private final boolean _ranSymbolicSimulation;
    private final boolean _ranConcreteSimulation;
    @Nullable private final SimulationSnapshot _concreteSnapshot;
    @Nullable private final PolicySliceInspector _concreteInspector;
    @Nullable private final LocalizationResult _concreteLocalization;
    @Nullable private final SymbolicSimulationResult _symbolicResult;
    @Nonnull private final ImmutableSortedMap<String, DeviceContract> _contracts;
    private final boolean _contractsWitnessed;
    @Nonnull private final ImmutableList<String> _contractWitnessErrors;
    @Nonnull private final ImmutableSortedMap<String, SortedSet<String>> _sharedObjectSliceOverlaps;
    private final boolean _dependencyGraphAcyclic;

    EvaluationOutcome(
        boolean satisfied,
        boolean infeasibleEdit,
        boolean ranSymbolicSimulation,
        boolean ranConcreteSimulation,
        @Nullable SimulationSnapshot concreteSnapshot,
        @Nullable PolicySliceInspector concreteInspector,
        @Nullable LocalizationResult concreteLocalization,
        @Nullable SymbolicSimulationResult symbolicResult,
        Map<String, DeviceContract> contracts,
        boolean contractsWitnessed,
        List<String> contractWitnessErrors,
        Map<String, SortedSet<String>> sharedObjectSliceOverlaps,
        boolean dependencyGraphAcyclic) {
      _satisfied = satisfied;
      _infeasibleEdit = infeasibleEdit;
      _ranSymbolicSimulation = ranSymbolicSimulation;
      _ranConcreteSimulation = ranConcreteSimulation;
      _concreteSnapshot = concreteSnapshot;
      _concreteInspector = concreteInspector;
      _concreteLocalization = concreteLocalization;
      _symbolicResult = symbolicResult;
      _contracts = ImmutableSortedMap.copyOf(contracts);
      _contractsWitnessed = contractsWitnessed;
      _contractWitnessErrors = ImmutableList.copyOf(contractWitnessErrors);
      Map<String, SortedSet<String>> ovCopy = new TreeMap<>();
      for (Map.Entry<String, SortedSet<String>> e : sharedObjectSliceOverlaps.entrySet()) {
        ovCopy.put(e.getKey(), ImmutableSortedSet.copyOf(e.getValue()));
      }
      _sharedObjectSliceOverlaps = ImmutableSortedMap.copyOf(ovCopy);
      _dependencyGraphAcyclic = dependencyGraphAcyclic;
    }

    @Nonnull
    public static EvaluationOutcome infeasibleEdit() {
      return new EvaluationOutcome(
          false,
          true,
          false,
          false,
          null,
          null,
          null,
          null,
          Collections.emptyMap(),
          false,
          Collections.emptyList(),
          Collections.emptyMap(),
          false);
    }

    public boolean isSatisfied() {
      return _satisfied;
    }

    public boolean isInfeasibleEdit() {
      return _infeasibleEdit;
    }

    public boolean ranSymbolicSimulation() {
      return _ranSymbolicSimulation;
    }

    public boolean ranConcreteSimulation() {
      return _ranConcreteSimulation;
    }

    public boolean ranAnySimulation() {
      return _ranSymbolicSimulation || _ranConcreteSimulation;
    }

    @Nullable
    public SimulationSnapshot getConcreteSnapshot() {
      return _concreteSnapshot;
    }

    @Nullable
    public PolicySliceInspector getConcreteInspector() {
      return _concreteInspector;
    }

    @Nullable
    public LocalizationResult getConcreteLocalization() {
      return _concreteLocalization;
    }

    @Nullable
    public SymbolicSimulationResult getSymbolicResult() {
      return _symbolicResult;
    }

    @Nonnull
    public SortedMap<String, DeviceContract> getContracts() {
      return _contracts;
    }

    public boolean isContractsWitnessed() {
      return _contractsWitnessed;
    }

    @Nonnull
    public List<String> getContractWitnessErrors() {
      return _contractWitnessErrors;
    }

    @Nonnull
    public SortedMap<String, SortedSet<String>> getSharedObjectSliceOverlaps() {
      return _sharedObjectSliceOverlaps;
    }

    public boolean isDependencyGraphAcyclic() {
      return _dependencyGraphAcyclic;
    }
  }

  /** Context required to expand an unsatisfied search node to {@code depth + 1}. */
  final class ExpansionState {
    @Nonnull private final SimulationSnapshot _snapshot;
    @Nonnull private final PolicySliceInspector _inspector;
    @Nonnull private final LocalizationResult _localization;
    private final boolean _ranConcreteSimulation;

    public ExpansionState(
        @Nonnull SimulationSnapshot snapshot,
        @Nonnull PolicySliceInspector inspector,
        @Nonnull LocalizationResult localization,
        boolean ranConcreteSimulation) {
      _snapshot = requireNonNull(snapshot, "snapshot");
      _inspector = requireNonNull(inspector, "inspector");
      _localization = requireNonNull(localization, "localization");
      _ranConcreteSimulation = ranConcreteSimulation;
    }

    @Nonnull
    public SimulationSnapshot getSnapshot() {
      return _snapshot;
    }

    @Nonnull
    public PolicySliceInspector getInspector() {
      return _inspector;
    }

    @Nonnull
    public LocalizationResult getLocalization() {
      return _localization;
    }

    public boolean ranConcreteSimulation() {
      return _ranConcreteSimulation;
    }
  }
}
