package org.batfish.starloom.reactive;

import java.io.IOException;
import java.util.ArrayList;
import java.util.Collections;
import java.util.List;
import java.util.SortedMap;
import javax.annotation.Nonnull;
import javax.annotation.Nullable;
import org.batfish.datamodel.Configuration;
import org.batfish.starloom.edit.BatfishConfigEditor;
import org.batfish.starloom.model.NetworkIntent;
import org.batfish.starloom.model.StarLoomEdit;
import org.batfish.starloom.reactive.ContractSynthesizer.DerivationStep;
import org.batfish.starloom.reactive.TriggerLocalizer.IntentEvaluator;
import org.batfish.starloom.reactive.TriggerLocalizer.LocalizationResult;
import org.batfish.starloom.sim.BatfishSimulationAdapter;
import org.batfish.starloom.sim.BatfishSimulationAdapter.SimulationSnapshot;
import org.batfish.starloom.sim.PolicySliceInspector;
import org.batfish.starloom.sym.SelectiveSymbolicSimulator;
import org.batfish.starloom.sym.SelectiveSymbolicSimulator.SymbolicSimulationResult;
import org.batfish.starloom.sym.SymbolicRepairPlan;
import org.batfish.starloom.sym.SymbolicSnapshotOverlay;

/**
 * Path B {@link SimulationBackend}: translates distributed {@code REQUEST / OFFER / REPLY}
 * candidate bundles directly into a {@link SymbolicRepairPlan} and evaluates them via {@link
 * SelectiveSymbolicSimulator} on the unmodified baseline snapshot {@code C0}.
 *
 * <p>In pure {@link SimulationMode#SELECTIVE_SYMBOLIC} mode, both single-step repairs and depth
 * {@code >= 2} cascading multi-fault expansions run purely on symbolic state ({@link
 * SymbolicSnapshotOverlay}) with <b>zero</b> concrete Batfish IBDP re-simulations, yielding wider
 * relative symbolic {@code A_R => G_R} {@link org.batfish.starloom.model.DeviceContract}s. When
 * constructed with {@code verifyWithConcreteWitness = true} ({@link
 * SimulationMode#SYMBOLIC_THEN_CONCRETE}), feasible symbolic solutions undergo one concrete Batfish
 * witness check while retaining the wider symbolic contracts.
 */
public final class SelectiveSymbolicBackend implements SimulationBackend {

  private final boolean _verifyWithConcreteWitness;
  private final ConcreteSimulationBackend _concreteDelegate = new ConcreteSimulationBackend();

  public SelectiveSymbolicBackend(boolean verifyWithConcreteWitness) {
    _verifyWithConcreteWitness = verifyWithConcreteWitness;
  }

  @Override
  @Nonnull
  public SimulationMode getMode() {
    return _verifyWithConcreteWitness
        ? SimulationMode.SYMBOLIC_THEN_CONCRETE
        : SimulationMode.SELECTIVE_SYMBOLIC;
  }

  @Override
  @Nonnull
  public EvaluationOutcome evaluate(
      @Nonnull SimulationSnapshot baseSnapshot,
      @Nonnull PolicySliceInspector baseInspector,
      @Nonnull List<NetworkIntent> allIntents,
      @Nonnull List<NetworkIntent> initiallyViolatedIntents,
      @Nonnull List<StarLoomEdit> normalizedEdits,
      @Nonnull List<DerivationStep> derivationSteps,
      @Nonnull IntentEvaluator intentEvaluator)
      throws IOException {
    // Reject structurally invalid edits (e.g., unknown device/VRF, missing target object, or
    // out-of-range parameters) without consuming a simulation budget, matching BatfishConfigEditor
    // validation rules identically.
    if (!BatfishConfigEditor.validateEdits(
        baseSnapshot.getConfigurations(), baseSnapshot.getLayer3Topology(), normalizedEdits)) {
      return EvaluationOutcome.infeasibleEdit();
    }

    // Custom black-box IntentEvaluators inspect concrete SimulationSnapshots directly; delegate to
    // the concrete backend so custom Java predicates are never silently bypassed.
    if (intentEvaluator != IntentEvaluator.DEFAULT) {
      return _concreteDelegate.evaluate(
          baseSnapshot,
          baseInspector,
          allIntents,
          initiallyViolatedIntents,
          normalizedEdits,
          derivationSteps,
          intentEvaluator);
    }

    SymbolicRepairPlan plan;
    try {
      plan =
          SymbolicRepairPlan.fromReactivePlan(
              baseSnapshot,
              baseInspector,
              initiallyViolatedIntents,
              Collections.emptyList(),
              derivationSteps,
              normalizedEdits);
    } catch (IllegalArgumentException | IllegalStateException e) {
      return EvaluationOutcome.infeasibleEdit();
    }

    SymbolicSimulationResult symResult =
        SelectiveSymbolicSimulator.simulate(
            baseSnapshot, baseInspector, plan, allIntents, initiallyViolatedIntents, true);

    boolean symSatisfied =
        symResult.isFeasible()
            && symResult.isDependencyGraphAcyclic()
            && symResult.getConflicts().isEmpty();

    if (!symSatisfied) {
      return new EvaluationOutcome(
          false,
          false,
          true,
          false,
          null,
          null,
          null,
          symResult,
          Collections.emptyMap(),
          false,
          symResult.getConflicts(),
          symResult.getSharedObjectSliceOverlaps(),
          symResult.isDependencyGraphAcyclic());
    }

    if (!_verifyWithConcreteWitness) {
      return new EvaluationOutcome(
          true,
          false,
          true,
          false,
          null,
          null,
          null,
          symResult,
          symResult.getContracts(),
          true,
          symResult.getConflicts(),
          symResult.getSharedObjectSliceOverlaps(),
          symResult.isDependencyGraphAcyclic());
    }

    // Hybrid mode (SYMBOLIC_THEN_CONCRETE): witness feasible symbolic candidate with 1 Batfish
    // concrete simulation while preserving Path B's wider symbolic contracts.
    SortedMap<String, Configuration> mutated;
    try {
      mutated =
          BatfishConfigEditor.applyEdits(
              baseSnapshot.getConfigurations(), baseSnapshot.getLayer3Topology(), normalizedEdits);
    } catch (IllegalArgumentException | IllegalStateException e) {
      return EvaluationOutcome.infeasibleEdit();
    }
    SimulationSnapshot concreteSnap = BatfishSimulationAdapter.simulateFromConfigurations(mutated);
    PolicySliceInspector concreteInspector = new PolicySliceInspector(concreteSnap);
    LocalizationResult concreteLoc =
        TriggerLocalizer.localizeIntents(
            concreteSnap, concreteInspector, allIntents, intentEvaluator);

    if (!concreteLoc.isAllSatisfied()) {
      List<String> errors = new ArrayList<>(symResult.getConflicts());
      errors.add(
          "Concrete witness check found "
              + concreteLoc.getViolatedIntents().size()
              + " remaining violated intent(s)");
      return new EvaluationOutcome(
          false,
          false,
          true,
          true,
          concreteSnap,
          concreteInspector,
          concreteLoc,
          symResult,
          Collections.emptyMap(),
          false,
          errors,
          symResult.getSharedObjectSliceOverlaps(),
          symResult.isDependencyGraphAcyclic());
    }

    return new EvaluationOutcome(
        true,
        false,
        true,
        true,
        concreteSnap,
        concreteInspector,
        concreteLoc,
        symResult,
        symResult.getContracts(),
        true,
        symResult.getConflicts(),
        symResult.getSharedObjectSliceOverlaps(),
        symResult.isDependencyGraphAcyclic());
  }

  @Override
  @Nullable
  public ExpansionState prepareExpansion(
      @Nonnull SimulationSnapshot baseSnapshot,
      @Nonnull List<NetworkIntent> allIntents,
      @Nonnull List<StarLoomEdit> normalizedEdits,
      @Nonnull EvaluationOutcome evaluation,
      @Nonnull IntentEvaluator intentEvaluator)
      throws IOException {
    if (evaluation.getConcreteSnapshot() != null
        && evaluation.getConcreteInspector() != null
        && evaluation.getConcreteLocalization() != null) {
      return new ExpansionState(
          evaluation.getConcreteSnapshot(),
          evaluation.getConcreteInspector(),
          evaluation.getConcreteLocalization(),
          false);
    }
    // Pure-symbolic depth >= 2 expansion: build a zero-IBDP overlay snapshot directly from the
    // converged SymbolicSimulationResult so ReactiveDeviceHandler observes newly exposed downstream
    // triggers without running concrete Batfish IBDP.
    if (intentEvaluator == IntentEvaluator.DEFAULT && evaluation.getSymbolicResult() != null) {
      SimulationSnapshot symSnap;
      try {
        symSnap =
            SymbolicSnapshotOverlay.build(
                baseSnapshot, normalizedEdits, evaluation.getSymbolicResult());
      } catch (IllegalArgumentException | IllegalStateException e) {
        return null;
      }
      PolicySliceInspector symInspector = new PolicySliceInspector(symSnap);
      LocalizationResult symLoc =
          TriggerLocalizer.localizeFromSymbolicResult(
              symInspector, allIntents, evaluation.getSymbolicResult());
      return new ExpansionState(symSnap, symInspector, symLoc, false);
    }

    // Fallback for custom black-box IntentEvaluators (which inspect concrete snapshots directly).
    SortedMap<String, Configuration> mutated;
    try {
      mutated =
          BatfishConfigEditor.applyEdits(
              baseSnapshot.getConfigurations(), baseSnapshot.getLayer3Topology(), normalizedEdits);
    } catch (IllegalArgumentException | IllegalStateException e) {
      return null;
    }
    SimulationSnapshot snap = BatfishSimulationAdapter.simulateFromConfigurations(mutated);
    PolicySliceInspector inspector = new PolicySliceInspector(snap);
    LocalizationResult loc =
        TriggerLocalizer.localizeIntents(snap, inspector, allIntents, intentEvaluator);
    return new ExpansionState(snap, inspector, loc, true);
  }
}
