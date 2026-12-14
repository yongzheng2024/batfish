package org.batfish.starloom.reactive;

import java.io.IOException;
import java.util.ArrayList;
import java.util.Collections;
import java.util.List;
import java.util.Map;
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

/**
 * Path B {@link SimulationBackend}: translates distributed {@code REQUEST / OFFER / REPLY}
 * candidate bundles directly into a {@link SymbolicRepairPlan} and evaluates them via {@link
 * SelectiveSymbolicSimulator} on the unmodified baseline snapshot {@code C0}.
 *
 * <p>In pure {@link SimulationMode#SELECTIVE_SYMBOLIC} mode, satisfied single-step and
 * disjoint-batch solutions require <b>zero</b> concrete Batfish re-simulations while yielding
 * wider relative symbolic {@code A_R => G_R} {@link org.batfish.starloom.model.DeviceContract}s.
 * When constructed with {@code verifyWithConcreteWitness = true} ({@link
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
    // Reject structurally invalid edits (e.g., unknown device or missing VRF) without consuming a
    // simulation budget, matching concrete BatfishConfigEditor pre-validation.
    if (!areEditsStructurallyApplicable(baseSnapshot, normalizedEdits)) {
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
            baseSnapshot, baseInspector, plan, allIntents, initiallyViolatedIntents);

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
    // Depth >= 2 cascading multi-fault expansion: lazily materialize intermediate snapshot so
    // ReactiveDeviceHandler can observe newly exposed downstream triggers after depth-1 edits.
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

  private static boolean areEditsStructurallyApplicable(
      SimulationSnapshot baseSnapshot, List<StarLoomEdit> edits) {
    Map<String, Configuration> configs = baseSnapshot.getConfigurations();
    for (StarLoomEdit edit : edits) {
      Configuration cfg = configs.get(edit.getDevice());
      if (cfg == null) {
        return false;
      }
      String vrf = edit.getParams().get("vrf");
      if (vrf != null && !vrf.trim().isEmpty() && !cfg.getVrfs().containsKey(vrf.trim())) {
        return false;
      }
      if (edit.getKind() == StarLoomEdit.Kind.SET_OSPF_COST
          || edit.getKind() == StarLoomEdit.Kind.SET_OSPF_PASSIVE
          || edit.getKind() == StarLoomEdit.Kind.SET_ISIS_METRIC
          || edit.getKind() == StarLoomEdit.Kind.ATTACH_INTERFACE_ACL
          || edit.getKind() == StarLoomEdit.Kind.DETACH_INTERFACE_ACL) {
        String iface = edit.getParams().getOrDefault("interface", edit.getTargetObject());
        if (iface == null || !cfg.getAllInterfaces().containsKey(iface)) {
          return false;
        }
      }
    }
    return true;
  }
}
