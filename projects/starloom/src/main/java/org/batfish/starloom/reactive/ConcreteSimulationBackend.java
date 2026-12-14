package org.batfish.starloom.reactive;

import java.io.IOException;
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
import org.batfish.starloom.reactive.ContractSynthesizer.SynthesisResult;
import org.batfish.starloom.reactive.TriggerLocalizer.IntentEvaluator;
import org.batfish.starloom.reactive.TriggerLocalizer.LocalizationResult;
import org.batfish.starloom.sim.BatfishSimulationAdapter;
import org.batfish.starloom.sim.BatfishSimulationAdapter.SimulationSnapshot;
import org.batfish.starloom.sim.PolicySliceInspector;

/**
 * Path A {@link SimulationBackend}: applies candidate edits concretely via {@link
 * BatfishConfigEditor}, executes full in-memory Batfish IBDP simulation via {@link
 * BatfishSimulationAdapter}, localizes intents via {@link TriggerLocalizer}, and synthesizes
 * witnessed {@code A_R => G_R} contracts via {@link ContractSynthesizer}.
 */
public final class ConcreteSimulationBackend implements SimulationBackend {

  @Override
  @Nonnull
  public SimulationMode getMode() {
    return SimulationMode.CONCRETE;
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
    SortedMap<String, Configuration> mutated;
    try {
      mutated =
          BatfishConfigEditor.applyEdits(
              baseSnapshot.getConfigurations(), baseSnapshot.getLayer3Topology(), normalizedEdits);
    } catch (IllegalArgumentException | IllegalStateException e) {
      return EvaluationOutcome.infeasibleEdit();
    }

    SimulationSnapshot snap = BatfishSimulationAdapter.simulateFromConfigurations(mutated);
    PolicySliceInspector inspector = new PolicySliceInspector(snap);
    LocalizationResult loc =
        TriggerLocalizer.localizeIntents(snap, inspector, allIntents, intentEvaluator);

    if (!loc.isAllSatisfied()) {
      return new EvaluationOutcome(
          false,
          false,
          false,
          true,
          snap,
          inspector,
          loc,
          null,
          Collections.emptyMap(),
          false,
          Collections.emptyList(),
          Collections.emptyMap(),
          true);
    }

    SynthesisResult syn =
        ContractSynthesizer.synthesize(
            snap,
            inspector,
            allIntents,
            initiallyViolatedIntents,
            normalizedEdits,
            derivationSteps);
    boolean acyclic =
        ContractSynthesizer.verifyDependencyGraphAcyclic(syn.getContracts()).isEmpty();
    return new EvaluationOutcome(
        true,
        false,
        false,
        true,
        snap,
        inspector,
        loc,
        null,
        syn.getContracts(),
        syn.isAllWitnessed(),
        syn.getWitnessErrors(),
        syn.getSharedObjectSliceOverlaps(),
        acyclic);
  }

  @Override
  @Nullable
  public ExpansionState prepareExpansion(
      @Nonnull SimulationSnapshot baseSnapshot,
      @Nonnull List<NetworkIntent> allIntents,
      @Nonnull List<StarLoomEdit> normalizedEdits,
      @Nonnull EvaluationOutcome evaluation,
      @Nonnull IntentEvaluator intentEvaluator) {
    if (evaluation.getConcreteSnapshot() == null
        || evaluation.getConcreteInspector() == null
        || evaluation.getConcreteLocalization() == null) {
      return null;
    }
    return new ExpansionState(
        evaluation.getConcreteSnapshot(),
        evaluation.getConcreteInspector(),
        evaluation.getConcreteLocalization(),
        false);
  }
}
