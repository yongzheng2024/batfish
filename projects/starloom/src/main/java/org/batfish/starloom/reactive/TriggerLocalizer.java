package org.batfish.starloom.reactive;

import static java.util.Objects.requireNonNull;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableSortedSet;
import com.google.common.collect.TreeBasedTable;
import java.util.ArrayList;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Set;
import java.util.SortedSet;
import java.util.function.Predicate;
import javax.annotation.Nonnull;
import org.batfish.datamodel.Configuration;
import org.batfish.datamodel.Prefix;
import org.batfish.starloom.model.NetworkIntent;
import org.batfish.starloom.model.SpecPredicate;
import org.batfish.starloom.model.SymbolicConstraint;
import org.batfish.starloom.sim.BatfishSimulationAdapter;
import org.batfish.starloom.sym.SelectiveSymbolicSimulator.SymbolicSimulationResult;

/**
 * Partitions intents into global guardrails and violated intents. Each device and VRF with a
 * violation starts a reactive query. Intact intents stay global so repairs can be checked against
 * every affected device, even when it has no trigger of its own.
 */
public final class TriggerLocalizer {

  /**
   * Pluggable evaluator for determining whether a {@link NetworkIntent} holds on a snapshot.
   *
   * <p>Allows custom global or multi-hop properties to plug into StarLoom without hardcoding
   * property types inside the localization or reactive engine.
   */
  @FunctionalInterface
  public interface IntentEvaluator {
    boolean holds(
        @Nonnull NetworkIntent intent,
        @Nonnull BatfishSimulationAdapter.SimulationSnapshot snapshot,
        @Nonnull ConstraintEvaluator evaluator);

    /**
     * Default evaluator: delegates Cornetto-adapted intents to {@code snapshot.evaluatePredicate}
     * and all general intents to {@link ConstraintEvaluator#evaluateIntent(NetworkIntent)}.
     */
    IntentEvaluator DEFAULT =
        (intent, snapshot, evaluator) -> {
          if (!snapshot.getConfigurations().containsKey(intent.getDevice())) {
            return false;
          }
          SpecPredicate sp = intent.getSourcePredicate();
          if (sp != null) {
            return snapshot.evaluatePredicate(sp, intent.getVrf()) == sp.expectedInRepaired();
          }
          return evaluator.evaluateIntent(intent);
        };
  }

  /** Violations observed at one (device, VRF), including every member of each prefix target. */
  public static final class DeviceTrigger {
    @Nonnull private final ImmutableList<NetworkIntent> _violatedIntents;
    @Nonnull private final ImmutableSortedSet<Prefix> _repairPrefixes;
    @Nonnull private final ImmutableSortedSet<SymbolicConstraint> _localGoals;

    private DeviceTrigger(List<NetworkIntent> violations) {
      _violatedIntents = ImmutableList.copyOf(violations);
      ImmutableSortedSet.Builder<Prefix> prefixes = ImmutableSortedSet.naturalOrder();
      ImmutableSortedSet.Builder<SymbolicConstraint> goals = ImmutableSortedSet.naturalOrder();
      for (NetworkIntent intent : violations) {
        prefixes.addAll(intent.getTarget().getMembers());
        goals.addAll(intent.getGoalConstraints());
      }
      _repairPrefixes = prefixes.build();
      _localGoals = goals.build();
    }

    @Nonnull
    public String getDevice() {
      return _violatedIntents.get(0).getDevice();
    }

    @Nonnull
    public String getVrf() {
      return _violatedIntents.get(0).getVrf();
    }

    @Nonnull
    public SortedSet<Prefix> getRepairPrefixes() {
      return _repairPrefixes;
    }

    @Nonnull
    public List<NetworkIntent> getViolatedIntents() {
      return _violatedIntents;
    }

    /** Convenience view returning underlying Cornetto predicates among violated intents. */
    @Nonnull
    public List<SpecPredicate> getViolatedSpecs() {
      return extractSourcePredicates(_violatedIntents);
    }

    @Nonnull
    public SortedSet<SymbolicConstraint> getLocalGoals() {
      return _localGoals;
    }
  }

  /** Complete Stage 1 localization outcome for a snapshot. */
  public static final class LocalizationResult {
    @Nonnull private final ImmutableList<NetworkIntent> _intactIntents;
    @Nonnull private final ImmutableList<NetworkIntent> _violatedIntents;
    @Nonnull private final ImmutableList<DeviceTrigger> _triggers;

    LocalizationResult(
        List<NetworkIntent> intactIntents,
        List<NetworkIntent> violatedIntents,
        List<DeviceTrigger> triggers) {
      _intactIntents = ImmutableList.copyOf(intactIntents);
      _violatedIntents = ImmutableList.copyOf(violatedIntents);
      _triggers = ImmutableList.copyOf(triggers);
    }

    @Nonnull
    public List<NetworkIntent> getIntactIntents() {
      return _intactIntents;
    }

    @Nonnull
    public List<NetworkIntent> getViolatedIntents() {
      return _violatedIntents;
    }

    @Nonnull
    public List<SpecPredicate> getIntactSpecs() {
      return extractSourcePredicates(_intactIntents);
    }

    @Nonnull
    public List<SpecPredicate> getViolatedSpecs() {
      return extractSourcePredicates(_violatedIntents);
    }

    @Nonnull
    public List<DeviceTrigger> getTriggers() {
      return _triggers;
    }

    public boolean isAllSatisfied() {
      return _violatedIntents.isEmpty();
    }
  }

  private TriggerLocalizer() {}

  /**
   * Evaluates arbitrary {@link NetworkIntent}s across any VRFs using {@link
   * IntentEvaluator#DEFAULT}.
   */
  @Nonnull
  public static LocalizationResult localizeIntents(
      @Nonnull BatfishSimulationAdapter.SimulationSnapshot snapshot,
      @Nonnull List<NetworkIntent> allIntents) {
    return localizeIntents(snapshot, allIntents, IntentEvaluator.DEFAULT);
  }

  /**
   * Evaluates arbitrary {@link NetworkIntent}s across any VRFs using a pluggable {@link
   * IntentEvaluator} and builds deterministic per-{@code (device, vrf)} triggers.
   */
  @Nonnull
  public static LocalizationResult localizeIntents(
      @Nonnull BatfishSimulationAdapter.SimulationSnapshot snapshot,
      @Nonnull List<NetworkIntent> allIntents,
      @Nonnull IntentEvaluator intentEvaluator) {
    requireNonNull(snapshot, "snapshot");
    requireNonNull(allIntents, "allIntents");
    requireNonNull(intentEvaluator, "intentEvaluator");

    ConstraintEvaluator constraintEval = new ConstraintEvaluator(snapshot);
    return buildLocalizationResult(
        allIntents, intent -> intentEvaluator.holds(intent, snapshot, constraintEval));
  }

  /**
   * Builds deterministic per-{@code (device, vrf)} triggers directly from a converged {@link
   * SymbolicSimulationResult} without running concrete Batfish IBDP, using the simulator's exact
   * unsatisfied violated intents and regressed intact intents as the violated partition.
   */
  @Nonnull
  public static LocalizationResult localizeFromSymbolicResult(
      @Nonnull List<NetworkIntent> allIntents,
      @Nonnull SymbolicSimulationResult symResult) {
    requireNonNull(allIntents, "allIntents");
    requireNonNull(symResult, "symResult");

    Set<NetworkIntent> violatedSet = new LinkedHashSet<>();
    violatedSet.addAll(symResult.getUnsatisfiedViolatedIntents());
    violatedSet.addAll(symResult.getRegressedIntactIntents());

    return buildLocalizationResult(allIntents, intent -> !violatedSet.contains(intent));
  }

  private static LocalizationResult buildLocalizationResult(
      List<NetworkIntent> allIntents, Predicate<NetworkIntent> holds) {
    List<NetworkIntent> intact = new ArrayList<>();
    List<NetworkIntent> violated = new ArrayList<>();
    TreeBasedTable<String, String, List<NetworkIntent>> groups = TreeBasedTable.create();
    for (NetworkIntent intent : allIntents) {
      if (holds.test(intent)) {
        intact.add(intent);
      } else {
        violated.add(intent);
        groups
            .row(intent.getDevice())
            .computeIfAbsent(intent.getVrf(), k -> new ArrayList<>())
            .add(intent);
      }
    }

    List<DeviceTrigger> triggers = new ArrayList<>();
    for (List<NetworkIntent> group : groups.values()) {
      triggers.add(new DeviceTrigger(group));
    }
    return new LocalizationResult(intact, violated, triggers);
  }

  /** Evaluates Cornetto {@link SpecPredicate}s on the default VRF. */
  @Nonnull
  public static LocalizationResult localize(
      @Nonnull BatfishSimulationAdapter.SimulationSnapshot snapshot,
      @Nonnull List<SpecPredicate> allSpecs) {
    return localize(snapshot, allSpecs, Configuration.DEFAULT_VRF_NAME);
  }

  /** Evaluates Cornetto {@link SpecPredicate}s on {@code vrf} by adapting them to intents. */
  @Nonnull
  public static LocalizationResult localize(
      @Nonnull BatfishSimulationAdapter.SimulationSnapshot snapshot,
      @Nonnull List<SpecPredicate> allSpecs,
      @Nonnull String vrf) {
    List<NetworkIntent> intents = new ArrayList<>(allSpecs.size());
    for (SpecPredicate sp : allSpecs) {
      intents.add(NetworkIntent.fromSpecPredicate(sp, vrf));
    }
    return localizeIntents(snapshot, intents, IntentEvaluator.DEFAULT);
  }

  /** Derives deterministic local goal constraints from a Cornetto {@link SpecPredicate}. */
  @Nonnull
  public static List<SymbolicConstraint> deriveLocalGoals(
      @Nonnull BatfishSimulationAdapter.SimulationSnapshot snapshot,
      @Nonnull String vrf,
      @Nonnull SpecPredicate pred) {
    requireNonNull(snapshot, "snapshot");
    return ImmutableList.copyOf(NetworkIntent.fromSpecPredicate(pred, vrf).getGoalConstraints());
  }

  private static List<SpecPredicate> extractSourcePredicates(List<NetworkIntent> intents) {
    List<SpecPredicate> specs = new ArrayList<>();
    for (NetworkIntent intent : intents) {
      if (intent.getSourcePredicate() != null) {
        specs.add(intent.getSourcePredicate());
      }
    }
    return ImmutableList.copyOf(specs);
  }
}
