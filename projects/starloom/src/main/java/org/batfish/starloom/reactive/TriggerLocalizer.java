package org.batfish.starloom.reactive;

import static java.util.Objects.requireNonNull;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableSortedSet;
import java.util.ArrayList;
import java.util.Collections;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.SortedSet;
import java.util.TreeMap;
import javax.annotation.Nonnull;
import org.batfish.datamodel.Configuration;
import org.batfish.datamodel.Prefix;
import org.batfish.starloom.model.NetworkIntent;
import org.batfish.starloom.model.SpecPredicate;
import org.batfish.starloom.model.SymbolicConstraint;
import org.batfish.starloom.sim.BatfishSimulationAdapter;
import org.batfish.starloom.sim.PolicySliceInspector;
import org.batfish.starloom.sym.SelectiveSymbolicSimulator.SymbolicSimulationResult;

/**
 * Stage 1 trigger localizer: partitions arbitrary {@link NetworkIntent}s (control-plane or
 * data-plane, across any VRF) into intact guardrails and violated intents, bundles co-affected
 * prefixes via {@code config <-> prefixes} indices, and collects initial per-device goals.
 *
 * <p>Intact intents never trigger outgoing reactive queries; they are attached as protection
 * guardrails so repairs avoid regressions on shared configuration objects.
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

  /** Initial localization unit for a single trigger {@code (device, vrf)} and its prefix bundle. */
  public static final class DeviceTrigger {
    @Nonnull private final String _device;
    @Nonnull private final String _vrf;
    @Nonnull private final ImmutableSortedSet<Prefix> _repairPrefixes;
    @Nonnull private final ImmutableSortedSet<Prefix> _protectedPrefixes;
    @Nonnull private final ImmutableList<NetworkIntent> _violatedIntents;
    @Nonnull private final ImmutableList<NetworkIntent> _protectedIntents;
    @Nonnull private final ImmutableSortedSet<SymbolicConstraint> _localGoals;
    @Nonnull private final ImmutableList<BatfishSimulationAdapter.ForwardingRow> _aclBlockedRows;

    DeviceTrigger(
        String device,
        String vrf,
        Set<Prefix> repairPrefixes,
        Set<Prefix> protectedPrefixes,
        List<NetworkIntent> violatedIntents,
        List<NetworkIntent> protectedIntents,
        Set<SymbolicConstraint> localGoals,
        List<BatfishSimulationAdapter.ForwardingRow> aclBlockedRows) {
      _device = requireNonNull(device, "device");
      _vrf = requireNonNull(vrf, "vrf");
      _repairPrefixes = ImmutableSortedSet.copyOf(repairPrefixes);
      _protectedPrefixes = ImmutableSortedSet.copyOf(protectedPrefixes);
      _violatedIntents = ImmutableList.copyOf(violatedIntents);
      _protectedIntents = ImmutableList.copyOf(protectedIntents);
      _localGoals = ImmutableSortedSet.copyOf(localGoals);
      _aclBlockedRows = ImmutableList.copyOf(aclBlockedRows);
    }

    @Nonnull
    public String getDevice() {
      return _device;
    }

    @Nonnull
    public String getVrf() {
      return _vrf;
    }

    @Nonnull
    public SortedSet<Prefix> getRepairPrefixes() {
      return _repairPrefixes;
    }

    /** Intact prefixes coupled via shared policy objects (disjoint from {@code repairPrefixes}). */
    @Nonnull
    public SortedSet<Prefix> getProtectedPrefixes() {
      return _protectedPrefixes;
    }

    @Nonnull
    public List<NetworkIntent> getViolatedIntents() {
      return _violatedIntents;
    }

    @Nonnull
    public List<NetworkIntent> getProtectedIntents() {
      return _protectedIntents;
    }

    /** Convenience view returning underlying Cornetto predicates among violated intents. */
    @Nonnull
    public List<SpecPredicate> getViolatedSpecs() {
      return extractSourcePredicates(_violatedIntents);
    }

    /** Convenience view returning underlying Cornetto predicates among protected intents. */
    @Nonnull
    public List<SpecPredicate> getProtectedSpecs() {
      return extractSourcePredicates(_protectedIntents);
    }

    @Nonnull
    public SortedSet<SymbolicConstraint> getLocalGoals() {
      return _localGoals;
    }

    @Nonnull
    public List<BatfishSimulationAdapter.ForwardingRow> getAclBlockedRows() {
      return _aclBlockedRows;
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
      @Nonnull PolicySliceInspector inspector,
      @Nonnull List<NetworkIntent> allIntents) {
    return localizeIntents(snapshot, inspector, allIntents, IntentEvaluator.DEFAULT);
  }

  /**
   * Evaluates arbitrary {@link NetworkIntent}s across any VRFs using a pluggable {@link
   * IntentEvaluator} and builds deterministic per-{@code (device, vrf)} triggers.
   */
  @Nonnull
  public static LocalizationResult localizeIntents(
      @Nonnull BatfishSimulationAdapter.SimulationSnapshot snapshot,
      @Nonnull PolicySliceInspector inspector,
      @Nonnull List<NetworkIntent> allIntents,
      @Nonnull IntentEvaluator intentEvaluator) {
    requireNonNull(snapshot, "snapshot");
    requireNonNull(inspector, "inspector");
    requireNonNull(allIntents, "allIntents");
    requireNonNull(intentEvaluator, "intentEvaluator");

    ConstraintEvaluator constraintEval = new ConstraintEvaluator(snapshot);
    List<NetworkIntent> intact = new ArrayList<>();
    List<NetworkIntent> violated = new ArrayList<>();
    for (NetworkIntent intent : allIntents) {
      if (intentEvaluator.holds(intent, snapshot, constraintEval)) {
        intact.add(intent);
      } else {
        violated.add(intent);
      }
    }
    return buildLocalizationResult(inspector, intact, violated);
  }

  /**
   * Builds deterministic per-{@code (device, vrf)} triggers directly from a converged {@link
   * SymbolicSimulationResult} without running concrete Batfish IBDP, using the simulator's exact
   * unsatisfied violated intents and regressed intact intents as the violated partition.
   */
  @Nonnull
  public static LocalizationResult localizeFromSymbolicResult(
      @Nonnull PolicySliceInspector symbolicInspector,
      @Nonnull List<NetworkIntent> allIntents,
      @Nonnull SymbolicSimulationResult symResult) {
    requireNonNull(symbolicInspector, "symbolicInspector");
    requireNonNull(allIntents, "allIntents");
    requireNonNull(symResult, "symResult");

    Set<NetworkIntent> violatedSet = new LinkedHashSet<>();
    violatedSet.addAll(symResult.getUnsatisfiedViolatedIntents());
    violatedSet.addAll(symResult.getRegressedIntactIntents());

    List<NetworkIntent> intact = new ArrayList<>();
    List<NetworkIntent> violated = new ArrayList<>();
    for (NetworkIntent intent : allIntents) {
      if (violatedSet.contains(intent)) {
        violated.add(intent);
      } else {
        intact.add(intent);
      }
    }
    return buildLocalizationResult(symbolicInspector, intact, violated);
  }

  private static LocalizationResult buildLocalizationResult(
      PolicySliceInspector inspector, List<NetworkIntent> intact, List<NetworkIntent> violated) {
    if (violated.isEmpty()) {
      return new LocalizationResult(intact, violated, Collections.emptyList());
    }

    // Group violated intents deterministically by (device, vrf).
    Map<String, List<NetworkIntent>> violatedByDevVrf = new TreeMap<>();
    for (NetworkIntent intent : violated) {
      String key = intent.getDevice() + "|" + intent.getVrf();
      violatedByDevVrf.computeIfAbsent(key, k -> new ArrayList<>()).add(intent);
    }

    // Index intact intents by (vrf, memberPrefix) for guardrail bundling.
    Map<String, Map<Prefix, List<NetworkIntent>>> intactByVrfAndPrefix = new LinkedHashMap<>();
    for (NetworkIntent intent : intact) {
      Map<Prefix, List<NetworkIntent>> byPfx =
          intactByVrfAndPrefix.computeIfAbsent(intent.getVrf(), k -> new LinkedHashMap<>());
      for (Prefix p : intent.getTarget().getMembers()) {
        byPfx.computeIfAbsent(p, k -> new ArrayList<>()).add(intent);
      }
    }

    List<DeviceTrigger> triggers = new ArrayList<>();
    for (List<NetworkIntent> group : violatedByDevVrf.values()) {
      String device = group.get(0).getDevice();
      String vrf = group.get(0).getVrf();

      Set<Prefix> repairPrefixes = new LinkedHashSet<>();
      Set<SymbolicConstraint> goals = new LinkedHashSet<>();
      List<BatfishSimulationAdapter.ForwardingRow> aclBlocked = new ArrayList<>();

      for (NetworkIntent intent : group) {
        goals.addAll(intent.getGoalConstraints());
        for (Prefix member : intent.getTarget().getMembers()) {
          if (repairPrefixes.add(member)) {
            for (BatfishSimulationAdapter.ForwardingRow row :
                inspector.getAclBlockedRows(device, member)) {
              if (vrf.equals(row.getVrf())) {
                aclBlocked.add(row);
              }
            }
          }
        }
      }

      // Bundle intact prefixes sharing any policy object with this trigger's repair prefixes.
      Map<Prefix, List<NetworkIntent>> vrfIntactByPrefix =
          intactByVrfAndPrefix.getOrDefault(vrf, Collections.emptyMap());
      Set<Prefix> protectedPrefixes = new LinkedHashSet<>();
      for (Prefix rp : repairPrefixes) {
        for (String cfgKey : inspector.getConfigsForPrefix(rp)) {
          for (Prefix sibling : inspector.getPrefixesForConfig(cfgKey)) {
            if (!repairPrefixes.contains(sibling) && vrfIntactByPrefix.containsKey(sibling)) {
              protectedPrefixes.add(sibling);
            }
          }
        }
      }

      Set<NetworkIntent> protectedIntentSet = new LinkedHashSet<>();
      for (Prefix pp : protectedPrefixes) {
        protectedIntentSet.addAll(vrfIntactByPrefix.getOrDefault(pp, Collections.emptyList()));
      }
      // Protect intact intents on the same (device, vrf) without polluting repairPrefixes.
      for (NetworkIntent intent : intact) {
        if (device.equals(intent.getDevice()) && vrf.equals(intent.getVrf())) {
          protectedIntentSet.add(intent);
          for (Prefix p : intent.getTarget().getMembers()) {
            if (!repairPrefixes.contains(p)) {
              protectedPrefixes.add(p);
            }
          }
        }
      }

      triggers.add(
          new DeviceTrigger(
              device,
              vrf,
              repairPrefixes,
              protectedPrefixes,
              group,
              new ArrayList<>(protectedIntentSet),
              goals,
              aclBlocked));
    }

    return new LocalizationResult(intact, violated, triggers);
  }

  /** Evaluates Cornetto {@link SpecPredicate}s on the default VRF. */
  @Nonnull
  public static LocalizationResult localize(
      @Nonnull BatfishSimulationAdapter.SimulationSnapshot snapshot,
      @Nonnull PolicySliceInspector inspector,
      @Nonnull List<SpecPredicate> allSpecs) {
    return localize(snapshot, inspector, allSpecs, Configuration.DEFAULT_VRF_NAME);
  }

  /** Evaluates Cornetto {@link SpecPredicate}s on {@code vrf} by adapting them to intents. */
  @Nonnull
  public static LocalizationResult localize(
      @Nonnull BatfishSimulationAdapter.SimulationSnapshot snapshot,
      @Nonnull PolicySliceInspector inspector,
      @Nonnull List<SpecPredicate> allSpecs,
      @Nonnull String vrf) {
    List<NetworkIntent> intents = new ArrayList<>(allSpecs.size());
    for (SpecPredicate sp : allSpecs) {
      intents.add(NetworkIntent.fromSpecPredicate(sp, vrf));
    }
    return localizeIntents(snapshot, inspector, intents, IntentEvaluator.DEFAULT);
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
