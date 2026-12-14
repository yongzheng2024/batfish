package org.batfish.starloom.reactive;

import static java.util.Objects.requireNonNull;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableSortedMap;
import com.google.common.collect.ImmutableSortedSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.SortedMap;
import java.util.SortedSet;
import java.util.TreeMap;
import javax.annotation.Nonnull;
import javax.annotation.Nullable;
import org.batfish.datamodel.CommunityList;
import org.batfish.datamodel.Configuration;
import org.batfish.datamodel.bgp.community.StandardCommunity;
import org.batfish.starloom.edit.PolicyEditApplier.ClauseView;
import org.batfish.starloom.model.DeviceContract;
import org.batfish.starloom.model.NetworkIntent;
import org.batfish.starloom.model.ReactiveMessage.Option;
import org.batfish.starloom.model.StarLoomEdit;
import org.batfish.starloom.refine.BidirectionalContractRefiner;
import org.batfish.starloom.refine.BidirectionalContractRefiner.RefinementResult;
import org.batfish.starloom.refine.BidirectionalContractRefiner.SymbolicSimulationTrace;
import org.batfish.starloom.refine.CommunityPathConditionExtractor;
import org.batfish.starloom.refine.ConcreteTraceAdapter;
import org.batfish.starloom.refine.DifferenceLogicProver;
import org.batfish.starloom.sim.BatfishSimulationAdapter.SimulationSnapshot;
import org.batfish.starloom.sim.PolicySliceInspector;
import org.batfish.starloom.sim.PolicySliceInspector.ClauseTrace;

/**
 * Facade bridging concrete Batfish snapshots (Path A) and legacy callers onto StarLoom's unified
 * Pillar 3 package ({@link BidirectionalContractRefiner}, {@link DifferenceLogicProver}, and {@link
 * CommunityPathConditionExtractor}).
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
     * Maps each modified physical configuration object shared across two or more 2-stage consumer
     * slices ({@code consumerDevice|vrf}) to the sorted set of overlapping consumer slice keys.
     */
    @Nonnull
    public SortedMap<String, SortedSet<String>> getSharedObjectSliceOverlaps() {
      return _sharedObjectSliceOverlaps;
    }
  }

  private ContractSynthesizer() {}

  /**
   * Synthesizes and witness-checks per-device symbolic {@link DeviceContract}s for a verified
   * concrete snapshot by adapting it to a {@link SymbolicSimulationTrace} and delegating to the
   * unified Pillar 3 {@link BidirectionalContractRefiner}.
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

    SymbolicSimulationTrace trace =
        ConcreteTraceAdapter.fromConcreteSnapshot(
            repairedSnapshot,
            repairedInspector,
            allIntents,
            initiallyViolatedIntents,
            appliedEdits,
            derivationSteps);
    RefinementResult refined = BidirectionalContractRefiner.refine(trace);

    ConstraintEvaluator eval = new ConstraintEvaluator(repairedSnapshot);
    List<String> witnessErrors = DifferenceLogicProver.verifyContracts(refined.contracts, eval);
    List<String> cycleErrors =
        DifferenceLogicProver.verifyDependencyGraphAcyclic(refined.contracts);
    boolean acyclic = cycleErrors.isEmpty();
    witnessErrors.addAll(cycleErrors);
    return new SynthesisResult(
        refined.contracts,
        witnessErrors.isEmpty(),
        acyclic,
        witnessErrors,
        refined.sharedObjectOverlaps);
  }

  /** Delegates to {@link CommunityPathConditionExtractor#extractTriggeringCommunitiesToExclude}. */
  @Nonnull
  public static SortedSet<StandardCommunity> extractTriggeringCommunitiesToExclude(
      @Nullable CommunityList cl,
      @Nonnull Set<StandardCommunity> presentComms,
      @Nullable Set<StandardCommunity> extraEntries) {
    return CommunityPathConditionExtractor.extractTriggeringCommunitiesToExclude(
        cl, presentComms, extraEntries);
  }

  /** Delegates to {@link CommunityPathConditionExtractor#extractNegativeBypassedCommunities}. */
  @Nonnull
  public static SortedSet<StandardCommunity> extractNegativeBypassedCommunities(
      @Nonnull Configuration ownerCfg,
      @Nonnull ClauseTrace trace,
      @Nonnull Set<StandardCommunity> inputComms) {
    return CommunityPathConditionExtractor.extractNegativeBypassedCommunities(
        ownerCfg, trace, inputComms);
  }

  /** Delegates to {@link CommunityPathConditionExtractor#hasSameRouteMutations}. */
  public static boolean hasSameRouteMutations(ClauseView a, ClauseView b) {
    return CommunityPathConditionExtractor.hasSameRouteMutations(a, b);
  }

  /** Delegates to {@link CommunityPathConditionExtractor#clauseStripsCommunity}. */
  public static boolean clauseStripsCommunity(
      @Nullable Configuration ownerCfg, @Nullable ClauseView clause, StandardCommunity comm) {
    return CommunityPathConditionExtractor.clauseStripsCommunity(ownerCfg, clause, comm);
  }

  /** Delegates to {@link DifferenceLogicProver#verifyContracts}. */
  public static List<String> verifyContracts(
      @Nonnull Map<String, DeviceContract> contracts, @Nonnull ConstraintEvaluator eval) {
    return DifferenceLogicProver.verifyContracts(contracts, eval);
  }

  /** Delegates to {@link DifferenceLogicProver#verifyCompositionalDischarge}. */
  @Nonnull
  public static List<String> verifyCompositionalDischarge(
      @Nonnull Map<String, DeviceContract> contracts) {
    return DifferenceLogicProver.verifyCompositionalDischarge(contracts);
  }

  /** Delegates to {@link DifferenceLogicProver#verifyDependencyGraphAcyclic}. */
  @Nonnull
  public static List<String> verifyDependencyGraphAcyclic(
      @Nonnull Map<String, DeviceContract> contracts) {
    return DifferenceLogicProver.verifyDependencyGraphAcyclic(contracts);
  }
}
