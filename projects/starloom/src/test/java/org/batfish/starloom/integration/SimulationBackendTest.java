package org.batfish.starloom.integration;

import static org.batfish.starloom.fixtures.BgpFixtures.singleExportDenyTopology;
import static org.batfish.starloom.fixtures.BgpFixtures.twoFaultCascadingTopology;
import static org.batfish.starloom.fixtures.ImportExportFixtures.P;
import static org.batfish.starloom.fixtures.ImportExportFixtures.r1Base;
import static org.batfish.starloom.fixtures.ImportExportFixtures.r2Origin;
import static org.batfish.starloom.fixtures.IosFixtures.simulateConfigs;
import static org.hamcrest.MatcherAssert.assertThat;
import static org.hamcrest.Matchers.empty;
import static org.hamcrest.Matchers.equalTo;
import static org.hamcrest.Matchers.greaterThan;
import static org.hamcrest.Matchers.is;
import static org.hamcrest.Matchers.not;
import static org.hamcrest.Matchers.notNullValue;
import static org.hamcrest.Matchers.nullValue;
import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertNotNull;
import static org.junit.Assert.assertTrue;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableMap;
import java.io.IOException;
import java.util.List;
import java.util.concurrent.atomic.AtomicInteger;
import org.batfish.datamodel.Configuration;
import org.batfish.datamodel.Prefix;
import org.batfish.starloom.model.DeviceContract;
import org.batfish.starloom.model.NetworkIntent;
import org.batfish.starloom.model.SpecPredicate;
import org.batfish.starloom.model.StarLoomEdit;
import org.batfish.starloom.reactive.BgpPolicyRepairContributor;
import org.batfish.starloom.reactive.ContractSynthesizer.DerivationStep;
import org.batfish.starloom.reactive.SimulationBackend;
import org.batfish.starloom.reactive.SimulationBackend.SimulationMode;
import org.batfish.starloom.reactive.StarLoomEngine;
import org.batfish.starloom.reactive.StarLoomEngine.EngineConfig;
import org.batfish.starloom.reactive.StarLoomEngine.RepairSolution;
import org.batfish.starloom.reactive.StarLoomEngine.SearchMode;
import org.batfish.starloom.reactive.StarLoomEngine.StarLoomResult;
import org.batfish.starloom.reactive.TriggerLocalizer.IntentEvaluator;
import org.batfish.starloom.sim.BatfishSimulationAdapter.SimulationSnapshot;
import org.batfish.starloom.sim.PolicySliceInspector;
import org.junit.Test;

/** Backend selection, custom injection and simulation accounting across cascades. */
public final class SimulationBackendTest {
  private static final Prefix P1 = Prefix.parse("192.0.2.0/24");

  private static SpecPredicate reachR1P1() {
    return new SpecPredicate(
        SpecPredicate.Type.REACHABILITY,
        "r1",
        P1,
        null,
        null,
        SpecPredicate.SourceLabel.BROKEN_REMOVED);
  }

  @Test
  public void testDefaultModeIsSelectiveSymbolicWithZeroConcreteResimulations() throws IOException {
    EngineConfig defaults = EngineConfig.defaults();
    assertThat(defaults.getSimulationMode(), equalTo(SimulationMode.SELECTIVE_SYMBOLIC));

    SimulationSnapshot snap = singleExportDenyTopology();
    StarLoomResult result =
        StarLoomEngine.solvePredicates(snap, ImmutableList.of(reachR1P1()), defaults);

    assertThat(result.isSolved(), is(true));
    assertThat(result.getSimulationMode(), equalTo(SimulationMode.SELECTIVE_SYMBOLIC));
    assertThat(result.getSymbolicSimulationsRun(), greaterThan(0));
    assertThat(
        "Single-step Path B repair must require zero concrete Batfish re-simulations",
        result.getConcreteSimulationsRun(),
        equalTo(0));
    assertThat(result.getBestCost(), equalTo(2));

    RepairSolution best = result.getBestSolution();
    assertThat(best, is(notNullValue()));
    assertThat(best.getSimulationMode(), equalTo(SimulationMode.SELECTIVE_SYMBOLIC));
    assertThat(best.getRepairedSnapshot(), is(nullValue()));
    assertThat(best.getSymbolicResult(), is(notNullValue()));
    assertThat(best.getSymbolicResult().isFeasible(), is(true));
    assertThat(best.isDependencyGraphAcyclic(), is(true));
    assertThat(best.isContractsWitnessed(), is(true));
    assertThat(best.getContracts().values(), is(not(empty())));
    DeviceContract r1c =
        best.getContracts().get(DeviceContract.contractKey("r1", Configuration.DEFAULT_VRF_NAME));
    assertThat(r1c, is(notNullValue()));
    assertThat(r1c.getGuarantees(), is(not(empty())));
  }

  @Test
  public void testConcreteModePathAProducesConcreteWitnessAndZeroSymbolicRuns() throws IOException {
    SimulationSnapshot snap = singleExportDenyTopology();
    StarLoomResult result =
        StarLoomEngine.solvePredicates(
            snap,
            ImmutableList.of(reachR1P1()),
            EngineConfig.builder().setSimulationMode(SimulationMode.CONCRETE).build());

    assertThat(result.isSolved(), is(true));
    assertThat(result.getSimulationMode(), equalTo(SimulationMode.CONCRETE));
    assertThat(result.getSymbolicSimulationsRun(), equalTo(0));
    assertThat(result.getConcreteSimulationsRun(), greaterThan(0));
    assertThat(result.getBestCost(), equalTo(2));

    RepairSolution best = result.getBestSolution();
    assertThat(best, is(notNullValue()));
    assertThat(best.getSimulationMode(), equalTo(SimulationMode.CONCRETE));
    assertThat(best.getRepairedSnapshot(), is(notNullValue()));
    assertThat(best.getRepairedSnapshot().evaluatePredicate(reachR1P1()), is(true));
    assertThat(best.getSymbolicResult(), is(nullValue()));
    assertThat(best.isDependencyGraphAcyclic(), is(true));
    assertThat(best.isContractsWitnessed(), is(true));
  }

  @Test
  public void testHybridModePreservesSymbolicContractsAndConcreteWitness() throws IOException {
    SimulationSnapshot snap = singleExportDenyTopology();
    StarLoomResult result =
        StarLoomEngine.solvePredicates(
            snap,
            ImmutableList.of(reachR1P1()),
            EngineConfig.builder()
                .setSearchMode(SearchMode.FIRST_OPTIMAL)
                .setSimulationMode(SimulationMode.SYMBOLIC_THEN_CONCRETE)
                .build());

    assertThat(result.isSolved(), is(true));
    assertThat(result.getSimulationMode(), equalTo(SimulationMode.SYMBOLIC_THEN_CONCRETE));
    assertThat(result.getSymbolicSimulationsRun(), greaterThan(0));
    assertThat(result.getConcreteSimulationsRun(), greaterThan(0));
    assertThat(result.getBestCost(), equalTo(2));

    RepairSolution best = result.getBestSolution();
    assertThat(best, is(notNullValue()));
    assertThat(best.getSimulationMode(), equalTo(SimulationMode.SYMBOLIC_THEN_CONCRETE));
    assertThat(best.getSymbolicResult(), is(notNullValue()));
    assertThat(best.getRepairedSnapshot(), is(notNullValue()));
    assertThat(best.getRepairedSnapshot().evaluatePredicate(reachR1P1()), is(true));
    assertThat(best.isDependencyGraphAcyclic(), is(true));
    assertThat(best.isContractsWitnessed(), is(true));
  }

  @Test
  public void testCustomPluggableSimulationBackendSpiIsHonored() throws IOException {
    SimulationBackend delegate = SimulationBackend.forMode(SimulationMode.SELECTIVE_SYMBOLIC);
    AtomicInteger evalCalls = new AtomicInteger();
    SimulationBackend spyBackend =
        new SimulationBackend() {
          @Override
          public SimulationMode getMode() {
            return delegate.getMode();
          }

          @Override
          public EvaluationOutcome evaluate(
              SimulationSnapshot baseSnapshot,
              PolicySliceInspector baseInspector,
              List<NetworkIntent> allIntents,
              List<NetworkIntent> initiallyViolatedIntents,
              List<StarLoomEdit> normalizedEdits,
              List<DerivationStep> derivationSteps,
              IntentEvaluator intentEvaluator)
              throws IOException {
            evalCalls.incrementAndGet();
            return delegate.evaluate(
                baseSnapshot,
                baseInspector,
                allIntents,
                initiallyViolatedIntents,
                normalizedEdits,
                derivationSteps,
                intentEvaluator);
          }

          @Override
          public ExpansionState prepareExpansion(
              SimulationSnapshot baseSnapshot,
              List<NetworkIntent> allIntents,
              List<StarLoomEdit> normalizedEdits,
              EvaluationOutcome evaluation,
              IntentEvaluator intentEvaluator)
              throws IOException {
            return delegate.prepareExpansion(
                baseSnapshot, allIntents, normalizedEdits, evaluation, intentEvaluator);
          }
        };

    SimulationSnapshot snap = singleExportDenyTopology();
    StarLoomResult result =
        StarLoomEngine.solvePredicates(
            snap,
            ImmutableList.of(reachR1P1()),
            EngineConfig.builder()
                .setSearchMode(SearchMode.FIRST_OPTIMAL)
                .setSimulationBackend(spyBackend)
                .build());

    assertThat(result.isSolved(), is(true));
    assertThat(evalCalls.get(), greaterThan(0));
    assertThat(result.getBestCost(), equalTo(2));
  }

  @Test
  public void testCascadingMultiFaultExpansionParityAcrossAllThreeModes() throws IOException {
    SimulationSnapshot snap = twoFaultCascadingTopology();
    for (SimulationMode mode : SimulationMode.values()) {
      StarLoomResult result =
          StarLoomEngine.solvePredicates(
              snap,
              ImmutableList.of(reachR1P1()),
              EngineConfig.builder()
                  .setSearchMode(SearchMode.FIRST_OPTIMAL)
                  .setSimulationMode(mode)
                  .build());
      assertThat("mode " + mode + " must solve 2-fault chain", result.isSolved(), is(true));
      assertThat("mode " + mode + " optimal cost", result.getBestCost(), equalTo(6));
      assertThat(
          "mode " + mode + " proven optimal", result.isProvenOptimalInSearchSpace(), is(true));
      RepairSolution best = result.getBestSolution();
      assertThat(best, is(notNullValue()));
      assertThat(best.isDependencyGraphAcyclic(), is(true));
      assertThat(best.isContractsWitnessed(), is(true));
      DeviceContract r3c =
          best.getContracts().get(DeviceContract.contractKey("r3", Configuration.DEFAULT_VRF_NAME));
      assertThat(r3c, is(notNullValue()));
      assertThat(r3c.isModified(), is(true));
    }
  }

  private static NetworkIntent reachIntent(String device, Prefix prefix) {
    return NetworkIntent.fromSpecPredicate(
        new SpecPredicate(
            SpecPredicate.Type.REACHABILITY,
            device,
            prefix,
            null,
            null,
            SpecPredicate.SourceLabel.BROKEN_REMOVED));
  }

  @Test
  public void testM2PureSymbolicDepth2CascadeUsesZeroConcreteSimulations() throws IOException {
    // r2 blocks export of P (clause 10 deny), AND r1 blocks import of P (clause 10 deny).
    // Fixing export alone exposes the hidden import deny at depth 2.
    String r1Cfg =
        r1Base(
            "ip prefix-list PL_P seq 10 permit 203.0.113.0/24\n"
                + "route-map IN_R2 deny 10\n"
                + " match ip address prefix-list PL_P\n"
                + "!\n"
                + "route-map IN_R2 permit 20\n"
                + "!\n");
    SimulationSnapshot base = simulateConfigs(ImmutableMap.of("r1", r1Cfg, "r2", r2Origin(true)));

    StarLoomResult symRes =
        StarLoomEngine.solveIntents(
            base,
            ImmutableList.of(reachIntent("r1", P)),
            EngineConfig.builder()
                .setSimulationMode(SimulationMode.SELECTIVE_SYMBOLIC)
                .setSearchMode(SearchMode.FIRST_OPTIMAL)
                .setContributors(ImmutableList.of(new BgpPolicyRepairContributor()))
                .setMaxDepth(3)
                .setMaxCost(8)
                .build());

    assertTrue(symRes.isSolved());
    assertEquals(
        "Pure-symbolic depth-2 cascade must use 0 Batfish IBDP passes",
        0,
        symRes.getConcreteSimulationsRun());
    assertTrue(symRes.getSymbolicSimulationsRun() >= 2);
    RepairSolution best = symRes.getBestSolution();
    assertNotNull(best);
    assertEquals(4, best.getTotalCost());
    assertEquals(2, best.getNormalizedEdits().size());
    assertTrue(best.isDependencyGraphAcyclic());
    assertTrue(best.isContractsWitnessed());
    assertFalse(best.getContracts().isEmpty());

    // Parity check against Concrete Batfish backend.
    StarLoomResult concRes =
        StarLoomEngine.solveIntents(
            base,
            ImmutableList.of(reachIntent("r1", P)),
            EngineConfig.builder()
                .setSimulationMode(SimulationMode.CONCRETE)
                .setSearchMode(SearchMode.FIRST_OPTIMAL)
                .setContributors(ImmutableList.of(new BgpPolicyRepairContributor()))
                .setMaxDepth(3)
                .setMaxCost(8)
                .build());
    assertTrue(concRes.isSolved());
    assertEquals(concRes.getBestCost(), symRes.getBestCost());
  }
}
