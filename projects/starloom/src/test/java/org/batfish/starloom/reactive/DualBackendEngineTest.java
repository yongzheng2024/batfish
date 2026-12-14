package org.batfish.starloom.reactive;

import static org.hamcrest.MatcherAssert.assertThat;
import static org.hamcrest.Matchers.empty;
import static org.hamcrest.Matchers.equalTo;
import static org.hamcrest.Matchers.greaterThan;
import static org.hamcrest.Matchers.is;
import static org.hamcrest.Matchers.lessThanOrEqualTo;
import static org.hamcrest.Matchers.not;
import static org.hamcrest.Matchers.notNullValue;
import static org.hamcrest.Matchers.nullValue;
import static org.junit.Assume.assumeTrue;

import com.google.common.collect.ImmutableList;
import java.io.IOException;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.Paths;
import java.util.List;
import java.util.concurrent.atomic.AtomicInteger;
import org.batfish.datamodel.Configuration;
import org.batfish.datamodel.Prefix;
import org.batfish.starloom.model.DeviceContract;
import org.batfish.starloom.model.NetworkIntent;
import org.batfish.starloom.model.SpecPredicate;
import org.batfish.starloom.model.StarLoomEdit;
import org.batfish.starloom.reactive.ContractSynthesizer.DerivationStep;
import org.batfish.starloom.reactive.SimulationBackend.SimulationMode;
import org.batfish.starloom.reactive.StarLoomEngine.EngineConfig;
import org.batfish.starloom.reactive.StarLoomEngine.RepairSolution;
import org.batfish.starloom.reactive.StarLoomEngine.SearchMode;
import org.batfish.starloom.reactive.StarLoomEngine.StarLoomResult;
import org.batfish.starloom.reactive.TriggerLocalizer.IntentEvaluator;
import org.batfish.starloom.sim.BatfishSimulationAdapter;
import org.batfish.starloom.sim.BatfishSimulationAdapter.SimulationSnapshot;
import org.batfish.starloom.sim.PolicySliceInspector;
import org.junit.Rule;
import org.junit.Test;
import org.junit.rules.TemporaryFolder;

/**
 * Verifies the modular {@link SimulationBackend} architecture of {@link StarLoomEngine} across Path
 * B ({@link SimulationMode#SELECTIVE_SYMBOLIC}, default), Path A ({@link SimulationMode#CONCRETE}),
 * hybrid ({@link SimulationMode#SYMBOLIC_THEN_CONCRETE}), and custom backend injection.
 */
public final class DualBackendEngineTest {

  private static final Prefix P1 = Prefix.parse("192.0.2.0/24");
  private static final String DEFAULT_CORNETTO_DIR =
      "/home/deza/codes/codex/netx/benchmarks/cornetto/cornetto-benchmark/main_dataset";
  private static final Path CORNETTO_MAIN =
      Paths.get(System.getenv().getOrDefault("CORNETTO_DATASET_DIR", DEFAULT_CORNETTO_DIR));

  @Rule public TemporaryFolder _folder = new TemporaryFolder();

  private SimulationSnapshot simulate(String... nameAndBody) throws IOException {
    Path dir = _folder.newFolder().toPath();
    for (int i = 0; i < nameAndBody.length; i += 2) {
      String name = nameAndBody[i];
      String body = "hostname " + name + "\n!\n" + nameAndBody[i + 1];
      Files.write(dir.resolve(name + ".cfg"), body.getBytes(StandardCharsets.UTF_8));
    }
    return BatfishSimulationAdapter.simulateFromConfigsDir(dir);
  }

  private SimulationSnapshot singleExportDenyTopology() throws IOException {
    String r1 =
        "interface GigabitEthernet0/0\n ip address 10.0.12.1 255.255.255.252\n!\n"
            + "router bgp 100\n bgp router-id 1.1.1.1\n neighbor 10.0.12.2 remote-as 200\n!\n";
    String r2 =
        "interface GigabitEthernet0/0\n ip address 10.0.12.2 255.255.255.252\n!\n"
            + "interface Loopback0\n ip address 192.0.2.1 255.255.255.0\n!\n"
            + "ip prefix-list PL_P1 permit 192.0.2.0/24\n"
            + "route-map OUT2 deny 10\n match ip address prefix-list PL_P1\n!\n"
            + "route-map OUT2 permit 20\n!\n"
            + "router bgp 200\n bgp router-id 2.2.2.2\n"
            + " network 192.0.2.0 mask 255.255.255.0\n"
            + " neighbor 10.0.12.1 remote-as 100\n neighbor 10.0.12.1 route-map OUT2 out\n!\n";
    return simulate("r1", r1, "r2", r2);
  }

  private SimulationSnapshot twoFaultCascadingTopology() throws IOException {
    String r1 =
        "interface GigabitEthernet0/0\n ip address 10.0.12.1 255.255.255.252\n!\n"
            + "router bgp 100\n bgp router-id 1.1.1.1\n neighbor 10.0.12.2 remote-as 200\n!\n";
    String r2 =
        "interface GigabitEthernet0/0\n ip address 10.0.12.2 255.255.255.252\n!\n"
            + "interface GigabitEthernet0/1\n ip address 10.0.23.1 255.255.255.252\n!\n"
            + "router bgp 200\n bgp router-id 2.2.2.2\n"
            + " neighbor 10.0.12.1 remote-as 100\n neighbor 10.0.23.2 remote-as 300\n!\n";
    String r3 =
        "interface GigabitEthernet0/0\n ip address 10.0.23.2 255.255.255.252\n!\n"
            + "interface Loopback0\n ip address 192.0.2.1 255.255.255.0\n!\n"
            + "ip prefix-list PL_P1 permit 192.0.2.0/24\n"
            + "route-map OUT3 deny 10\n match ip address prefix-list PL_P1\n!\n"
            + "route-map OUT3 permit 20\n!\n"
            + "router bgp 300\n bgp router-id 3.3.3.3\n"
            + " neighbor 10.0.23.1 remote-as 200\n neighbor 10.0.23.1 route-map OUT3 out\n!\n";
    return simulate("r1", r1, "r2", r2, "r3", r3);
  }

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

  @Test
  public void testDualBackendCornettoBenchmarks302To306Parity() throws IOException {
    assumeTrue("Cornetto main_dataset must exist locally", Files.isDirectory(CORNETTO_MAIN));

    String[] scenarios = {
      "scenario-302", "scenario-303", "scenario-304", "scenario-305", "scenario-306"
    };
    int[] expectedCosts = {6, 4, 2, 4, 6};

    for (int i = 0; i < scenarios.length; i++) {
      String scenario = scenarios[i];
      Path scenarioDir = CORNETTO_MAIN.resolve(scenario);
      List<SpecPredicate> specs =
          SpecPredicate.loadCornettoCsv(
              scenarioDir.resolve("specifications/specifications_100pct.csv"));
      SimulationSnapshot base =
          BatfishSimulationAdapter.simulateFromConfigsDir(
              scenarioDir.resolve("final_configs/configs"));

      StarLoomResult pathB =
          StarLoomEngine.solvePredicates(
              base,
              specs,
              EngineConfig.builder()
                  .setSearchMode(SearchMode.FIRST_OPTIMAL)
                  .setMaxCost(10)
                  .build());
      StarLoomResult pathA =
          StarLoomEngine.solvePredicates(
              base,
              specs,
              EngineConfig.builder()
                  .setSearchMode(SearchMode.FIRST_OPTIMAL)
                  .setSimulationMode(SimulationMode.CONCRETE)
                  .setMaxCost(10)
                  .build());

      assertThat(scenario + " Path B solved", pathB.isSolved(), is(true));
      assertThat(scenario + " Path A solved", pathA.isSolved(), is(true));
      assertThat(scenario + " Path B cost", pathB.getBestCost(), equalTo(expectedCosts[i]));
      assertThat(scenario + " Path A cost", pathA.getBestCost(), equalTo(expectedCosts[i]));
      assertThat(
          scenario + " Path B mode",
          pathB.getSimulationMode(),
          equalTo(SimulationMode.SELECTIVE_SYMBOLIC));
      assertThat(
          scenario + " Path A mode", pathA.getSimulationMode(), equalTo(SimulationMode.CONCRETE));
      assertThat(
          scenario + " Path B symbolic runs", pathB.getSymbolicSimulationsRun(), greaterThan(0));
      assertThat(scenario + " Path A symbolic runs", pathA.getSymbolicSimulationsRun(), equalTo(0));
      assertThat(
          scenario + " Path B must run no more concrete Batfish simulations than Path A",
          pathB.getConcreteSimulationsRun(),
          lessThanOrEqualTo(pathA.getConcreteSimulationsRun()));
      assertThat(
          scenario + " Path B acyclic",
          pathB.getBestSolution().isDependencyGraphAcyclic(),
          is(true));
      assertThat(
          scenario + " Path A acyclic",
          pathA.getBestSolution().isDependencyGraphAcyclic(),
          is(true));
    }
  }
}
