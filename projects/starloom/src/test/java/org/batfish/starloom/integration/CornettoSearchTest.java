package org.batfish.starloom.integration;

import static org.batfish.starloom.fixtures.ConcreteReplay.witness;
import static org.batfish.starloom.fixtures.CornettoScenario.CORNETTO_MAIN;
import static org.hamcrest.MatcherAssert.assertThat;
import static org.hamcrest.Matchers.empty;
import static org.hamcrest.Matchers.equalTo;
import static org.hamcrest.Matchers.greaterThan;
import static org.hamcrest.Matchers.greaterThanOrEqualTo;
import static org.hamcrest.Matchers.hasItem;
import static org.hamcrest.Matchers.is;
import static org.hamcrest.Matchers.lessThanOrEqualTo;
import static org.hamcrest.Matchers.not;
import static org.hamcrest.Matchers.notNullValue;
import static org.junit.Assume.assumeTrue;

import java.io.IOException;
import java.nio.file.Files;
import java.util.List;
import java.util.Set;
import java.util.stream.Collectors;
import org.batfish.datamodel.Configuration;
import org.batfish.datamodel.Prefix;
import org.batfish.datamodel.bgp.community.StandardCommunity;
import org.batfish.starloom.fixtures.CornettoScenario;
import org.batfish.starloom.model.DeviceContract;
import org.batfish.starloom.model.PrefixTarget;
import org.batfish.starloom.model.SpecPredicate;
import org.batfish.starloom.model.SymbolicConstraint;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintOp;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintValue;
import org.batfish.starloom.model.SymbolicConstraint.ObservationPoint;
import org.batfish.starloom.model.SymbolicConstraint.RouteField;
import org.batfish.starloom.reactive.ConstraintEvaluator;
import org.batfish.starloom.reactive.ContractSynthesizer;
import org.batfish.starloom.reactive.SimulationBackend.SimulationMode;
import org.batfish.starloom.reactive.StarLoomEngine.EngineConfig;
import org.batfish.starloom.reactive.StarLoomEngine.RepairSolution;
import org.batfish.starloom.reactive.StarLoomEngine.SearchMode;
import org.batfish.starloom.reactive.StarLoomEngine.StarLoomResult;
import org.batfish.starloom.sim.BatfishSimulationAdapter.SimulationSnapshot;
import org.junit.Test;

/** Backend costs, concrete witnesses and contract proofs on the five repair benchmarks. */
public final class CornettoSearchTest {
  private static final String VRF = Configuration.DEFAULT_VRF_NAME;
  private static final StandardCommunity COMM_400_100 = StandardCommunity.of(400, 100);

  @Test
  public void testCornetto302To306DefaultPathBPassesVerifyContractsAndNegativeGuard()
      throws IOException {
    assumeTrue("Cornetto main_dataset must exist locally", Files.isDirectory(CORNETTO_MAIN));

    String[] scenarios = {
      "scenario-302", "scenario-303", "scenario-304", "scenario-305", "scenario-306"
    };
    int[] expectedCosts = {6, 4, 2, 4, 6};

    for (int i = 0; i < scenarios.length; i++) {
      String scenario = scenarios[i];
      CornettoScenario inputs = CornettoScenario.load(scenario);
      SimulationSnapshot base = inputs.getBaseline();
      StarLoomResult result = inputs.firstOptimal();
      assertThat(
          scenario
              + " solved (reason="
              + result.getTerminationReason()
              + ", sims="
              + result.getSimulationsRun()
              + ")",
          result.isSolved(),
          is(true));
      assertThat(scenario + " cost", result.getBestCost(), equalTo(expectedCosts[i]));

      RepairSolution sol = result.getBestSolution();
      assertThat(sol, is(notNullValue()));
      SimulationSnapshot witness = witness(base, sol);
      List<String> verifyErrors =
          ContractSynthesizer.verifyContracts(sol.getContracts(), new ConstraintEvaluator(witness));
      assertThat(
          scenario + " independent verifyContracts must have 0 errors", verifyErrors, is(empty()));
      assertThat(
          scenario + " compositional discharge must have 0 errors",
          ContractSynthesizer.verifyCompositionalDischarge(sol.getContracts()),
          is(empty()));
      assertThat(
          scenario + " dependency DAG must be strictly acyclic",
          ContractSynthesizer.verifyDependencyGraphAcyclic(sol.getContracts()),
          is(empty()));

      if ("scenario-302".equals(scenario)) {
        Prefix p203 = Prefix.parse("203.0.113.0/24");
        Prefix p198 = Prefix.parse("198.51.100.0/24");
        DeviceContract r1c = sol.getContracts().get(DeviceContract.contractKey("r1", VRF));
        DeviceContract r2c = sol.getContracts().get(DeviceContract.contractKey("r2", VRF));
        DeviceContract r3c = sol.getContracts().get(DeviceContract.contractKey("r3", VRF));
        assertThat(r1c, is(notNullValue()));
        assertThat(r2c, is(notNullValue()));
        assertThat(r3c, is(notNullValue()));

        // 1. Negative bypassed-clause community guard on r3 (blocks clause 10 shadowing).
        SymbolicConstraint r2Lacks400 =
            new SymbolicConstraint(
                ObservationPoint.bestRoute(
                    VRF, "r2", PrefixTarget.of(p203), RouteField.COMMUNITIES),
                ConstraintOp.NOT_CONTAINS,
                ConstraintValue.ofCommunity(COMM_400_100));
        assertThat(
            "scenario-302 r3 must emit negative community guard 400:100 NOT_CONTAINS",
            r3c.getAssumptions().contains(r2Lacks400),
            is(true));

        // 2. Symbolic affine transfer on r1 (r1.AS_PATH_LEN == r2.AS_PATH_LEN + 1) with NO
        // constant over-pinning of AS_PATH_LEN on shared root r2!
        SymbolicConstraint r1AffineAs =
            new SymbolicConstraint(
                ObservationPoint.bestRoute(
                    VRF, "r1", PrefixTarget.of(p203), RouteField.AS_PATH_LEN),
                ConstraintOp.EQ,
                ConstraintValue.relativeRef(
                    ObservationPoint.bestRoute(
                        VRF, "r2", PrefixTarget.of(p203), RouteField.AS_PATH_LEN),
                    1L));
        assertThat(
            "scenario-302 r1 must emit symbolic affine transfer r1.AS_PATH_LEN == r2.AS_PATH_LEN+1",
            r1c.getGuarantees().contains(r1AffineAs),
            is(true));
        boolean r2PinnedAsPath =
            r2c.getGuarantees().stream()
                .anyMatch(
                    g ->
                        g.getLhs().getField() == RouteField.AS_PATH_LEN
                            && g.getLhs().getTarget().contains(p203)
                            && g.getRhs().getKind() == ConstraintValue.Kind.LONG);
        assertThat(
            "scenario-302 shared root r2 must stay symbolic (NOT over-pinned to AS_PATH_LEN == 1)",
            r2PinnedAsPath,
            is(false));

        // 3. Explicit DENY positive community guard on r3 for intact waypoint prefix 198.51.100/24
        // (R1_OUT_TO_R3 deny 10 match community 400100).
        SymbolicConstraint r1Has400For198 =
            new SymbolicConstraint(
                ObservationPoint.bestRoute(
                    VRF, "r1", PrefixTarget.of(p198), RouteField.COMMUNITIES),
                ConstraintOp.CONTAINS,
                ConstraintValue.ofCommunity(COMM_400_100));
        assertThat(
            "scenario-302 r3 must emit explicit DENY positive guard 400:100 CONTAINS on r1",
            r3c.getAssumptions().contains(r1Has400For198),
            is(true));

        // 4. Path A parity check on scenario-302: Path A must also keep shared root r2 symbolic,
        // emit r1.AS_PATH_LEN == r2.AS_PATH_LEN + 1, and pass full Difference Logic discharge.
        StarLoomResult pathARes =
            inputs.solve(
                EngineConfig.builder()
                    .setSearchMode(SearchMode.FIRST_OPTIMAL)
                    .setSimulationMode(SimulationMode.CONCRETE)
                    .setMaxCost(10)
                    .build());
        assertThat("Path A scenario-302 must solve", pathARes.isSolved(), is(true));
        RepairSolution pathASol = pathARes.getBestSolution();
        assertThat(pathASol, is(notNullValue()));
        SimulationSnapshot pathAWitness = witness(base, pathASol);
        assertThat(
            "Path A scenario-302 verifyContracts",
            ContractSynthesizer.verifyContracts(
                pathASol.getContracts(), new ConstraintEvaluator(pathAWitness)),
            is(empty()));
        DeviceContract pathAR1 = pathASol.getContracts().get(DeviceContract.contractKey("r1", VRF));
        DeviceContract pathAR2 = pathASol.getContracts().get(DeviceContract.contractKey("r2", VRF));
        DeviceContract pathAR3 = pathASol.getContracts().get(DeviceContract.contractKey("r3", VRF));
        assertThat(pathAR1, is(notNullValue()));
        assertThat(pathAR2, is(notNullValue()));
        assertThat(pathAR3, is(notNullValue()));
        assertThat(
            "Path A r1 must emit symbolic affine transfer r1.AS_PATH_LEN == r2.AS_PATH_LEN + 1",
            pathAR1.getGuarantees().contains(r1AffineAs),
            is(true));
        boolean pathAR2Pinned =
            pathAR2.getGuarantees().stream()
                .anyMatch(
                    g ->
                        g.getLhs().getField() == RouteField.AS_PATH_LEN
                            && g.getLhs().getTarget().contains(p203)
                            && g.getRhs().getKind() == ConstraintValue.Kind.LONG);
        assertThat(
            "Path A shared root r2 must stay symbolic (NOT over-pinned)", pathAR2Pinned, is(false));
        assertThat(
            "Path A r3 must emit explicit DENY positive guard 400:100 CONTAINS on r1",
            pathAR3.getAssumptions().contains(r1Has400For198),
            is(true));
      }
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
      CornettoScenario inputs = CornettoScenario.load(scenario);
      StarLoomResult pathB = inputs.firstOptimal();
      StarLoomResult pathA =
          inputs.solve(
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

  @Test
  public void testCornettoBenchmarks302To306EndToEnd() throws IOException {
    assumeTrue("Cornetto main_dataset must exist locally", Files.isDirectory(CORNETTO_MAIN));

    // scenario-302: missing origination + shadowing deny (cost 6, 71/71)
    CornettoScenario s302 = CornettoScenario.load("scenario-302");
    assertCornettoScenario(s302, s302.firstOptimal(), 6, 1);

    // scenario-303: over-restrictive export / missing permit (cost 4, 69/69)
    CornettoScenario s303 = CornettoScenario.load("scenario-303");
    assertCornettoScenario(s303, s303.firstOptimal(), 4, 1);

    // scenario-304: dual-point prepend + 9 prefixes (cost 2, >= 2 optimal families, 131/131)
    CornettoScenario s304 = CornettoScenario.load("scenario-304");
    StarLoomResult r304 =
        assertCornettoScenario(
            s304,
            s304.solve(
                EngineConfig.builder().setSearchMode(SearchMode.ALL_OPTIMAL).setMaxCost(6).build()),
            2,
            2);
    for (RepairSolution sol : r304.getSolutions()) {
      boolean hasRelativeRef =
          sol.getContracts().values().stream()
              .flatMap(c -> c.getAssumptions().stream())
              .anyMatch(a -> a.getRhs().getKind() == ConstraintValue.Kind.RELATIVE_REF);
      assertThat("scenario-304 should synthesize parameterized A_R", hasRelativeRef, is(true));
      boolean hasCommunityAssume =
          sol.getContracts().values().stream()
              .flatMap(c -> c.getAssumptions().stream())
              .anyMatch(a -> a.getLhs().getField() == RouteField.COMMUNITIES);
      assertThat(
          "scenario-304 should extract matched community dependencies into A_R",
          hasCommunityAssume,
          is(true));
      assertThat(
          "scenario-304 dependency graph must be strictly acyclic",
          ContractSynthesizer.verifyDependencyGraphAcyclic(sol.getContracts()),
          empty());
    }

    // scenario-305: shared prefix-list misbinding + missing export (rebind cost 4 & split cost 7)
    CornettoScenario s305 = CornettoScenario.load("scenario-305");
    StarLoomResult r305 =
        assertCornettoScenario(
            s305,
            s305.solve(
                EngineConfig.builder()
                    .setSearchMode(SearchMode.WITH_COST_SLACK)
                    .setCostSlack(3)
                    .setMaxCost(10)
                    .setMaxSimulations(80)
                    .build()),
            4,
            2);
    Set<Integer> costs305 =
        r305.getSolutions().stream().map(RepairSolution::getTotalCost).collect(Collectors.toSet());
    assertThat("scenario-305 should find cost-4 rebind family", costs305, hasItem(4));

    // scenario-306: missing origination + shadowing deny (cost 6, 136/136, 114 intact 0 regression)
    CornettoScenario s306 = CornettoScenario.load("scenario-306");
    assertCornettoScenario(s306, s306.firstOptimal(), 6, 1);
  }

  private static StarLoomResult assertCornettoScenario(
      CornettoScenario inputs, StarLoomResult result, int expectedBestCost, int minSolutions)
      throws IOException {
    String scenario = inputs.getName();
    List<SpecPredicate> specs = inputs.getSpecs();
    SimulationSnapshot base = inputs.getBaseline();
    assertThat(
        scenario
            + " must be solved (reason="
            + result.getTerminationReason()
            + ", sims="
            + result.getSimulationsRun()
            + ")",
        result.isSolved(),
        is(true));
    assertThat(scenario + " best cost", result.getBestCost(), equalTo(expectedBestCost));
    assertThat(
        scenario + " solution count",
        result.getSolutions().size(),
        greaterThanOrEqualTo(minSolutions));
    assertThat(
        scenario + " should be proven optimal", result.isProvenOptimalInSearchSpace(), is(true));

    for (RepairSolution sol : result.getSolutions()) {
      SimulationSnapshot witness = witness(base, sol);
      for (SpecPredicate p : specs) {
        assertThat(
            scenario + " predicate failed on repaired snapshot: " + p,
            witness.evaluatePredicate(p),
            equalTo(p.expectedInRepaired()));
      }
      assertThat(
          scenario + " contracts must be witnessed: " + sol.getContractWitnessErrors(),
          sol.isContractsWitnessed(),
          is(true));
      assertThat(
          scenario + " contracts must not be empty", sol.getContracts().values(), is(not(empty())));
    }
    return result;
  }
}
