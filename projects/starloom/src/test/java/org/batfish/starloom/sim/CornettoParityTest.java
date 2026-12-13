package org.batfish.starloom.sim;

import static org.hamcrest.Matchers.equalTo;
import static org.hamcrest.Matchers.is;
import static org.junit.Assert.assertThat;
import static org.junit.Assume.assumeTrue;

import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.Paths;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;
import java.util.SortedMap;
import org.batfish.datamodel.Configuration;
import org.batfish.starloom.model.SpecPredicate;
import org.junit.Test;

/**
 * Verifies exact parity between {@link BatfishSimulationAdapter} / {@link ForwardingGraph} and the
 * 606 forwarding predicates across Cornetto scenarios 301 through 306.
 */
public class CornettoParityTest {

  private static final String DEFAULT_CORNETTO_DIR =
      "/home/deza/codes/codex/netx/benchmarks/cornetto/cornetto-benchmark/main_dataset";

  private static final Path CORNETTO_MAIN =
      Paths.get(System.getenv().getOrDefault("CORNETTO_DATASET_DIR", DEFAULT_CORNETTO_DIR));

  @Test
  public void testScenario301To306ExactCornettoParity() throws Exception {
    assumeTrue("Cornetto main_dataset must exist locally", Files.isDirectory(CORNETTO_MAIN));

    List<String> scenarios =
        Arrays.asList(
            "scenario-301",
            "scenario-302",
            "scenario-303",
            "scenario-304",
            "scenario-305",
            "scenario-306");

    int totalChecked = 0;
    for (String scenario : scenarios) {
      Path scenarioDir = CORNETTO_MAIN.resolve(scenario);
      Path configsDir = scenarioDir.resolve("final_configs/configs");
      Path csvPath = scenarioDir.resolve("specifications/specifications_100pct.csv");

      List<SpecPredicate> specs = SpecPredicate.loadCornettoCsv(csvPath);
      BatfishSimulationAdapter.SimulationSnapshot snap =
          BatfishSimulationAdapter.simulateFromConfigsDir(configsDir);

      List<String> mismatches = new ArrayList<>();
      for (SpecPredicate pred : specs) {
        boolean actual = snap.evaluatePredicate(pred);
        boolean expectedFaulty = pred.expectedInFaultyBaseline();
        if (actual != expectedFaulty) {
          mismatches.add(
              scenario + ": " + pred + " actual=" + actual + " expectedFaulty=" + expectedFaulty);
        }
      }
      totalChecked += specs.size();
      assertThat("Mismatches in " + scenario + ": " + mismatches, mismatches.isEmpty(), is(true));
    }

    assertThat(totalChecked, equalTo(606));
  }

  @Test
  public void testInMemoryConfigurationReplayMatchesDiskConfigs() throws Exception {
    assumeTrue("Cornetto main_dataset must exist locally", Files.isDirectory(CORNETTO_MAIN));

    Path scenarioDir = CORNETTO_MAIN.resolve("scenario-304");
    List<SpecPredicate> specs =
        SpecPredicate.loadCornettoCsv(
            scenarioDir.resolve("specifications/specifications_100pct.csv"));

    // Parse once from disk, then deep-clone in-memory Configurations and re-run IBDP
    BatfishSimulationAdapter.SimulationSnapshot baseline =
        BatfishSimulationAdapter.simulateFromConfigsDir(
            scenarioDir.resolve("final_configs/configs"));
    SortedMap<String, Configuration> cloned = baseline.cloneConfigurations();
    BatfishSimulationAdapter.SimulationSnapshot replayed =
        BatfishSimulationAdapter.simulateFromConfigurations(cloned);

    for (SpecPredicate pred : specs) {
      assertThat(
          "In-memory replay diverged on " + pred,
          replayed.evaluatePredicate(pred),
          equalTo(baseline.evaluatePredicate(pred)));
    }

    // Verify that golden initial_configs satisfy all expected repaired predicates.
    BatfishSimulationAdapter.SimulationSnapshot golden =
        BatfishSimulationAdapter.simulateFromConfigsDir(
            scenarioDir.resolve("initial_configs/configs"));
    for (SpecPredicate pred : specs) {
      assertThat(
          "Golden scenario-304 failed " + pred,
          golden.evaluatePredicate(pred),
          equalTo(pred.expectedInRepaired()));
    }
  }
}
