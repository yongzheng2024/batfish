package org.batfish.starloom.fixtures;

import com.google.common.collect.ImmutableList;
import java.io.IOException;
import java.nio.file.Path;
import java.nio.file.Paths;
import java.util.HashMap;
import java.util.Map;
import org.batfish.starloom.model.SpecPredicate;
import org.batfish.starloom.reactive.StarLoomEngine;
import org.batfish.starloom.reactive.StarLoomEngine.EngineConfig;
import org.batfish.starloom.reactive.StarLoomEngine.SearchMode;
import org.batfish.starloom.reactive.StarLoomEngine.StarLoomResult;
import org.batfish.starloom.sim.BatfishSimulationAdapter;
import org.batfish.starloom.sim.BatfishSimulationAdapter.SimulationSnapshot;

/**
 * Read-only Cornetto inputs for one test JVM. The disk parser and golden replay tests load their
 * own copies. Edits to a scenario must always start from a clone of its baseline.
 */
public final class CornettoScenario {
  private static final String DEFAULT_CORNETTO_DIR =
      "/home/deza/codes/codex/netx/benchmarks/cornetto/cornetto-benchmark/main_dataset";
  public static final Path CORNETTO_MAIN =
      Paths.get(System.getenv().getOrDefault("CORNETTO_DATASET_DIR", DEFAULT_CORNETTO_DIR));

  private static final Map<String, CornettoScenario> SCENARIOS = new HashMap<>();

  public static synchronized CornettoScenario load(String name) throws IOException {
    CornettoScenario scenario = SCENARIOS.get(name);
    if (scenario == null) {
      scenario = new CornettoScenario(name);
      SCENARIOS.put(name, scenario);
    }
    return scenario;
  }

  private final String _name;
  private final SimulationSnapshot _baseline;
  private final ImmutableList<SpecPredicate> _specs;
  private StarLoomResult _firstOptimal;

  private CornettoScenario(String name) throws IOException {
    _name = name;
    Path dir = CORNETTO_MAIN.resolve(name);
    _specs =
        ImmutableList.copyOf(
            SpecPredicate.loadCornettoCsv(dir.resolve("specifications/specifications_100pct.csv")));
    _baseline =
        BatfishSimulationAdapter.simulateFromConfigsDir(dir.resolve("final_configs/configs"));
  }

  public String getName() {
    return _name;
  }

  public SimulationSnapshot getBaseline() {
    return _baseline;
  }

  public ImmutableList<SpecPredicate> getSpecs() {
    return _specs;
  }

  /** Run any caller-specified configuration independently. */
  public StarLoomResult solve(EngineConfig config) throws IOException {
    return StarLoomEngine.solvePredicates(_baseline, _specs, config);
  }

  /**
   * Only this exact search is shared. The scenario fixes the full predicate list and baseline. The
   * builder fixes the default backend, contributors, evaluator and all remaining budgets. Each
   * caller still checks its own contracts and replays its own witnesses.
   */
  public synchronized StarLoomResult firstOptimal() throws IOException {
    if (_firstOptimal == null) {
      _firstOptimal =
          solve(
              EngineConfig.builder()
                  .setSearchMode(SearchMode.FIRST_OPTIMAL)
                  .setMaxCost(10)
                  .build());
    }
    return _firstOptimal;
  }
}
