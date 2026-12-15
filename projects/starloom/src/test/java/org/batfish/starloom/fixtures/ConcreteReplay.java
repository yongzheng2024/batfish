package org.batfish.starloom.fixtures;

import com.google.common.collect.ImmutableList;
import java.io.IOException;
import java.util.List;
import java.util.SortedMap;
import org.batfish.datamodel.Configuration;
import org.batfish.starloom.edit.BatfishConfigEditor;
import org.batfish.starloom.model.StarLoomEdit;
import org.batfish.starloom.reactive.StarLoomEngine.RepairSolution;
import org.batfish.starloom.sim.BatfishSimulationAdapter;
import org.batfish.starloom.sim.BatfishSimulationAdapter.SimulationSnapshot;

/** Concrete checks use independent full configuration clones, even for the same edits. */
public final class ConcreteReplay {
  private ConcreteReplay() {}

  public static SortedMap<String, Configuration> apply(
      SimulationSnapshot base, StarLoomEdit... edits) {
    return BatfishConfigEditor.applyEdits(
        base.getConfigurations(), base.getLayer3Topology(), ImmutableList.copyOf(edits));
  }

  public static SimulationSnapshot replay(SimulationSnapshot base, StarLoomEdit... edits)
      throws IOException {
    return replay(base, ImmutableList.copyOf(edits));
  }

  public static SimulationSnapshot replay(SimulationSnapshot base, List<StarLoomEdit> edits)
      throws IOException {
    return BatfishSimulationAdapter.simulateFromConfigurations(
        BatfishConfigEditor.applyEdits(base.getConfigurations(), base.getLayer3Topology(), edits));
  }

  public static SimulationSnapshot witness(SimulationSnapshot base, RepairSolution solution)
      throws IOException {
    return solution.getRepairedSnapshot() != null
        ? solution.getRepairedSnapshot()
        : replay(base, solution.getNormalizedEdits());
  }
}
