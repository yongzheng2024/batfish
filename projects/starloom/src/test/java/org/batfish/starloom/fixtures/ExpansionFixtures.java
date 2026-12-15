package org.batfish.starloom.fixtures;

import static org.batfish.starloom.fixtures.BgpFixtures.P;
import static org.batfish.starloom.fixtures.BgpFixtures.VRF;
import static org.batfish.starloom.fixtures.RouteGoals.intent;
import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertNotNull;
import static org.junit.Assert.assertTrue;

import com.google.common.collect.ImmutableList;
import java.io.IOException;
import java.util.ArrayList;
import java.util.List;
import java.util.Set;
import java.util.stream.Collectors;
import org.batfish.datamodel.AbstractRoute;
import org.batfish.datamodel.Bgpv4Route;
import org.batfish.datamodel.Ip;
import org.batfish.datamodel.Prefix;
import org.batfish.starloom.model.NetworkIntent;
import org.batfish.starloom.model.PrefixTarget;
import org.batfish.starloom.model.ReactiveMessage.MessageScope;
import org.batfish.starloom.model.ReactiveMessage.ReactiveQuery;
import org.batfish.starloom.model.ReactiveMessage.ReactiveReply;
import org.batfish.starloom.model.StarLoomEdit;
import org.batfish.starloom.model.SymbolicConstraint;
import org.batfish.starloom.reactive.BgpPolicyRepairContributor;
import org.batfish.starloom.reactive.ConstraintEvaluator;
import org.batfish.starloom.reactive.ReactiveContext;
import org.batfish.starloom.reactive.ReactiveContext.ReactiveMode;
import org.batfish.starloom.reactive.ReactiveDeviceHandler;
import org.batfish.starloom.reactive.ReactiveMessenger;
import org.batfish.starloom.reactive.ReactiveRepairContributor;
import org.batfish.starloom.reactive.SelectiveSymbolicBackend;
import org.batfish.starloom.reactive.SimulationBackend;
import org.batfish.starloom.reactive.SimulationBackend.EvaluationOutcome;
import org.batfish.starloom.reactive.SimulationBackend.ExpansionState;
import org.batfish.starloom.reactive.SimulationBackend.SimulationMode;
import org.batfish.starloom.reactive.StarLoomEngine;
import org.batfish.starloom.reactive.StarLoomEngine.EngineConfig;
import org.batfish.starloom.reactive.StarLoomEngine.StarLoomResult;
import org.batfish.starloom.reactive.TriggerLocalizer;
import org.batfish.starloom.reactive.TriggerLocalizer.IntentEvaluator;
import org.batfish.starloom.reactive.TriggerLocalizer.LocalizationResult;
import org.batfish.starloom.sim.BatfishSimulationAdapter.SimulationSnapshot;
import org.batfish.starloom.sim.PolicySliceInspector;

/** Run fresh reactive queries and inspect intermediate backend snapshots. */
public final class ExpansionFixtures {
  public static ReactiveQuery request(
      ReactiveMessenger bus, String from, String to, int depth, List<SymbolicConstraint> goals) {
    List<PrefixTarget> targets = new ArrayList<>();
    for (SymbolicConstraint goal : goals) {
      if (!targets.contains(goal.getLhs().getTarget())) {
        targets.add(goal.getLhs().getTarget());
      }
    }
    return ReactiveQuery.request(
        bus.nextQueryId(),
        bus.getBranchId(),
        from,
        to,
        MessageScope.ipv4Default(targets),
        goals,
        depth);
  }

  public static ReactiveDeviceHandler handler(
      SimulationSnapshot base,
      ReactiveMode mode,
      List<NetworkIntent> intact,
      ReactiveRepairContributor... contributors) {
    ReactiveContext ctx = new ReactiveContext(base, new PolicySliceInspector(base), intact, mode);
    return new ReactiveDeviceHandler(ctx, ImmutableList.copyOf(contributors), 64, 128);
  }

  public static ReactiveReply root(ReactiveMessenger bus, List<SymbolicConstraint> goals) {
    return bus.dispatch(request(bus, "engine_trigger", "r1", 0, goals));
  }

  public static EvaluationOutcome evaluate(
      SimulationBackend backend,
      SimulationSnapshot base,
      List<StarLoomEdit> edits,
      List<NetworkIntent> goals)
      throws IOException {
    PolicySliceInspector inspector = new PolicySliceInspector(base);
    LocalizationResult initial = TriggerLocalizer.localizeIntents(base, inspector, goals);
    return backend.evaluate(
        base,
        inspector,
        goals,
        initial.getViolatedIntents(),
        StarLoomEdit.normalize(edits),
        ImmutableList.of(),
        IntentEvaluator.DEFAULT);
  }

  // Leave a second fault unsolved so the exact search expansion path is exercised.
  public static ExpansionState expand(
      SimulationSnapshot base, StarLoomEdit first, SymbolicConstraint... requirements)
      throws IOException {
    List<NetworkIntent> goals = new ArrayList<>();
    for (SymbolicConstraint requirement : requirements) {
      goals.add(intent(requirement));
    }
    List<StarLoomEdit> edits = ImmutableList.of(first);
    SimulationBackend backend = new SelectiveSymbolicBackend(false);
    EvaluationOutcome result = evaluate(backend, base, edits, goals);
    assertTrue(result.ranSymbolicSimulation());
    assertFalse(result.ranConcreteSimulation());
    assertFalse("The first edit must leave a residual goal", result.isSatisfied());
    ExpansionState state =
        backend.prepareExpansion(base, goals, edits, result, IntentEvaluator.DEFAULT);
    assertNotNull("A valid, unsolved candidate must be expandable", state);
    assertFalse(state.ranConcreteSimulation());
    assertTrue(state.getSnapshot().isSymbolicOverlay());
    return state;
  }

  public static AbstractRoute installed(SimulationSnapshot snap, Prefix prefix) {
    AbstractRoute route = new ConstraintEvaluator(snap).findOverallBestRoute("r1", VRF, prefix);
    assertNotNull("No installed route to " + prefix, route);
    return route;
  }

  public static List<Set<Ip>> pathSets(SimulationSnapshot snap) {
    return ImmutableList.of(
        snap.getBgpRoutes("r1", VRF).stream()
            .filter(r -> P.equals(r.getNetwork()))
            .map(Bgpv4Route::getNextHopIp)
            .collect(Collectors.toSet()),
        snap.getMainRibRoutes("r1", VRF).stream()
            .filter(r -> P.equals(r.getNetwork()))
            .map(AbstractRoute::getNextHopIp)
            .collect(Collectors.toSet()));
  }

  // Symbolic goal evaluation and replay of solutions produced by the engine.
  public static StarLoomResult solvePolicy(
      SimulationSnapshot base, List<NetworkIntent> goals, SimulationMode mode) throws IOException {
    return StarLoomEngine.solveIntents(
        base,
        goals,
        EngineConfig.builder()
            .setSimulationMode(mode)
            .setMaxDepth(1)
            .setMaxCost(2)
            .setContributors(ImmutableList.of(new BgpPolicyRepairContributor()))
            .build());
  }

  private ExpansionFixtures() {}
}
