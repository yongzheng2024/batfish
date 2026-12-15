package org.batfish.starloom.sym;

import static org.batfish.starloom.fixtures.BgpFixtures.BLOCK;
import static org.batfish.starloom.fixtures.BgpFixtures.ONE;
import static org.batfish.starloom.fixtures.BgpFixtures.P;
import static org.batfish.starloom.fixtures.BgpFixtures.Q;
import static org.batfish.starloom.fixtures.BgpFixtures.inbound;
import static org.batfish.starloom.fixtures.BgpFixtures.twoImportedPrefixes;
import static org.batfish.starloom.fixtures.ConcreteReplay.replay;
import static org.batfish.starloom.fixtures.ExpansionFixtures.evaluate;
import static org.batfish.starloom.fixtures.ExpansionFixtures.installed;
import static org.batfish.starloom.fixtures.ExpansionFixtures.pathSets;
import static org.batfish.starloom.fixtures.ExpansionFixtures.solvePolicy;
import static org.batfish.starloom.fixtures.RouteGoals.edit;
import static org.batfish.starloom.fixtures.RouteGoals.flipInbound;
import static org.batfish.starloom.fixtures.RouteGoals.intent;
import static org.batfish.starloom.fixtures.RouteGoals.num;
import static org.batfish.starloom.fixtures.RouteGoals.present;
import static org.batfish.starloom.fixtures.RouteGoals.reach;
import static org.batfish.starloom.model.SymbolicConstraint.ConstraintOp.EQ;
import static org.batfish.starloom.model.SymbolicConstraint.ConstraintValue.ofLong;
import static org.batfish.starloom.model.SymbolicConstraint.ConstraintValue.relativeRef;
import static org.batfish.starloom.model.SymbolicConstraint.ObservationPoint.bestRoute;
import static org.batfish.starloom.model.SymbolicConstraint.ObservationPoint.forwarding;
import static org.batfish.starloom.model.SymbolicConstraint.RouteField.LOCAL_PREF;
import static org.batfish.starloom.model.SymbolicConstraint.RouteField.METRIC;
import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertTrue;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableMap;
import com.google.common.collect.ImmutableSet;
import java.io.IOException;
import java.util.List;
import org.batfish.datamodel.Bgpv4Route;
import org.batfish.datamodel.Ip;
import org.batfish.datamodel.RoutingProtocol;
import org.batfish.datamodel.bgp.community.StandardCommunity;
import org.batfish.starloom.model.NetworkIntent;
import org.batfish.starloom.model.PrefixTarget;
import org.batfish.starloom.model.StarLoomEdit;
import org.batfish.starloom.model.StarLoomEdit.Kind;
import org.batfish.starloom.model.SymbolicConstraint;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintOp;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintValue;
import org.batfish.starloom.model.SymbolicConstraint.RouteField;
import org.batfish.starloom.reactive.ConstraintEvaluator;
import org.batfish.starloom.reactive.SelectiveSymbolicBackend;
import org.batfish.starloom.reactive.SimulationBackend.EvaluationOutcome;
import org.batfish.starloom.reactive.SimulationBackend.SimulationMode;
import org.batfish.starloom.reactive.StarLoomEngine.StarLoomResult;
import org.batfish.starloom.sim.BatfishSimulationAdapter.SimulationSnapshot;
import org.batfish.starloom.sim.PolicySliceInspector;
import org.batfish.starloom.sym.SelectiveSymbolicSimulator.SymbolicSimulationResult;
import org.junit.Test;

/** Concrete and symbolic agreement on route and forwarding predicates. */
public final class SymbolicGoalEvaluationTest {
  private static SymbolicConstraint nextHop(String address) {
    return new SymbolicConstraint(
        bestRoute("r1", ONE, RouteField.NEXT_HOP_IP), EQ, ConstraintValue.ofIp(Ip.parse(address)));
  }

  @Test
  public void testHybridChecksTheActualNextHop() throws IOException {
    SimulationMode mode = SimulationMode.SYMBOLIC_THEN_CONCRETE;
    StarLoomResult valid =
        solvePolicy(
            inbound(BLOCK), ImmutableList.of(intent(reach()), intent(nextHop("10.0.12.2"))), mode);
    assertTrue(valid.isSolved());
    assertTrue(valid.getConcreteSimulationsRun() > 0);
    assertTrue(valid.getSymbolicSimulationsRun() > 0);
    StarLoomResult wrong =
        solvePolicy(
            inbound(BLOCK), ImmutableList.of(intent(reach()), intent(nextHop("10.0.13.2"))), mode);
    assertFalse(wrong.isSolved());
  }

  @Test
  public void testWrongNextHopCannotBeCertified() throws IOException {
    SimulationSnapshot base = inbound(BLOCK);
    SymbolicConstraint other = nextHop("10.0.13.2");
    List<NetworkIntent> goals = ImmutableList.of(intent(reach()), intent(other));
    StarLoomResult symbolic = solvePolicy(base, goals, SimulationMode.SELECTIVE_SYMBOLIC);
    assertFalse(solvePolicy(base, goals, SimulationMode.CONCRETE).isSolved());
    if (symbolic.isSolved()) {
      List<StarLoomEdit> selected = symbolic.getBestSolution().getNormalizedEdits();
      SimulationSnapshot replayed = replay(base, selected);
      assertTrue(
          "Certified " + other + " with next hop " + installed(replayed, P).getNextHopIp(),
          new ConstraintEvaluator(replayed).evaluate(other));
    }
    assertFalse("No candidate can supply the requested next hop", symbolic.isSolved());
  }

  @Test
  public void testAbsentForwardingDoesNotWitnessZeroPaths() throws IOException {
    SimulationSnapshot base = inbound(BLOCK);
    SymbolicConstraint zero =
        new SymbolicConstraint(forwarding("r1", ONE, RouteField.NEXT_HOP_COUNT), EQ, ofLong(0));
    List<NetworkIntent> goals = ImmutableList.of(intent(zero));
    assertFalse(new ConstraintEvaluator(base).evaluate(zero));
    SymbolicSimulationResult result =
        SelectiveSymbolicSimulator.simulate(
            base,
            new PolicySliceInspector(base),
            SymbolicRepairPlan.builder().addTargetPrefix(P).build(),
            goals,
            goals);
    assertTrue(
        "Counting forwarding paths requires reachability, as in ConstraintEvaluator",
        result.getUnsatisfiedViolatedIntents().contains(intent(zero)));
  }

  @Test
  public void testCommunitySetMustActuallyBePresent() throws IOException {
    SimulationSnapshot base = inbound(BLOCK);
    SymbolicConstraint need =
        new SymbolicConstraint(
            bestRoute("r1", ONE, RouteField.COMMUNITIES),
            ConstraintOp.CONTAINS_ALL,
            ConstraintValue.ofCommunitySet(
                ImmutableSet.of(StandardCommunity.of(101, 1), StandardCommunity.of(101, 2))));
    List<StarLoomEdit> edits = ImmutableList.of(flipInbound());
    ConstraintEvaluator after = new ConstraintEvaluator(replay(base, edits));
    assertTrue(after.evaluate(reach()));
    assertFalse(after.evaluate(need));
    EvaluationOutcome symbolic =
        evaluate(new SelectiveSymbolicBackend(false), base, edits, ImmutableList.of(intent(need)));
    assertFalse("An empty set does not contain both named communities", symbolic.isSatisfied());
  }

  @Test
  public void testCrossPrefixReferenceReadsTheRightRoute() throws IOException {
    SimulationSnapshot base = twoImportedPrefixes();
    SymbolicConstraint compare =
        new SymbolicConstraint(
            bestRoute("r1", ONE, LOCAL_PREF),
            EQ,
            relativeRef(bestRoute("r1", PrefixTarget.of(Q), LOCAL_PREF), 0));
    List<StarLoomEdit> edits = ImmutableList.of(flipInbound());
    SimulationSnapshot after = replay(base, edits);
    assertEquals(100, ((Bgpv4Route) installed(after, P)).getLocalPreference());
    assertEquals(200, ((Bgpv4Route) installed(after, Q)).getLocalPreference());
    assertFalse(new ConstraintEvaluator(after).evaluate(compare));
    List<NetworkIntent> goals = ImmutableList.of(intent(compare), intent(present("r1", Q)));
    SymbolicRepairPlan plan =
        SymbolicRepairPlan.builder().addTargetPrefix(P).addTargetPrefix(Q).build();
    SymbolicSimulationResult trace =
        SelectiveSymbolicSimulator.simulate(
            after, new PolicySliceInspector(after), plan, goals, ImmutableList.of(intent(compare)));
    assertTrue(
        "LP(P) = LP(Q) is not a self-comparison",
        trace.getUnsatisfiedViolatedIntents().contains(intent(compare)));
  }

  @Test
  public void testDesiredProtocolCannotDefeatStaticWinner() throws IOException {
    SimulationSnapshot base = inbound(BLOCK);
    StarLoomEdit add =
        edit(
            Kind.ADD_STATIC_ROUTE,
            "r1",
            "route",
            ImmutableMap.of("prefix", P.toString(), "nextHopIp", "10.0.12.2"));
    SimulationSnapshot routed = replay(base, ImmutableList.of(add));
    List<StarLoomEdit> edits = ImmutableList.of(flipInbound());
    SimulationSnapshot after = replay(routed, edits);
    assertFalse(pathSets(after).get(0).isEmpty());
    assertEquals(RoutingProtocol.STATIC, installed(after, P).getProtocol());
    SymbolicConstraint bgp =
        new SymbolicConstraint(
            bestRoute("r1", ONE, RouteField.PROTOCOL),
            EQ,
            ConstraintValue.ofProtocol(RoutingProtocol.BGP));
    assertFalse(new ConstraintEvaluator(after).evaluate(bgp));
    EvaluationOutcome result =
        evaluate(new SelectiveSymbolicBackend(false), routed, edits, ImmutableList.of(intent(bgp)));
    assertFalse("The goal cannot promote BGP over a fixed distance-1 static", result.isSatisfied());
  }

  @Test
  public void testStaticRouteHasNoLocalPreference() throws IOException {
    SimulationSnapshot base = inbound(BLOCK);
    StarLoomEdit add =
        edit(
            Kind.ADD_STATIC_ROUTE,
            "r1",
            "route",
            ImmutableMap.of("prefix", P.toString(), "nextHopIp", "10.0.12.2"));
    List<StarLoomEdit> edits = ImmutableList.of(add);
    SimulationSnapshot after = replay(base, edits);
    assertEquals(RoutingProtocol.STATIC, installed(after, P).getProtocol());
    SymbolicConstraint lp = num("r1", LOCAL_PREF, EQ, 100);
    assertFalse(new ConstraintEvaluator(after).evaluate(lp));
    EvaluationOutcome result =
        evaluate(new SelectiveSymbolicBackend(false), base, edits, ImmutableList.of(intent(lp)));
    assertFalse("A static route has no BGP LOCAL_PREF", result.isSatisfied());
  }

  @Test
  public void testBgpMetricIsIndependentOfRecursiveCost() throws IOException {
    SimulationSnapshot base = inbound("route-map INBOUND permit 10\n");
    List<StarLoomEdit> edits =
        ImmutableList.of(
            edit(
                Kind.SET_RM_ATTRIBUTE,
                "r1",
                "INBOUND",
                ImmutableMap.of("seq", "10", "attribute", "med", "value", "37")));
    SimulationSnapshot after = replay(base, edits);
    SymbolicConstraint metric = num("r1", METRIC, EQ, 37);
    SymbolicConstraint med = num("r1", RouteField.MED, EQ, 37);
    assertEquals(RoutingProtocol.BGP, installed(after, P).getProtocol());
    assertEquals(Long.valueOf(37), installed(after, P).getMetric());
    assertTrue(new ConstraintEvaluator(after).evaluateAll(ImmutableList.of(metric, med)));
    EvaluationOutcome result =
        evaluate(
            new SelectiveSymbolicBackend(false),
            base,
            edits,
            ImmutableList.of(intent(metric), intent(med)));
    SymbolicSimulationResult trace = result.getSymbolicResult();
    assertTrue(trace.getSatisfiedViolatedIntents().contains(intent(med)));
    assertTrue(
        "The installed BGP metric must equal MED 37",
        trace.getSatisfiedViolatedIntents().contains(intent(metric)));
  }
}
