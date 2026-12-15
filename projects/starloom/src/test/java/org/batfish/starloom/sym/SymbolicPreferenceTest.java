package org.batfish.starloom.sym;

import static org.batfish.starloom.fixtures.BgpFixtures.ONE;
import static org.batfish.starloom.fixtures.BgpFixtures.P;
import static org.batfish.starloom.fixtures.BgpFixtures.VRF;
import static org.batfish.starloom.fixtures.BgpFixtures.inbound;
import static org.batfish.starloom.fixtures.BgpFixtures.twoOrigins;
import static org.batfish.starloom.fixtures.ExpansionFixtures.installed;
import static org.batfish.starloom.fixtures.IosFixtures.simulateConfigs;
import static org.batfish.starloom.fixtures.RouteGoals.ecmp;
import static org.batfish.starloom.fixtures.RouteGoals.intent;
import static org.batfish.starloom.fixtures.RouteGoals.node;
import static org.batfish.starloom.fixtures.RouteGoals.num;
import static org.batfish.starloom.model.SymbolicConstraint.ConstraintOp.EQ;
import static org.batfish.starloom.model.SymbolicConstraint.ConstraintOp.GE;
import static org.batfish.starloom.model.SymbolicConstraint.ObservationPoint.forwarding;
import static org.batfish.starloom.model.SymbolicConstraint.RouteField.AS_PATH_LEN;
import static org.batfish.starloom.model.SymbolicConstraint.RouteField.LOCAL_PREF;
import static org.batfish.starloom.sym.SymbolicFixtures.Router;
import static org.batfish.starloom.sym.SymbolicFixtures.best;
import static org.batfish.starloom.sym.SymbolicFixtures.origin;
import static org.batfish.starloom.sym.SymbolicFixtures.reach;
import static org.batfish.starloom.sym.SymbolicFixtures.receiver;
import static org.batfish.starloom.sym.SymbolicFixtures.run;
import static org.batfish.starloom.sym.SymbolicFixtures.scope;
import static org.batfish.starloom.sym.SymbolicFixtures.snapshot;
import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertTrue;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableSet;
import java.io.IOException;
import java.util.Collections;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;
import org.batfish.datamodel.Bgpv4Route;
import org.batfish.starloom.model.DeviceContract;
import org.batfish.starloom.model.NetworkIntent;
import org.batfish.starloom.model.PrefixTarget;
import org.batfish.starloom.model.SpecPredicate;
import org.batfish.starloom.model.SpecPredicate.SourceLabel;
import org.batfish.starloom.model.SymbolicConstraint;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintOp;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintValue;
import org.batfish.starloom.model.SymbolicConstraint.ObservationPoint;
import org.batfish.starloom.model.SymbolicConstraint.RouteField;
import org.batfish.starloom.reactive.ConstraintEvaluator;
import org.batfish.starloom.reactive.TriggerLocalizer;
import org.batfish.starloom.reactive.TriggerLocalizer.LocalizationResult;
import org.batfish.starloom.sim.BatfishSimulationAdapter.SimulationSnapshot;
import org.batfish.starloom.sim.PolicySliceInspector;
import org.batfish.starloom.sym.SelectiveSymbolicSimulator.SymbolicSimulationResult;
import org.batfish.starloom.sym.SymbolicRepairPlan.NodeSelectionDirective;
import org.batfish.starloom.sym.SymbolicRepairPlan.SelectionMode;
import org.batfish.starloom.sym.SymbolicRepairPlan.SymbolicEdgeDirective;
import org.junit.Test;

/** Joint preference assignments, BGP multipath limits and dependency cycles. */
public final class SymbolicPreferenceTest {
  // A single assignment must witness path selection, the goal, and the projected snapshot.
  private static SymbolicSimulationResult traceWithKnobs(
      SimulationSnapshot base, SymbolicEdgeDirective tune, List<NetworkIntent> goals) {
    SymbolicRepairPlan plan =
        SymbolicRepairPlan.builder()
            .addTargetPrefix(P)
            .putEdgeDirective(VRF, "r2", "r1", P, tune)
            .build();
    return SelectiveSymbolicSimulator.simulate(
        base, new PolicySliceInspector(base), plan, goals, goals, true);
  }

  @Test
  public void testOverlayKeepsFeasibleLocalPreference() throws IOException {
    SimulationSnapshot base = inbound("route-map INBOUND permit 10\n");
    SymbolicEdgeDirective tune =
        SymbolicEdgeDirective.symbolicTune(
            80L, 200L, null, null, null, null, ImmutableSet.of(), ImmutableSet.of(), false, false);
    NetworkIntent exact = intent(num("r1", LOCAL_PREF, EQ, 150));
    NetworkIntent pending = intent(num("r1", RouteField.MED, EQ, 44));
    List<NetworkIntent> goals = ImmutableList.of(exact, pending);
    SymbolicSimulationResult trace = traceWithKnobs(base, tune, goals);
    SymInt lp = trace.getConvergedRoutes().get(node("r1")).getLocalPref();
    assertTrue(lp.canEqual(SymInt.concrete(150)));
    SimulationSnapshot overlay = SymbolicSnapshotOverlay.build(base, ImmutableList.of(), trace);
    LocalizationResult partition =
        TriggerLocalizer.localizeFromSymbolicResult(
            new PolicySliceInspector(overlay), goals, trace);
    assertTrue(partition.getViolatedIntents().contains(pending));
    assertTrue(partition.getIntactIntents().contains(exact));
    assertEquals(
        "Only LP=150 witnesses the goal classified intact in " + lp,
        150L,
        ((Bgpv4Route) installed(overlay, P)).getLocalPreference());
  }

  @Test
  public void testOverlayAsPathLengthInsideDomain() throws IOException {
    SimulationSnapshot base = inbound("route-map INBOUND permit 10\n");
    SymbolicEdgeDirective tune =
        SymbolicEdgeDirective.symbolicTune(
            null, null, 70L, 75L, null, null, ImmutableSet.of(), ImmutableSet.of(), false, false);
    SymbolicSimulationResult trace =
        traceWithKnobs(
            base,
            tune,
            ImmutableList.of(
                intent(num("r1", AS_PATH_LEN, GE, 70)), intent(num("r1", LOCAL_PREF, EQ, 150))));
    SymInt length = trace.getConvergedRoutes().get(node("r1")).getAsPathLen();
    assertFalse(length.isConcrete());
    assertTrue(length.getMinValue() >= 70);
    SimulationSnapshot overlay = SymbolicSnapshotOverlay.build(base, ImmutableList.of(), trace);
    int witness = ((Bgpv4Route) installed(overlay, P)).getAsPath().length();
    assertTrue(
        "Length "
            + witness
            + " is outside ["
            + length.getMinValue()
            + ", "
            + length.getMaxValue()
            + "]",
        length.canEqual(SymInt.concrete(witness)));
  }

  private static SymbolicSimulationResult preferWithRange(
      SimulationSnapshot base, Set<String> peers, List<NetworkIntent> goals) {
    SymbolicEdgeDirective tune =
        SymbolicEdgeDirective.symbolicTune(
            80L, 200L, null, null, null, null, ImmutableSet.of(), ImmutableSet.of(), false, false);
    NodeSelectionDirective select =
        new NodeSelectionDirective(
            SelectionMode.PREFER_PEERS, peers, ImmutableSet.of(), null, ImmutableList.of());
    SymbolicRepairPlan plan =
        SymbolicRepairPlan.builder()
            .addTargetPrefix(P)
            .putEdgeDirective(VRF, "r2", "r1", P, tune)
            .putNodeSelection("r1", VRF, P, select)
            .build();
    return SelectiveSymbolicSimulator.simulate(
        base, new PolicySliceInspector(base), plan, goals, goals);
  }

  @Test
  public void testWinningPreferenceAndExactGoalNeedOneAssignment() throws IOException {
    SimulationSnapshot base = twoOrigins("route-map INBOUND permit 10\n!\n", "");
    SymbolicConstraint viaR2 =
        new SymbolicConstraint(
            forwarding("r1", ONE, RouteField.NEXT_HOPS),
            EQ,
            ConstraintValue.ofStringSet(ImmutableSet.of("r2")));
    SymbolicSimulationResult possible =
        preferWithRange(
            base,
            ImmutableSet.of("r2"),
            ImmutableList.of(intent(viaR2), intent(num("r1", LOCAL_PREF, EQ, 150))));
    assertTrue(possible.getConflicts().toString(), possible.isFeasible());
    SymbolicSimulationResult impossible =
        preferWithRange(
            base,
            ImmutableSet.of("r2"),
            ImmutableList.of(intent(viaR2), intent(num("r1", LOCAL_PREF, EQ, 80))));
    SymInt other =
        impossible
            .getEdgeRoutes()
            .get(SymbolicRepairPlan.edgeKey(VRF, "r3", "r1", P))
            .getLocalPref();
    assertEquals(SymInt.concrete(100), other);
    assertFalse("LP=80 cannot win against the fixed LP=100 on r3", impossible.isFeasible());
  }

  @Test
  public void testOverlayEcmpPreferenceReallyTies() throws IOException {
    SimulationSnapshot base = twoOrigins("route-map INBOUND permit 10\n!\n", " maximum-paths 2\n");
    List<NetworkIntent> goals =
        ImmutableList.of(intent(ecmp()), intent(num("r1", RouteField.MED, EQ, 44)));
    SymbolicSimulationResult trace = preferWithRange(base, ImmutableSet.of("r2", "r3"), goals);
    assertTrue(trace.getSatisfiedViolatedIntents().contains(intent(ecmp())));
    assertTrue(trace.getUnsatisfiedViolatedIntents().contains(goals.get(1)));
    SymInt fixed =
        trace.getEdgeRoutes().get(SymbolicRepairPlan.edgeKey(VRF, "r3", "r1", P)).getLocalPref();
    assertEquals(SymInt.concrete(100), fixed);
    SimulationSnapshot overlay = SymbolicSnapshotOverlay.build(base, ImmutableList.of(), trace);
    assertTrue(new ConstraintEvaluator(overlay).evaluate(ecmp()));
    assertEquals(
        "An ECMP witness must tie the unedited peer at 100",
        100L,
        ((Bgpv4Route) installed(overlay, P)).getLocalPreference());
  }

  @Test
  public void testBoundedAffineEqualityRequiresActualWitness() {
    SymInt x = SymInt.symbolicVar("x", 0, 1);
    SymInt y = SymInt.symbolicVar("y", 0, 1);
    SymInt total = x.add(x).add(y).add(y).add(y);
    Set<Long> reachable = ImmutableSet.of(0L, 2L, 3L, 5L);
    for (long n = 0; n <= 5; n++) {
      assertEquals(
          "2x + 3y = " + n + " with binary x,y",
          reachable.contains(n),
          total.canEqual(SymInt.concrete(n)));
    }
  }

  /**
   * Symbolic attribute tuning ({@link SymInt} domain) + infeasible preference detection (CEGAR): r1
   * prefers r2 (concrete AS len 3) over r3 (concrete AS len 1). Without a localized knob the
   * preference is rejected as infeasible; with a symbolic LP knob on r2->r1 import, it succeeds and
   * emits a relative LOCAL_PREF assumption.
   */
  @Test
  public void testSymbolicAttributeTuningAndInfeasiblePreferenceCegar() throws IOException {
    Map<String, String> cfgs = new LinkedHashMap<>();
    cfgs.put(
        "r4",
        "hostname r4\n"
            + "interface Loopback0\n ip address 192.0.2.1 255.255.255.0\n!\n"
            + "interface Ethernet0/0\n ip address 10.0.24.2 255.255.255.252\n!\n"
            + "interface Ethernet0/1\n ip address 10.0.34.2 255.255.255.252\n!\n"
            + "route-map PREP2 permit 10\n set as-path prepend 65004 65004\n!\n"
            + "router bgp 65004\n bgp router-id 4.4.4.4\n"
            + " network 192.0.2.0 mask 255.255.255.0\n"
            + " neighbor 10.0.24.1 remote-as 65002\n"
            + " neighbor 10.0.24.1 route-map PREP2 out\n"
            + " neighbor 10.0.34.1 remote-as 65003\n!\n");
    cfgs.put(
        "r2",
        "hostname r2\n"
            + "interface Ethernet0/0\n ip address 10.0.24.1 255.255.255.252\n!\n"
            + "interface Ethernet0/1\n ip address 10.0.12.2 255.255.255.252\n!\n"
            + "router bgp 65002\n bgp router-id 2.2.2.2\n"
            + " neighbor 10.0.24.2 remote-as 65004\n"
            + " neighbor 10.0.12.1 remote-as 65001\n!\n");
    cfgs.put(
        "r3",
        "hostname r3\n"
            + "interface Ethernet0/0\n ip address 10.0.34.1 255.255.255.252\n!\n"
            + "interface Ethernet0/1\n ip address 10.0.13.2 255.255.255.252\n!\n"
            + "router bgp 65003\n bgp router-id 3.3.3.3\n"
            + " neighbor 10.0.34.2 remote-as 65004\n"
            + " neighbor 10.0.13.1 remote-as 65001\n!\n");
    cfgs.put(
        "r1",
        "hostname r1\n"
            + "interface Ethernet0/0\n ip address 10.0.12.1 255.255.255.252\n!\n"
            + "interface Ethernet0/1\n ip address 10.0.13.1 255.255.255.252\n!\n"
            + "router bgp 65001\n bgp router-id 1.1.1.1\n"
            + " neighbor 10.0.12.2 remote-as 65002\n"
            + " neighbor 10.0.13.2 remote-as 65003\n!\n");

    SimulationSnapshot base = simulateConfigs(cfgs);
    PolicySliceInspector insp = new PolicySliceInspector(base);
    NetworkIntent wpR2 =
        NetworkIntent.fromSpecPredicate(
            new SpecPredicate(
                SpecPredicate.Type.WAYPOINTING, "r1", P, "r2", null, SourceLabel.BROKEN_REMOVED),
            VRF);
    assertFalse(new ConstraintEvaluator(base).evaluateIntent(wpR2));

    // 1. Infeasible plan: prefer r2 without any symbolic tuning knob.
    SymbolicRepairPlan infeasiblePlan =
        SymbolicRepairPlan.builder()
            .addTargetPrefix(P)
            .putNodeSelection(
                "r1",
                VRF,
                P,
                new NodeSelectionDirective(
                    SelectionMode.PREFER_PEERS,
                    ImmutableSet.of("r2"),
                    Collections.emptyList(),
                    null,
                    Collections.emptyList()))
            .build();
    SymbolicSimulationResult infRes =
        SelectiveSymbolicSimulator.simulate(
            base, insp, infeasiblePlan, ImmutableList.of(wpR2), ImmutableList.of(wpR2));
    assertFalse(infRes.isFeasible());
    assertTrue(
        infRes.getConflicts().stream().anyMatch(c -> c.contains("cannot beat competitor r3")));

    // 2. Feasible symbolic LP tuning on r2 -> r1 import!
    SymbolicRepairPlan lpPlan =
        SymbolicRepairPlan.builder()
            .addTargetPrefix(P)
            .addLocalizedTarget("r1|bgp|default")
            .putEdgeDirective(
                VRF,
                "r2",
                "r1",
                P,
                SymbolicEdgeDirective.symbolicTune(
                    100L,
                    500L,
                    null,
                    null,
                    null,
                    null,
                    Collections.emptyList(),
                    Collections.emptyList(),
                    false,
                    false))
            .putNodeSelection(
                "r1",
                VRF,
                P,
                new NodeSelectionDirective(
                    SelectionMode.PREFER_PEERS,
                    ImmutableSet.of("r2"),
                    Collections.emptyList(),
                    null,
                    Collections.emptyList()))
            .build();
    SymbolicSimulationResult okRes =
        SelectiveSymbolicSimulator.simulate(
            base, insp, lpPlan, ImmutableList.of(wpR2), ImmutableList.of(wpR2));
    assertTrue("Conflicts: " + okRes.getConflicts(), okRes.isFeasible());
    assertTrue(okRes.isDependencyGraphAcyclic());
    assertEquals(
        ImmutableSet.of("r2"),
        okRes.getSelectedNextHops().get(SymbolicRepairPlan.nodeKey("r1", VRF, P)));
    assertTrue(
        okRes.getContracts().get("r1|default").getAssumptions().stream()
            .anyMatch(a -> a.getLhs().getField() == RouteField.LOCAL_PREF));
  }

  @Test
  public void jointLocalPreferenceRequirementsNeedOneAssignment() throws IOException {
    SimulationSnapshot base = snapshot(origin(), receiver());
    SymbolicEdgeDirective tune =
        SymbolicEdgeDirective.symbolicTune(
            100L, 200L, null, null, null, null, ImmutableSet.of(), ImmutableSet.of(), false, false);
    SymbolicRepairPlan plan = scope(P).putEdgeDirective(VRF, "r1", "r2", P, tune).build();
    ObservationPoint lp =
        ObservationPoint.bestRoute(VRF, "r2", PrefixTarget.of(P), RouteField.LOCAL_PREF);
    SymbolicConstraint low =
        new SymbolicConstraint(lp, ConstraintOp.LE, ConstraintValue.ofLong(120));
    SymbolicConstraint high =
        new SymbolicConstraint(lp, ConstraintOp.GE, ConstraintValue.ofLong(180));
    assertTrue(run(base, plan, intent(low)).isFeasible());
    assertTrue(run(base, plan, intent(high)).isFeasible());
    NetworkIntent both = intent(low, high);
    SymbolicSimulationResult result = run(base, plan, both);
    assertEquals(ImmutableList.of(both), result.getUnsatisfiedViolatedIntents());
    assertFalse(result.isFeasible());
    assertFalse(result.getConflicts().isEmpty());
  }

  @Test
  public void fixedSinglePathProcessCannotPromiseEcmp() throws IOException {
    Router a = new Router(1, 65100).originate(P, 0).link(3).peer(3, 65300);
    Router b = new Router(2, 65100).originate(P, 0).link(3).peer(3, 65300);
    Router client = new Router(3, 65300).link(1).link(2).peer(1, 65100).peer(2, 65100);
    SimulationSnapshot single = snapshot(a, b, client);
    SymbolicRepairPlan request =
        scope(P)
            .putNodeSelection(
                "r3",
                VRF,
                P,
                new NodeSelectionDirective(
                    SelectionMode.PREFER_PEERS,
                    ImmutableSet.of("r1", "r2"),
                    ImmutableSet.of(),
                    null,
                    ImmutableList.of()))
            .build();
    String key = SymbolicRepairPlan.nodeKey("r3", VRF, P);
    assertEquals(1, run(single, scope(P).build()).getSelectedNextHops().get(key).size());
    client.bgp.add(" maximum-paths 2");
    SimulationSnapshot multi = snapshot(a, b, client);
    SymbolicSimulationResult allowed = run(multi, request);
    assertEquals(
        ImmutableSet.of("r1", "r2"), run(multi, scope(P).build()).getSelectedNextHops().get(key));
    assertTrue(allowed.getConflicts().toString(), allowed.isFeasible());
    SymbolicSimulationResult impossible = run(single, request);
    assertFalse("Two winners on a fixed single-path process", impossible.isFeasible());
    assertFalse(impossible.getConflicts().isEmpty());
  }

  @Test
  public void kahnIncludesBothProvidersOfRelativeAssumptions() throws IOException {
    // r2 and r3 each prefer their directly attached origin. The opposite border offers a longer
    // backup. Both chosen paths are acyclic, but their relative preference assumptions cross.
    Router a = new Router(1, 65001).originate(P, 0).link(2).peer(2, 65002);
    Router b = new Router(2, 65002).link(1).link(3).peer(1, 65001).peer(3, 65003);
    Router c = new Router(3, 65003).link(2).link(4).peer(2, 65002).peer(4, 65004);
    Router d = new Router(4, 65004).originate(P, 0).link(3).peer(3, 65003);
    SimulationSnapshot base = snapshot(a, b, c, d);
    SymbolicSimulationResult result = run(base, scope(P).build(), reach("r2", P), reach("r3", P));
    assertEquals("r1", best(result, "r2", P).getNextHopPeer());
    assertEquals("r4", best(result, "r3", P).getNextHopPeer());
    assertTrue(result.getContracts().get("r1|default").getAssumptions().isEmpty());
    assertTrue(result.getContracts().get("r4|default").getAssumptions().isEmpty());
    DeviceContract r2 = result.getContracts().get("r2|default");
    DeviceContract r3 = result.getContracts().get("r3|default");
    boolean cycle =
        r2.getReferencedNeighbors().contains("r3") && r3.getReferencedNeighbors().contains("r2");
    assertEquals(
        "Kahn result for " + r2.getReferencedNeighbors() + " and " + r3.getReferencedNeighbors(),
        !cycle,
        result.isDependencyGraphAcyclic());
    if (cycle) {
      assertFalse(result.isFeasible());
    }
  }
}
