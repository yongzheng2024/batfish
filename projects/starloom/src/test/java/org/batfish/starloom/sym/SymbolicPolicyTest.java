package org.batfish.starloom.sym;

import static org.batfish.starloom.fixtures.BgpFixtures.P;
import static org.batfish.starloom.fixtures.BgpFixtures.Q;
import static org.batfish.starloom.fixtures.BgpFixtures.VRF;
import static org.batfish.starloom.fixtures.BgpFixtures.colored;
import static org.batfish.starloom.fixtures.BgpFixtures.inbound;
import static org.batfish.starloom.fixtures.BgpFixtures.shadowedPermit;
import static org.batfish.starloom.fixtures.ConcreteReplay.replay;
import static org.batfish.starloom.fixtures.ExpansionFixtures.evaluate;
import static org.batfish.starloom.fixtures.ExpansionFixtures.solvePolicy;
import static org.batfish.starloom.fixtures.IosFixtures.simulateConfigs;
import static org.batfish.starloom.fixtures.RouteGoals.absent;
import static org.batfish.starloom.fixtures.RouteGoals.edit;
import static org.batfish.starloom.fixtures.RouteGoals.intent;
import static org.batfish.starloom.fixtures.RouteGoals.reach;
import static org.batfish.starloom.sym.SymbolicFixtures.isolate;
import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertNotNull;
import static org.junit.Assert.assertTrue;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableMap;
import com.google.common.collect.ImmutableSet;
import java.io.IOException;
import java.util.Collections;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import org.batfish.datamodel.bgp.community.StandardCommunity;
import org.batfish.starloom.model.NetworkIntent;
import org.batfish.starloom.model.ReactiveMessage.Option;
import org.batfish.starloom.model.StarLoomEdit;
import org.batfish.starloom.model.StarLoomEdit.Kind;
import org.batfish.starloom.reactive.ConstraintEvaluator;
import org.batfish.starloom.reactive.SelectiveSymbolicBackend;
import org.batfish.starloom.reactive.SimulationBackend.EvaluationOutcome;
import org.batfish.starloom.reactive.SimulationBackend.SimulationMode;
import org.batfish.starloom.reactive.StarLoomEngine.StarLoomResult;
import org.batfish.starloom.sim.BatfishSimulationAdapter.SimulationSnapshot;
import org.batfish.starloom.sim.PolicySliceInspector;
import org.batfish.starloom.sym.SelectiveSymbolicSimulator.SymbolicSimulationResult;
import org.batfish.starloom.sym.SymbolicRepairPlan.SymbolicEdgeDirective;
import org.junit.Test;

/** Symbolic list edits, route-map replay and protected sibling exports. */
public final class SymbolicPolicyTest {
  @Test
  public void testSolvedPrefixListMustReplay() throws IOException {
    SimulationSnapshot base = shadowedPermit();
    List<NetworkIntent> goals = ImmutableList.of(intent(reach()));
    StarLoomResult concrete = solvePolicy(base, goals, SimulationMode.CONCRETE);
    assertTrue(concrete.isSolved());
    assertEquals(2, concrete.getBestCost());
    StarLoomResult symbolic = solvePolicy(base, goals, SimulationMode.SELECTIVE_SYMBOLIC);
    assertTrue("A cost-2 rebind exists", symbolic.isSolved());
    List<StarLoomEdit> selected = symbolic.getBestSolution().getNormalizedEdits();
    assertTrue(
        "A verified solution must work under first-match evaluation: " + selected,
        new ConstraintEvaluator(replay(base, selected)).evaluate(reach()));
  }

  private static void checkPrefixEntry(Map<String, String> params, boolean permit)
      throws IOException {
    SimulationSnapshot base =
        inbound(
            "ip prefix-list OLD permit 198.51.100.0/24\n"
                + "route-map INBOUND permit 10\n match ip address prefix-list OLD\n");
    List<StarLoomEdit> edits =
        ImmutableList.of(edit(Kind.ADD_PREFIX_LIST_ENTRY, "r1", "OLD", params));
    assertFalse(new ConstraintEvaluator(base).evaluate(reach()));
    assertEquals(permit, new ConstraintEvaluator(replay(base, edits)).evaluate(reach()));
    EvaluationOutcome result =
        evaluate(
            new SelectiveSymbolicBackend(false), base, edits, ImmutableList.of(intent(reach())));
    assertTrue(result.ranSymbolicSimulation());
    assertEquals(
        "Prefix-list entry " + params + " evaluated on " + P, permit, result.isSatisfied());
    assertEquals(
        permit, result.getSymbolicResult().getSatisfiedViolatedIntents().contains(intent(reach())));
  }

  @Test
  public void testAppendedExactPermit() throws IOException {
    checkPrefixEntry(ImmutableMap.of("prefix", P.toString(), "action", "PERMIT"), true);
  }

  @Test
  public void testAppendedDenyCannotGrantAccess() throws IOException {
    checkPrefixEntry(ImmutableMap.of("prefix", P.toString(), "action", "DENY"), false);
  }

  @Test
  public void testPrefixLengthRangeMatchesMoreSpecific() throws IOException {
    checkPrefixEntry(
        ImmutableMap.of("prefix", "192.0.0.0/16", "ge", "24", "le", "24", "action", "PERMIT"),
        true);
  }

  @Test
  public void testPrefixLengthRangeRejectsShorterMask() throws IOException {
    checkPrefixEntry(
        ImmutableMap.of("prefix", "192.0.0.0/16", "ge", "25", "le", "26", "action", "PERMIT"),
        false);
  }

  private static void checkCommunityEntry(boolean match) throws IOException {
    SimulationSnapshot base = colored("standard COLOR permit 101:7", "102:1");
    String action = match ? "PERMIT" : "DENY";
    List<StarLoomEdit> edits =
        ImmutableList.of(
            edit(
                Kind.ADD_COMMUNITY_LIST_ENTRY,
                "r1",
                "COLOR",
                ImmutableMap.of("action", action, "communities", "102:1")));
    assertTrue(new ConstraintEvaluator(base).evaluate(reach()));
    assertEquals(match, new ConstraintEvaluator(replay(base, edits)).evaluate(absent()));
    EvaluationOutcome result =
        evaluate(
            new SelectiveSymbolicBackend(false), base, edits, ImmutableList.of(intent(absent())));
    assertTrue(result.ranSymbolicSimulation());
    assertEquals(
        action + " 102:1 in COLOR controls the outer deny clause",
        match,
        result.getSymbolicResult().getSatisfiedViolatedIntents().contains(intent(absent())));
    assertEquals(match, result.isSatisfied());
  }

  @Test
  public void testCommunityListDenyIsNotAMatch() throws IOException {
    checkCommunityEntry(false);
  }

  @Test
  public void testCommunityListPermitActivatesDeny() throws IOException {
    checkCommunityEntry(true);
  }

  /**
   * Shared upstream export object: whitelisting {@code r2|route_map|RM_SHARED} in-place detects the
   * sibling isolation leak on r3 AND flags {@code sharedObjectSliceOverlaps}; using per-peer split
   * preserves r3's isolation + Q Fixed Propagation guardrail with zero overlap.
   */
  @Test
  public void testSharedExportSiblingLeakDetectionAndTier2FixedPropagation() throws IOException {
    Map<String, String> cfgs = new LinkedHashMap<>();
    cfgs.put(
        "r1",
        "hostname r1\n"
            + "interface Ethernet0/0\n ip address 10.0.12.1 255.255.255.252\n!\n"
            + "router bgp 65001\n bgp router-id 1.1.1.1\n"
            + " neighbor 10.0.12.2 remote-as 65002\n!\n");
    cfgs.put(
        "r2",
        "hostname r2\n"
            + "interface Loopback0\n ip address 192.0.2.1 255.255.255.0\n!\n"
            + "interface Loopback1\n ip address 198.51.100.1 255.255.255.0\n!\n"
            + "interface Ethernet0/0\n ip address 10.0.12.2 255.255.255.252\n!\n"
            + "interface Ethernet0/1\n ip address 10.0.23.1 255.255.255.252\n!\n"
            + "ip prefix-list PL_Q seq 5 permit 198.51.100.0/24\n!\n"
            + "route-map RM_SHARED permit 5\n match ip address prefix-list PL_Q\n!\n"
            + "route-map RM_SHARED deny 10\n!\n"
            + "router bgp 65002\n bgp router-id 2.2.2.2\n"
            + " network 192.0.2.0 mask 255.255.255.0\n"
            + " network 198.51.100.0 mask 255.255.255.0\n"
            + " neighbor 10.0.12.1 remote-as 65001\n"
            + " neighbor 10.0.12.1 route-map RM_SHARED out\n"
            + " neighbor 10.0.23.2 remote-as 65003\n"
            + " neighbor 10.0.23.2 route-map RM_SHARED out\n!\n");
    cfgs.put(
        "r3",
        "hostname r3\n"
            + "interface Ethernet0/0\n ip address 10.0.23.2 255.255.255.252\n!\n"
            + "router bgp 65003\n bgp router-id 3.3.3.3\n"
            + " neighbor 10.0.23.1 remote-as 65002\n!\n");

    SimulationSnapshot base = simulateConfigs(cfgs);
    PolicySliceInspector insp = new PolicySliceInspector(base);
    NetworkIntent r1ReachP = SymbolicFixtures.reach("r1", VRF, P);
    NetworkIntent r3IsoP = isolate("r3", VRF, P);
    NetworkIntent r3ReachQ = SymbolicFixtures.reach("r3", VRF, Q);
    List<NetworkIntent> all = ImmutableList.of(r1ReachP, r3IsoP, r3ReachQ);

    // 1. In-place whitelisting of RM_SHARED leaks P to r3!
    SymbolicRepairPlan inPlacePlan =
        SymbolicRepairPlan.builder()
            .addTargetPrefix(P)
            .addLocalizedTarget("r2|route_map|RM_SHARED")
            .build();
    SymbolicSimulationResult leakRes =
        SelectiveSymbolicSimulator.simulate(
            base, insp, inPlacePlan, all, ImmutableList.of(r1ReachP));
    assertFalse("In-place edit must be flagged infeasible due to r3 leak", leakRes.isFeasible());
    assertFalse("Sibling leak must be explicitly reported", leakRes.getSiblingLeakages().isEmpty());
    assertEquals(ImmutableList.of(r3IsoP), leakRes.getRegressedIntactIntents());
    assertEquals(
        ImmutableSet.of("r1|default", "r3|default"),
        leakRes.getSharedObjectSliceOverlaps().get("r2|route_map|RM_SHARED"));

    // 2. Per-peer split onto dedicated RM_SHARED_R1 isolates r3 and pins Q in Tier-2 guardrails!
    SymbolicRepairPlan splitPlan =
        SymbolicRepairPlan.builder()
            .addTargetPrefix(P)
            .addLocalizedTarget("r2|route_map|RM_SHARED_R1")
            .putEdgeDirective(VRF, "r2", "r1", P, SymbolicEdgeDirective.allow(true))
            .build();
    SymbolicSimulationResult splitRes =
        SelectiveSymbolicSimulator.simulate(base, insp, splitPlan, all, ImmutableList.of(r1ReachP));
    assertTrue("Conflicts: " + splitRes.getConflicts(), splitRes.isFeasible());
    assertTrue(splitRes.getSiblingLeakages().isEmpty());
    assertTrue(splitRes.getSharedObjectSliceOverlaps().isEmpty());
  }

  /**
   * Clause-by-clause replay of newly created / cloned route-map ({@code CREATE_ROUTE_MAP} + {@code
   * ATTACH_PEER_POLICY} + {@code ADD_RM_CLAUSE} + {@code SET_RM_ATTRIBUTE}): verifies target {@code
   * P} is denied on {@code r1 -> r2}, intact {@code Q} passes through the cloned clause with
   * original community &amp; AS-path prepend preserved, sibling {@code r1 -> r3} is unaffected, and
   * {@code sharedObjectSliceOverlaps} is empty.
   */
  @Test
  public void testClonedNewRouteMapMultiClauseReplay() throws IOException {
    Map<String, String> cfgs = new LinkedHashMap<>();
    cfgs.put(
        "r1",
        "hostname r1\n"
            + "interface Loopback0\n ip address 192.0.2.1 255.255.255.0\n!\n"
            + "interface Loopback1\n ip address 198.51.100.1 255.255.255.0\n!\n"
            + "interface Ethernet0/0\n ip address 10.0.12.1 255.255.255.252\n!\n"
            + "interface Ethernet0/1\n ip address 10.0.13.1 255.255.255.252\n!\n"
            + "ip prefix-list PL_ALL seq 5 permit 192.0.2.0/24\n"
            + "ip prefix-list PL_ALL seq 10 permit 198.51.100.0/24\n!\n"
            + "route-map EXPORT_SHARED permit 10\n"
            + " match ip address prefix-list PL_ALL\n"
            + " set community 500:200\n"
            + " set as-path prepend 65001\n!\n"
            + "router bgp 65001\n bgp router-id 1.1.1.1\n"
            + " network 192.0.2.0 mask 255.255.255.0\n"
            + " network 198.51.100.0 mask 255.255.255.0\n"
            + " neighbor 10.0.12.2 remote-as 65002\n"
            + " neighbor 10.0.12.2 route-map EXPORT_SHARED out\n"
            + " neighbor 10.0.13.2 remote-as 65003\n"
            + " neighbor 10.0.13.2 route-map EXPORT_SHARED out\n!\n");
    cfgs.put(
        "r2",
        "hostname r2\n"
            + "interface Ethernet0/0\n ip address 10.0.12.2 255.255.255.252\n!\n"
            + "router bgp 65002\n bgp router-id 2.2.2.2\n"
            + " neighbor 10.0.12.1 remote-as 65001\n!\n");
    cfgs.put(
        "r3",
        "hostname r3\n"
            + "interface Ethernet0/0\n ip address 10.0.13.2 255.255.255.252\n!\n"
            + "router bgp 65003\n bgp router-id 3.3.3.3\n"
            + " neighbor 10.0.13.1 remote-as 65001\n!\n");

    SimulationSnapshot base = simulateConfigs(cfgs);
    PolicySliceInspector insp = new PolicySliceInspector(base);
    NetworkIntent r2IsoP = isolate("r2", "default", P);
    NetworkIntent r2ReachQ = SymbolicFixtures.reach("r2", "default", Q);
    NetworkIntent r3ReachP = SymbolicFixtures.reach("r3", "default", P);

    // Construct the exact reactive Option emitted by PolicyObjectRepairHelper for per-peer split.
    List<StarLoomEdit> splitEdits =
        ImmutableList.of(
            new StarLoomEdit(
                StarLoomEdit.Kind.CREATE_PREFIX_LIST,
                "r1",
                "PL_DENY_P",
                ImmutableMap.of("prefixes", P.toString()),
                "create deny prefix list"),
            new StarLoomEdit(
                StarLoomEdit.Kind.CREATE_ROUTE_MAP,
                "r1",
                "EXPORT_SHARED_R2",
                ImmutableMap.of(),
                "clone shared route-map"),
            new StarLoomEdit(
                StarLoomEdit.Kind.ATTACH_PEER_POLICY,
                "r1",
                "EXPORT_SHARED_R2",
                ImmutableMap.of(
                    "vrf", "default",
                    "peerDevice", "r2",
                    "direction", "out",
                    "routeMap", "EXPORT_SHARED_R2"),
                "attach cloned route-map to r2"),
            new StarLoomEdit(
                StarLoomEdit.Kind.ADD_RM_CLAUSE,
                "r1",
                "EXPORT_SHARED_R2",
                ImmutableMap.of("seq", "5", "action", "DENY", "matchPrefixLists", "PL_DENY_P"),
                "deny P"),
            new StarLoomEdit(
                StarLoomEdit.Kind.ADD_RM_CLAUSE,
                "r1",
                "EXPORT_SHARED_R2",
                ImmutableMap.of("seq", "10", "action", "PERMIT", "matchPrefixLists", "PL_ALL"),
                "cloned permit clause"),
            new StarLoomEdit(
                StarLoomEdit.Kind.SET_RM_ATTRIBUTE,
                "r1",
                "EXPORT_SHARED_R2",
                ImmutableMap.of("seq", "10", "attribute", "setCommunity", "value", "500:200"),
                "preserve set community"),
            new StarLoomEdit(
                StarLoomEdit.Kind.SET_RM_ATTRIBUTE,
                "r1",
                "EXPORT_SHARED_R2",
                ImmutableMap.of("seq", "10", "attribute", "asPathPrepend", "value", "65001"),
                "preserve prepend"));

    Option splitOpt =
        new Option(
            "split_clone_r2",
            ImmutableList.of(),
            r2IsoP.getGoalConstraints(),
            splitEdits,
            ImmutableList.of("r1:route_map:EXPORT_SHARED"),
            ImmutableList.of(
                "r1:prefix_list:PL_DENY_P", "r1:route_map:EXPORT_SHARED_R2", "r1:bgp:default"),
            ImmutableList.of());

    SymbolicSimulationResult res =
        SelectiveSymbolicSimulator.simulate(
            base,
            insp,
            SymbolicRepairPlan.fromReactivePlan(
                base,
                insp,
                ImmutableList.of(r2IsoP, r2ReachQ),
                ImmutableList.of(splitOpt),
                Collections.emptyList()),
            ImmutableList.of(r2IsoP, r2ReachQ, r3ReachP),
            ImmutableList.of(r2IsoP));

    assertTrue("Conflicts: " + res.getConflicts(), res.isFeasible());
    assertTrue(res.getSharedObjectSliceOverlaps().isEmpty());
    // P is blocked on r2, still reachable on r3.
    assertFalse(res.getConvergedRoutes().containsKey("r2|default|" + P));
    assertTrue(res.getConvergedRoutes().containsKey("r3|default|" + P));
    // Q passed through cloned clause 10 on EXPORT_SHARED_R2 preserving 500:200 AND prepend!
    SymbolicRouteState r2Q = res.getConvergedRoutes().get("r2|default|" + Q);
    assertNotNull(r2Q);
    assertTrue(r2Q.getConcreteCommunities().contains(StandardCommunity.parse("500:200")));
    assertEquals(2L, r2Q.getAsPathLen().getConstant());
  }
}
