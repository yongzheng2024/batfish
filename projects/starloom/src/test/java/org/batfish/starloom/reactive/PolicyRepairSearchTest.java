package org.batfish.starloom.reactive;

import static org.batfish.starloom.fixtures.ConcreteReplay.replay;
import static org.batfish.starloom.fixtures.ConcreteReplay.witness;
import static org.batfish.starloom.fixtures.IosFixtures.communityPeer;
import static org.batfish.starloom.fixtures.IosFixtures.link;
import static org.batfish.starloom.fixtures.IosFixtures.peer;
import static org.batfish.starloom.fixtures.IosFixtures.routers;
import static org.batfish.starloom.fixtures.SearchFixtures.DEFAULT;
import static org.batfish.starloom.fixtures.SearchFixtures.NETWORKS;
import static org.batfish.starloom.fixtures.SearchFixtures.ORIGIN;
import static org.batfish.starloom.fixtures.SearchFixtures.P;
import static org.batfish.starloom.fixtures.SearchFixtures.Q;
import static org.batfish.starloom.fixtures.SearchFixtures.T;
import static org.batfish.starloom.fixtures.SearchFixtures.bgp;
import static org.batfish.starloom.fixtures.SearchFixtures.community;
import static org.batfish.starloom.fixtures.SearchFixtures.communityChain;
import static org.batfish.starloom.fixtures.SearchFixtures.denied;
import static org.batfish.starloom.fixtures.SearchFixtures.intent;
import static org.batfish.starloom.fixtures.SearchFixtures.option;
import static org.batfish.starloom.fixtures.SearchFixtures.policyPair;
import static org.batfish.starloom.fixtures.SearchFixtures.present;
import static org.batfish.starloom.fixtures.SearchFixtures.solve;
import static org.batfish.starloom.fixtures.SearchFixtures.spec;
import static org.batfish.starloom.fixtures.SearchFixtures.synth;
import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertTrue;
import static org.junit.Assert.fail;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableMap;
import com.google.common.collect.ImmutableSet;
import java.io.IOException;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import org.batfish.starloom.model.DeviceContract;
import org.batfish.starloom.model.NetworkIntent;
import org.batfish.starloom.model.PrefixTarget;
import org.batfish.starloom.model.ReactiveMessage.Option;
import org.batfish.starloom.model.SpecPredicate;
import org.batfish.starloom.model.StarLoomEdit;
import org.batfish.starloom.model.StarLoomEdit.Kind;
import org.batfish.starloom.model.SymbolicConstraint;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintOp;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintValue;
import org.batfish.starloom.model.SymbolicConstraint.ObservationPoint;
import org.batfish.starloom.model.SymbolicConstraint.RouteField;
import org.batfish.starloom.reactive.ContractSynthesizer.SynthesisResult;
import org.batfish.starloom.reactive.StarLoomEngine.EngineConfig;
import org.batfish.starloom.reactive.StarLoomEngine.RepairSolution;
import org.batfish.starloom.reactive.StarLoomEngine.SearchMode;
import org.batfish.starloom.reactive.StarLoomEngine.StarLoomResult;
import org.batfish.starloom.sim.BatfishSimulationAdapter.SimulationSnapshot;
import org.batfish.starloom.sim.PolicySliceInspector;
import org.junit.Test;

/** End-to-end policy repairs with competing candidates and protected prefixes. */
public final class PolicyRepairSearchTest {
  private static NetworkIntent length(int len) {
    return intent(
        new SymbolicConstraint(
            ObservationPoint.bestRoute("r1", PrefixTarget.of(P), RouteField.AS_PATH_LEN),
            ConstraintOp.EQ,
            ConstraintValue.ofLong(len)));
  }

  private SimulationSnapshot prepends(boolean ibgp) throws IOException {
    return policyPair(
        "route-map IN permit 10\n set as-path prepend 90 90 90\n!\n",
        "route-map OUT permit 10\n set as-path prepend 90\n!\n",
        " neighbor 10.0.12.2 route-map IN in\n",
        " neighbor 10.0.12.1 route-map OUT out\n",
        ibgp);
  }

  private static StarLoomEdit setPrepend(String dev, String map, String value) {
    return new StarLoomEdit(
        Kind.SET_RM_ATTRIBUTE,
        dev,
        map,
        ImmutableMap.of("seq", "10", "attribute", "asPathPrepend", "value", value),
        "adjust the matched prepend");
  }

  @Test
  public void testDualPrependCanReduceImportAlone() throws IOException {
    SimulationSnapshot snap = prepends(false);
    NetworkIntent goal = length(3);
    assertTrue(new ConstraintEvaluator(snap).evaluateIntent(length(5)));
    SimulationSnapshot witness = replay(snap, ImmutableList.of(setPrepend("r1", "IN", "90")));
    assertTrue(new ConstraintEvaluator(witness).evaluateIntent(goal));
    assertEquals(
        "Keeping the export prepend and reducing import is a verified one-edit repair",
        1,
        solve(snap, EngineConfig.builder().setMaxCost(1), goal).getBestCost());
  }

  @Test
  public void testBothPrependsCanBeCleared() throws IOException {
    for (boolean ibgp : ImmutableList.of(false, true)) {
      SimulationSnapshot snap = prepends(ibgp);
      NetworkIntent want = length(ibgp ? 0 : 1);
      StarLoomResult result = solve(snap, EngineConfig.builder().setMaxCost(2), want);
      assertEquals(2, result.getBestCost());
      assertTrue(
          new ConstraintEvaluator(witness(snap, result.getBestSolution())).evaluateIntent(want));
    }
  }

  @Test
  public void testSafeIbgpImportPrependCanBeShortened() throws IOException {
    SimulationSnapshot snap = prepends(true);
    NetworkIntent goal = length(2);
    assertTrue(new ConstraintEvaluator(snap).evaluateIntent(length(4)));
    SimulationSnapshot witness = replay(snap, ImmutableList.of(setPrepend("r1", "IN", "90")));
    assertTrue(new ConstraintEvaluator(witness).evaluateIntent(goal));
    assertEquals(
        "Retain one copy of the existing foreign ASN on import",
        1,
        solve(snap, EngineConfig.builder().setMaxCost(1), goal).getBestCost());
  }

  @Test
  public void testIsolationAndEcmpOnOneImportWithoutRegressingOtherEcmp() throws IOException {
    // P is one hop shorter via r2 than via r3/r4. Q already balances over r2/r5 and r3/r4.
    // T must be blocked at the same import policy where P and Q share a permit clause.
    SimulationSnapshot base =
        routers(
            link(0, "10.0.12.1")
                + link(1, "10.0.13.1")
                + "ip prefix-list HIDDEN permit 10.10.0.0/16\n"
                + "route-map EDGE deny 7\n match ip address prefix-list HIDDEN\n!\n"
                + "route-map EDGE permit 40\n!\n"
                + bgp(1)
                + " bgp bestpath as-path multipath-relax\n maximum-paths 2\n"
                + peer("10.0.12.2", 2)
                + " neighbor 10.0.12.2 route-map EDGE in\n"
                + peer("10.0.13.2", 3),
            link(0, "10.0.12.2")
                + link(1, "10.0.25.1")
                + "interface Loopback0\n ip address 192.0.2.2 255.255.255.0\n!\n"
                + "interface Loopback2\n ip address 203.0.113.1 255.255.255.0\n!\n"
                + bgp(2)
                + " network 192.0.2.0 mask 255.255.255.0\n"
                + " network 203.0.113.0 mask 255.255.255.0\n"
                + peer("10.0.25.2", 5)
                + peer("10.0.12.1", 1),
            link(0, "10.0.13.2")
                + link(1, "10.0.34.1")
                + bgp(3)
                + peer("10.0.13.1", 1)
                + peer("10.0.34.2", 4),
            link(0, "10.0.34.2") + ORIGIN + bgp(4) + NETWORKS + peer("10.0.34.1", 3),
            link(0, "10.0.25.2")
                + "interface Loopback0\n ip address 198.51.100.2 255.255.255.0\n!\n"
                + bgp(5)
                + " network 198.51.100.0 mask 255.255.255.0\n"
                + peer("10.0.25.1", 2));
    NetworkIntent isolate = spec(SpecPredicate.Type.ISOLATION, "r1", T);
    NetworkIntent balance =
        NetworkIntent.fromSpecPredicate(
            new SpecPredicate(
                SpecPredicate.Type.LOAD_BALANCING,
                "r1",
                P,
                null,
                2,
                SpecPredicate.SourceLabel.BROKEN_REMOVED));
    NetworkIntent keep =
        NetworkIntent.fromSpecPredicate(
            new SpecPredicate(
                SpecPredicate.Type.LOAD_BALANCING,
                "r1",
                Q,
                null,
                2,
                SpecPredicate.SourceLabel.INTACT));
    ConstraintEvaluator before = new ConstraintEvaluator(base);
    assertFalse(before.evaluateIntent(isolate));
    assertFalse(before.evaluateIntent(balance));
    assertTrue(before.evaluateIntent(keep));

    StarLoomResult result =
        solve(
            base,
            EngineConfig.builder().setMaxCost(8).setSearchMode(SearchMode.FIRST_OPTIMAL),
            isolate,
            balance,
            keep);
    assertEquals(result.getTerminationReason().toString(), 8, result.getBestCost());
    RepairSolution solution = result.getBestSolution();
    ConstraintEvaluator after =
        new ConstraintEvaluator(replay(base, solution.getNormalizedEdits()));
    assertTrue(after.evaluateIntent(isolate));
    assertTrue(after.evaluateIntent(balance));
    assertTrue(after.evaluateIntent(keep));
    DeviceContract contract = solution.getContracts().get("r1|default");
    assertTrue(contract.getProtectedPrefixes().contains(Q));
    SymbolicConstraint tie =
        new SymbolicConstraint(
            ObservationPoint.bestRoute("r3", PrefixTarget.of(Q), RouteField.AS_PATH_LEN),
            ConstraintOp.EQ,
            ConstraintValue.relativeRef(
                ObservationPoint.bestRoute("r2", PrefixTarget.of(Q), RouteField.AS_PATH_LEN), 0));
    assertTrue(contract.getAssumptions().toString(), contract.getAssumptions().contains(tie));
    assertTrue(solution.isContractsWitnessed());
  }

  @Test
  public void testIndependentIsolationCannotSuppressSafeDenyFlip() throws IOException {
    SimulationSnapshot snap = denied("route-map FILTER deny 1\n!\n");
    NetworkIntent reach = spec(SpecPredicate.Type.REACHABILITY, "r1", P);
    NetworkIntent isolated = spec(SpecPredicate.Type.ISOLATION, "r3", Q);
    StarLoomResult alone = solve(snap, EngineConfig.builder().setMaxCost(2), reach);
    assertEquals(2, alone.getBestCost());
    assertTrue(
        new ConstraintEvaluator(witness(snap, alone.getBestSolution())).evaluateIntent(isolated));
    assertEquals(
        "r3 has no adjacency to the repaired pair",
        2,
        solve(snap, EngineConfig.builder().setMaxCost(2), reach, isolated).getBestCost());
  }

  @Test
  public void testEarlierFreeSequenceBeforeContiguousClauses() throws IOException {
    SimulationSnapshot snap =
        denied(
            "ip prefix-list OTHER permit 203.0.113.0/24\n"
                + "route-map FILTER permit 9\n match ip address prefix-list OTHER\n!\n"
                + "route-map FILTER deny 10\n!\n");
    NetworkIntent reach = spec(SpecPredicate.Type.REACHABILITY, "r1", P);
    NetworkIntent isolated = spec(SpecPredicate.Type.ISOLATION, "r1", Q);
    List<StarLoomEdit> feasible =
        ImmutableList.of(
            new StarLoomEdit(
                Kind.CREATE_PREFIX_LIST,
                "r2",
                "ONLY_P",
                ImmutableMap.of("action", "PERMIT", "prefixes", P.toString()),
                "match P"),
            new StarLoomEdit(
                Kind.ADD_RM_CLAUSE,
                "r2",
                "FILTER",
                ImmutableMap.of("seq", "8", "action", "PERMIT", "matchPrefixLists", "ONLY_P"),
                "permit only P"));
    ConstraintEvaluator after = new ConstraintEvaluator(replay(snap, feasible));
    assertTrue(after.evaluateIntent(reach));
    assertTrue(after.evaluateIntent(isolated));
    assertTrue(
        solve(
                snap,
                EngineConfig.builder().setMaxCost(StarLoomEdit.totalCost(feasible)),
                reach,
                isolated)
            .isSolved());
    PolicySliceInspector inspector = new PolicySliceInspector(snap);
    ReactiveContext ctx = new ReactiveContext(snap, inspector, ImmutableList.of(isolated));
    Map<String, Option> options = new LinkedHashMap<>();
    PolicyObjectRepairHelper.proposeUnblockPolicyEdits(
        "r2",
        "r1",
        "out",
        inspector.getExportTrace("r2", "r1", P),
        P,
        present("r2", P),
        reach.getGoalConstraints().first(),
        ctx,
        options);
    for (Option o : options.values()) {
      ConstraintEvaluator candidate = new ConstraintEvaluator(replay(snap, o.getEdits()));
      if (candidate.evaluateIntent(reach) && candidate.evaluateIntent(isolated)) {
        return;
      }
    }
    fail("No local guarded permit proposed despite the verified slot at 8");
  }

  @Test
  public void testProtectedPrefixAndCommunityFollowSharedPolicy() throws IOException {
    SimulationSnapshot snap =
        communityChain(DEFAULT, true, "ip community-list standard REQUIRED permit 3:10\n", "");
    NetworkIntent reach = spec(SpecPredicate.Type.REACHABILITY, "r1", P);
    NetworkIntent keep = spec(SpecPredicate.Type.REACHABILITY, "r1", Q);
    StarLoomEdit edit =
        new StarLoomEdit(
            Kind.SET_RM_ATTRIBUTE,
            "r1",
            "MATCH",
            ImmutableMap.of("seq", "10", "attribute", "localPref", "value", "125"),
            "raise preference");
    SimulationSnapshot after = replay(snap, ImmutableList.of(edit));
    Option trace =
        option(
            ImmutableList.of(present("r2", P)),
            reach.getGoalConstraints().first(),
            ImmutableList.of(edit),
            ImmutableSet.of());
    DeviceContract c =
        synth(after, reach, ImmutableList.of(edit), trace, keep).getContracts().get("r1|default");
    assertTrue(c.getProtectedPrefixes().contains(Q));
    assertFalse(c.getRepairPrefixes().contains(Q));
    assertTrue(c.getGuarantees().containsAll(keep.getGoalConstraints()));
    assertTrue(c.getAssumptions().contains(community("r2", DEFAULT, Q, "3:10")));
  }

  @Test
  public void testModifiedAclProtectsOtherPrefixesUsingIt() throws IOException {
    SimulationSnapshot snap =
        routers(
            "ip access-list extended OUT\n"
                + " deny ip any 192.0.2.0 0.0.0.255\n permit ip any any\n!\n"
                + link(0, "10.0.12.1").replace("!\n", " ip access-group OUT out\n!\n")
                + bgp(1)
                + communityPeer("10.0.12.2", 2),
            link(0, "10.0.12.2") + ORIGIN + bgp(2) + NETWORKS + communityPeer("10.0.12.1", 1));
    NetworkIntent reach = spec(SpecPredicate.Type.REACHABILITY, "r1", P);
    NetworkIntent keep = spec(SpecPredicate.Type.REACHABILITY, "r1", Q);
    StarLoomResult result =
        solve(snap, EngineConfig.builder().setSearchMode(SearchMode.ALL_OPTIMAL), reach, keep);
    assertTrue(result.isSolved());
    RepairSolution modified =
        result.getSolutions().stream()
            .filter(
                sol ->
                    sol.getNormalizedEdits().stream()
                        .anyMatch(e -> e.getKind() == Kind.FLIP_ACL_LINE))
            .findFirst()
            .get();
    assertTrue(new ConstraintEvaluator(witness(snap, modified)).evaluateIntent(keep));
    assertTrue(
        "Q uses the same outbound ACL as P",
        modified.getContracts().get("r1|default").getProtectedPrefixes().contains(Q));
  }

  @Test
  public void testSpecializedRedirectPreservesEarlierSharedListAndIntactPrefix()
      throws IOException {
    // Clause 5 shares PL and also requires an absent community. Q already uses clause 10.
    String policy =
        "ip prefix-list PL permit 198.51.100.0/24\n"
            + "ip prefix-list ONLY_P permit 192.0.2.0/24\n"
            + "ip community-list standard EXTRA permit 9:9\n"
            + "route-map FILTER deny 5\n"
            + " match ip address prefix-list PL\n"
            + " match community EXTRA\n"
            + "!\n"
            + "route-map FILTER permit 10\n"
            + " match ip address prefix-list PL\n"
            + " set as-path prepend 2\n"
            + "!\n"
            + "route-map FILTER permit 20\n"
            + "!\n";
    SimulationSnapshot snap = denied(policy);
    SymbolicConstraint want = length(2).getGoalConstraints().first();
    SymbolicConstraint keep =
        new SymbolicConstraint(
            ObservationPoint.bestRoute("r1", PrefixTarget.of(Q), RouteField.AS_PATH_LEN),
            ConstraintOp.EQ,
            ConstraintValue.ofLong(2));
    ConstraintEvaluator before = new ConstraintEvaluator(snap);
    assertTrue(before.evaluate(keep));
    assertFalse(before.evaluate(want));
    PolicySliceInspector inspector = new PolicySliceInspector(snap);
    ReactiveContext ctx = new ReactiveContext(snap, inspector, ImmutableList.of(intent(keep)));
    Map<String, Option> options = new LinkedHashMap<>();
    PolicyObjectRepairHelper.proposeUnmatchedSpecializedClauseRedirect(
        inspector.getExportTrace("r2", "r1", P),
        1,
        null,
        ImmutableList.of(),
        want,
        ctx,
        options);
    assertFalse(options.isEmpty());
    for (Option o : options.values()) {
      assertFalse(
          "Extending PL would also change the earlier deny clause",
          o.getEdits().stream().anyMatch(e -> e.getKind() == Kind.ADD_PREFIX_LIST_ENTRY));
      ConstraintEvaluator after = new ConstraintEvaluator(replay(snap, o.getEdits()));
      assertTrue(o.getEdits().toString(), after.evaluateAll(ImmutableList.of(want, keep)));
    }
  }

  @Test
  public void testCoupledIntactPrefixStaysProtectedUpstream() throws IOException {
    // Changing r1's import policy touches both prefixes. r3 merely originates the intact Q.
    String policy = "route-map SHARED permit 10\n!\n";
    SimulationSnapshot snap =
        routers(
            link(0, "10.0.12.1")
                + policy
                + bgp(1)
                + communityPeer("10.0.12.2", 2)
                + " neighbor 10.0.12.2 route-map SHARED in\n",
            link(0, "10.0.12.2")
                + link(1, "10.0.23.1")
                + bgp(2)
                + communityPeer("10.0.12.1", 1)
                + communityPeer("10.0.23.2", 3),
            link(0, "10.0.23.2") + ORIGIN + bgp(3) + NETWORKS + communityPeer("10.0.23.1", 2));
    SymbolicConstraint raised =
        new SymbolicConstraint(
            ObservationPoint.bestRoute("r1", PrefixTarget.of(P), RouteField.LOCAL_PREF),
            ConstraintOp.EQ,
            ConstraintValue.ofLong(125));
    NetworkIntent keep = spec(SpecPredicate.Type.REACHABILITY, "r1", Q);
    StarLoomEdit edit =
        new StarLoomEdit(
            Kind.SET_RM_ATTRIBUTE,
            "r1",
            "SHARED",
            ImmutableMap.of("seq", "10", "attribute", "localPref", "value", "125"),
            "raise preference");
    assertFalse(new ConstraintEvaluator(snap).evaluate(raised));
    SimulationSnapshot repaired = replay(snap, ImmutableList.of(edit));
    assertTrue(new ConstraintEvaluator(repaired).evaluate(raised));
    SynthesisResult syn =
        synth(
            repaired,
            intent(raised),
            ImmutableList.of(edit),
            option(
                ImmutableSet.of(present("r2", P)),
                raised,
                ImmutableList.of(edit),
                ImmutableSet.of()),
            keep);
    assertTrue(syn.getContracts().get("r1|default").getProtectedPrefixes().contains(Q));
    assertTrue(syn.getContracts().get("r2|default").getProtectedPrefixes().contains(Q));
    DeviceContract origin = syn.getContracts().get("r3|default");
    assertTrue(
        "Intact Q should remain protected at its origin: " + origin.getRepairPrefixes(),
        origin.getProtectedPrefixes().contains(Q));
  }

  @Test
  public void testThreeFaultSearchAcrossOriginationAndTwoFilters() throws IOException {
    String deny =
        "ip prefix-list PREFIX permit 192.0.2.0/24\n"
            + "route-map OUT deny 10\n match ip address prefix-list PREFIX\n!\n"
            + "route-map OUT permit 20\n!\n";
    SimulationSnapshot snap =
        routers(
            link(0, "10.0.12.1") + bgp(1) + communityPeer("10.0.12.2", 2),
            link(0, "10.0.12.2")
                + link(1, "10.0.23.1")
                + deny
                + bgp(2)
                + communityPeer("10.0.12.1", 1)
                + communityPeer("10.0.23.2", 3)
                + " neighbor 10.0.12.1 route-map OUT out\n",
            link(0, "10.0.23.2")
                + ORIGIN
                + deny
                + bgp(3)
                + communityPeer("10.0.23.1", 2)
                + " neighbor 10.0.23.1 route-map OUT out\n");
    NetworkIntent reach = spec(SpecPredicate.Type.REACHABILITY, "r1", P);
    StarLoomResult result =
        solve(
            snap,
            EngineConfig.builder()
                .setContributors(ImmutableList.of(new BgpPolicyRepairContributor()))
                .setSearchMode(SearchMode.FIRST_OPTIMAL)
                .setMaxDepth(3)
                .setMaxCost(8),
            reach);
    assertEquals(8, result.getBestCost());
    assertTrue(result.getBestSolution().getDerivationSteps().size() <= 3);
    assertTrue(
        new ConstraintEvaluator(witness(snap, result.getBestSolution())).evaluateIntent(reach));
  }

  @Test
  public void testDenyFlipThatBreaksWaypointCannotWin() throws IOException {
    String onlyQ =
        "ip prefix-list ONLY_Q permit 198.51.100.0/24\n"
            + "route-map INDIRECT permit 10\n match ip address prefix-list ONLY_Q\n!\n";
    SimulationSnapshot snap =
        routers(
            link(0, "10.0.12.1")
                + link(1, "10.0.13.1")
                + bgp(1)
                + communityPeer("10.0.12.2", 2)
                + communityPeer("10.0.13.2", 3),
            link(0, "10.0.12.2")
                + link(1, "10.0.23.1")
                + bgp(2)
                + communityPeer("10.0.12.1", 1)
                + communityPeer("10.0.23.2", 3),
            link(0, "10.0.13.2")
                + link(1, "10.0.23.2")
                + ORIGIN
                + onlyQ
                + "route-map DIRECT deny 10\n!\n"
                + bgp(3)
                + NETWORKS
                + communityPeer("10.0.13.1", 1)
                + communityPeer("10.0.23.1", 2)
                + " neighbor 10.0.13.1 route-map DIRECT out\n"
                + " neighbor 10.0.23.1 route-map INDIRECT out\n");
    NetworkIntent reach = spec(SpecPredicate.Type.REACHABILITY, "r1", P);
    NetworkIntent waypoint =
        NetworkIntent.fromSpecPredicate(
            new SpecPredicate(
                SpecPredicate.Type.WAYPOINTING,
                "r1",
                Q,
                "r2",
                null,
                SpecPredicate.SourceLabel.INTACT));
    assertTrue(new ConstraintEvaluator(snap).evaluateIntent(waypoint));
    StarLoomEdit unsafe =
        new StarLoomEdit(
            Kind.FLIP_RM_CLAUSE,
            "r3",
            "DIRECT",
            ImmutableMap.of("seq", "10"),
            "allow both prefixes directly");
    ConstraintEvaluator flipped = new ConstraintEvaluator(replay(snap, ImmutableList.of(unsafe)));
    assertTrue(flipped.evaluateIntent(reach));
    assertFalse(flipped.evaluateIntent(waypoint));
    StarLoomResult result = solve(snap, EngineConfig.builder(), reach, waypoint);
    assertTrue(result.isSolved());
    for (RepairSolution solution : result.getSolutions()) {
      ConstraintEvaluator verified = new ConstraintEvaluator(witness(snap, solution));
      assertTrue(verified.evaluateIntent(reach));
      assertTrue(verified.evaluateIntent(waypoint));
    }
  }
}
