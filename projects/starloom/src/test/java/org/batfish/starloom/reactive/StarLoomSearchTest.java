package org.batfish.starloom.reactive;

import static org.batfish.starloom.fixtures.ConcreteReplay.replay;
import static org.batfish.starloom.fixtures.ConcreteReplay.witness;
import static org.batfish.starloom.fixtures.IosFixtures.link;
import static org.batfish.starloom.fixtures.IosFixtures.routers;
import static org.batfish.starloom.fixtures.SearchFixtures.BLUE;
import static org.batfish.starloom.fixtures.SearchFixtures.Contributor;
import static org.batfish.starloom.fixtures.SearchFixtures.DEFAULT;
import static org.batfish.starloom.fixtures.SearchFixtures.ORIGIN;
import static org.batfish.starloom.fixtures.SearchFixtures.P;
import static org.batfish.starloom.fixtures.SearchFixtures.Q;
import static org.batfish.starloom.fixtures.SearchFixtures.T;
import static org.batfish.starloom.fixtures.SearchFixtures.U;
import static org.batfish.starloom.fixtures.SearchFixtures.config;
import static org.batfish.starloom.fixtures.SearchFixtures.intent;
import static org.batfish.starloom.fixtures.SearchFixtures.option;
import static org.batfish.starloom.fixtures.SearchFixtures.present;
import static org.batfish.starloom.fixtures.SearchFixtures.route;
import static org.batfish.starloom.fixtures.SearchFixtures.solve;
import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertTrue;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableMap;
import com.google.common.collect.ImmutableSet;
import java.io.IOException;
import java.util.ArrayList;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import org.batfish.starloom.model.NetworkIntent;
import org.batfish.starloom.model.PrefixTarget;
import org.batfish.starloom.model.ReactiveMessage.Option;
import org.batfish.starloom.model.ReactiveMessage.ReactiveQuery;
import org.batfish.starloom.model.ReactiveMessage.ReactiveReply;
import org.batfish.starloom.model.ReactiveMessage.ReplyStatus;
import org.batfish.starloom.model.StarLoomEdit;
import org.batfish.starloom.model.StarLoomEdit.Kind;
import org.batfish.starloom.model.SymbolicConstraint;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintOp;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintValue;
import org.batfish.starloom.model.SymbolicConstraint.ObservationPoint;
import org.batfish.starloom.model.SymbolicConstraint.RouteField;
import org.batfish.starloom.reactive.ContractSynthesizer.DerivationStep;
import org.batfish.starloom.reactive.StarLoomEngine.EngineConfig;
import org.batfish.starloom.reactive.StarLoomEngine.RepairSolution;
import org.batfish.starloom.reactive.StarLoomEngine.SearchMode;
import org.batfish.starloom.reactive.StarLoomEngine.StarLoomResult;
import org.batfish.starloom.reactive.StarLoomEngine.TerminationReason;
import org.batfish.starloom.sim.BatfishSimulationAdapter.SimulationSnapshot;
import org.junit.Test;

/** Search optimality, pruning, batching and honest budget termination. */
public final class StarLoomSearchTest {
  private static void propose(
      ReactiveContext ctx,
      Map<String, Option> out,
      SymbolicConstraint goal,
      StarLoomEdit... edits) {
    ctx.recordOption(
        out, option(ImmutableList.of(), goal, ImmutableList.copyOf(edits), ImmutableSet.of()));
  }

  private static Contributor alternatives() {
    return (query, goal, p, ctx, messenger, out) -> {
      for (int admin = 1; admin <= 3; admin++) {
        propose(ctx, out, goal, route("r1", DEFAULT, p, admin == 3 ? 3 : 2, admin));
      }
    };
  }

  @Test
  public void testModesBudgetsAndIndependentSolutionWitnesses() throws IOException {
    SimulationSnapshot snap = routers(ORIGIN);
    NetworkIntent want = intent(present("r1", T));
    for (SearchMode mode : SearchMode.values()) {
      StarLoomResult result =
          solve(snap, config(alternatives()).setSearchMode(mode).setCostSlack(1), want);
      assertEquals(2, result.getBestCost());
      assertTrue(result.isProvenOptimalInSearchSpace());
      int expected = mode == SearchMode.FIRST_OPTIMAL ? 1 : mode == SearchMode.ALL_OPTIMAL ? 2 : 3;
      assertEquals(expected, result.getSolutions().size());
      Set<String> keys = new HashSet<>();
      for (RepairSolution sol : result.getSolutions()) {
        assertTrue(keys.add(sol.getBundleKey()));
        assertTrue(sol.getContractWitnessErrors().toString(), sol.isContractsWitnessed());
        int admin = Integer.parseInt(sol.getNormalizedEdits().get(0).getParams().get("admin"));
        assertEquals(
            admin,
            new ConstraintEvaluator(witness(snap, sol))
                .findOverallBestRoute("r1", DEFAULT, T)
                .getAdministrativeCost());
        assertTrue(
            sol.getContracts()
                .get("r1|default")
                .getGuarantees()
                .containsAll(want.getGoalConstraints()));
      }
    }
    assertFalse(solve(snap, config(alternatives()).setMaxCost(1), want).isSolved());
    assertFalse(
        solve(snap, config(alternatives()).setMaxDepth(0), want).isProvenOptimalInSearchSpace());
    for (EngineConfig.Builder limit :
        ImmutableList.of(
            config(alternatives()).setMaxSolutions(1),
            config(alternatives()).setMaxSimulations(1))) {
      StarLoomResult limited = solve(snap, limit, want);
      assertEquals(1, limited.getSolutions().size());
      assertTrue(
          "Only equal- or higher-cost alternatives remain", limited.isProvenOptimalInSearchSpace());
    }
  }

  @Test
  public void testSlackCeilingCannotWrapBelowBestCost() throws IOException {
    StarLoomResult result =
        solve(
            routers(ORIGIN),
            config(alternatives())
                .setSearchMode(SearchMode.WITH_COST_SLACK)
                .setCostSlack(Integer.MAX_VALUE),
            intent(present("r1", T)));
    assertEquals(
        "All three verified families lie within the configured slack",
        3,
        result.getSolutions().size());
  }

  private void assertRemoteBudget(boolean cutHops) throws IOException {
    SimulationSnapshot snap = routers(link(0, "10.0.0.1"), link(0, "10.0.0.2") + ORIGIN);
    Contributor contributor =
        (query, goal, p, ctx, messenger, out) -> {
          propose(ctx, out, goal, route(p, 5));
          ReactiveReply remote =
              messenger.dispatch(
                  ReactiveQuery.request(
                      messenger.nextQueryId(),
                      query.getBranchId(),
                      "r1",
                      "r2",
                      query.getScope(),
                      ImmutableList.of(present("r2", p)),
                      query.getHopDepth() + 1));
          if (remote.getStatus() == ReplyStatus.OBSERVED) {
            StarLoomEdit viaPeer =
                new StarLoomEdit(
                    Kind.ADD_STATIC_ROUTE,
                    "r1",
                    DEFAULT,
                    1,
                    ImmutableMap.of("prefix", p.toString(), "nextHopIp", "10.0.0.2"),
                    "use r2");
            ctx.recordOption(
                out,
                option(
                    ImmutableSet.of(present("r2", p)),
                    goal,
                    ImmutableList.of(viaPeer),
                    ImmutableSet.of()));
          }
        };
    NetworkIntent want = intent(present("r1", P));
    assertEquals(1, solve(snap, config(contributor), want).getBestCost());
    List<SearchMode> falseProofs = new ArrayList<>();
    for (SearchMode mode : SearchMode.values()) {
      EngineConfig.Builder bounded = config(contributor).setSearchMode(mode);
      if (cutHops) {
        bounded.setMaxHopDepth(0);
      } else {
        bounded.setMaxMessagesPerExpansion(1);
      }
      StarLoomResult limited = solve(snap, bounded, want);
      assertEquals(5, limited.getBestCost());
      if (limited.isProvenOptimalInSearchSpace()) {
        falseProofs.add(mode);
      }
    }
    assertTrue(
        "Modes certifying 5 despite the cost-1 witness: " + falseProofs, falseProofs.isEmpty());
  }

  @Test
  public void testHopCutoffCannotCertifyMoreExpensiveRepair() throws IOException {
    assertRemoteBudget(true);
  }

  @Test
  public void testMessageCutoffCannotCertifyMoreExpensiveRepair() throws IOException {
    assertRemoteBudget(false);
  }

  @Test
  public void testShallowerArrivalAtIdenticalDiffRetainsRemainingDepth() throws IOException {
    // A cheap two-round path (P then Q) enqueues P+Q+T before costlier T is expanded.
    // T can add P+Q together. That path still has a third round for the requested route U.
    SimulationSnapshot snap = routers(link(0, "10.0.0.1"));
    NetworkIntent want = intent(present("r1", U));
    Contributor contributor =
        (query, goal, prefix, ctx, messenger, out) -> {
          ConstraintEvaluator ev = ctx.getEvaluator();
          boolean hasP = ev.evaluate(present("r1", P));
          boolean hasQ = ev.evaluate(present("r1", Q));
          boolean hasT = ev.evaluate(present("r1", T));
          if (!hasP && !hasT) {
            propose(ctx, out, goal, route(P, 1));
            propose(ctx, out, goal, route(T, 4));
          } else if (!hasP) {
            propose(ctx, out, goal, route(P, 1), route(Q, 1));
          } else if (!hasQ) {
            propose(ctx, out, goal, route(Q, 1));
          } else if (!hasT) {
            propose(ctx, out, goal, route(T, 4));
          } else {
            propose(ctx, out, goal, route(U, 1));
          }
        };
    assertEquals(7, solve(snap, config(contributor).setMaxDepth(4), want).getBestCost());
    assertEquals(
        "T, then P+Q, then U fits three rounds",
        7,
        solve(snap, config(contributor).setMaxDepth(3), want).getBestCost());
  }

  @Test
  public void testBatchAndSequentialMixedVrfRounds() throws IOException {
    SimulationSnapshot snap =
        routers(
            "ip vrf BLUE\n rd 10:1\n!\n"
                + ORIGIN
                + "interface Loopback9\n"
                + " ip vrf forwarding BLUE\n"
                + " ip address 10.99.0.1 255.255.255.0\n"
                + "!\n");
    Contributor contributor =
        (query, goal, p, ctx, messenger, out) ->
            propose(ctx, out, goal, route("r1", goal.getLhs().getVrf(), p, 2, 1));
    NetworkIntent blue = intent(present("r1", BLUE, T, true));
    NetworkIntent base = intent(present("r1", T));
    ConstraintEvaluator replayed =
        new ConstraintEvaluator(
            replay(
                snap, ImmutableList.of(route("r1", BLUE, T, 2, 1), route("r1", DEFAULT, T, 2, 1))));
    assertTrue(replayed.evaluateIntent(blue));
    assertTrue(replayed.evaluateIntent(base));
    for (boolean batch : ImmutableList.of(true, false)) {
      StarLoomResult result =
          solve(
              snap,
              config(contributor).setEnableDisjointBatching(batch).setMaxDepth(batch ? 1 : 2),
              blue,
              base);
      assertEquals(4, result.getBestCost());
      RepairSolution sol = result.getBestSolution();
      assertEquals(2, sol.getDerivationSteps().size());
      Set<String> vrfs = new HashSet<>();
      int lastRound = 0;
      for (DerivationStep s : sol.getDerivationSteps()) {
        vrfs.add(s.getTriggerVrf());
        lastRound = Math.max(lastRound, s.getRound());
        assertEquals(s.getTriggerVrf(), s.getOption().getEdits().get(0).getParams().get("vrf"));
      }
      assertEquals(ImmutableSet.of(DEFAULT, BLUE), vrfs);
      assertEquals(batch ? 1 : 2, lastRound);
      assertTrue(sol.isContractsWitnessed());
    }
    assertFalse(
        solve(snap, config(contributor).setEnableDisjointBatching(false).setMaxDepth(1), blue, base)
            .isSolved());
  }

  @Test
  public void testIntermediateGuardrailRegressionRecovers() throws IOException {
    SimulationSnapshot snap = routers(ORIGIN);
    StarLoomEdit add = route(T, 1);
    // Installing T also introduces a distance-7 route for the previously absent U.
    NetworkIntent primary = intent(present("r1", T));
    NetworkIntent guard = intent(present("r1", DEFAULT, U, false));
    StarLoomEdit extra = route(U, 1);
    // A better administrative distance recovers the guard without undoing the first edit.
    SymbolicConstraint preferredDistance =
        new SymbolicConstraint(
            ObservationPoint.bestRoute("r1", PrefixTarget.of(U), RouteField.ADMIN_DISTANCE),
            ConstraintOp.EQ,
            ConstraintValue.ofLong(1));
    StarLoomEdit backup = route("r1", DEFAULT, U, 1, 7);
    Contributor contributor =
        (query, goal, p, ctx, messenger, out) -> {
          if (p.equals(T)) {
            propose(ctx, out, goal, add, backup);
          } else {
            propose(ctx, out, goal, extra);
          }
        };
    NetworkIntent backupIntent = intent(preferredDistance);
    // Custom guard accepts an absent backup or an installed route of distance 1.
    StarLoomResult result =
        solve(
            snap,
            config(contributor)
                .setIntentEvaluator(
                    (i, s, e) ->
                        e.evaluateIntent(i) || (i.equals(backupIntent) && e.evaluateIntent(guard))),
            primary,
            backupIntent);
    assertEquals(ImmutableList.of(backupIntent), result.getInitiallyIntactIntents());
    assertEquals(3, result.getBestCost());
    assertEquals(2, result.getBestSolution().getDerivationSteps().size());
    assertTrue(
        new ConstraintEvaluator(result.getBestSolution().getRepairedSnapshot())
            .evaluate(preferredDistance));
  }

  @Test
  public void testInfeasibleEditDoesNotConsumeSimulationOrHideFeasibleSibling() throws IOException {
    Contributor contributor =
        (query, goal, p, ctx, messenger, out) -> {
          propose(ctx, out, goal, route("r1", "missing", p, 1, 1));
          propose(ctx, out, goal, route(p, 2));
        };
    StarLoomResult result =
        solve(routers(ORIGIN), config(contributor).setMaxSimulations(1), intent(present("r1", T)));
    assertEquals(2, result.getBestCost());
    assertEquals(1, result.getSimulationsRun());
    assertTrue(result.isProvenOptimalInSearchSpace());
  }

  @Test
  public void testEmptyUnknownAndUnsolvableIntents() throws IOException {
    SimulationSnapshot snap = routers(ORIGIN);
    Contributor none = (query, goal, p, ctx, messenger, out) -> {};
    StarLoomResult empty = solve(snap, config(none));
    assertEquals(TerminationReason.ALREADY_SATISFIED, empty.getTerminationReason());
    assertEquals(0, empty.getSimulationsRun());
    assertTrue(empty.getBestSolution().getContracts().isEmpty());
    for (String dev : ImmutableList.of("r1", "unknown")) {
      StarLoomResult result = solve(snap, config(none), intent(present(dev, T)));
      assertFalse(result.isSolved());
      assertFalse(result.isProvenOptimalInSearchSpace());
      assertEquals(TerminationReason.SEARCH_SPACE_EXHAUSTED, result.getTerminationReason());
    }
  }

  @Test
  public void testConflictingAndIndexShiftingBatchesAreNeverApplied() throws IOException {
    String acl = "ip access-list extended FILTER\n deny ip any any\n permit ip any any\n!\n";
    SimulationSnapshot snap = routers(acl + ORIGIN, ORIGIN);
    NetworkIntent left = intent(present("r1", T));
    NetworkIntent right = intent(present("r2", T));
    for (boolean shift : ImmutableList.of(false, true)) {
      Contributor contributor =
          (query, goal, p, ctx, messenger, out) -> {
            boolean first = query.getTo().equals("r1");
            StarLoomEdit write =
                shift
                    ? new StarLoomEdit(
                        first ? Kind.DELETE_ACL_LINE : Kind.FLIP_ACL_LINE,
                        "r1",
                        "FILTER",
                        ImmutableMap.of("index", first ? "0" : "1"),
                        "positional ACL edit")
                    : new StarLoomEdit(
                        Kind.CREATE_PREFIX_LIST,
                        "r1",
                        "SHARED",
                        ImmutableMap.of("action", "PERMIT", "prefixes", (first ? P : Q).toString()),
                        "create shared list");
            propose(ctx, out, goal, write, route(query.getTo(), DEFAULT, p, 1, 1));
          };
      StarLoomResult result = solve(snap, config(contributor), left, right);
      assertFalse(result.isSolved());
      assertEquals(
          "Only the two compatible singleton bundles can reach simulation",
          2,
          result.getSimulationsRun());
    }
  }

  @Test
  public void testZeroCostFinalEditIsIncludedInDepthLowerBound() throws IOException {
    SimulationSnapshot snap = routers(ORIGIN);
    Contributor contributor =
        (query, goal, p, ctx, messenger, out) -> {
          if (ctx.getEvaluator().evaluate(present("r1", T))) {
            propose(ctx, out, goal, route(U, 0));
          } else {
            propose(ctx, out, goal, route("r1", DEFAULT, U, 2, 2));
            propose(ctx, out, goal, route(T, 1));
          }
        };
    NetworkIntent want = intent(present("r1", U));
    assertEquals(1, solve(snap, config(contributor).setMaxDepth(2), want).getBestCost());
    StarLoomResult cut = solve(snap, config(contributor).setMaxDepth(1), want);
    assertEquals(2, cut.getBestCost());
    assertFalse(
        "The supported zero-cost extension yields a cost-1 solution",
        cut.isProvenOptimalInSearchSpace());
  }

  @Test
  public void testThreeIndependentRepairsInThreeSequentialRounds() throws IOException {
    SimulationSnapshot snap = routers(ORIGIN, ORIGIN, ORIGIN);
    Contributor onePerDevice =
        (query, goal, prefix, ctx, messenger, out) ->
            propose(ctx, out, goal, route(query.getTo(), DEFAULT, prefix, 1, 1));
    StarLoomResult result =
        solve(
            snap,
            config(onePerDevice)
                .setEnableDisjointBatching(false)
                .setSearchMode(SearchMode.FIRST_OPTIMAL)
                .setMaxDepth(3),
            intent(present("r1", T)),
            intent(present("r2", T)),
            intent(present("r3", T)));
    assertEquals(3, result.getBestCost());
    List<DerivationStep> steps = result.getBestSolution().getDerivationSteps();
    assertEquals(3, steps.size());
    for (int round = 1; round <= steps.size(); round++) {
      assertEquals(round, steps.get(round - 1).getRound());
    }
    assertTrue(result.isProvenOptimalInSearchSpace());
  }
}
