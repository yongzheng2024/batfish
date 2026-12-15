package org.batfish.starloom.reactive;

import static org.batfish.starloom.fixtures.BgpFixtures.LINK;
import static org.batfish.starloom.fixtures.BgpFixtures.P;
import static org.batfish.starloom.fixtures.BgpFixtures.passiveChain;
import static org.batfish.starloom.fixtures.BgpFixtures.passiveLoopbackChain;
import static org.batfish.starloom.fixtures.ConcreteReplay.replay;
import static org.batfish.starloom.fixtures.ExpansionFixtures.handler;
import static org.batfish.starloom.fixtures.ExpansionFixtures.request;
import static org.batfish.starloom.fixtures.ExpansionFixtures.root;
import static org.batfish.starloom.fixtures.RouteGoals.intent;
import static org.batfish.starloom.fixtures.RouteGoals.present;
import static org.batfish.starloom.fixtures.RouteGoals.unpassive;
import static org.batfish.starloom.fixtures.RouteGoals.waypoint;
import static org.batfish.starloom.model.SymbolicConstraint.ConstraintOp.EQ;
import static org.batfish.starloom.model.SymbolicConstraint.ConstraintValue.ofBool;
import static org.batfish.starloom.reactive.ReactiveContext.ReactiveMode.ABSTRACT_BEHAVIORAL;
import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertTrue;

import com.google.common.collect.ImmutableList;
import java.io.IOException;
import java.util.List;
import org.batfish.datamodel.Prefix;
import org.batfish.starloom.model.NetworkIntent;
import org.batfish.starloom.model.PrefixTarget;
import org.batfish.starloom.model.ReactiveMessage.FailureReason;
import org.batfish.starloom.model.ReactiveMessage.ReactiveReply;
import org.batfish.starloom.model.ReactiveMessage.ReplyStatus;
import org.batfish.starloom.model.StarLoomEdit.Kind;
import org.batfish.starloom.model.SymbolicConstraint;
import org.batfish.starloom.model.SymbolicConstraint.ObservationPoint;
import org.batfish.starloom.model.SymbolicConstraint.RouteField;
import org.batfish.starloom.reactive.ReactiveMessenger.QueryHandler;
import org.batfish.starloom.reactive.ReactiveMessenger.SharedReplyCache;
import org.batfish.starloom.reactive.SimulationBackend.SimulationMode;
import org.batfish.starloom.reactive.StarLoomEngine.EngineConfig;
import org.batfish.starloom.reactive.StarLoomEngine.StarLoomResult;
import org.batfish.starloom.sim.BatfishSimulationAdapter.SimulationSnapshot;
import org.junit.Test;

/** Reply and root-option reuse across callers, recursion depths and budgets. */
public final class ReactiveCacheTest {
  // A deterministic provider chain. A proof for b needs c, which needs a.
  private static final QueryHandler CHAIN =
      (q, bus) -> {
        String node = q.getTo();
        if ("a".equals(node)) {
          return ReactiveReply.observed(q, q.getProve());
        }
        String next = "b".equals(node) ? "c" : "a";
        ReactiveReply child = ask(bus, node, next, q.getHopDepth() + 1);
        return child.getStatus() == ReplyStatus.OBSERVED
            ? ReactiveReply.observed(q, q.getProve())
            : ReactiveReply.unknown(q, child.getReason());
      };

  private static ReactiveDeviceHandler underlayHandler(SimulationSnapshot base) {
    return handler(
        base,
        ABSTRACT_BEHAVIORAL,
        ImmutableList.of(),
        new BgpPolicyRepairContributor(),
        new IgpRepairContributor());
  }

  private static boolean hasPassiveRepair(ReactiveReply reply) {
    return reply.getOptions().stream()
        .flatMap(o -> o.getEdits().stream())
        .anyMatch(e -> e.getKind() == Kind.SET_OSPF_PASSIVE);
  }

  @Test
  public void testCombinedCycleCannotPoisonSinglePrefix() throws IOException {
    SimulationSnapshot base = passiveChain();
    List<SymbolicConstraint> single = ImmutableList.of(waypoint());
    List<SymbolicConstraint> both = ImmutableList.of(waypoint(), present("r1", LINK));
    ReactiveReply cold = root(new ReactiveMessenger("cold", 5, 64, underlayHandler(base)), single);
    assertTrue("A clean underlay request should find the OSPF repair", hasPassiveRepair(cold));
    ReactiveDeviceHandler h = underlayHandler(base);
    SharedReplyCache shared = new SharedReplyCache();
    ReactiveMessenger combined = new ReactiveMessenger("comb", 5, 64, h, shared);
    root(combined, both);
    ReactiveReply warm = root(new ReactiveMessenger("ind0", 5, 64, h, shared), single);
    assertTrue(
        "Lost the OSPF witness after combined query, cycles="
            + combined.getCycleCount()
            + ", single status="
            + warm.getStatus(),
        hasPassiveRepair(warm));
  }

  @Test
  public void testCombinedCycleCannotCertifyMoreExpensiveSolution() throws IOException {
    // A single OSPF edit can supply both the loopback and P. Adding a static costs twice as much.
    SimulationSnapshot base = passiveLoopbackChain();
    PrefixTarget loopback = PrefixTarget.of(Prefix.parse("198.51.100.2/32"));
    SymbolicConstraint other =
        new SymbolicConstraint(
            ObservationPoint.forwardingScoped("r1", loopback, RouteField.WAYPOINT_ALL_PATHS, "r2"),
            EQ,
            ofBool(true));
    List<NetworkIntent> goals = ImmutableList.of(intent(waypoint()), intent(other));
    assertTrue(goals.stream().noneMatch(new ConstraintEvaluator(base)::evaluateIntent));
    ConstraintEvaluator fixed =
        new ConstraintEvaluator(replay(base, ImmutableList.of(unpassive())));
    assertTrue(
        "Both waypoints must hold after an unpassive",
        goals.stream().allMatch(fixed::evaluateIntent));
    EngineConfig config =
        EngineConfig.builder()
            .setSimulationMode(SimulationMode.CONCRETE)
            .setMaxDepth(2)
            .setMaxCost(8)
            .setMaxMessagesPerExpansion(64)
            .setContributors(
                ImmutableList.of(
                    new BgpPolicyRepairContributor(),
                    new IgpRepairContributor(),
                    new MissingChannelRepairContributor()))
            .build();
    StarLoomResult single = StarLoomEngine.solveIntents(base, goals.subList(0, 1), config);
    assertTrue("The same contributors find a cost-2 option for P alone", single.isSolved());
    assertEquals(2, single.getBestCost());
    ConstraintEvaluator witness =
        new ConstraintEvaluator(replay(base, single.getBestSolution().getNormalizedEdits()));
    assertTrue(
        "The single-goal solution also solves both",
        goals.stream().allMatch(witness::evaluateIntent));
    StarLoomResult combined = StarLoomEngine.solveIntents(base, goals, config);
    assertTrue("The conjunction is solvable", combined.isSolved());
    assertTrue(
        "Certified "
            + combined.getBestSolution().getNormalizedEdits()
            + " despite the same engine's cost-2 witness",
        !combined.isProvenOptimalInSearchSpace() || combined.getBestCost() <= 2);
    assertEquals("The available cost-2 repair must survive", 2, combined.getBestCost());
  }

  @Test
  public void testRootCacheRespectsHopLimit() throws IOException {
    SimulationSnapshot base = passiveChain();
    ReactiveDeviceHandler h = underlayHandler(base);
    List<SymbolicConstraint> goals = ImmutableList.of(waypoint());
    ReactiveReply warm = root(new ReactiveMessenger("warm", 5, 64, h), goals);
    assertTrue(hasPassiveRepair(warm));
    ReactiveMessenger cold = new ReactiveMessenger("cold", 0, 64, underlayHandler(base));
    ReactiveReply expected = root(cold, goals);
    assertTrue(cold.getDepthCutoffs() > 0);
    ReactiveMessenger limited = new ReactiveMessenger("limited", 0, 64, h);
    assertEquals(
        "Root memo must respect an identical fresh request's hop bound",
        expected.getStatus(),
        root(limited, goals).getStatus());
    assertEquals(cold.getDepthCutoffs(), limited.getDepthCutoffs());
  }

  private static ReactiveReply ask(ReactiveMessenger bus, String from, String to, int depth) {
    return bus.dispatch(request(bus, from, to, depth, ImmutableList.of(present(to, P))));
  }

  @Test
  public void testSharedReplayChecksNewCaller() {
    SharedReplyCache shared = new SharedReplyCache();
    ReactiveMessenger first = new ReactiveMessenger("first", 4, 10, CHAIN, shared);
    assertEquals(ReplyStatus.OBSERVED, ask(first, "b", "c", 0).getStatus());
    ReactiveMessenger cold = new ReactiveMessenger("cold", 4, 10, CHAIN);
    assertEquals(FailureReason.CYCLE, ask(cold, "a", "c", 0).getReason());
    ReactiveMessenger second = new ReactiveMessenger("second", 4, 10, CHAIN, shared);
    ReactiveReply result = ask(second, "a", "c", 0);
    assertEquals(
        "a -> c -> a must still be cyclic after caching b -> c -> a",
        FailureReason.CYCLE,
        result.getReason());
    assertEquals(1, second.getCycleCount());
  }

  @Test
  public void testLocalReplayChecksAncestor() {
    ReactiveMessenger bus = new ReactiveMessenger("local", 4, 10, CHAIN);
    assertEquals(ReplyStatus.OBSERVED, ask(bus, "b", "c", 1).getStatus());
    assertEquals(
        "A cached b -> c -> a cannot justify a -> b -> c -> a",
        FailureReason.CYCLE,
        ask(bus, "a", "b", 0).getReason());
    assertTrue(bus.hasUnresolvedCutoffs());
  }

  @Test
  public void testLocalReplayChecksDepth() {
    ReactiveMessenger bus = new ReactiveMessenger("local", 1, 10, CHAIN);
    assertEquals(ReplyStatus.OBSERVED, ask(bus, "b", "c", 0).getStatus());
    assertEquals(
        "c needs one more hop to reach a",
        FailureReason.DEPTH_LIMIT,
        ask(bus, "b", "c", 1).getReason());
    assertEquals(1, bus.getDepthCutoffs());
  }

  @Test
  public void testLocalHitPreservesSharedSubtreeDepth() {
    SharedReplyCache shared = new SharedReplyCache();
    ReactiveMessenger bus = new ReactiveMessenger("prime", 3, 10, CHAIN, shared);
    assertEquals(ReplyStatus.OBSERVED, ask(bus, "b", "c", 1).getStatus());
    assertEquals(ReplyStatus.OBSERVED, ask(bus, "d", "b", 0).getStatus());
    ReactiveMessenger limited = new ReactiveMessenger("limited", 1, 10, CHAIN, shared);
    assertEquals(
        "d -> b needs two additional hops even if b -> c hit a local cache",
        FailureReason.DEPTH_LIMIT,
        ask(limited, "d", "b", 0).getReason());
  }

  @Test
  public void testSharedReplayHonorsDepthAndAncestors() {
    SharedReplyCache shared = new SharedReplyCache();
    ReactiveMessenger first = new ReactiveMessenger("prime", 3, 10, CHAIN, shared);
    assertEquals(ReplyStatus.OBSERVED, ask(first, "b", "c", 0).getStatus());
    ReactiveMessenger limited = new ReactiveMessenger("limited", 1, 10, CHAIN, shared);
    assertEquals(FailureReason.DEPTH_LIMIT, ask(limited, "d", "b", 0).getReason());
    ReactiveMessenger cycle = new ReactiveMessenger("cycle", 3, 10, CHAIN, shared);
    assertEquals(FailureReason.CYCLE, ask(cycle, "a", "b", 0).getReason());
    ReactiveMessenger clean = new ReactiveMessenger("clean", 3, 10, CHAIN, shared);
    ReactiveReply result = ask(clean, "d", "b", 0);
    assertEquals(ReplyStatus.OBSERVED, result.getStatus());
    assertEquals("d", result.getTo());
    assertEquals("clean", result.getBranchId());
    assertFalse(clean.hasUnresolvedCutoffs());
  }

  @Test
  public void testBudgetCountsWorkAndRejectsUncachedMiss() {
    SharedReplyCache shared = new SharedReplyCache();
    ReactiveMessenger first = new ReactiveMessenger("first", 4, 3, CHAIN, shared);
    assertEquals(ReplyStatus.OBSERVED, ask(first, "c", "a", 0).getStatus());
    ReactiveMessenger limited = new ReactiveMessenger("limited", 4, 1, CHAIN, shared);
    // Exactly one handler call is sufficient for c because a's proof is complete.
    assertEquals(ReplyStatus.OBSERVED, ask(limited, "b", "c", 0).getStatus());
    assertEquals(1, limited.getTotalDispatched());
    assertEquals(1, limited.getCacheHits());
    assertEquals(FailureReason.BUDGET_EXCEEDED, ask(limited, "d", "b", 0).getReason());
    assertEquals(1, limited.getBudgetCutoffs());
    assertTrue(limited.hasUnresolvedCutoffs());
    ReactiveMessenger retry = new ReactiveMessenger("retry", 4, 4, CHAIN, shared);
    assertEquals(ReplyStatus.OBSERVED, ask(retry, "d", "b", 0).getStatus());
    assertFalse(retry.hasUnresolvedCutoffs());
  }

  private static StarLoomResult limitedSearch(SimulationSnapshot base, int messages)
      throws IOException {
    return StarLoomEngine.solveIntents(
        base,
        ImmutableList.of(intent(present("r1", P))),
        EngineConfig.builder()
            .setSimulationMode(SimulationMode.CONCRETE)
            .setMaxDepth(2)
            .setMaxMessagesPerExpansion(messages)
            .setContributors(
                ImmutableList.of(new BgpPolicyRepairContributor(), new IgpRepairContributor()))
            .build());
  }

  @Test
  public void testMessageCutoffPreventsOptimalityClaim() throws IOException {
    SimulationSnapshot base = passiveChain();
    StarLoomResult full = limitedSearch(base, 64);
    assertTrue("A concrete unpassive repair exists", full.isSolved());
    assertTrue(full.isProvenOptimalInSearchSpace());
    StarLoomResult limited = limitedSearch(base, 1);
    assertTrue("A direct IGP proposal is still available", limited.isSolved());
    assertEquals(full.getBestCost(), limited.getBestCost());
    assertFalse(
        "One handler dispatch truncates the recursive underlay query",
        limited.isProvenOptimalInSearchSpace());
  }
}
