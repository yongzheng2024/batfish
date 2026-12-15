package org.batfish.starloom.reactive;

import static org.batfish.starloom.fixtures.BgpFixtures.BLOCK;
import static org.batfish.starloom.fixtures.BgpFixtures.NET;
import static org.batfish.starloom.fixtures.BgpFixtures.ONE;
import static org.batfish.starloom.fixtures.BgpFixtures.ORIGIN;
import static org.batfish.starloom.fixtures.BgpFixtures.P;
import static org.batfish.starloom.fixtures.BgpFixtures.bgp;
import static org.batfish.starloom.fixtures.BgpFixtures.inbound;
import static org.batfish.starloom.fixtures.BgpFixtures.network;
import static org.batfish.starloom.fixtures.BgpFixtures.peer;
import static org.batfish.starloom.fixtures.BgpFixtures.shadowedPermit;
import static org.batfish.starloom.fixtures.BgpFixtures.twoOrigins;
import static org.batfish.starloom.fixtures.ConcreteReplay.replay;
import static org.batfish.starloom.fixtures.ExpansionFixtures.handler;
import static org.batfish.starloom.fixtures.ExpansionFixtures.root;
import static org.batfish.starloom.fixtures.IosFixtures.link;
import static org.batfish.starloom.fixtures.RouteGoals.edit;
import static org.batfish.starloom.fixtures.RouteGoals.flipInbound;
import static org.batfish.starloom.fixtures.RouteGoals.intent;
import static org.batfish.starloom.fixtures.RouteGoals.num;
import static org.batfish.starloom.fixtures.RouteGoals.present;
import static org.batfish.starloom.model.SymbolicConstraint.ConstraintOp.EQ;
import static org.batfish.starloom.model.SymbolicConstraint.ObservationPoint.bestRoute;
import static org.batfish.starloom.model.SymbolicConstraint.ObservationPoint.forwarding;
import static org.batfish.starloom.model.SymbolicConstraint.RouteField.AS_PATH_LEN;
import static org.batfish.starloom.model.SymbolicConstraint.RouteField.LOCAL_PREF;
import static org.batfish.starloom.model.SymbolicConstraint.RouteField.METRIC;
import static org.batfish.starloom.model.SymbolicConstraint.RouteField.PRESENT;
import static org.batfish.starloom.reactive.ReactiveContext.ReactiveMode.ABSTRACT_BEHAVIORAL;
import static org.batfish.starloom.reactive.ReactiveContext.ReactiveMode.CONCRETE_CLI;
import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertTrue;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableMap;
import com.google.common.collect.ImmutableSet;
import java.io.IOException;
import java.util.List;
import java.util.Map;
import java.util.Set;
import org.batfish.datamodel.Prefix;
import org.batfish.datamodel.bgp.community.StandardCommunity;
import org.batfish.starloom.model.NetworkIntent;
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
import org.batfish.starloom.reactive.ReactiveContext.ReactiveMode;
import org.batfish.starloom.sim.BatfishSimulationAdapter.SimulationSnapshot;
import org.junit.Test;

/** Compare repair witnesses in both reactive modes under identical budgets and goals. */
public final class BehavioralRepairTest {
  // Compare semantic witnesses within the same budget. An equivalent edit of any kind is fine.
  private static List<StarLoomEdit> findWitness(
      SimulationSnapshot base,
      ReactiveMode mode,
      List<SymbolicConstraint> goals,
      List<NetworkIntent> intact,
      int budget)
      throws IOException {
    ReactiveDeviceHandler h = handler(base, mode, intact, new BgpPolicyRepairContributor());
    ReactiveReply reply = root(new ReactiveMessenger("trial", 5, 100, h), goals);
    for (Option candidate : reply.getOptions()) {
      if (candidate.getEditCost() > budget) {
        continue;
      }
      ConstraintEvaluator after = new ConstraintEvaluator(replay(base, candidate.getEdits()));
      if (after.evaluateAll(goals) && intact.stream().allMatch(after::evaluateIntent)) {
        return candidate.getEdits();
      }
    }
    return ImmutableList.of();
  }

  private static void checkCoverage(
      SimulationSnapshot base,
      List<SymbolicConstraint> goals,
      List<NetworkIntent> intact,
      int budget)
      throws IOException {
    ConstraintEvaluator before = new ConstraintEvaluator(base);
    assertFalse(before.evaluateAll(goals));
    assertTrue(intact.stream().allMatch(before::evaluateIntent));
    List<StarLoomEdit> control = findWitness(base, CONCRETE_CLI, goals, intact, budget);
    assertFalse("Concrete control must supply a replayable witness", control.isEmpty());
    assertFalse(
        "No abstract candidate meets "
            + goals
            + " and "
            + intact
            + " at cost <= "
            + budget
            + ". Concrete witness "
            + control,
        findWitness(base, ABSTRACT_BEHAVIORAL, goals, intact, budget).isEmpty());
  }

  private static void checkFallThrough(
      String mutation, SymbolicConstraint want, SymbolicConstraint destructive) throws IOException {
    SimulationSnapshot base = inbound(BLOCK + " set " + mutation + "\n");
    StarLoomEdit delete =
        edit(Kind.DELETE_RM_CLAUSE, "r1", "INBOUND", ImmutableMap.of("seq", "10"));
    ConstraintEvaluator deleted = new ConstraintEvaluator(replay(base, ImmutableList.of(delete)));
    assertTrue(deleted.evaluate(destructive));
    assertFalse(deleted.evaluate(want));
    assertTrue(
        new ConstraintEvaluator(replay(base, ImmutableList.of(flipInbound()))).evaluate(want));
    checkCoverage(base, ImmutableList.of(want), ImmutableList.of(), 2);
  }

  @Test
  public void testFallThroughWritesLocalPreference() throws IOException {
    checkFallThrough(
        "local-preference 50", num("r1", LOCAL_PREF, EQ, 100), num("r1", LOCAL_PREF, EQ, 50));
  }

  @Test
  public void testFallThroughPrependsAs() throws IOException {
    checkFallThrough(
        "as-path prepend 102", num("r1", AS_PATH_LEN, EQ, 1), num("r1", AS_PATH_LEN, EQ, 2));
  }

  @Test
  public void testFallThroughSetsCommunity() throws IOException {
    ObservationPoint colors = bestRoute("r1", ONE, RouteField.COMMUNITIES);
    ConstraintValue red = ConstraintValue.ofCommunity(StandardCommunity.of(101, 7));
    checkFallThrough(
        "community 101:7",
        new SymbolicConstraint(colors, ConstraintOp.NOT_CONTAINS, red),
        new SymbolicConstraint(colors, ConstraintOp.CONTAINS, red));
  }

  @Test
  public void testFirstMatchBeatsAppendedPermit() throws IOException {
    checkCoverage(shadowedPermit(), ImmutableList.of(present("r1", P)), ImmutableList.of(), 2);
  }

  @Test
  public void testSharedListProtectsSiblingLength() throws IOException {
    SimulationSnapshot base =
        network(
            link(0, "10.0.12.1", "") + bgp(1, 101) + peer("10.0.12.2", 102, ""),
            link(0, "10.0.12.2", "")
                + link(1, "10.0.23.1", "")
                + ORIGIN
                + "ip prefix-list BOTH permit 198.51.100.0/24\n"
                + "ip prefix-list GOOD permit 192.0.2.0/24\n"
                + "route-map LEFT permit 10\n match ip address prefix-list BOTH\n!\n"
                + "route-map RIGHT permit 10\n match ip address prefix-list BOTH\n"
                + " set as-path prepend 102\n!\nroute-map RIGHT permit 20\n!\n"
                + bgp(2, 102)
                + NET
                + peer("10.0.12.1", 101, "LEFT out")
                + peer("10.0.23.2", 103, "RIGHT out"),
            link(0, "10.0.23.2", "") + bgp(3, 103) + peer("10.0.23.1", 102, ""));
    NetworkIntent keep = intent(num("r3", AS_PATH_LEN, EQ, 1));
    StarLoomEdit extend =
        edit(
            Kind.ADD_PREFIX_LIST_ENTRY,
            "r2",
            "BOTH",
            ImmutableMap.of("action", "PERMIT", "prefix", P.toString()));
    ConstraintEvaluator global = new ConstraintEvaluator(replay(base, ImmutableList.of(extend)));
    assertTrue(global.evaluate(present("r1", P)));
    assertTrue(global.evaluate(num("r3", AS_PATH_LEN, EQ, 2)));
    checkCoverage(base, ImmutableList.of(present("r1", P)), ImmutableList.of(keep), 2);
  }

  @Test
  public void testSharedPreferenceKeepsWinningSplit() throws IOException {
    // Lowering the winner and raising the loser target the same shared (map, seq, field).
    // Only a peer-specific raise meets BOTH goals in the cost of one four-edit clone.
    SimulationSnapshot base = twoOrigins("route-map INBOUND permit 10\n!\n", "");
    Set<String> selected = base.getForwardingGraphs().get(P).getForwardedTargets("r1");
    assertEquals(1, selected.size());
    String loser = selected.contains("r2") ? "r3" : "r2";
    SymbolicConstraint via =
        new SymbolicConstraint(
            forwarding("r1", ONE, RouteField.NEXT_HOPS),
            EQ,
            ConstraintValue.ofStringSet(ImmutableSet.of(loser)));
    checkCoverage(
        base, ImmutableList.of(via, num("r1", LOCAL_PREF, EQ, 150)), ImmutableList.of(), 8);
  }

  private static Option option(String id, SymbolicConstraint assume, SymbolicConstraint goal) {
    StarLoomEdit flip = edit(Kind.FLIP_RM_CLAUSE, "r1", "INBOUND", ImmutableMap.of("seq", "10"));
    return new Option(
        id,
        ImmutableList.of(assume),
        ImmutableList.of(goal),
        ImmutableList.of(flip),
        ImmutableList.of(),
        ImmutableList.of(),
        ImmutableList.of());
  }

  private static final class AlternativeProofs implements ReactiveRepairContributor {
    @Override
    public String getName() {
      return "alternative proofs";
    }

    @Override
    public void contributeRequest(
        ReactiveQuery query,
        SymbolicConstraint goal,
        Prefix prefix,
        ReactiveContext ctx,
        ReactiveMessenger bus,
        Map<String, Option> out) {
      if (goal.getLhs().getField() == PRESENT) {
        ctx.recordOption(out, option("strict", num("r2", METRIC, EQ, 1), goal));
        ctx.recordOption(out, option("weak", present("r2", prefix), goal));
      } else {
        ctx.recordOption(out, option("connected", num("r2", METRIC, EQ, 0), goal));
      }
    }
  }

  @Test
  public void testAlternativeAssumptionsSurviveConjunction() throws IOException {
    SimulationSnapshot base = inbound(BLOCK);
    List<SymbolicConstraint> goals =
        ImmutableList.of(present("r1", P), num("r1", LOCAL_PREF, EQ, 100));
    for (ReactiveMode mode : ImmutableList.of(CONCRETE_CLI, ABSTRACT_BEHAVIORAL)) {
      ReactiveDeviceHandler h = handler(base, mode, ImmutableList.of(), new AlternativeProofs());
      ReactiveReply reply = root(new ReactiveMessenger("both", 3, 20, h), goals);
      assertEquals(
          mode + " must retain the compatible proof", ReplyStatus.CONDITIONAL, reply.getStatus());
      Option witness = reply.getOptions().get(0);
      ConstraintEvaluator after = new ConstraintEvaluator(replay(base, witness.getEdits()));
      assertTrue(after.evaluateAll(witness.getAssume()));
      assertTrue(after.evaluateAll(goals));
    }
  }
}
