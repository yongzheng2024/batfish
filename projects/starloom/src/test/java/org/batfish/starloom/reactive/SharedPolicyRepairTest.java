package org.batfish.starloom.reactive;

import static org.batfish.starloom.fixtures.ConcreteReplay.replay;
import static org.batfish.starloom.fixtures.ConcreteReplay.witness;
import static org.batfish.starloom.reactive.SharedPolicyFixtures.BLUE;
import static org.batfish.starloom.reactive.SharedPolicyFixtures.CL;
import static org.batfish.starloom.reactive.SharedPolicyFixtures.MATCH_PL;
import static org.batfish.starloom.reactive.SharedPolicyFixtures.ONLY_Q;
import static org.batfish.starloom.reactive.SharedPolicyFixtures.P;
import static org.batfish.starloom.reactive.SharedPolicyFixtures.PL;
import static org.batfish.starloom.reactive.SharedPolicyFixtures.Q;
import static org.batfish.starloom.reactive.SharedPolicyFixtures.RM;
import static org.batfish.starloom.reactive.SharedPolicyFixtures.VRF;
import static org.batfish.starloom.reactive.SharedPolicyFixtures.baseline;
import static org.batfish.starloom.reactive.SharedPolicyFixtures.blueExports;
import static org.batfish.starloom.reactive.SharedPolicyFixtures.clause;
import static org.batfish.starloom.reactive.SharedPolicyFixtures.has;
import static org.batfish.starloom.reactive.SharedPolicyFixtures.holds;
import static org.batfish.starloom.reactive.SharedPolicyFixtures.isolate;
import static org.batfish.starloom.reactive.SharedPolicyFixtures.lists;
import static org.batfish.starloom.reactive.SharedPolicyFixtures.numeric;
import static org.batfish.starloom.reactive.SharedPolicyFixtures.reach;
import static org.batfish.starloom.reactive.SharedPolicyFixtures.shared;
import static org.batfish.starloom.reactive.SharedPolicyFixtures.solve;
import static org.batfish.starloom.reactive.SharedPolicyFixtures.spec;
import static org.batfish.starloom.reactive.SharedPolicyFixtures.synth;
import static org.batfish.starloom.reactive.SharedPolicyFixtures.unblock;
import static org.batfish.starloom.reactive.SharedPolicyFixtures.withKind;
import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertTrue;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableSet;
import java.io.IOException;
import org.batfish.starloom.model.NetworkIntent;
import org.batfish.starloom.model.ReactiveMessage.Option;
import org.batfish.starloom.model.SpecPredicate.Type;
import org.batfish.starloom.model.StarLoomEdit.Kind;
import org.batfish.starloom.model.SymbolicConstraint.RouteField;
import org.batfish.starloom.reactive.StarLoomEngine.RepairSolution;
import org.batfish.starloom.sim.BatfishSimulationAdapter.SimulationSnapshot;
import org.batfish.starloom.sim.PolicySliceInspector;
import org.junit.Test;

/** Policy splits and rebindings that protect other prefixes and peers. */
public final class SharedPolicyRepairTest {
  @Test
  public void explicitDenySamePrefixRequiresIndependentPeerBinding() throws IOException {
    SimulationSnapshot base = shared(clause(RM, "deny", 1, ""));
    NetworkIntent repair = reach("r1", P);
    NetworkIntent keep = isolate("r3", P);
    baseline(base, repair, keep);
    for (RepairSolution sol : solve(base, new BgpPolicyRepairContributor(), repair, keep)) {
      assertTrue(has(sol.getNormalizedEdits(), Kind.ATTACH_PEER_POLICY));
      PolicySliceInspector after = new PolicySliceInspector(witness(base, sol));
      String dedicated = after.getExportTrace("r2", "r1", P).policyName;
      assertFalse(RM.equals(dedicated));
      assertEquals(RM, after.getExportTrace("r2", "r3", P).policyName);
      assertEquals(
          ImmutableSet.of("r1|default"),
          after.getAffectedConsumerSlicesForConfig("r2|route_map|" + dedicated));
      assertTrue(
          sol.getSharedObjectSliceOverlaps().toString(),
          sol.getSharedObjectSliceOverlaps().isEmpty());
    }
  }

  @Test
  public void explicitDenyDifferentPrefixKeepsSiblingIsolated() throws IOException {
    SimulationSnapshot base = shared(clause(RM, "deny", 10, ""));
    NetworkIntent repair = reach("r1", P);
    NetworkIntent keep = isolate("r3", Q);
    baseline(base, repair, keep);
    solve(base, new BgpPolicyRepairContributor(), repair, keep);
  }

  @Test
  public void explicitDenySplitPreservesOtherMatchingRoutesOnTarget() throws IOException {
    SimulationSnapshot base = shared(clause(RM, "deny", 1, ""));
    NetworkIntent repair = reach("r1", P);
    NetworkIntent sibling = isolate("r3", P);
    NetworkIntent other = isolate("r1", Q);
    baseline(base, repair, sibling, other);
    for (Option opt : unblock(base, repair, sibling, other)) {
      if (has(opt.getEdits(), Kind.ATTACH_PEER_POLICY)) {
        SimulationSnapshot after = replay(base, opt.getEdits());
        ConstraintEvaluator eval = new ConstraintEvaluator(after);
        if (eval.evaluateIntent(repair)
            && eval.evaluateIntent(other)
            && eval.evaluateIntent(sibling)) {
          return;
        }
      }
    }
    throw new AssertionError("No dedicated permit for P preserves the target peer's deny for Q");
  }

  @Test
  public void implicitDenySplitPreservesSeqOneAndFiveAndSiblingIsolation() throws IOException {
    String policy =
        ONLY_Q
            + clause(RM, "permit", 1, MATCH_PL + " set metric 37\n")
            + clause(RM, "deny", 5, " match ip address prefix-list UNUSED\n");
    SimulationSnapshot base = shared("ip prefix-list UNUSED permit 203.0.113.0/24\n" + policy);
    NetworkIntent repair = reach("r1", P);
    NetworkIntent keep = isolate("r3", P);
    NetworkIntent metric = numeric("r1", Q, RouteField.MED, 37);
    baseline(base, repair, keep, metric);
    assertEquals(
        "implicit_deny",
        new PolicySliceInspector(base).getExportTrace("r2", "r1", P).matchedAction);
    Option clone = withKind(unblock(base, repair, keep, metric), Kind.ATTACH_PEER_POLICY);
    holds(replay(base, clone.getEdits()), repair, keep, metric, reach("r3", Q));
  }

  @Test
  public void denyInsertionOnExportKeepsSiblingReachability() throws IOException {
    SimulationSnapshot base =
        shared(ONLY_Q + clause(RM, "permit", 1, MATCH_PL) + clause(RM, "permit", 5, ""));
    NetworkIntent repair = isolate("r1", P);
    NetworkIntent keep = reach("r3", P);
    baseline(base, repair, keep, reach("r1", Q));
    PolicySliceInspector index = new PolicySliceInspector(base);
    Option split =
        withKind(
            PolicyObjectRepairHelper.buildDenyPeerPrefixOptions(
                "r2",
                "r1",
                "out",
                VRF,
                P,
                ImmutableList.of(),
                repair.getGoalConstraints().first(),
                new ReactiveContext(base, index, ImmutableList.of(keep))),
            Kind.ATTACH_PEER_POLICY);
    holds(replay(base, split.getEdits()), repair, keep, reach("r1", Q));
  }

  private void listRebind(boolean communities) throws IOException {
    SimulationSnapshot base = lists(communities);
    NetworkIntent repair = reach("r1", P);
    NetworkIntent intact = isolate("r3", P);
    baseline(base, repair, intact, reach("r1", Q));
    Option unsafe =
        withKind(
            unblock(base, repair),
            communities ? Kind.ADD_COMMUNITY_LIST_ENTRY : Kind.ADD_PREFIX_LIST_ENTRY);
    SimulationSnapshot regression = replay(base, unsafe.getEdits());
    holds(regression, repair);
    assertFalse(new ConstraintEvaluator(regression).evaluateIntent(intact));
    Option safe = withKind(unblock(base, repair, intact, reach("r1", Q)), Kind.REBIND_RM_OBJECT);
    SimulationSnapshot after = replay(base, safe.getEdits());
    holds(after, repair, intact, reach("r1", Q), reach("r3", Q));
    String key = communities ? "r2|community_list|" + CL : "r2|prefix_list|" + PL;
    assertEquals(
        ImmutableSet.of("r3|default"),
        new PolicySliceInspector(after).getAffectedConsumerSlicesForConfig(key));
    assertTrue(
        synth(after, safe.getEdits(), ImmutableList.of(), repair, intact)
            .getSharedObjectSliceOverlaps()
            .isEmpty());
  }

  @Test
  public void sharedPrefixListConflictRebindsOnlyLeftMap() throws IOException {
    listRebind(false);
  }

  @Test
  public void sharedCommunityListConflictRebindsOnlyLeftMap() throws IOException {
    listRebind(true);
  }

  @Test
  public void implicitDenyDifferentPrefixKeepsSiblingIsolated() throws IOException {
    String policy =
        "ip prefix-list " + PL + " permit 203.0.113.0/24\n" + clause(RM, "permit", 10, MATCH_PL);
    SimulationSnapshot base = shared(policy);
    NetworkIntent repair = reach("r1", P);
    NetworkIntent keep = isolate("r3", Q);
    baseline(base, repair, keep);
    assertEquals(
        "implicit_deny",
        new PolicySliceInspector(base).getExportTrace("r2", "r1", P).matchedAction);
    solve(base, new BgpPolicyRepairContributor(), repair, keep);
  }

  @Test
  public void explicitDenyBeforeUnrelatedPermitSplitActuallyUnblocks() throws IOException {
    SimulationSnapshot base =
        shared(
            "ip prefix-list ONLY_P permit "
                + P
                + "\n"
                + ONLY_Q
                + clause(RM, "deny", 1, " match ip address prefix-list ONLY_P\n")
                + clause(RM, "permit", 10, MATCH_PL));
    NetworkIntent repair = reach("r1", P);
    NetworkIntent sibling = isolate("r3", P);
    NetworkIntent other = reach("r1", Q);
    baseline(base, repair, sibling, other);
    Option clone = withKind(unblock(base, repair, sibling, other), Kind.ATTACH_PEER_POLICY);
    holds(replay(base, clone.getEdits()), repair, sibling, other);
  }

  @Test
  public void blueEngineDiscoversReplayableExportSplit() throws IOException {
    SimulationSnapshot base = blueExports(clause(RM, "deny", 1, ""));
    NetworkIntent repair = spec(Type.REACHABILITY, "r1", P, BLUE);
    NetworkIntent keep = spec(Type.ISOLATION, "r3", P, BLUE);
    baseline(base, repair, keep);
    Option feasible = withKind(unblock(base, repair, keep), Kind.ATTACH_PEER_POLICY);
    holds(replay(base, feasible.getEdits()), repair, keep);
    solve(base, new BgpPolicyRepairContributor(), repair, keep);
  }
}
