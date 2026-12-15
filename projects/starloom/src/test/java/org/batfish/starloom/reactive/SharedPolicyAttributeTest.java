package org.batfish.starloom.reactive;

import static org.batfish.starloom.fixtures.ConcreteReplay.replay;
import static org.batfish.starloom.fixtures.IosFixtures.communityPeer;
import static org.batfish.starloom.fixtures.IosFixtures.routers;
import static org.batfish.starloom.reactive.SharedPolicyFixtures.BLUE;
import static org.batfish.starloom.reactive.SharedPolicyFixtures.MATCH_PL;
import static org.batfish.starloom.reactive.SharedPolicyFixtures.NETWORKS;
import static org.batfish.starloom.reactive.SharedPolicyFixtures.ONLY_Q;
import static org.batfish.starloom.reactive.SharedPolicyFixtures.ORIGIN;
import static org.batfish.starloom.reactive.SharedPolicyFixtures.P;
import static org.batfish.starloom.reactive.SharedPolicyFixtures.Q;
import static org.batfish.starloom.reactive.SharedPolicyFixtures.RM;
import static org.batfish.starloom.reactive.SharedPolicyFixtures.VRF;
import static org.batfish.starloom.reactive.SharedPolicyFixtures.attach;
import static org.batfish.starloom.reactive.SharedPolicyFixtures.baseline;
import static org.batfish.starloom.reactive.SharedPolicyFixtures.bgp;
import static org.batfish.starloom.reactive.SharedPolicyFixtures.blueExports;
import static org.batfish.starloom.reactive.SharedPolicyFixtures.clause;
import static org.batfish.starloom.reactive.SharedPolicyFixtures.holds;
import static org.batfish.starloom.reactive.SharedPolicyFixtures.link;
import static org.batfish.starloom.reactive.SharedPolicyFixtures.numeric;
import static org.batfish.starloom.reactive.SharedPolicyFixtures.shared;
import static org.batfish.starloom.reactive.SharedPolicyFixtures.sharedImports;
import static org.batfish.starloom.reactive.SharedPolicyFixtures.synth;
import static org.batfish.starloom.reactive.SharedPolicyFixtures.tagged;
import static org.batfish.starloom.reactive.SharedPolicyFixtures.tune;
import static org.batfish.starloom.reactive.SharedPolicyFixtures.withKind;
import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertNotNull;
import static org.junit.Assert.assertTrue;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableSet;
import java.io.IOException;
import java.util.Arrays;
import java.util.Set;
import org.batfish.datamodel.Bgpv4Route;
import org.batfish.datamodel.Prefix;
import org.batfish.datamodel.bgp.community.StandardCommunity;
import org.batfish.starloom.model.NetworkIntent;
import org.batfish.starloom.model.ReactiveMessage.Option;
import org.batfish.starloom.model.StarLoomEdit.Kind;
import org.batfish.starloom.model.SymbolicConstraint.RouteField;
import org.batfish.starloom.reactive.ContractSynthesizer.DerivationStep;
import org.batfish.starloom.sim.BatfishSimulationAdapter.SimulationSnapshot;
import org.batfish.starloom.sim.PolicySliceInspector;
import org.junit.Test;

/** Attribute edits and cloning for policies with multiple consumers. */
public final class SharedPolicyAttributeTest {
  private static void attributes(
      SimulationSnapshot snapshot, String dev, Prefix p, long lp, long med, String tag) {
    Bgpv4Route route = new PolicySliceInspector(snapshot).getBgpBest(dev, p);
    assertNotNull(dev + " " + p, route);
    assertEquals(dev + " LP for " + p, lp, route.getLocalPreference());
    assertEquals(dev + " MED for " + p, med, route.getMetric().longValue());
    assertEquals(
        dev + " communities for " + p,
        ImmutableSet.of(StandardCommunity.parse(tag)),
        route.getStandardCommunities());
  }

  @Test
  public void attributeClonePreservesCommunitiesLocalPrefAndMed() throws IOException {
    // iBGP lets the receivers independently observe every exported attribute, including LP.
    String policy =
        ONLY_Q
            + clause(
                RM,
                "permit",
                5,
                MATCH_PL + " set local-preference 145\n set metric 47\n set community 2:47\n")
            + clause(
                RM,
                "permit",
                10,
                " set local-preference 135\n set metric 37\n set community 2:37\n");
    String hub =
        ORIGIN
            + link(0, "10.0.12.2")
            + link(1, "10.0.23.1")
            + "!\n"
            + policy
            + bgp(2)
            + NETWORKS
            + communityPeer("10.0.12.1", 2)
            + communityPeer("10.0.23.2", 2)
            + attach("10.0.12.1", RM, "out")
            + attach("10.0.23.2", RM, "out");
    SimulationSnapshot base =
        routers(
            link(0, "10.0.12.1")
                + bgp(2).replace("2.0.0.1", "1.0.0.1")
                + communityPeer("10.0.12.2", 2),
            hub,
            link(0, "10.0.23.2")
                + bgp(2).replace("2.0.0.1", "3.0.0.1")
                + communityPeer("10.0.23.1", 2));
    NetworkIntent repair = numeric("r1", P, RouteField.MED, 80);
    NetworkIntent keep = numeric("r3", P, RouteField.MED, 37);
    baseline(base, repair, keep);
    for (String dev : ImmutableList.of("r1", "r3")) {
      attributes(base, dev, P, 135, 37, "2:37");
      attributes(base, dev, Q, 145, 47, "2:47");
    }
    Option clone =
        withKind(tune(base, "r1", "out", "med", "80", repair, keep), Kind.ATTACH_PEER_POLICY);
    SimulationSnapshot after = replay(base, clone.getEdits());
    attributes(after, "r1", P, 135, 80, "2:37");
    attributes(after, "r3", P, 135, 37, "2:37");
    for (String dev : ImmutableList.of("r1", "r3")) {
      attributes(after, dev, Q, 145, 47, "2:47");
    }
    assertTrue(
        synth(
                after,
                clone.getEdits(),
                ImmutableList.of(new DerivationStep(1, "r1", VRF, clone)),
                repair,
                keep)
            .getSharedObjectSliceOverlaps()
            .isEmpty());
  }

  @Test
  public void blueAttributeSplitPreservesOtherClauseAndSibling() throws IOException {
    SimulationSnapshot base =
        blueExports(
            ONLY_Q
                + clause(RM, "permit", 5, MATCH_PL + " set metric 47\n")
                + clause(RM, "permit", 10, " set metric 37\n"));
    NetworkIntent repair = numeric(BLUE, "r1", P, RouteField.MED, 80);
    NetworkIntent sibling = numeric(BLUE, "r3", P, RouteField.MED, 37);
    NetworkIntent other = numeric(BLUE, "r1", Q, RouteField.MED, 47);
    baseline(base, repair, sibling, other);
    Option split =
        withKind(
            tune(base, "r1", "out", "med", "80", repair, sibling, other), Kind.ATTACH_PEER_POLICY);
    SimulationSnapshot after = replay(base, split.getEdits());
    holds(after, repair, sibling);
    assertEquals(
        "Q must retain the MED from BLUE's original export clause",
        Long.valueOf(47),
        new ConstraintEvaluator(after).findOverallBestRoute("r1", BLUE, Q).getMetric());
  }

  @Test
  public void twoImportsOnOneSliceCanTuneOnePeerIndependently() throws IOException {
    SimulationSnapshot base = sharedImports();
    NetworkIntent repair = numeric("r2", P, RouteField.LOCAL_PREF, 180);
    NetworkIntent keep = numeric("r2", Q, RouteField.LOCAL_PREF, 130);
    baseline(base, repair, keep);
    for (Option option : tune(base, "r1", "in", "localPref", "180", repair, keep)) {
      ConstraintEvaluator eval = new ConstraintEvaluator(replay(base, option.getEdits()));
      if (eval.evaluateIntent(repair) && eval.evaluateIntent(keep)) {
        return;
      }
    }
    throw new AssertionError("No import tuning option raises r1's LP while preserving r3's LP");
  }

  private static void communities(SimulationSnapshot snap, String dev, Prefix p, String... tags) {
    Bgpv4Route best = new PolicySliceInspector(snap).getBgpBest(dev, p);
    assertNotNull(dev + " must have " + p, best);
    Set<StandardCommunity> expected =
        Arrays.stream(tags).map(StandardCommunity::parse).collect(ImmutableSet.toImmutableSet());
    assertEquals(dev + " " + p, expected, best.getStandardCommunities());
  }

  private void cloneWithCommunityAction(String definitions, String action, String... expected)
      throws IOException {
    String policy = definitions + clause(RM, "permit", 10, action + " set metric 37\n");
    SimulationSnapshot base = tagged(policy, RM, RM);
    NetworkIntent repair = numeric("r1", P, RouteField.MED, 80);
    NetworkIntent keep = numeric("r3", P, RouteField.MED, 37);
    baseline(base, repair, keep);
    communities(base, "r2", P, "4:10");
    communities(base, "r1", P, expected);
    communities(base, "r3", P, expected);
    Option clone =
        withKind(tune(base, "r1", "out", "med", "80", repair, keep), Kind.ATTACH_PEER_POLICY);
    SimulationSnapshot after = replay(base, clone.getEdits());
    holds(after, repair, keep);
    communities(after, "r3", P, expected);
    communities(after, "r1", P, expected);
  }

  @Test
  public void attributeCloneRetainsAdditiveCommunityAndUpstreamTag() throws IOException {
    cloneWithCommunityAction("", " set community 2:37 additive\n", "2:37", "4:10");
  }

  @Test
  public void attributeCloneRetainsNamedCommunityDeletion() throws IOException {
    cloneWithCommunityAction(
        "ip community-list standard STRIP permit 4:10\n", " set comm-list STRIP delete\n");
  }

  @Test
  public void clearAllCommunitiesOnOriginalAndClonedExport() throws IOException {
    cloneWithCommunityAction("", " set community none\n");
  }

  @Test
  public void attributeTuningPreservesOtherPrefixInSameTargetClause() throws IOException {
    SimulationSnapshot base = shared(clause(RM, "permit", 1, " set metric 37\n"));
    NetworkIntent repair = numeric("r1", P, RouteField.MED, 80);
    NetworkIntent sibling = numeric("r3", P, RouteField.MED, 37);
    NetworkIntent other = numeric("r1", Q, RouteField.MED, 37);
    baseline(base, repair, sibling, other);
    for (Option option : tune(base, "r1", "out", "med", "80", repair, sibling, other)) {
      ConstraintEvaluator eval = new ConstraintEvaluator(replay(base, option.getEdits()));
      if (eval.evaluateIntent(repair)
          && eval.evaluateIntent(sibling)
          && eval.evaluateIntent(other)) {
        return;
      }
    }
    throw new AssertionError("No export tuning option changes MED on just r1's P");
  }
}
