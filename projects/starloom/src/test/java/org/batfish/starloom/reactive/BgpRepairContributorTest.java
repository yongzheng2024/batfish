package org.batfish.starloom.reactive;

import static org.batfish.starloom.fixtures.IosFixtures.peer;
import static org.batfish.starloom.model.SymbolicConstraint.ConstraintOp.EQ;
import static org.batfish.starloom.model.SymbolicConstraint.ConstraintValue.ofLong;
import static org.batfish.starloom.model.SymbolicConstraint.ObservationPoint.bestRoute;
import static org.batfish.starloom.model.SymbolicConstraint.ObservationPoint.forwarding;
import static org.batfish.starloom.reactive.ContributorFixtures.EXPORT;
import static org.batfish.starloom.reactive.ContributorFixtures.G0;
import static org.batfish.starloom.reactive.ContributorFixtures.G1;
import static org.batfish.starloom.reactive.ContributorFixtures.LEFT;
import static org.batfish.starloom.reactive.ContributorFixtures.NET_P;
import static org.batfish.starloom.reactive.ContributorFixtures.NET_Q;
import static org.batfish.starloom.reactive.ContributorFixtures.ONE;
import static org.batfish.starloom.reactive.ContributorFixtures.OSPF;
import static org.batfish.starloom.reactive.ContributorFixtures.P;
import static org.batfish.starloom.reactive.ContributorFixtures.PERMIT;
import static org.batfish.starloom.reactive.ContributorFixtures.Q;
import static org.batfish.starloom.reactive.ContributorFixtures.RIGHT;
import static org.batfish.starloom.reactive.ContributorFixtures.TWO;
import static org.batfish.starloom.reactive.ContributorFixtures.VRF;
import static org.batfish.starloom.reactive.ContributorFixtures.bgp;
import static org.batfish.starloom.reactive.ContributorFixtures.compare;
import static org.batfish.starloom.reactive.ContributorFixtures.demand;
import static org.batfish.starloom.reactive.ContributorFixtures.ecmp;
import static org.batfish.starloom.reactive.ContributorFixtures.handler;
import static org.batfish.starloom.reactive.ContributorFixtures.has;
import static org.batfish.starloom.reactive.ContributorFixtures.ibgpDiamond;
import static org.batfish.starloom.reactive.ContributorFixtures.intact;
import static org.batfish.starloom.reactive.ContributorFixtures.link;
import static org.batfish.starloom.reactive.ContributorFixtures.matching;
import static org.batfish.starloom.reactive.ContributorFixtures.network;
import static org.batfish.starloom.reactive.ContributorFixtures.origins;
import static org.batfish.starloom.reactive.ContributorFixtures.present;
import static org.batfish.starloom.reactive.ContributorFixtures.process;
import static org.batfish.starloom.reactive.ContributorFixtures.replay;
import static org.batfish.starloom.reactive.ContributorFixtures.request;
import static org.batfish.starloom.reactive.ContributorFixtures.verify;
import static org.hamcrest.Matchers.empty;
import static org.hamcrest.Matchers.equalTo;
import static org.hamcrest.Matchers.hasSize;
import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertThat;
import static org.junit.Assert.assertTrue;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableSet;
import java.io.IOException;
import java.util.ArrayList;
import java.util.List;
import org.batfish.datamodel.Ip;
import org.batfish.datamodel.Prefix;
import org.batfish.datamodel.bgp.community.StandardCommunity;
import org.batfish.starloom.model.NetworkIntent;
import org.batfish.starloom.model.ReactiveMessage.MessageScope;
import org.batfish.starloom.model.ReactiveMessage.Option;
import org.batfish.starloom.model.ReactiveMessage.ReactiveQuery;
import org.batfish.starloom.model.ReactiveMessage.ReactiveReply;
import org.batfish.starloom.model.SpecPredicate;
import org.batfish.starloom.model.StarLoomEdit;
import org.batfish.starloom.model.StarLoomEdit.Kind;
import org.batfish.starloom.model.SymbolicConstraint;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintOp;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintValue;
import org.batfish.starloom.model.SymbolicConstraint.ObservationPoint;
import org.batfish.starloom.model.SymbolicConstraint.RouteField;
import org.batfish.starloom.sim.BatfishSimulationAdapter.SimulationSnapshot;
import org.junit.Test;

/** BGP policy repairs, recursive underlays and relative ECMP assumptions. */
public final class BgpRepairContributorTest {

  private static final String ADVERTISE_COMM = " neighbor 10.0.12.1 send-community\n";

  private SimulationSnapshot pair(String receiver, String policy, String advertised)
      throws IOException {
    return network(
        link(G0, LEFT, "") + bgp(100, 1, peer(RIGHT, 200) + receiver),
        link(G0, RIGHT, "") + origins(VRF) + policy + bgp(200, 2, peer(LEFT, 100) + advertised));
  }

  @Test
  public void testLocalPrefAndMedWitnesses() throws IOException {
    SimulationSnapshot base = pair("", PERMIT + "!\n", NET_P + NET_Q + EXPORT);
    for (RouteField field : ImmutableList.of(RouteField.LOCAL_PREF, RouteField.MED)) {
      SymbolicConstraint goal =
          new SymbolicConstraint(bestRoute("r1", ONE, field), EQ, ofLong(180));
      for (Option opt : matching(demand(base, goal, new BgpPolicyRepairContributor()), o -> true)) {
        verify(base, opt, goal);
      }
    }
  }

  @Test
  public void testCommunityAdditionAndRemoval() throws IOException {
    StandardCommunity gold = StandardCommunity.parse("200:10");
    for (boolean add : new boolean[] {true, false}) {
      String policy = PERMIT + (add ? "" : " set community 200:10 200:20\n") + "!\n";
      SimulationSnapshot base = pair("", policy, NET_P + EXPORT + ADVERTISE_COMM);
      SymbolicConstraint goal =
          new SymbolicConstraint(
              bestRoute("r1", ONE, RouteField.COMMUNITIES),
              add ? ConstraintOp.CONTAINS : ConstraintOp.NOT_CONTAINS,
              ConstraintValue.ofCommunity(gold));
      // Apply an import edit so the sender's original announcement remains independently
      // observable.
      for (Option opt :
          matching(
              demand(base, goal, new BgpPolicyRepairContributor()),
              o -> o.getEdits().stream().allMatch(e -> "r1".equals(e.getDevice())))) {
        ConstraintEvaluator after = verify(base, opt, goal);
        if (!add) {
          assertTrue(
              after.evaluate(
                  new SymbolicConstraint(
                      goal.getLhs(),
                      ConstraintOp.CONTAINS,
                      ConstraintValue.ofCommunity(StandardCommunity.parse("200:20")))));
        }
      }
    }
  }

  @Test
  public void testOriginatedPathHasAWitnessableAssumption() throws IOException {
    SimulationSnapshot base = pair("", PERMIT + "!\n", NET_P + EXPORT);
    SymbolicConstraint goal =
        new SymbolicConstraint(bestRoute("r1", ONE, RouteField.AS_PATH_LEN), EQ, ofLong(3));
    for (Option option :
        matching(
            demand(base, goal, new BgpPolicyRepairContributor()),
            o -> has(o, Kind.SET_RM_ATTRIBUTE))) {
      verify(base, option, goal);
    }
  }

  @Test
  public void testProtectedDenyAllowsOnlyPrefixSpecificException() throws IOException {
    String policy =
        "ip prefix-list BLOCK permit 192.0.2.0/24\n"
            + "ip prefix-list BLOCK permit 198.51.100.0/24\n"
            + "route-map EXPORT deny 10\n match ip address prefix-list BLOCK\n!\n"
            + "route-map EXPORT permit 20\n!\n";
    SimulationSnapshot base = pair("", policy, NET_P + NET_Q + EXPORT);
    NetworkIntent isolated = intact(SpecPredicate.Type.ISOLATION, "r1", Q, null);
    SymbolicConstraint goal = present(VRF, "r1", ONE, true);
    assertTrue(new ConstraintEvaluator(base).evaluateIntent(isolated));
    assertFalse(new ConstraintEvaluator(base).evaluate(goal));
    ReactiveReply reply =
        request(handler(base, ImmutableList.of(isolated), new BgpPolicyRepairContributor()), goal);
    for (Option opt : matching(reply, o -> true)) {
      assertFalse(has(opt, Kind.DELETE_RM_CLAUSE) || has(opt, Kind.FLIP_RM_CLAUSE));
      assertTrue(verify(base, opt, goal).evaluateIntent(isolated));
    }
  }

  @Test
  public void testIsolationExtendsCheckedDenyListAndRetainsFallback() throws IOException {
    String policy =
        "ip prefix-list EXCLUDE permit 203.0.113.0/24\n"
            + "route-map EXPORT deny 7\n match ip address prefix-list EXCLUDE\n!\n"
            + PERMIT
            + "!\n";
    SimulationSnapshot base = pair("", policy, NET_P + NET_Q + EXPORT);
    SymbolicConstraint goal = present(VRF, "r1", ONE, false);
    NetworkIntent keep = intact(SpecPredicate.Type.REACHABILITY, "r1", Q, null);
    ReactiveReply reply =
        request(handler(base, ImmutableList.of(keep), new BgpPolicyRepairContributor()), goal);
    for (Option option : matching(reply, o -> has(o, Kind.ADD_PREFIX_LIST_ENTRY))) {
      assertThat(option.getEdits(), hasSize(1));
      StarLoomEdit entry = option.getEdits().get(0);
      assertThat(entry.getTargetObject(), equalTo("EXCLUDE"));
      assertThat(entry.getParams().get("action"), equalTo("PERMIT"));
      assertThat(entry.getParams().get("prefix"), equalTo(P.toString()));
      assertTrue(verify(base, option, goal).evaluateIntent(keep));
    }
    for (Option option :
        matching(reply, o -> has(o, Kind.ADD_RM_CLAUSE) && !has(o, Kind.CREATE_ROUTE_MAP))) {
      assertTrue(verify(base, option, goal).evaluateIntent(keep));
    }
  }

  @Test
  public void testSkipIneffectiveDenyListExtensions() throws IOException {
    String policy =
        "ip prefix-list FIRST deny 192.0.2.0/24\n"
            + "ip prefix-list BOTH permit 203.0.113.0/24\n"
            + "ip prefix-list LATE permit 203.0.113.0/24\n"
            + "ip community-list standard REQUIRED permit 65000:42\n"
            + "route-map EXPORT deny 5\n"
            + " match ip address prefix-list FIRST\n"
            + "!\n"
            + "route-map EXPORT deny 7\n"
            + " match ip address prefix-list BOTH\n"
            + " match community REQUIRED\n"
            + "!\n"
            + PERMIT
            + "!\n"
            + "route-map EXPORT deny 20\n match ip address prefix-list LATE\n!\n";
    SimulationSnapshot base = pair("", policy, NET_P + NET_Q + EXPORT);
    SymbolicConstraint goal = present(VRF, "r1", ONE, false);
    ReactiveReply reply = demand(base, goal, new BgpPolicyRepairContributor());
    for (Option option : matching(reply, o -> true)) {
      assertFalse(has(option, Kind.ADD_PREFIX_LIST_ENTRY));
    }
    for (Option option : matching(reply, o -> has(o, Kind.ADD_RM_CLAUSE))) {
      verify(base, option, goal);
    }
  }

  @Test
  public void testIsolationFiltersOnlyDemandedPrefix() throws IOException {
    SimulationSnapshot base = pair("", PERMIT + "!\n", NET_P + NET_Q + EXPORT);
    SymbolicConstraint goal = present(VRF, "r1", ONE, false);
    NetworkIntent keep = intact(SpecPredicate.Type.REACHABILITY, "r1", Q, null);
    assertFalse(new ConstraintEvaluator(base).evaluate(goal));
    assertTrue(new ConstraintEvaluator(base).evaluateIntent(keep));
    ReactiveReply reply =
        request(handler(base, ImmutableList.of(keep), new BgpPolicyRepairContributor()), goal);
    for (boolean newPolicy : new boolean[] {true, false}) {
      for (Option option :
          matching(
              reply,
              o -> has(o, Kind.ADD_RM_CLAUSE) && has(o, Kind.CREATE_ROUTE_MAP) == newPolicy)) {
        assertTrue(verify(base, option, goal).evaluateIntent(keep));
      }
    }
  }

  private SimulationSnapshot dualOrigin(String r1Options) throws IOException {
    return network(
        link(G0, LEFT, "")
            + link(G1, "10.0.13.1", "")
            + bgp(100, 1, peer(RIGHT, 200) + peer("10.0.13.2", 200) + r1Options),
        link(G0, RIGHT, "") + origins(VRF) + bgp(200, 2, peer(LEFT, 100) + NET_P + NET_Q),
        link(G0, "10.0.13.2", "")
            + origins(VRF)
            + bgp(200, 3, peer("10.0.13.1", 100) + NET_P + NET_Q));
  }

  @Test
  public void testDisjointNextHopsRetainsAlternatePath() throws IOException {
    SimulationSnapshot base = dualOrigin(" maximum-paths 2\n");
    SymbolicConstraint goal =
        new SymbolicConstraint(
            forwarding("r1", ONE, RouteField.NEXT_HOPS),
            ConstraintOp.DISJOINT_FROM,
            ConstraintValue.ofStringSet(ImmutableSet.of("r2")));
    for (Option option :
        matching(
            demand(base, goal, new BgpPolicyRepairContributor()),
            o -> has(o, Kind.ADD_RM_CLAUSE))) {
      ConstraintEvaluator after = verify(base, option, goal);
      assertTrue(
          after.evaluate(
              new SymbolicConstraint(
                  goal.getLhs(), EQ, ConstraintValue.ofStringSet(ImmutableSet.of("r3")))));
      assertTrue(
          after.evaluate(
              new SymbolicConstraint(
                  forwarding("r1", TWO, RouteField.NEXT_HOPS),
                  EQ,
                  ConstraintValue.ofStringSet(ImmutableSet.of("r2", "r3")))));
    }
  }

  // r3 originates P. r2 learns it externally and sends it on to r1.
  private SimulationSnapshot chain(
      int receiverAs,
      String upstreamNetworks,
      String exportPolicy,
      String linkSettings,
      String remoteOspf,
      String downstreamOptions)
      throws IOException {
    return network(
        link(G0, LEFT, linkSettings)
            + (linkSettings.contains(OSPF) ? process(false, 1) : "")
            + bgp(receiverAs, 1, peer(RIGHT, 200)),
        link(G0, RIGHT, linkSettings)
            + link(G1, "10.0.23.1", linkSettings)
            + remoteOspf
            + exportPolicy
            + bgp(200, 2, peer(LEFT, receiverAs) + peer("10.0.23.2", 300) + downstreamOptions),
        link(G0, "10.0.23.2", "")
            + origins(VRF)
            + bgp(300, 3, peer("10.0.23.1", 200) + upstreamNetworks));
  }

  @Test
  public void testRecursiveRequestRecoversUpstreamOrigination() throws IOException {
    SimulationSnapshot base = chain(100, "", "", "", "", "");
    SymbolicConstraint goal = present(VRF, "r1", ONE, true);
    for (Option option :
        matching(
            demand(base, goal, new BgpPolicyRepairContributor()),
            o -> has(o, Kind.ADD_BGP_NETWORK))) {
      assertThat(option.getEdits(), hasSize(1));
      assertThat(option.getEdits().get(0).getDevice(), equalTo("r3"));
      verify(base, option, goal);
    }
  }

  private void checkWireHop(int receiverAs) throws IOException {
    SimulationSnapshot base =
        chain(
            receiverAs,
            NET_P,
            PERMIT + " set as-path prepend 65050 65050\n!\n",
            "",
            "",
            EXPORT + " neighbor 10.0.12.1 next-hop-self\n");
    SymbolicConstraint goal =
        new SymbolicConstraint(
            bestRoute("r1", ONE, RouteField.AS_PATH_LEN), EQ, ofLong(receiverAs == 200 ? 1 : 2));
    // r2's installed BGP path has length one for either downstream session type.
    SymbolicConstraint upstream =
        new SymbolicConstraint(bestRoute("r2", ONE, RouteField.AS_PATH_LEN), EQ, ofLong(1));
    assertTrue(new ConstraintEvaluator(base).evaluate(upstream));
    for (Option option :
        matching(
            demand(base, goal, new BgpPolicyRepairContributor()),
            o -> has(o, Kind.SET_RM_ATTRIBUTE))) {
      verify(base, option, goal);
    }
  }

  @Test
  public void testEbgpWireHopInExactPathContract() throws IOException {
    checkWireHop(100);
  }

  @Test
  public void testIbgpWireHopInExactPathContract() throws IOException {
    checkWireHop(200);
  }

  @Test
  public void testRemotePassiveIbgpUnderlayWitness() throws IOException {
    SimulationSnapshot base =
        chain(
            200, NET_P, "", OSPF, "router ospf 1\n passive-interface GigabitEthernet0/0\n!\n", "");
    SymbolicConstraint goal = present(VRF, "r1", ONE, true);
    ReactiveReply reply =
        demand(base, goal, new BgpPolicyRepairContributor(), new IgpRepairContributor());
    for (Option option : matching(reply, o -> has(o, Kind.SET_OSPF_PASSIVE))) {
      assertThat(option.getEdits(), hasSize(1));
      assertThat(option.getEdits().get(0).getDevice(), equalTo("r2"));
      verify(base, option, goal);
    }
  }

  @Test
  public void testIbgpEcmpContractTracksPeerLocalPreference() throws IOException {
    SimulationSnapshot base = ibgpDiamond(0, false);
    for (Option option :
        matching(
            demand(base, ecmp(), new BgpPolicyRepairContributor()),
            o -> has(o, Kind.SET_RM_ATTRIBUTE))) {
      verify(base, option, ecmp());
      assertTrue(
          "iBGP peers can advertise unequal local preferences",
          option.getAssume().stream()
              .anyMatch(
                  c ->
                      c.getLhs().getField() == RouteField.LOCAL_PREF
                          && c.getOp() == EQ
                          && c.getRhs().getKind() == ConstraintValue.Kind.RELATIVE_REF
                          && c.getRhs().getRefPoint().getField() == RouteField.LOCAL_PREF
                          && c.getRhs().getOffset() == 0
                          && !c.getLhs().getDevice().equals(c.getRhs().getRefPoint().getDevice())));
    }
  }

  @Test
  public void testEcmpContractRemainsSufficientWhenUpstreamMedChanges() throws IOException {
    SimulationSnapshot base = ibgpDiamond(0, false);
    SimulationSnapshot varied = ibgpDiamond(90, false);
    assertTrue(
        new ConstraintEvaluator(varied)
            .evaluate(
                compare(
                    bestRoute("r2", ONE, RouteField.MED),
                    EQ,
                    bestRoute("r3", ONE, RouteField.MED),
                    90)));
    for (Option option :
        matching(
            demand(base, ecmp(), new BgpPolicyRepairContributor()),
            o -> has(o, Kind.SET_RM_ATTRIBUTE))) {
      verify(base, option, ecmp());
      ConstraintEvaluator after = new ConstraintEvaluator(replay(varied, option));
      assertTrue(
          "different upstream MED must invalidate the assumptions or still yield ECMP",
          !after.evaluateAll(option.getAssume()) || after.evaluate(ecmp()));
    }
  }

  @Test
  public void testRebindingSharedListPreservesProtectedPrefix() throws IOException {
    String policy =
        "ip prefix-list OLD permit 198.51.100.0/24\n"
            + "ip prefix-list P_ONLY permit 192.0.2.0/24\n"
            + "route-map EXPORT permit 10\n match ip address prefix-list OLD\n!\n"
            + "route-map OTHER deny 10\n match ip address prefix-list OLD\n!\n"
            + "route-map OTHER permit 20\n!\n";
    SimulationSnapshot base =
        network(
            link(G0, LEFT, "") + bgp(100, 1, peer(RIGHT, 200)),
            link(G0, RIGHT, "")
                + link(G1, "10.0.23.1", "")
                + origins(VRF)
                + policy
                + bgp(
                    200,
                    2,
                    peer(LEFT, 100)
                        + NET_P
                        + NET_Q
                        + EXPORT
                        + peer("10.0.23.2", 300)
                        + " neighbor 10.0.23.2 route-map OTHER out\n"),
            link(G0, "10.0.23.2", "") + bgp(300, 3, peer("10.0.23.1", 200)));
    NetworkIntent keepQ = intact(SpecPredicate.Type.REACHABILITY, "r1", Q, null);
    NetworkIntent keepP = intact(SpecPredicate.Type.REACHABILITY, "r3", P, null);
    SymbolicConstraint goal = present(VRF, "r1", ONE, true);
    ConstraintEvaluator before = new ConstraintEvaluator(base);
    assertTrue(before.evaluateIntent(keepQ));
    assertTrue(before.evaluateIntent(keepP));
    assertFalse(before.evaluate(goal));
    ReactiveReply reply =
        request(
            handler(base, ImmutableList.of(keepP, keepQ), new BgpPolicyRepairContributor()), goal);
    List<String> violations = new ArrayList<>();
    for (Option option : matching(reply, o -> o.getResidualViolations().isEmpty())) {
      ConstraintEvaluator after = verify(base, option, goal);
      if (!after.evaluateIntent(keepP) || !after.evaluateIntent(keepQ)) {
        violations.add(StarLoomEdit.bundleKey(option.getEdits()));
      }
    }
    assertThat("options that silently break protected reachability", violations, empty());
  }

  @Test
  public void testIsolationAccountsForAllAvailableBgpPaths() throws IOException {
    SimulationSnapshot base = dualOrigin(" maximum-paths 2\n");
    SymbolicConstraint goal = present(VRF, "r1", ONE, false);
    assertFalse(new ConstraintEvaluator(base).evaluate(goal));
    ReactiveReply reply =
        request(handler(base, ImmutableList.of(), new BgpPolicyRepairContributor()), goal);
    // A search may return no witness. Every conditional guarantee must account for the other peer.
    for (Option option : reply.getOptions()) {
      ConstraintEvaluator after = new ConstraintEvaluator(replay(base, option));
      assertTrue(
          "a surviving advertisement defeats isolation: " + option.getEdits(),
          !after.evaluateAll(option.getAssume()) || after.evaluate(goal));
    }
  }

  @Test
  public void testIbgpPrependCannotIntroduceReceiverAsLoop() throws IOException {
    SimulationSnapshot base =
        chain(200, NET_P, PERMIT + "!\n", "", "", EXPORT + " neighbor 10.0.12.1 next-hop-self\n");
    SymbolicConstraint goal =
        new SymbolicConstraint(bestRoute("r1", ONE, RouteField.AS_PATH_LEN), EQ, ofLong(4));
    ConstraintEvaluator before = new ConstraintEvaluator(base);
    assertTrue(before.evaluate(new SymbolicConstraint(goal.getLhs(), EQ, ofLong(1))));
    ReactiveReply reply = demand(base, goal, new BgpPolicyRepairContributor());
    // With one input, an export edit that invariably fails AS-loop detection cannot be a witness.
    for (Option option : reply.getOptions()) {
      assertTrue(
          "advertisement must survive receiver AS-loop detection: " + option.getEdits(),
          new ConstraintEvaluator(replay(base, option)).evaluate(present(VRF, "r1", ONE, true)));
    }
  }

  @Test
  public void testUnresolvedIbgpNextHopRequestsUnderlayRepair() throws IOException {
    SimulationSnapshot base =
        chain(
            200, NET_P, "", OSPF, "router ospf 1\n passive-interface GigabitEthernet0/0\n!\n", "");
    SymbolicConstraint goal = present(VRF, "r1", ONE, true);
    assertFalse(new ConstraintEvaluator(base).evaluate(goal));
    ReactiveDeviceHandler bgp = handler(base, ImmutableList.of(), new BgpPolicyRepairContributor());
    ReactiveDeviceHandler igp = handler(base, ImmutableList.of(), new IgpRepairContributor());
    // Dispatch the original demand to BGP. Only an underlay subquery gets an IGP contributor.
    // Otherwise IGP can propose the same interface edit directly for the overlay prefix.
    ReactiveMessenger messenger =
        new ReactiveMessenger(
            "branch",
            5,
            100,
            (query, bus) -> {
              if (query.getTo().equals("r1")
                  && !query.getScope().getAllMemberPrefixes().contains(P)) {
                return igp.handle(query, bus);
              }
              return bgp.handle(query, bus);
            });
    ReactiveReply reply =
        messenger.dispatch(
            ReactiveQuery.request(
                messenger.nextQueryId(),
                "branch",
                "trigger",
                "r1",
                MessageScope.ipv4Default(ImmutableList.of(ONE)),
                ImmutableList.of(goal),
                0));
    for (Option option : matching(reply, o -> has(o, Kind.SET_OSPF_PASSIVE))) {
      verify(base, option, goal);
    }
  }

  @Test
  public void testRelativeEcmpContractAdmitsCommonUpstreamPathGrowth() throws IOException {
    SimulationSnapshot base = ibgpDiamond(0, false);
    SimulationSnapshot longer = ibgpDiamond(0, true);
    for (String peer : ImmutableList.of("r2", "r3")) {
      ObservationPoint length = bestRoute(peer, ONE, RouteField.AS_PATH_LEN);
      assertTrue(
          new ConstraintEvaluator(base).evaluate(new SymbolicConstraint(length, EQ, ofLong(1))));
      assertTrue(
          new ConstraintEvaluator(longer).evaluate(new SymbolicConstraint(length, EQ, ofLong(2))));
    }
    assertFalse(new ConstraintEvaluator(longer).evaluate(ecmp()));
    for (Option option :
        matching(
            demand(base, ecmp(), new BgpPolicyRepairContributor()),
            o -> has(o, Kind.SET_RM_ATTRIBUTE))) {
      verify(base, option, ecmp());
      verify(longer, option, ecmp());
    }
  }

  @Test
  public void testReachableIbgpNextHopNeedsOnlyAclRepair() throws IOException {
    String acl =
        "ip access-list extended BLOCK\n deny ip any 192.0.2.0 0.0.0.255\n"
            + " permit ip any any\n!\n";
    SimulationSnapshot base =
        network(
            acl + link(G0, LEFT, " ip access-group BLOCK out\n") + bgp(200, 1, peer(RIGHT, 200)),
            link(G0, RIGHT, "")
                + link(G1, "10.0.23.1", "")
                + bgp(
                    200,
                    2,
                    peer(LEFT, 200)
                        + peer("10.0.23.2", 300)
                        + " neighbor 10.0.12.1 next-hop-self\n"),
            link(G0, "10.0.23.2", "") + origins(VRF) + bgp(300, 3, NET_P + peer("10.0.23.1", 200)));
    SymbolicConstraint nh =
        new SymbolicConstraint(
            bestRoute("r1", ONE, RouteField.NEXT_HOP_IP),
            EQ,
            ConstraintValue.ofIp(Ip.parse(RIGHT)));
    SymbolicConstraint goal = present(VRF, "r1", ONE, true);
    ConstraintEvaluator initial = new ConstraintEvaluator(base);
    assertTrue(initial.evaluate(nh));
    assertFalse(initial.evaluate(goal));
    List<ReactiveQuery> queries = new ArrayList<>();
    ReactiveDeviceHandler handler =
        handler(
            base, ImmutableList.of(), new BgpPolicyRepairContributor(), new AclRepairContributor());
    ReactiveMessenger messenger =
        new ReactiveMessenger(
            "branch",
            5,
            100,
            (query, bus) -> {
              queries.add(query);
              return handler.handle(query, bus);
            });
    ReactiveReply reply =
        messenger.dispatch(
            ReactiveQuery.request(
                messenger.nextQueryId(),
                "branch",
                "trigger",
                "r1",
                MessageScope.ipv4Default(ImmutableList.of(ONE)),
                ImmutableList.of(goal),
                0));
    assertFalse(
        "installed iBGP path already resolves through the connected subnet",
        queries.stream()
            .anyMatch(
                q ->
                    q.getHopDepth() > 0
                        && q.getTo().equals("r1")
                        && q.getScope()
                            .getAllMemberPrefixes()
                            .contains(Prefix.create(Ip.parse(RIGHT), 32))));
    for (Option option : matching(reply, o -> has(o, Kind.FLIP_ACL_LINE))) {
      assertTrue(verify(base, option, goal).evaluate(nh));
    }
  }
}
