package org.batfish.starloom.reactive;

import static org.batfish.starloom.fixtures.IosFixtures.peer;
import static org.batfish.starloom.model.SymbolicConstraint.ConstraintOp.EQ;
import static org.batfish.starloom.model.SymbolicConstraint.ConstraintValue.ofBool;
import static org.batfish.starloom.model.SymbolicConstraint.ConstraintValue.ofLong;
import static org.batfish.starloom.model.SymbolicConstraint.ObservationPoint.bestRoute;
import static org.batfish.starloom.reactive.ContributorFixtures.BOTH;
import static org.batfish.starloom.reactive.ContributorFixtures.G0;
import static org.batfish.starloom.reactive.ContributorFixtures.G1;
import static org.batfish.starloom.reactive.ContributorFixtures.LEFT;
import static org.batfish.starloom.reactive.ContributorFixtures.NET_P;
import static org.batfish.starloom.reactive.ContributorFixtures.NET_Q;
import static org.batfish.starloom.reactive.ContributorFixtures.ONE;
import static org.batfish.starloom.reactive.ContributorFixtures.OSPF;
import static org.batfish.starloom.reactive.ContributorFixtures.P;
import static org.batfish.starloom.reactive.ContributorFixtures.Q;
import static org.batfish.starloom.reactive.ContributorFixtures.RIGHT;
import static org.batfish.starloom.reactive.ContributorFixtures.TWO;
import static org.batfish.starloom.reactive.ContributorFixtures.VRF;
import static org.batfish.starloom.reactive.ContributorFixtures.bgp;
import static org.batfish.starloom.reactive.ContributorFixtures.demand;
import static org.batfish.starloom.reactive.ContributorFixtures.handler;
import static org.batfish.starloom.reactive.ContributorFixtures.has;
import static org.batfish.starloom.reactive.ContributorFixtures.intact;
import static org.batfish.starloom.reactive.ContributorFixtures.link;
import static org.batfish.starloom.reactive.ContributorFixtures.matching;
import static org.batfish.starloom.reactive.ContributorFixtures.network;
import static org.batfish.starloom.reactive.ContributorFixtures.origins;
import static org.batfish.starloom.reactive.ContributorFixtures.present;
import static org.batfish.starloom.reactive.ContributorFixtures.replay;
import static org.batfish.starloom.reactive.ContributorFixtures.request;
import static org.batfish.starloom.reactive.ContributorFixtures.verify;
import static org.batfish.starloom.reactive.ContributorFixtures.via;
import static org.hamcrest.Matchers.contains;
import static org.hamcrest.Matchers.containsInAnyOrder;
import static org.hamcrest.Matchers.empty;
import static org.hamcrest.Matchers.equalTo;
import static org.hamcrest.Matchers.hasSize;
import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertThat;
import static org.junit.Assert.assertTrue;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableMap;
import com.google.common.collect.ImmutableSet;
import java.io.IOException;
import java.util.List;
import java.util.Map;
import java.util.stream.Collectors;
import org.batfish.datamodel.Ip;
import org.batfish.datamodel.Prefix;
import org.batfish.datamodel.RoutingProtocol;
import org.batfish.starloom.model.NetworkIntent;
import org.batfish.starloom.model.ReactiveMessage.ChannelKind;
import org.batfish.starloom.model.ReactiveMessage.FailureReason;
import org.batfish.starloom.model.ReactiveMessage.MessageScope;
import org.batfish.starloom.model.ReactiveMessage.OfferPayload;
import org.batfish.starloom.model.ReactiveMessage.Option;
import org.batfish.starloom.model.ReactiveMessage.ReactiveQuery;
import org.batfish.starloom.model.ReactiveMessage.ReactiveReply;
import org.batfish.starloom.model.ReactiveMessage.ReplyStatus;
import org.batfish.starloom.model.ReactiveMessage.RouteProfile;
import org.batfish.starloom.model.SpecPredicate;
import org.batfish.starloom.model.StarLoomEdit;
import org.batfish.starloom.model.StarLoomEdit.Kind;
import org.batfish.starloom.model.SymbolicConstraint;
import org.batfish.starloom.model.SymbolicConstraint.RouteField;
import org.batfish.starloom.sim.BatfishSimulationAdapter.SimulationSnapshot;
import org.batfish.starloom.sim.PolicySliceInspector;
import org.junit.Test;

/** Bundle coverage, residual offers and contributor selection. */
public final class ReactiveRequestTest {
  @Test
  public void testFilteredOfferPreservesWaypointAndIsolation() throws IOException {
    // r1 currently learns Q from r3 via r2. r3 exports neither P nor the isolated prefix to r2.
    Prefix secret = Prefix.parse("203.0.113.0/24");
    String r1 = link(G0, LEFT, "") + link(G1, "10.0.13.1", "") + bgp(100, 1, peer(RIGHT, 200));
    String r2 =
        link(G0, RIGHT, "")
            + link(G1, "10.0.23.1", "")
            + bgp(200, 2, peer(LEFT, 100) + peer("10.0.23.2", 300));
    String r3 =
        link(G0, "10.0.13.2", "")
            + link(G1, "10.0.23.2", "")
            + origins(VRF)
            + link("Loopback2", "203.0.113.1", "")
            + "ip prefix-list Q permit 198.51.100.0/24\n"
            + "route-map Q_ONLY permit 10\n match ip address prefix-list Q\n!\n"
            + bgp(
                300,
                3,
                peer("10.0.23.1", 200)
                    + NET_P
                    + NET_Q
                    + " network 203.0.113.0 mask 255.255.255.0\n"
                    + " neighbor 10.0.23.1 route-map Q_ONLY out\n");
    SimulationSnapshot base = network(r1, r2, r3);
    NetworkIntent via = intact(SpecPredicate.Type.WAYPOINTING, "r1", Q, "r2");
    NetworkIntent isolate = intact(SpecPredicate.Type.ISOLATION, "r1", secret, null);
    SymbolicConstraint goal = present(VRF, "r1", ONE, true);
    ConstraintEvaluator initial = new ConstraintEvaluator(base);
    assertFalse(initial.evaluate(goal));
    assertTrue(initial.evaluateIntent(via));
    assertTrue(initial.evaluateIntent(isolate));
    ReactiveReply reply =
        request(
            handler(base, ImmutableList.of(via, isolate), new MissingChannelRepairContributor()),
            goal);
    for (Option option :
        matching(reply, o -> o.getEdits().size() == 1 && has(o, Kind.ADD_EBGP_PEER))) {
      assertThat(option.getResidualViolations(), containsInAnyOrder(via, isolate));
      ConstraintEvaluator after = verify(base, option, goal);
      assertFalse(after.evaluateIntent(via));
      assertFalse(after.evaluateIntent(isolate));
    }
    for (Option option :
        matching(reply, o -> has(o, Kind.ADD_EBGP_PEER) && has(o, Kind.CREATE_ROUTE_MAP))) {
      assertThat(option.getResidualViolations(), empty());
      ConstraintEvaluator after = verify(base, option, goal);
      assertTrue(after.evaluateIntent(via));
      assertTrue(after.evaluateIntent(isolate));
    }
  }

  @Test
  public void testCandidateIbgpOfferWithReachableEndpoints() throws IOException {
    String ospf = "router ospf 1\n!\n";
    SimulationSnapshot base =
        network(
            link(G0, LEFT, OSPF) + link("Loopback0", "10.1.1.1", OSPF) + ospf + bgp(200, 1, ""),
            link(G0, RIGHT, OSPF)
                + link("Loopback0", "10.2.2.2", OSPF)
                + link("Loopback1", "192.0.2.1", "")
                + ospf
                + bgp(200, 2, NET_P));
    SymbolicConstraint goal = present(VRF, "r1", ONE, true);
    for (Option option :
        matching(
            demand(base, goal, new MissingChannelRepairContributor()),
            o -> has(o, Kind.ADD_IBGP_PEER))) {
      ConstraintEvaluator after = verify(base, option, goal);
      assertTrue(
          after.evaluate(
              new SymbolicConstraint(
                  bestRoute("r1", ONE, RouteField.LEARNED_FROM_IBGP), EQ, ofBool(true))));
    }
  }

  private SimulationSnapshot staticBundle(boolean firstPresent) throws IOException {
    return network(
        link(G0, LEFT, "") + (firstPresent ? via(VRF, P, RIGHT) : ""),
        link(G0, RIGHT, "") + origins(VRF));
  }

  private void checkStaticBundle(boolean firstPresent) throws IOException {
    SimulationSnapshot base = staticBundle(firstPresent);
    SymbolicConstraint goal = present(VRF, "r1", BOTH, true);
    for (Option option :
        matching(
            demand(base, goal, new MissingChannelRepairContributor()),
            o -> has(o, Kind.ADD_STATIC_ROUTE))) {
      assertThat(
          option.getEdits().stream()
              .map(e -> e.getParams().get("prefix"))
              .collect(Collectors.toSet()),
          equalTo(
              firstPresent
                  ? ImmutableSet.of(Q.toString())
                  : ImmutableSet.of(P.toString(), Q.toString())));
      verify(base, option, goal);
    }
  }

  @Test
  public void testPartiallySatisfiedBundle() throws IOException {
    checkStaticBundle(true);
  }

  @Test
  public void testBundleNeedsDistinctStaticRoutes() throws IOException {
    checkStaticBundle(false);
  }

  @Test
  public void testConflictingBundleGoalsHaveNoWitness() throws IOException {
    SimulationSnapshot base = staticBundle(false);
    ReactiveReply reply =
        request(
            handler(base, ImmutableList.of(), new MissingChannelRepairContributor()),
            present(VRF, "r1", BOTH, true),
            present(VRF, "r1", TWO, false));
    assertThat(reply.getStatus(), equalTo(ReplyStatus.UNKNOWN));
    assertThat(reply.getReason(), equalTo(FailureReason.NO_WITNESS));
    assertThat(reply.getOptions(), empty());
  }

  private static SimulationSnapshot sharedImport(int seq) throws IOException {
    return network(
        link(G0, LEFT, "")
            + "route-map IMPORT permit "
            + seq
            + "\n!\n"
            + bgp(100, 1, peer(RIGHT, 200) + " neighbor 10.0.12.2 route-map IMPORT in\n"),
        link(G0, RIGHT, "") + origins(VRF) + bgp(200, 2, peer(LEFT, 100) + NET_P + NET_Q));
  }

  @Test
  public void testOnePeerCanUseDifferentLocalPreferencesForTwoPrefixes() throws IOException {
    SimulationSnapshot base = sharedImport(10);
    SymbolicConstraint p =
        new SymbolicConstraint(bestRoute("r1", ONE, RouteField.LOCAL_PREF), EQ, ofLong(120));
    SymbolicConstraint q =
        new SymbolicConstraint(bestRoute("r1", TWO, RouteField.LOCAL_PREF), EQ, ofLong(140));
    ReactiveReply reply =
        request(handler(base, ImmutableList.of(), new BgpPolicyRepairContributor()), p, q);
    for (Option option : matching(reply, o -> has(o, Kind.ADD_RM_CLAUSE))) {
      assertTrue(verify(base, option, p).evaluate(q));
    }
  }

  @Test
  public void testConflictingWritesWithoutAnInsertionSlotHaveNoWitness() throws IOException {
    SimulationSnapshot base = sharedImport(1);
    ReactiveReply reply =
        request(
            handler(base, ImmutableList.of(), new BgpPolicyRepairContributor()),
            new SymbolicConstraint(bestRoute("r1", ONE, RouteField.LOCAL_PREF), EQ, ofLong(120)),
            new SymbolicConstraint(bestRoute("r1", TWO, RouteField.LOCAL_PREF), EQ, ofLong(140)));
    assertThat(reply.getStatus(), equalTo(ReplyStatus.UNKNOWN));
    assertThat(reply.getReason(), equalTo(FailureReason.NO_WITNESS));
    assertThat(reply.getOptions(), empty());
  }

  /** Alternative static routes through one gateway, all valid on the two-provider LAN. */
  private static final class GatewayContributor implements ReactiveRepairContributor {
    private final String _gateway;
    private final int _variants;

    GatewayContributor(String gateway, int variants) {
      _gateway = gateway;
      _variants = variants;
    }

    @Override
    public String getName() {
      return _gateway;
    }

    @Override
    public void contributeRequest(
        ReactiveQuery query,
        SymbolicConstraint goal,
        Prefix memberPrefix,
        ReactiveContext ctx,
        ReactiveMessenger messenger,
        Map<String, Option> options) {
      for (int admin = 1; admin <= _variants; admin++) {
        StarLoomEdit edit =
            new StarLoomEdit(
                Kind.ADD_STATIC_ROUTE,
                query.getTo(),
                memberPrefix.toString(),
                ImmutableMap.of(
                    "vrf",
                    goal.getLhs().getVrf(),
                    "prefix",
                    memberPrefix.toString(),
                    "nextHopIp",
                    _gateway,
                    "admin",
                    Integer.toString(admin)),
                "static via " + _gateway);
        ctx.recordOption(
            options,
            new Option(
                ctx.nextTrialId("gateway"),
                ImmutableList.of(),
                ImmutableList.of(goal),
                ImmutableList.of(edit),
                ImmutableList.of(),
                ImmutableList.of(),
                ImmutableList.of()));
      }
    }
  }

  @Test
  public void testBeamKeepsBothContributors() throws IOException {
    SimulationSnapshot base =
        network(
            link(G0, LEFT, ""),
            link(G0, RIGHT, "") + origins(VRF),
            link(G0, "10.0.12.3", "") + origins(VRF));
    ReactiveDeviceHandler handler =
        new ReactiveDeviceHandler(
            new ReactiveContext(base, new PolicySliceInspector(base), ImmutableList.of()),
            ImmutableList.of(
                new GatewayContributor(RIGHT, 4), new GatewayContributor("10.0.12.3", 1)),
            2,
            10);
    SymbolicConstraint goal = present(VRF, "r1", ONE, true);
    List<Option> options = matching(request(handler, goal), o -> true);
    assertThat(
        options.stream()
            .map(o -> o.getEdits().get(0).getParams().get("nextHopIp"))
            .collect(Collectors.toList()),
        containsInAnyOrder(RIGHT, "10.0.12.3"));
    for (Option option : options) {
      verify(base, option, goal);
    }
  }

  @Test
  public void testObservedBundleAndUnknownRecipient() throws IOException {
    SimulationSnapshot base = staticBundle(false);
    ReactiveDeviceHandler h = handler(base, ImmutableList.of(), new GatewayContributor(RIGHT, 1));
    SymbolicConstraint already = present(VRF, "r2", BOTH, true);
    ReactiveReply observed = request(h, already);
    assertThat(observed.getStatus(), equalTo(ReplyStatus.OBSERVED));
    assertThat(observed.getOptions(), hasSize(1));
    assertThat(observed.getOptions().get(0).getEdits(), empty());
    assertThat(observed.getOptions().get(0).getObserved(), contains(already));
    ReactiveReply unknown = request(h, present(VRF, "missing", BOTH, false));
    assertThat(unknown.getReason(), equalTo(FailureReason.INVALID_REQUEST));
    assertThat(unknown.getOptions(), empty());
  }

  @Test
  public void testPartialOfferCannotClaimWholeBundle() throws IOException {
    SimulationSnapshot base = network(link(G0, LEFT, ""), link(G0, RIGHT, "") + origins(VRF));
    SymbolicConstraint goal = present(VRF, "r1", BOTH, true);
    SymbolicConstraint prerequisite = present(VRF, "r2", ONE, true);
    assertTrue(new ConstraintEvaluator(base).evaluate(prerequisite));
    StarLoomEdit edit =
        new StarLoomEdit(
            Kind.ADD_STATIC_ROUTE,
            "r1",
            P.toString(),
            ImmutableMap.of("vrf", VRF, "prefix", P.toString(), "nextHopIp", RIGHT),
            "static to P");
    OfferPayload payload =
        new OfferPayload(
            ChannelKind.CANDIDATE_STATIC_ROUTE,
            ImmutableList.of(edit),
            ImmutableMap.of(
                ONE,
                new RouteProfile(
                    true,
                    RoutingProtocol.STATIC,
                    null,
                    null,
                    null,
                    0L,
                    1L,
                    0L,
                    ImmutableList.of(),
                    Ip.parse(RIGHT),
                    false,
                    "static")),
            ImmutableList.of(prerequisite));
    ReactiveMessenger messenger =
        new ReactiveMessenger(
            "branch",
            5,
            100,
            handler(base, ImmutableList.of(), new MissingChannelRepairContributor()));
    ReactiveReply reply =
        messenger.dispatch(
            ReactiveQuery.offer(
                messenger.nextQueryId(),
                "branch",
                "r2",
                "r1",
                MessageScope.ipv4Default(ImmutableList.of(BOTH)),
                payload,
                ImmutableList.of(goal),
                0));
    for (Option option : reply.getOptions()) {
      ConstraintEvaluator after = new ConstraintEvaluator(replay(base, option));
      assertTrue(
          "an offer for P alone cannot witness P and Q",
          !after.evaluateAll(option.getAssume()) || after.evaluateAll(option.getObserved()));
    }
  }
}
