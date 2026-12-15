package org.batfish.starloom.sym;

import static org.batfish.starloom.fixtures.BgpFixtures.P;
import static org.batfish.starloom.fixtures.BgpFixtures.Q;
import static org.batfish.starloom.fixtures.BgpFixtures.VRF;
import static org.batfish.starloom.fixtures.IosFixtures.simulateConfigs;
import static org.batfish.starloom.fixtures.RouteGoals.intent;
import static org.batfish.starloom.sym.SymbolicFixtures.OSPF;
import static org.batfish.starloom.sym.SymbolicFixtures.Router;
import static org.batfish.starloom.sym.SymbolicFixtures.best;
import static org.batfish.starloom.sym.SymbolicFixtures.edge;
import static org.batfish.starloom.sym.SymbolicFixtures.linkIp;
import static org.batfish.starloom.sym.SymbolicFixtures.probe;
import static org.batfish.starloom.sym.SymbolicFixtures.reach;
import static org.batfish.starloom.sym.SymbolicFixtures.received;
import static org.batfish.starloom.sym.SymbolicFixtures.routerId;
import static org.batfish.starloom.sym.SymbolicFixtures.run;
import static org.batfish.starloom.sym.SymbolicFixtures.scope;
import static org.batfish.starloom.sym.SymbolicFixtures.snapshot;
import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertNotNull;
import static org.junit.Assert.assertTrue;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableSet;
import java.io.IOException;
import java.util.LinkedHashMap;
import java.util.Map;
import java.util.stream.Collectors;
import org.batfish.datamodel.AsPath;
import org.batfish.datamodel.Bgpv4Route;
import org.batfish.datamodel.Ip;
import org.batfish.datamodel.OriginType;
import org.batfish.datamodel.OspfExternalRoute;
import org.batfish.datamodel.Prefix;
import org.batfish.datamodel.RoutingProtocol;
import org.batfish.datamodel.ospf.OspfMetricType;
import org.batfish.datamodel.route.nh.NextHopDiscard;
import org.batfish.starloom.model.NetworkIntent;
import org.batfish.starloom.model.PrefixTarget;
import org.batfish.starloom.model.SymbolicConstraint;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintOp;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintValue;
import org.batfish.starloom.model.SymbolicConstraint.ObservationPoint;
import org.batfish.starloom.model.SymbolicConstraint.RouteField;
import org.batfish.starloom.sim.BatfishSimulationAdapter;
import org.batfish.starloom.sim.BatfishSimulationAdapter.SimulationSnapshot;
import org.batfish.starloom.sim.PolicySliceInspector;
import org.batfish.starloom.sym.SelectiveSymbolicSimulator.SymbolicSimulationResult;
import org.junit.Test;

/** Route preference, tie breaking and iBGP reflection across the symbolic topology. */
public final class SymbolicRouteSelectionTest {
  private static SymbolicRouteState.Builder route(RoutingProtocol protocol, long igp) {
    return SymbolicRouteState.builder(P, protocol).setIgpMetric(SymInt.concrete(igp));
  }

  private static void prefers(SymbolicRouteState a, SymbolicRouteState b) {
    assertTrue(
        a + " should beat " + b,
        SymbolicRouteState.comparePreferenceDeterministic(a, b, false, false) < 0);
    assertTrue(SymbolicRouteState.comparePreferenceDeterministic(b, a, false, false) > 0);
  }

  @Test
  public void administrativeDistancesOspfTypesAndE2Ties() {
    RoutingProtocol[] order = {
      RoutingProtocol.CONNECTED,
      RoutingProtocol.STATIC,
      RoutingProtocol.BGP,
      RoutingProtocol.OSPF,
      RoutingProtocol.OSPF_IA,
      RoutingProtocol.OSPF_E1,
      RoutingProtocol.OSPF_E2,
      RoutingProtocol.ISIS_L2,
      RoutingProtocol.IBGP
    };
    long[] distances = {0, 1, 20, 110, 110, 110, 110, 115, 200};
    for (int i = 0; i < order.length; i++) {
      assertEquals(distances[i], route(order[i], 0).build().getAdminDistance().getConstant());
      if (i > 0) {
        prefers(route(order[i - 1], 900).build(), route(order[i], 1).build());
      }
    }
    SymbolicRouteState near =
        route(RoutingProtocol.OSPF_E2, 1).setOspfExternalMetric(SymInt.concrete(40)).build();
    SymbolicRouteState far = near.toBuilder().setIgpMetric(SymInt.concrete(99)).build();
    prefers(near, far);
    prefers(far.toBuilder().setOspfExternalMetric(SymInt.concrete(39)).build(), near);
  }

  @Test
  public void concreteE1ComparesTotalCost() {
    OspfExternalRoute costly =
        OspfExternalRoute.builder()
            .setOspfMetricType(OspfMetricType.E1)
            .setNetwork(P)
            .setArea(0)
            .setAdvertiser("near")
            .setCostToAdvertiser(1)
            .setLsaMetric(100)
            .setMetric(101)
            .setAdmin(110)
            .setNextHop(NextHopDiscard.instance())
            .build();
    OspfExternalRoute cheap =
        costly.toBuilder()
            .setAdvertiser("far")
            .setCostToAdvertiser(10)
            .setLsaMetric(5)
            .setMetric(15)
            .build();
    prefers(
        SymbolicRouteState.fromConcreteRoute(cheap, "far", "far"),
        SymbolicRouteState.fromConcreteRoute(costly, "near", "near"));
  }

  @Test
  public void reflectorTieBreakUsesEffectiveIdThenPeerAddress() {
    SymbolicRouteState reflected =
        route(RoutingProtocol.IBGP, 8)
            .setOriginatorId(routerId(1))
            .setPeerRouterId(routerId(9))
            .setClusterList(ImmutableList.of(100L, 200L))
            .build();
    SymbolicRouteState direct = route(RoutingProtocol.IBGP, 8).setPeerRouterId(routerId(2)).build();
    assertEquals(
        0, SymbolicRouteState.comparePreferenceDeterministic(direct, reflected, false, true));
    prefers(direct.toBuilder().setIgpMetric(SymInt.concrete(7)).build(), reflected);
    prefers(direct.toBuilder().setPeerRouterId(routerId(1)).build(), reflected);
    // RFC 4456 section 9 inserts cluster length after the effective BGP identifier.
    Bgpv4Route viaA =
        probe(AsPath.empty()).toBuilder()
            .setProtocol(RoutingProtocol.IBGP)
            .setAdmin(200)
            .setOriginatorIp(routerId(1))
            .setNextHopIp(linkIp(1, 2))
            .setReceivedFromIp(routerId(7))
            .build();
    Bgpv4Route viaB = viaA.toBuilder().setReceivedFromIp(routerId(8)).build();
    assertEquals(
        "lower effective ID, then lower peer address with identical reflected NEXT_HOP",
        ImmutableList.of(-1, -1),
        ImmutableList.of(
            Integer.signum(
                SymbolicRouteState.comparePreferenceDeterministic(reflected, direct, false, false)),
            Integer.signum(
                SymbolicRouteState.comparePreferenceDeterministic(
                    SymbolicRouteState.fromConcreteRoute(viaA, "rr-a", "origin"),
                    SymbolicRouteState.fromConcreteRoute(viaB, "rr-b", "origin"),
                    false,
                    false))));
  }

  @Test
  public void medOnlyComparesPathsFromTheSameNeighborAs() {
    SymbolicRouteState first =
        route(RoutingProtocol.IBGP, 40)
            .setAsPathSequence(ImmutableList.of(65101L))
            .setAsPathAsns(ImmutableSet.of(65101L))
            .setAsPathLen(SymInt.concrete(1))
            .setMed(SymInt.concrete(5))
            .setPeerRouterId(routerId(1))
            .build();
    SymbolicRouteState second =
        first.toBuilder()
            .setMed(SymInt.concrete(90))
            .setPeerRouterId(routerId(2))
            .setIgpMetric(SymInt.concrete(1))
            .build();
    prefers(first, second);
    prefers(
        second.toBuilder()
            .setAsPathSequence(ImmutableList.of(65102L))
            .setAsPathAsns(ImmutableSet.of(65102L))
            .build(),
        first);
  }

  @Test
  public void bgpDecisionUsesLocalPreferenceAndOrigin() {
    Bgpv4Route external =
        probe(AsPath.ofSingletonAsSets(65100L)).toBuilder()
            .setAdmin(20)
            .setLocalPreference(100)
            .setOriginType(OriginType.INCOMPLETE)
            .setReceivedFromIp(linkIp(1, 2))
            .setNextHopIp(linkIp(1, 2))
            .build();
    Bgpv4Route internal =
        external.toBuilder()
            .setProtocol(RoutingProtocol.IBGP)
            .setAdmin(200)
            .setLocalPreference(200)
            .setReceivedFromIp(routerId(3))
            .build();
    Bgpv4Route igpOrigin = external.toBuilder().setOriginType(OriginType.IGP).build();
    SymbolicRouteState competitor = SymbolicRouteState.fromConcreteRoute(external, "r1", "origin");
    assertEquals(
        "higher LOCAL_PREF on iBGP, then IGP ORIGIN versus INCOMPLETE on eBGP",
        ImmutableList.of(-1, -1),
        ImmutableList.of(
            Integer.signum(
                SymbolicRouteState.comparePreferenceDeterministic(
                    SymbolicRouteState.fromConcreteRoute(internal, "r3", "origin"), competitor)),
            Integer.signum(
                SymbolicRouteState.comparePreferenceDeterministic(
                    SymbolicRouteState.fromConcreteRoute(igpOrigin, "r1", "origin"), competitor))));
  }

  /**
   * Complex multi-RR iBGP cluster: verifies RFC 4456 Client-&gt;NonClient and NonClient-&gt;Client
   * reflection, {@code ORIGINATOR_ID} and {@code CLUSTER_LIST} loop prevention, and deterministic
   * single-path {@code CLUSTER_LIST} length tie-breaking.
   */
  @Test
  public void testMultiRrClusterLoopPreventionAndTieBreak() throws IOException {
    Prefix pRr = Prefix.parse("10.77.0.0/24");
    Map<String, String> cfgs = new LinkedHashMap<>();
    cfgs.put(
        "c1",
        "hostname c1\n"
            + "interface Loopback0\n ip address 1.1.1.1 255.255.255.255\n ip ospf 1 area 0\n!\n"
            + "interface Loopback1\n ip address 10.77.0.1 255.255.255.0\n!\n"
            + "interface Ethernet0/0\n ip address 10.0.12.1 255.255.255.252\n ip ospf 1 area 0\n!\n"
            + "router ospf 1\n router-id 1.1.1.1\n!\n"
            + "router bgp 65000\n bgp router-id 1.1.1.1\n"
            + " network 10.77.0.0 mask 255.255.255.0\n"
            + " neighbor 2.2.2.2 remote-as 65000\n"
            + " neighbor 2.2.2.2 update-source Loopback0\n!\n");
    cfgs.put(
        "rr1",
        "hostname rr1\n"
            + "interface Loopback0\n ip address 2.2.2.2 255.255.255.255\n ip ospf 1 area 0\n!\n"
            + "interface Ethernet0/0\n ip address 10.0.12.2 255.255.255.252\n ip ospf 1 area 0\n!\n"
            + "interface Ethernet0/1\n ip address 10.0.23.1 255.255.255.252\n ip ospf 1 area 0\n!\n"
            + "interface Ethernet0/2\n ip address 10.0.24.1 255.255.255.252\n ip ospf 1 area 0\n!\n"
            + "router ospf 1\n router-id 2.2.2.2\n!\n"
            + "router bgp 65000\n bgp router-id 2.2.2.2\n bgp cluster-id 100\n"
            + " neighbor 1.1.1.1 remote-as 65000\n"
            + " neighbor 1.1.1.1 update-source Loopback0\n"
            + " neighbor 1.1.1.1 route-reflector-client\n"
            + " neighbor 3.3.3.3 remote-as 65000\n"
            + " neighbor 3.3.3.3 update-source Loopback0\n"
            + " neighbor 4.4.4.4 remote-as 65000\n"
            + " neighbor 4.4.4.4 update-source Loopback0\n"
            + " neighbor 4.4.4.4 route-reflector-client\n!\n");
    cfgs.put(
        "rr2",
        "hostname rr2\n"
            + "interface Loopback0\n ip address 3.3.3.3 255.255.255.255\n ip ospf 1 area 0\n!\n"
            + "interface Ethernet0/0\n ip address 10.0.23.2 255.255.255.252\n ip ospf 1 area 0\n!\n"
            + "interface Ethernet0/1\n ip address 10.0.34.1 255.255.255.252\n ip ospf 1 area 0\n!\n"
            + "router ospf 1\n router-id 3.3.3.3\n!\n"
            + "router bgp 65000\n bgp router-id 3.3.3.3\n bgp cluster-id 200\n"
            + " neighbor 2.2.2.2 remote-as 65000\n"
            + " neighbor 2.2.2.2 update-source Loopback0\n"
            + " neighbor 4.4.4.4 remote-as 65000\n"
            + " neighbor 4.4.4.4 update-source Loopback0\n"
            + " neighbor 4.4.4.4 route-reflector-client\n!\n");
    cfgs.put(
        "c2",
        "hostname c2\n"
            + "interface Loopback0\n ip address 4.4.4.4 255.255.255.255\n ip ospf 1 area 0\n!\n"
            + "interface Ethernet0/0\n ip address 10.0.24.2 255.255.255.252\n ip ospf 1 area 0\n!\n"
            + "interface Ethernet0/1\n ip address 10.0.34.2 255.255.255.252\n ip ospf 1 area 0\n!\n"
            + "router ospf 1\n router-id 4.4.4.4\n!\n"
            + "router bgp 65000\n bgp router-id 4.4.4.4\n"
            + " neighbor 2.2.2.2 remote-as 65000\n"
            + " neighbor 2.2.2.2 update-source Loopback0\n"
            + " neighbor 3.3.3.3 remote-as 65000\n"
            + " neighbor 3.3.3.3 update-source Loopback0\n!\n");

    SimulationSnapshot base = simulateConfigs(cfgs);
    PolicySliceInspector insp = new PolicySliceInspector(base);
    NetworkIntent c2Reach = reach("c2", "default", pRr);

    SymbolicRepairPlan plan = SymbolicRepairPlan.builder().addTargetPrefix(pRr).build();
    SymbolicSimulationResult res =
        SelectiveSymbolicSimulator.simulate(
            base, insp, plan, ImmutableList.of(c2Reach), ImmutableList.of(c2Reach));

    assertTrue("Conflicts: " + res.getConflicts(), res.isFeasible());

    // rr1 -> rr2 (Client -> Non-Client reflection): ORIGINATOR_ID=1.1.1.1, CLUSTER_LIST=[100].
    SymbolicRouteState rr1ToRr2 = res.getEdgeRoutes().get("default|rr1|rr2|" + pRr);
    assertNotNull(rr1ToRr2);
    assertTrue(rr1ToRr2.isReachableCandidate());
    assertEquals(Ip.parse("1.1.1.1"), rr1ToRr2.getOriginatorId());
    assertEquals(ImmutableSet.of(100L), rr1ToRr2.getClusterList());

    // rr2 -> c2 (Non-Client -> Client reflection): CLUSTER_LIST=[100, 200].
    SymbolicRouteState rr2ToC2 = res.getEdgeRoutes().get("default|rr2|c2|" + pRr);
    assertNotNull(rr2ToC2);
    assertTrue(rr2ToC2.isReachableCandidate());
    assertEquals(ImmutableSet.of(100L, 200L), rr2ToC2.getClusterList());

    // Loop prevention: rr2 reflecting back to rr1 must be dropped because 100 is in CLUSTER_LIST,
    // and rr1 reflecting back to c1 must be dropped because ORIGINATOR_ID == 1.1.1.1!
    SymbolicRouteState rr2ToRr1 = res.getEdgeRoutes().get("default|rr2|rr1|" + pRr);
    assertTrue(rr2ToRr1 == null || !rr2ToRr1.isReachableCandidate());
    SymbolicRouteState rr1ToC1 = res.getEdgeRoutes().get("default|rr1|c1|" + pRr);
    assertTrue(rr1ToC1 == null || !rr1ToC1.isReachableCandidate());

    // Single-path RFC 4456 tie-break: c2 receives equal IGP metric to 1.1.1.1 from rr1 (1 cluster)
    // and rr2 (2 clusters) -> deterministically selects rr1 (shorter CLUSTER_LIST)!
    SymbolicRouteState c2Best = res.getConvergedRoutes().get("c2|default|" + pRr);
    assertNotNull(c2Best);
    assertEquals("rr1", c2Best.getNextHopPeer());
    assertEquals(ImmutableSet.of("rr1"), res.getSelectedNextHops().get("c2|default|" + pRr));
  }

  private SimulationSnapshot reflectors(int secondCluster) throws IOException {
    Router c1 = new Router(1, 65000).originate(P, 0).link(2, OSPF).ospf().peer(2, 65000);
    Router rr1 =
        new Router(2, 65000)
            .link(1, OSPF)
            .link(3, OSPF)
            .link(4, OSPF)
            .ospf()
            .peer(1, 65000, "route-reflector-client")
            .peer(3, 65000)
            .peer(4, 65000, "route-reflector-client");
    Router rr2 =
        new Router(3, 65000)
            .link(2, OSPF)
            .link(5, OSPF)
            .link(6, OSPF)
            .ospf()
            .peer(2, 65000)
            .peer(5, 65000, "route-reflector-client")
            .peer(6, 65000);
    rr1.bgp.add(" bgp cluster-id 100");
    rr2.bgp.add(" bgp cluster-id " + secondCluster);
    return snapshot(
        c1,
        rr1,
        rr2,
        new Router(4, 65000).link(2, OSPF).ospf().peer(2, 65000),
        new Router(5, 65000).link(3, OSPF).ospf().peer(3, 65000),
        new Router(6, 65000).link(3, OSPF).ospf().peer(3, 65000));
  }

  @Test
  public void reflectionMatrixAndIndependentLoopChecks() throws IOException {
    SymbolicRepairPlan plan = scope(P).build();
    SymbolicSimulationResult result = run(reflectors(200), plan);
    assertEquals(ImmutableSet.of(100L), received(result, 2, 4, P).getClusterList());
    assertEquals(routerId(1), received(result, 2, 3, P).getOriginatorId());
    assertEquals(ImmutableSet.of(100L, 200L), received(result, 3, 5, P).getClusterList());
    assertFalse("Non-client to non-client", edge(result, 3, 6, P).isReachableCandidate());
    assertFalse("Reflection to originating client", edge(result, 2, 1, P).isReachableCandidate());
    // Same originator and session roles as the accepted r2 -> r3 above, only cluster ID changes.
    SymbolicSimulationResult sameCluster = run(reflectors(100), plan);
    received(sameCluster, 2, 4, P);
    assertFalse("Receiving RR's own cluster", edge(sameCluster, 2, 3, P).isReachableCandidate());
  }

  @Test
  public void firstReflectionOfEbgpRouteUsesTheInternalOriginator() throws IOException {
    Router external = new Router(1, 65100).originate(P, 0).link(2).peer(2, 65000);
    Router border =
        new Router(2, 65000)
            .originate(Q, 0)
            .link(1, OSPF)
            .link(3, OSPF)
            .ospf()
            .peer(1, 65100)
            .peer(3, 65000);
    Router rr =
        new Router(3, 65000)
            .link(2, OSPF)
            .link(4, OSPF)
            .ospf()
            .peer(2, 65000, "route-reflector-client")
            .peer(4, 65000, "route-reflector-client");
    Router client = new Router(4, 65000).link(3, OSPF).ospf().peer(3, 65000);
    SimulationSnapshot base = snapshot(external, border, rr, client);
    assertEquals(routerId(2), new PolicySliceInspector(base).getBgpBest("r4", P).getOriginatorIp());
    SymbolicSimulationResult result = run(base, scope(P, Q).build());
    assertEquals(linkIp(2, 3), received(result, 2, 3, Q).getNextHopIp());
    assertEquals(linkIp(1, 2), received(result, 2, 3, P).getNextHopIp());
    SymbolicRouteState reflected = received(result, 3, 4, P);
    assertEquals(linkIp(1, 2), reflected.getNextHopIp());
    assertEquals("Originator within AS 65000", routerId(2), reflected.getOriginatorId());
  }

  @Test
  public void forwardingResolvesNextHopEvenWhenReflectorIsAdjacent() throws IOException {
    Router origin =
        new Router(1, 65000).originate(P, 0).link(2, OSPF).link(3, OSPF).ospf().peer(2, 65000);
    Router rr =
        new Router(2, 65000)
            .link(1, OSPF)
            .link(3, OSPF)
            .ospf()
            .peer(1, 65000, "route-reflector-client")
            .peer(3, 65000, "route-reflector-client");
    Router client =
        new Router(3, 65000)
            .link(1, OSPF, "ip ospf cost 1")
            .link(2, OSPF, "ip ospf cost 80")
            .ospf()
            .peer(2, 65000);
    SimulationSnapshot base = snapshot(origin, rr, client);
    assertEquals(
        ImmutableSet.of("Ethernet0/1"),
        base.getForwardingRows().stream()
            .filter(row -> row.getNode().equals("r3") && row.getPrefix().equals(P))
            .map(BatfishSimulationAdapter.ForwardingRow::getNextHopInterface)
            .collect(Collectors.toSet()));
    NetworkIntent skipRr =
        intent(
            new SymbolicConstraint(
                ObservationPoint.forwardingScoped(
                    VRF, "r3", PrefixTarget.of(P), RouteField.WAYPOINT_ALL_PATHS, "r2"),
                ConstraintOp.EQ,
                ConstraintValue.ofBool(false)));
    NetworkIntent fib =
        intent(
            new SymbolicConstraint(
                ObservationPoint.forwarding(VRF, "r3", PrefixTarget.of(P), RouteField.NEXT_HOPS),
                ConstraintOp.EQ,
                ConstraintValue.ofStringSet(ImmutableSet.of("r1"))));
    SymbolicSimulationResult result = run(base, scope(P).build(), skipRr, fib);
    assertEquals(linkIp(1, 2), received(result, 2, 3, P).getNextHopIp());
    assertEquals("r1", best(result, "r3", Prefix.parse("10.1.2.0/30")).getNextHopPeer());
    assertEquals(ImmutableList.of(skipRr, fib), result.getSatisfiedViolatedIntents());
  }
}
