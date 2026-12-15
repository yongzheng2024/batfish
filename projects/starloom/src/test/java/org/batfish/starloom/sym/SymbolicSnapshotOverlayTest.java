package org.batfish.starloom.sym;

import static org.batfish.starloom.fixtures.BgpFixtures.BLOCK;
import static org.batfish.starloom.fixtures.BgpFixtures.G0;
import static org.batfish.starloom.fixtures.BgpFixtures.LINK;
import static org.batfish.starloom.fixtures.BgpFixtures.NET;
import static org.batfish.starloom.fixtures.BgpFixtures.ORIGIN;
import static org.batfish.starloom.fixtures.BgpFixtures.P;
import static org.batfish.starloom.fixtures.BgpFixtures.Q;
import static org.batfish.starloom.fixtures.BgpFixtures.VRF;
import static org.batfish.starloom.fixtures.BgpFixtures.bgp;
import static org.batfish.starloom.fixtures.BgpFixtures.inbound;
import static org.batfish.starloom.fixtures.BgpFixtures.network;
import static org.batfish.starloom.fixtures.BgpFixtures.passiveChain;
import static org.batfish.starloom.fixtures.BgpFixtures.passiveLoopbackChain;
import static org.batfish.starloom.fixtures.BgpFixtures.peer;
import static org.batfish.starloom.fixtures.BgpFixtures.twoImportedPrefixes;
import static org.batfish.starloom.fixtures.BgpFixtures.twoOrigins;
import static org.batfish.starloom.fixtures.ConcreteReplay.replay;
import static org.batfish.starloom.fixtures.ExpansionFixtures.expand;
import static org.batfish.starloom.fixtures.ExpansionFixtures.installed;
import static org.batfish.starloom.fixtures.ExpansionFixtures.pathSets;
import static org.batfish.starloom.fixtures.IosFixtures.link;
import static org.batfish.starloom.fixtures.RouteGoals.edit;
import static org.batfish.starloom.fixtures.RouteGoals.flipInbound;
import static org.batfish.starloom.fixtures.RouteGoals.intent;
import static org.batfish.starloom.fixtures.RouteGoals.num;
import static org.batfish.starloom.fixtures.RouteGoals.present;
import static org.batfish.starloom.fixtures.RouteGoals.reach;
import static org.batfish.starloom.fixtures.RouteGoals.unpassive;
import static org.batfish.starloom.fixtures.RouteGoals.waypoint;
import static org.batfish.starloom.model.SymbolicConstraint.ConstraintOp.EQ;
import static org.batfish.starloom.model.SymbolicConstraint.ConstraintValue.ofBool;
import static org.batfish.starloom.model.SymbolicConstraint.ConstraintValue.ofLong;
import static org.batfish.starloom.model.SymbolicConstraint.ObservationPoint.bestRoute;
import static org.batfish.starloom.model.SymbolicConstraint.ObservationPoint.forwarding;
import static org.batfish.starloom.model.SymbolicConstraint.RouteField.LOCAL_PREF;
import static org.batfish.starloom.model.SymbolicConstraint.RouteField.METRIC;
import static org.batfish.starloom.model.SymbolicConstraint.RouteField.PRESENT;
import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertTrue;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableMap;
import com.google.common.collect.ImmutableSet;
import java.io.IOException;
import java.util.Set;
import org.batfish.datamodel.AbstractRoute;
import org.batfish.datamodel.Bgpv4Route;
import org.batfish.datamodel.Ip;
import org.batfish.datamodel.Prefix;
import org.batfish.datamodel.RoutingProtocol;
import org.batfish.starloom.model.PrefixTarget;
import org.batfish.starloom.model.StarLoomEdit;
import org.batfish.starloom.model.StarLoomEdit.Kind;
import org.batfish.starloom.model.SymbolicConstraint;
import org.batfish.starloom.model.SymbolicConstraint.RouteField;
import org.batfish.starloom.reactive.ConstraintEvaluator;
import org.batfish.starloom.reactive.SimulationBackend.ExpansionState;
import org.batfish.starloom.sim.BatfishSimulationAdapter.SimulationSnapshot;
import org.batfish.starloom.sim.PolicySliceInspector;
import org.junit.Test;

/** RIBs, recursive resolution and forwarding after symbolic expansion. */
public final class SymbolicSnapshotOverlayTest {
  @Test
  public void testOverlayRetainsBothEcmpRibs() throws IOException {
    SimulationSnapshot base = twoOrigins(BLOCK + "!\n", " maximum-paths 2\n");
    StarLoomEdit flip = flipInbound();
    SimulationSnapshot reference = replay(base, ImmutableList.of(flip));
    Set<Ip> both = ImmutableSet.of(Ip.parse("10.0.12.2"), Ip.parse("10.0.13.2"));
    assertEquals(ImmutableList.of(both, both), pathSets(reference));
    SimulationSnapshot overlay =
        expand(base, flip, reach(), num("r1", LOCAL_PREF, EQ, 150)).getSnapshot();
    assertEquals(
        ImmutableSet.of("r2", "r3"),
        overlay.getForwardingGraphs().get(P).getForwardedTargets("r1"));
    assertEquals(
        "BGP and main RIB next hops must agree with two-way forwarding",
        pathSets(reference),
        pathSets(overlay));
  }

  @Test
  public void testOverlayBgpDistance() throws IOException {
    SimulationSnapshot base = inbound(BLOCK);
    StarLoomEdit first = flipInbound();
    SimulationSnapshot reference = replay(base, ImmutableList.of(first));
    int distance = installed(reference, P).getAdministrativeCost();
    assertEquals(20, distance);
    SymbolicConstraint ad = num("r1", RouteField.ADMIN_DISTANCE, EQ, distance);
    ExpansionState state = expand(base, first, ad, num("r1", LOCAL_PREF, EQ, 150));
    assertTrue(state.getLocalization().getIntactIntents().contains(intent(ad)));
    assertEquals(
        "Localized eBGP distance must survive materialization",
        distance,
        installed(state.getSnapshot(), P).getAdministrativeCost());
  }

  @Test
  public void testOverlayOspfRecursiveIbgp() throws IOException {
    SimulationSnapshot base = passiveChain();
    SimulationSnapshot reference = replay(base, ImmutableList.of(unpassive()));
    ExpansionState state = expand(base, unpassive(), waypoint(), num("r1", LOCAL_PREF, EQ, 150));
    SimulationSnapshot overlay = state.getSnapshot();
    assertEquals(RoutingProtocol.IBGP, installed(reference, P).getProtocol());
    assertEquals(installed(reference, P).getNextHopIp(), installed(overlay, P).getNextHopIp());
    assertTrue(new ConstraintEvaluator(overlay).evaluate(waypoint()));
    assertTrue(state.getInspector().getImportedRoutes(VRF, "r1", P).containsKey("r2"));
    assertEquals(installed(reference, LINK).getProtocol(), installed(overlay, LINK).getProtocol());
    assertEquals(
        "The resolved iBGP underlay is a forwarding OSPF route",
        installed(reference, LINK).getNextHop(),
        installed(overlay, LINK).getNextHop());
  }

  private static String isis(int id) {
    return "router isis CORE\n net 49.0001.0000.0000.000" + id + ".00\n is-type level-2-only\n!\n";
  }

  @Test
  public void testOverlayIsisMetricAndDistance() throws IOException {
    String settings = " ip router isis CORE\n";
    SimulationSnapshot base =
        network(
            link(0, "10.0.12.1", settings) + isis(1),
            link(0, "10.0.12.2", settings)
                + "interface Loopback0\n ip address 192.0.2.1 255.255.255.0\n"
                + settings
                + "!\n"
                + isis(2));
    StarLoomEdit first = edit(Kind.SET_ISIS_METRIC, "r1", G0, ImmutableMap.of("metric", "31"));
    SimulationSnapshot reference = replay(base, ImmutableList.of(first));
    AbstractRoute actual = installed(reference, P);
    assertEquals(RoutingProtocol.ISIS_L2, actual.getProtocol());
    assertTrue(actual.getMetric() > installed(base, P).getMetric());
    ExpansionState state = expand(base, first, num("r1", METRIC, EQ, actual.getMetric() + 1));
    AbstractRoute route = installed(state.getSnapshot(), P);
    assertEquals(
        "IS-IS metric, distance and next hop after the edit",
        ImmutableList.of(actual.getMetric(), actual.getAdministrativeCost(), actual.getNextHop()),
        ImmutableList.of(route.getMetric(), route.getAdministrativeCost(), route.getNextHop()));
  }

  @Test
  public void testRecursiveIbgpUsesPhysicalTransitRouter() throws IOException {
    SimulationSnapshot base = passiveChain();
    SimulationSnapshot reference = replay(base, ImmutableList.of(unpassive()));
    assertEquals(Ip.parse("10.0.23.2"), installed(reference, P).getNextHopIp());
    assertEquals(Ip.parse("10.0.12.2"), installed(reference, LINK).getNextHopIp());
    // r1 has a single physical link to r2, and no direct link to r3.
    Set<String> transit = reference.getForwardingGraphs().get(P).getForwardedTargets("r1");
    assertEquals("The recursively resolved hop must traverse r2", ImmutableSet.of("r2"), transit);
    assertTrue(new ConstraintEvaluator(reference).evaluate(waypoint()));
  }

  @Test
  public void testStaticWinnerKeepsBgpCandidate() throws IOException {
    SimulationSnapshot base = inbound(BLOCK);
    StarLoomEdit first =
        edit(
            Kind.ADD_STATIC_ROUTE,
            "r1",
            "route",
            ImmutableMap.of("prefix", P.toString(), "nextHopIp", "10.0.12.2"));
    SimulationSnapshot routed = replay(base, ImmutableList.of(first));
    SimulationSnapshot reference = replay(routed, ImmutableList.of(flipInbound()));
    assertEquals(RoutingProtocol.STATIC, installed(reference, P).getProtocol());
    assertFalse(pathSets(reference).get(0).isEmpty());
    SimulationSnapshot overlay =
        expand(routed, flipInbound(), num("r1", LOCAL_PREF, EQ, 150)).getSnapshot();
    assertEquals(RoutingProtocol.STATIC, installed(overlay, P).getProtocol());
    assertEquals(pathSets(reference), pathSets(overlay));
    assertEquals(
        new PolicySliceInspector(reference).getImportedRoutes(VRF, "r1", P).keySet(),
        new PolicySliceInspector(overlay).getImportedRoutes(VRF, "r1", P).keySet());
  }

  @Test
  public void testShorterIbgpPathWinsBeforeDistance() throws IOException {
    SimulationSnapshot base =
        network(
            link(0, "10.0.12.1", "")
                + link(1, "10.0.13.1", "")
                + BLOCK
                + "!\n"
                + bgp(1, 101)
                + peer("10.0.12.2", 101, "INBOUND in")
                + peer("10.0.13.2", 103, ""),
            link(0, "10.0.12.2", "") + ORIGIN + bgp(2, 101) + NET + peer("10.0.12.1", 101, ""),
            link(0, "10.0.13.2", "")
                + ORIGIN.replace("192.0.2.1 ", "192.0.2.2 ")
                + bgp(3, 103)
                + NET
                + peer("10.0.13.1", 101, ""));
    assertEquals(RoutingProtocol.BGP, installed(base, P).getProtocol());
    SimulationSnapshot after = replay(base, ImmutableList.of(flipInbound()));
    assertEquals(RoutingProtocol.IBGP, installed(after, P).getProtocol());
    assertEquals(0, ((Bgpv4Route) installed(after, P)).getAsPath().length());
    SimulationSnapshot overlay =
        expand(base, flipInbound(), num("r1", LOCAL_PREF, EQ, 150)).getSnapshot();
    assertEquals(RoutingProtocol.IBGP, installed(overlay, P).getProtocol());
    assertEquals(pathSets(after), pathSets(overlay));
    assertEquals(
        ImmutableSet.of("r2"), overlay.getForwardingGraphs().get(P).getForwardedTargets("r1"));
  }

  @Test
  public void testOspfWinnerKeepsIbgpCandidate() throws IOException {
    String ospf = " ip ospf 1 area 0\n";
    SimulationSnapshot base =
        network(
            link(0, "10.0.12.1", "")
                + link(1, "10.0.13.1", ospf)
                + "router ospf 1\n router-id 1.1.1.1\n!\n"
                + BLOCK
                + "!\n"
                + bgp(1, 101)
                + peer("10.0.12.2", 101, "INBOUND in"),
            link(0, "10.0.12.2", "") + ORIGIN + bgp(2, 101) + NET + peer("10.0.12.1", 101, ""),
            link(0, "10.0.13.2", ospf)
                + "interface GigabitEthernet0/1\n ip address 192.0.2.2 255.255.255.0\n"
                + ospf
                + "!\nrouter ospf 1\n router-id 3.3.3.3\n");
    SimulationSnapshot after = replay(base, ImmutableList.of(flipInbound()));
    assertEquals(RoutingProtocol.OSPF, installed(after, P).getProtocol());
    assertEquals(ImmutableSet.of(Ip.parse("10.0.12.2")), pathSets(after).get(0));
    SimulationSnapshot overlay =
        expand(base, flipInbound(), num("r1", METRIC, EQ, 999)).getSnapshot();
    assertEquals(RoutingProtocol.OSPF, installed(overlay, P).getProtocol());
    assertEquals(pathSets(after).get(0), pathSets(overlay).get(0));
    assertEquals(
        ImmutableSet.of("r3"), overlay.getForwardingGraphs().get(P).getForwardedTargets("r1"));
  }

  @Test
  public void testOverlayKeepsUntouchedBgpSibling() throws IOException {
    // Q is connected on r2, but r1 learns it only via BGP. Clause 10 matches P alone.
    SimulationSnapshot base = twoImportedPrefixes();
    SimulationSnapshot reference = replay(base, ImmutableList.of(flipInbound()));
    SimulationSnapshot overlay =
        expand(base, flipInbound(), reach(), num("r1", LOCAL_PREF, EQ, 150)).getSnapshot();
    SymbolicConstraint sibling =
        new SymbolicConstraint(bestRoute("r1", PrefixTarget.of(Q), LOCAL_PREF), EQ, ofLong(200));
    assertTrue(new ConstraintEvaluator(base).evaluate(sibling));
    assertTrue(new ConstraintEvaluator(reference).evaluate(sibling));
    assertEquals(
        ImmutableSet.of("r2"), overlay.getForwardingGraphs().get(Q).getForwardedTargets("r1"));
    assertTrue(overlay.getBgpRoutes("r1", VRF).stream().anyMatch(r -> Q.equals(r.getNetwork())));
    assertTrue(
        "Q must remain installed when only P changes",
        new ConstraintEvaluator(overlay).evaluate(present("r1", Q)));
    assertTrue(new ConstraintEvaluator(overlay).evaluate(sibling));
  }

  @Test
  public void testOverlayRefreshesRecursiveUnderlayForwarding() throws IOException {
    SimulationSnapshot base = passiveLoopbackChain();
    Prefix loopback = Prefix.parse("198.51.100.2/32");
    SimulationSnapshot reference = replay(base, ImmutableList.of(unpassive()));
    assertEquals(loopback.getStartIp(), installed(reference, P).getNextHopIp());
    SymbolicConstraint underlay =
        new SymbolicConstraint(
            forwarding("r1", PrefixTarget.of(loopback), PRESENT), EQ, ofBool(true));
    assertFalse(new ConstraintEvaluator(base).evaluate(underlay));
    assertTrue(new ConstraintEvaluator(reference).evaluate(underlay));
    SimulationSnapshot overlay =
        expand(base, unpassive(), waypoint(), num("r1", LOCAL_PREF, EQ, 150)).getSnapshot();
    assertEquals(RoutingProtocol.OSPF, installed(overlay, loopback).getProtocol());
    assertTrue(
        "A repaired recursive next hop needs a fresh forwarding graph for " + loopback,
        new ConstraintEvaluator(overlay).evaluate(underlay));
  }
}
