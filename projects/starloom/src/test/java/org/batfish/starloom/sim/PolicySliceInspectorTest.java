package org.batfish.starloom.sim;

import static org.batfish.starloom.fixtures.ConcreteReplay.replay;
import static org.batfish.starloom.fixtures.IosFixtures.link;
import static org.batfish.starloom.fixtures.IosFixtures.peer;
import static org.batfish.starloom.fixtures.IosFixtures.versioned;
import static org.batfish.starloom.fixtures.ProtocolFixtures.DEST;
import static org.batfish.starloom.fixtures.ProtocolFixtures.LAN;
import static org.batfish.starloom.fixtures.ProtocolFixtures.MATCH;
import static org.batfish.starloom.fixtures.ProtocolFixtures.NET;
import static org.batfish.starloom.fixtures.ProtocolFixtures.NETWORK;
import static org.batfish.starloom.fixtures.ProtocolFixtures.SELECT;
import static org.batfish.starloom.fixtures.ProtocolFixtures.bgp;
import static org.batfish.starloom.fixtures.ProtocolFixtures.edit;
import static org.batfish.starloom.fixtures.ProtocolFixtures.ibgp;
import static org.batfish.starloom.fixtures.ProtocolFixtures.route;
import static org.batfish.starloom.fixtures.ProtocolFixtures.routes;
import static org.hamcrest.MatcherAssert.assertThat;
import static org.hamcrest.Matchers.empty;
import static org.hamcrest.Matchers.equalTo;
import static org.hamcrest.Matchers.hasItem;
import static org.hamcrest.Matchers.hasSize;
import static org.hamcrest.Matchers.notNullValue;
import static org.junit.Assert.assertTrue;

import com.google.common.collect.ImmutableList;
import java.io.IOException;
import org.batfish.datamodel.AsPath;
import org.batfish.datamodel.Bgpv4Route;
import org.batfish.datamodel.Configuration;
import org.batfish.datamodel.Ip;
import org.batfish.datamodel.Prefix;
import org.batfish.datamodel.routing_policy.Environment;
import org.batfish.starloom.model.StarLoomEdit.Kind;
import org.batfish.starloom.sim.BatfishSimulationAdapter.SimulationSnapshot;
import org.batfish.starloom.sim.PolicySliceInspector.ClauseTrace;
import org.junit.Test;

/** Peer, origination, import and best-path indexes against Batfish. */
public final class PolicySliceInspectorTest {
  @Test
  public void testInspectorPreservesThirdPartyIbgpNextHop() throws IOException {
    SimulationSnapshot base = bgp("", "");
    SimulationSnapshot peered =
        replay(
            base,
            ibgp(false),
            edit(
                Kind.ADD_STATIC_ROUTE,
                "r2",
                "external-link",
                "prefix",
                "10.0.13.0/30",
                "nextHopIp",
                "10.0.12.1"));
    Ip actual = route(peered, "r2").getNextHopIp();
    assertThat(actual, equalTo(Ip.parse("10.0.13.2")));
    PolicySliceInspector.ClauseTrace trace =
        new PolicySliceInspector(peered).getImportTrace("r2", "r1", DEST);
    assertThat(trace, notNullValue());
    assertThat(trace.outputRoute.getNextHopIp(), equalTo(actual));
  }

  @Test
  public void testInspectorEvaluatesAsPathGuard() throws IOException {
    SimulationSnapshot base =
        bgp(
            "ip as-path access-list 1 permit ^$\n"
                + "route-map CHECK deny 10\n match as-path 1\n!\nroute-map CHECK permit 20\n!\n",
            "");
    Configuration cfg = base.getConfigurations().get("r1");
    Bgpv4Route received = route(base, "r1");
    assertThat(
        cfg.getRoutingPolicies()
            .get("CHECK")
            .process(received, received.toBuilder(), Environment.Direction.IN),
        equalTo(true));
    PolicySliceInspector.ClauseTrace trace =
        PolicySliceInspector.traceRouteMap(
            cfg, "CHECK", received, "r3", "import", Environment.Direction.IN);
    assertThat(trace.accepted, equalTo(true));
    assertThat(trace.matchedSeq, equalTo(20));
  }

  @Test
  public void testActivePeerRequiresEstablishedSession() throws IOException {
    SimulationSnapshot base =
        versioned(
            link(0, "10.0.12.1", "") + "router bgp 65001\n neighbor 10.0.12.2 remote-as 65002\n",
            link(0, "10.0.12.2", "") + "router bgp 65002\n neighbor 10.0.12.1 remote-as 65003\n");
    assertThat(base.getBgpTopology().getGraph().edges(), empty());
    assertThat(new PolicySliceInspector(base).getActivePeerDevices("r1"), empty());
  }

  @Test
  public void testBackingPrefixesIncludeSecondaryAddress() throws IOException {
    SimulationSnapshot base =
        versioned(link(0, "10.0.12.1", " ip address 192.0.2.1 255.255.255.0 secondary\n"));
    Prefix secondary = Prefix.parse("192.0.2.0/24");
    assertThat(base.getForwardingGraphs().containsKey(secondary), equalTo(true));
    assertThat(
        new PolicySliceInspector(base).getBackingConnectedPrefixes("r1").containsKey(secondary),
        equalTo(true));
  }

  @Test
  public void testTraceAttributesAcrossEbgpExportAndImport() throws IOException {
    SimulationSnapshot snap =
        versioned(
            LAN
                + link(0, "10.0.12.1")
                + bgp(
                    100,
                    "1.1.1.1",
                    NETWORK
                        + peer("10.0.12.2", 200)
                        + " neighbor 10.0.12.2 send-community\n"
                        + " neighbor 10.0.12.2 route-map OUT out\n")
                + SELECT
                + "route-map OUT permit 10\n"
                + MATCH
                + " set as-path prepend 300 400\n set community 65001:7\n set metric 79\n!\n",
            link(0, "10.0.12.2")
                + bgp(
                    200,
                    "2.2.2.2",
                    peer("10.0.12.1", 100) + " neighbor 10.0.12.1 route-map IN in\n")
                + "ip community-list standard TAG permit 65001:7\n"
                + "route-map IN permit 15\n match community TAG\n set local-preference 180\n!\n");
    Bgpv4Route actual = route(snap, "r2", NET);
    assertThat(actual.getAsPath(), equalTo(AsPath.ofSingletonAsSets(100L, 300L, 400L)));
    PolicySliceInspector inspector = new PolicySliceInspector(snap);
    ClauseTrace exp = inspector.getExportTrace("r1", "r2", NET);
    ClauseTrace imp = inspector.getImportTrace("r2", "r1", NET);
    assertThat(exp, notNullValue());
    assertThat(imp, notNullValue());
    assertThat(exp.matchedSeq, equalTo(10));
    assertThat(imp.matchedSeq, equalTo(15));
    assertTrue(imp.accepted);
    assertThat(imp.outputRoute.getLocalPreference(), equalTo(actual.getLocalPreference()));
    assertThat(imp.inputRoute.getStandardCommunities(), equalTo(actual.getStandardCommunities()));
    assertThat(imp.inputRoute.getMetric(), equalTo(actual.getMetric()));
    assertThat(imp.inputRoute.getAsPath(), equalTo(actual.getAsPath()));
  }

  @Test
  public void testPeerGeneratedDefaultAppearsInImportIndices() throws IOException {
    SimulationSnapshot snap =
        versioned(
            link(0, "10.0.12.1")
                + bgp(
                    100,
                    "1.1.1.1",
                    peer("10.0.12.2", 200) + " neighbor 10.0.12.2 default-originate\n"),
            link(0, "10.0.12.2")
                + bgp(
                    200,
                    "2.2.2.2",
                    peer("10.0.12.1", 100) + " neighbor 10.0.12.1 route-map IN in\n")
                + "ip prefix-list DEFAULT permit 0.0.0.0/0\nroute-map IN permit 10\n"
                + " match ip address prefix-list DEFAULT\n set local-preference 164\n!\n");
    assertThat(routes(snap, "r1", Prefix.ZERO), empty());
    assertThat(route(snap, "r2", Prefix.ZERO).getLocalPreference(), equalTo(164L));
    PolicySliceInspector inspector = new PolicySliceInspector(snap);
    for (String key :
        ImmutableList.of(
            PolicySliceInspector.configKey("r2", "route_map", "IN"),
            PolicySliceInspector.configKey("r2", "prefix_list", "DEFAULT"))) {
      assertThat(inspector.getPrefixesForConfig(key), hasItem(Prefix.ZERO));
      assertThat(inspector.getConfigsForPrefix(Prefix.ZERO), hasItem(key));
    }
    assertThat(inspector.getImportTrace("r2", "r1", Prefix.ZERO).matchedSeq, equalTo(10));
  }

  private static SimulationSnapshot equalPaths(String maximumPaths) throws IOException {
    String backing = "ip route 192.0.2.0 255.255.255.0 Null0\n";
    return versioned(
        link(0, "10.0.12.1")
            + link(1, "10.0.13.1")
            + bgp(100, "1.1.1.1", maximumPaths + peer("10.0.12.2", 200) + peer("10.0.13.2", 200)),
        link(0, "10.0.12.2") + backing + bgp(200, "9.9.9.9", NETWORK + peer("10.0.12.1", 100)),
        link(0, "10.0.13.2") + backing + bgp(200, "2.2.2.2", NETWORK + peer("10.0.13.1", 100)));
  }

  @Test
  public void testEcmpBestPathMatchesIbdpRouterIdTieBreak() throws IOException {
    Bgpv4Route best = route(equalPaths(""), "r1", NET);
    assertThat(best.getReceivedFromIp(), equalTo(Ip.parse("10.0.13.2")));
    SimulationSnapshot multi = equalPaths(" maximum-paths 2\n");
    assertThat(routes(multi, "r1", NET), hasSize(2));
    assertThat(new PolicySliceInspector(multi).getBgpBest("r1", NET), equalTo(best));
  }
}
