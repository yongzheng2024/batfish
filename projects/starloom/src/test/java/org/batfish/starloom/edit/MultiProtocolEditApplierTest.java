package org.batfish.starloom.edit;

import static org.hamcrest.Matchers.contains;
import static org.hamcrest.Matchers.containsString;
import static org.hamcrest.Matchers.empty;
import static org.hamcrest.Matchers.equalTo;
import static org.hamcrest.Matchers.notNullValue;
import static org.hamcrest.Matchers.nullValue;
import static org.junit.Assert.assertThat;
import static org.junit.Assert.fail;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableMap;
import com.google.common.collect.ImmutableSet;
import com.google.common.collect.ImmutableSortedMap;
import java.io.IOException;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.List;
import java.util.Set;
import java.util.SortedMap;
import org.batfish.datamodel.BgpProcess;
import org.batfish.datamodel.Bgpv4Route;
import org.batfish.datamodel.CommunityList;
import org.batfish.datamodel.CommunityListLine;
import org.batfish.datamodel.Configuration;
import org.batfish.datamodel.ConfigurationFormat;
import org.batfish.datamodel.Flow;
import org.batfish.datamodel.Ip;
import org.batfish.datamodel.IpAccessList;
import org.batfish.datamodel.LineAction;
import org.batfish.datamodel.NetworkConfigurations;
import org.batfish.datamodel.Prefix;
import org.batfish.datamodel.RoutingProtocol;
import org.batfish.datamodel.Topology;
import org.batfish.datamodel.Vrf;
import org.batfish.datamodel.bgp.community.StandardCommunity;
import org.batfish.datamodel.ospf.OspfTopologyUtils;
import org.batfish.datamodel.routing_policy.Environment;
import org.batfish.datamodel.routing_policy.expr.LiteralCommunitySet;
import org.batfish.starloom.model.StarLoomEdit;
import org.batfish.starloom.model.StarLoomEdit.Kind;
import org.batfish.starloom.sim.BatfishSimulationAdapter;
import org.batfish.starloom.sim.BatfishSimulationAdapter.SimulationSnapshot;
import org.batfish.starloom.sim.PolicySliceInspector;
import org.junit.Test;

/** End-to-end tests of edits to independent, locally constructed Cisco IOS networks. */
public class MultiProtocolEditApplierTest {

  private static final Prefix DEST = Prefix.parse("3.3.3.3/32");
  private static final String DIRECT = "GigabitEthernet0/1";
  private static final String IMPORT = "IMPORT";
  private static final String FILTER = "FILTER";
  private static final String OSPF = " ip ospf 1 area 0\n ip ospf cost 10\n";
  private static final String ISIS = " ip router isis CORE\n isis metric 10\n";

  private static SimulationSnapshot simulate(String... bodies) throws IOException {
    Path dir = Files.createTempDirectory("starloom-ios-");
    try {
      for (int i = 0; i < bodies.length; i++) {
        String hostname = "r" + (i + 1);
        String config = "version 15.2\nhostname " + hostname + "\n!\n" + bodies[i] + "end\n";
        Files.write(dir.resolve(hostname + ".cfg"), config.getBytes(StandardCharsets.UTF_8));
      }
      return BatfishSimulationAdapter.simulateFromConfigsDir(dir);
    } finally {
      for (int i = 1; i <= bodies.length; i++) {
        Files.deleteIfExists(dir.resolve("r" + i + ".cfg"));
      }
      Files.delete(dir);
    }
  }

  private static String loopback(int node, String settings) {
    return "interface Loopback0\n ip address "
        + node
        + "."
        + node
        + "."
        + node
        + "."
        + node
        + " 255.255.255.255\n"
        + settings
        + "!\n";
  }

  private static String link(int port, String address, String settings) {
    return "interface GigabitEthernet0/"
        + port
        + "\n ip address "
        + address
        + " 255.255.255.252\n"
        + settings
        + "!\n";
  }

  private static String process(int node, String protocol) {
    if (protocol.equals(OSPF)) {
      return "router ospf 1\n router-id " + node + "." + node + "." + node + "." + node + "\n!\n";
    }
    return "router isis CORE\n net 49.0001.0000.0000.000"
        + node
        + ".00\n is-type level-2-only\n!\n";
  }

  private static SimulationSnapshot triangle(String protocol, String r1Extra) throws IOException {
    return simulate(
        loopback(1, protocol)
            + link(0, "10.0.12.1", protocol)
            + link(1, "10.0.13.1", protocol)
            + process(1, protocol)
            + r1Extra,
        loopback(2, protocol)
            + link(0, "10.0.12.2", protocol)
            + link(1, "10.0.23.1", protocol)
            + process(2, protocol),
        loopback(3, protocol)
            + link(0, "10.0.13.2", protocol)
            + link(1, "10.0.23.2", protocol)
            + process(3, protocol));
  }

  // r3 originates DEST with two communities. Only the r1-r2 link and loopbacks run OSPF.
  // The unpaired neighbor gives r2 a local ASN in the 2021 vendor-independent model.
  private static SimulationSnapshot bgp(String r1Extra, String r3NeighborOptions)
      throws IOException {
    return simulate(
        loopback(1, OSPF)
            + link(0, "10.0.12.1", OSPF)
            + link(1, "10.0.13.1", "")
            + process(1, OSPF)
            + "router bgp 65001\n neighbor 10.0.13.2 remote-as 65003\n!\n"
            + r1Extra,
        loopback(2, OSPF)
            + link(0, "10.0.12.2", OSPF)
            + process(2, OSPF)
            + "router bgp 65001\n neighbor 192.0.2.254 remote-as 65004\n!\n",
        loopback(3, "")
            + link(0, "10.0.13.2", "")
            + "router bgp 65003\n"
            + " network 3.3.3.3 mask 255.255.255.255\n neighbor 10.0.13.1 remote-as 65001\n"
            + " neighbor 10.0.13.1 send-community\n neighbor 10.0.13.1 route-map TAG out\n"
            + r3NeighborOptions
            + "!\nroute-map TAG permit 10\n set community 65003:1 65003:2\n!\n");
  }

  private static StarLoomEdit edit(Kind kind, String node, String target, String... params) {
    ImmutableMap.Builder<String, String> values = ImmutableMap.builder();
    for (int i = 0; i < params.length; i += 2) {
      values.put(params[i], params[i + 1]);
    }
    return new StarLoomEdit(kind, node, target, values.build(), kind.name());
  }

  private static SortedMap<String, Configuration> apply(
      SimulationSnapshot base, StarLoomEdit... edits) {
    return BatfishConfigEditor.applyEdits(
        base.getConfigurations(), base.getLayer3Topology(), ImmutableList.copyOf(edits));
  }

  private static SimulationSnapshot replay(SimulationSnapshot base, StarLoomEdit... edits)
      throws IOException {
    return BatfishSimulationAdapter.simulateFromConfigurations(apply(base, edits));
  }

  private static Set<String> nextHops(SimulationSnapshot snap) {
    return snap.getForwardingGraphs().get(DEST).getForwardedTargets("r1");
  }

  private static List<Bgpv4Route> routes(SimulationSnapshot snap, String node, Prefix prefix) {
    return snap.getBgpRoutes(node, Configuration.DEFAULT_VRF_NAME).stream()
        .filter(r -> r.getNetwork().equals(prefix))
        .collect(ImmutableList.toImmutableList());
  }

  private static Bgpv4Route route(SimulationSnapshot snap, String node) {
    List<Bgpv4Route> matches = routes(snap, node, DEST);
    assertThat("Expected one BGP route on " + node, matches.size(), equalTo(1));
    return matches.get(0);
  }

  private static StarLoomEdit ibgp(boolean nextHopSelf) {
    return edit(
        Kind.ADD_IBGP_PEER,
        "r1",
        "r2",
        "peerDevice",
        "r2",
        "nextHopSelf",
        Boolean.toString(nextHopSelf));
  }

  private static StarLoomEdit attach(String node, String peer, String direction) {
    return edit(
        Kind.ATTACH_PEER_POLICY,
        node,
        IMPORT,
        "peerDevice",
        peer,
        "direction",
        direction,
        "routeMap",
        IMPORT);
  }

  private static StarLoomEdit detach(String peer, String direction) {
    return edit(Kind.DETACH_PEER_POLICY, "r1", IMPORT, "peerDevice", peer, "direction", direction);
  }

  private static StarLoomEdit clause(String action) {
    return edit(Kind.ADD_RM_CLAUSE, "r1", IMPORT, "seq", "10", "action", action);
  }

  private static StarLoomEdit attribute(String name, String value) {
    return edit(
        Kind.SET_RM_ATTRIBUTE, "r1", IMPORT, "seq", "10", "attribute", name, "value", value);
  }

  private static void assertSelfRoute(SimulationSnapshot snap) {
    Bgpv4Route route = route(snap, "r2");
    assertThat(route.getProtocol(), equalTo(RoutingProtocol.IBGP));
    assertThat(route.getNextHopIp(), equalTo(Ip.parse("1.1.1.1")));
  }

  @Test
  public void testIbgpDiscoveryAndNextHopSelfAcrossPolicyChanges() throws IOException {
    SimulationSnapshot base = bgp("", "");
    PolicySliceInspector inspector = new PolicySliceInspector(base);
    assertThat(inspector.getCandidateIbgpNeighbors("r1"), contains("r2"));
    assertThat(inspector.getCandidateIbgpNeighbors("r2"), contains("r1"));
    assertThat(route(base, "r1").getNextHopIp(), equalTo(Ip.parse("10.0.13.2")));
    assertThat(routes(base, "r2", DEST), empty());
    SimulationSnapshot peered = replay(base, ibgp(true));
    assertSelfRoute(peered);
    assertThat(new PolicySliceInspector(peered).getCandidateIbgpNeighbors("r1"), empty());

    SimulationSnapshot attached =
        replay(
            peered,
            edit(Kind.CREATE_ROUTE_MAP, "r1", IMPORT),
            clause("PERMIT"),
            attribute("localPref", "275"),
            attach("r1", "r2", "out"));
    assertSelfRoute(attached);
    assertThat(route(attached, "r2").getLocalPreference(), equalTo(275L));
    SimulationSnapshot detached = replay(attached, detach("r2", "out"));
    assertSelfRoute(detached);
    assertThat(
        route(detached, "r2").getLocalPreference(),
        equalTo(route(peered, "r2").getLocalPreference()));
  }

  @Test
  public void testFourPhasesInReverseAndFlip() throws IOException {
    SimulationSnapshot base = bgp("", "");
    SimulationSnapshot denied =
        replay(
            base,
            clause("DENY"),
            attach("r1", "r2", "out"),
            edit(Kind.CREATE_ROUTE_MAP, "r1", IMPORT),
            ibgp(true));
    assertThat(new PolicySliceInspector(denied).getActivePeerDevices("r2"), contains("r1"));
    assertThat(routes(denied, "r2", DEST), empty());
    assertSelfRoute(replay(denied, edit(Kind.FLIP_RM_CLAUSE, "r1", IMPORT, "seq", "10")));
    assertSelfRoute(replay(denied, detach("r2", "out")));
    assertThat(
        base.getConfigurations().get("r1").getRoutingPolicies().containsKey(IMPORT),
        equalTo(false));
  }

  @Test
  public void testOspfCostSwitchAndEcmp() throws IOException {
    SimulationSnapshot direct = triangle(OSPF, "");
    assertThat(nextHops(direct), contains("r3"));
    SimulationSnapshot via = replay(direct, edit(Kind.SET_OSPF_COST, "r1", DIRECT, "cost", "30"));
    assertThat(nextHops(via), contains("r2"));
    SimulationSnapshot both = replay(via, edit(Kind.SET_OSPF_COST, "r1", DIRECT, "cost", "20"));
    assertThat(nextHops(both), equalTo(ImmutableSet.of("r2", "r3")));
  }

  private static boolean directAdjacency(SimulationSnapshot snap) {
    return OspfTopologyUtils.computeOspfTopology(
            NetworkConfigurations.of(snap.getConfigurations()), snap.getLayer3Topology())
        .getGraph()
        .edges()
        .stream()
        .anyMatch(
            e -> e.source().getHostname().equals("r1") && e.target().getHostname().equals("r3"));
  }

  @Test
  public void testOspfPassiveBreaksAdjacency() throws IOException {
    SimulationSnapshot base = triangle(OSPF, "");
    assertThat(directAdjacency(base), equalTo(true));
    SimulationSnapshot passive =
        replay(base, edit(Kind.SET_OSPF_PASSIVE, "r1", DIRECT, "passive", "true"));
    assertThat(directAdjacency(passive), equalTo(false));
    assertThat(nextHops(passive), contains("r2"));
  }

  @Test
  public void testOspfActiveRestoresAdjacency() throws IOException {
    SimulationSnapshot base =
        triangle(OSPF, "router ospf 1\n passive-interface " + DIRECT + "\n!\n");
    assertThat(directAdjacency(base), equalTo(false));
    assertThat(nextHops(base), contains("r2"));
    SimulationSnapshot active =
        replay(base, edit(Kind.SET_OSPF_PASSIVE, "r1", DIRECT, "passive", "false"));
    assertThat(directAdjacency(active), equalTo(true));
    assertThat(nextHops(active), contains("r3"));
  }

  @Test
  public void testIsisMetricSwitchesNextHop() throws IOException {
    SimulationSnapshot direct = triangle(ISIS, "");
    assertThat(nextHops(direct), contains("r3"));
    SimulationSnapshot via =
        replay(direct, edit(Kind.SET_ISIS_METRIC, "r1", DIRECT, "metric", "30", "level", "l2"));
    assertThat(nextHops(via), contains("r2"));
  }

  private static SimulationSnapshot importPolicy() throws IOException {
    return replay(
        bgp("", ""),
        edit(Kind.CREATE_ROUTE_MAP, "r1", IMPORT),
        clause("PERMIT"),
        attach("r1", "r3", "in"));
  }

  @Test
  public void testImportAttributes() throws IOException {
    SimulationSnapshot base = importPolicy();
    Bgpv4Route initial = route(base, "r1");
    StandardCommunity first = StandardCommunity.parse("65003:1");
    StandardCommunity second = StandardCommunity.parse("65003:2");
    StandardCommunity extra = StandardCommunity.parse("65001:3");
    assertThat(initial.getStandardCommunities(), equalTo(ImmutableSet.of(first, second)));
    Bgpv4Route changed =
        route(
            replay(
                base,
                attribute("localPref", "220"),
                attribute("med", "91"),
                attribute("setCommunity", "65001:3")),
            "r1");
    assertThat(changed.getLocalPreference(), equalTo(220L));
    assertThat(changed.getMetric(), equalTo(91L));
    assertThat(changed.getStandardCommunities(), equalTo(ImmutableSet.of(extra)));
    assertThat(
        route(replay(base, attribute("addCommunity", "65001:3")), "r1").getStandardCommunities(),
        equalTo(ImmutableSet.of(first, second, extra)));
    assertThat(
        route(replay(base, attribute("deleteCommunity", "65003:1")), "r1").getStandardCommunities(),
        equalTo(ImmutableSet.of(second)));
  }

  @Test
  public void testCommunityListCreateAppendAndRebind() throws IOException {
    SimulationSnapshot base = bgp("", "");
    SimulationSnapshot denied =
        replay(
            base,
            edit(Kind.CREATE_ROUTE_MAP, "r1", IMPORT),
            edit(Kind.CREATE_COMMUNITY_LIST, "r1", "OLD", "communities", "65003:1"),
            edit(Kind.CREATE_COMMUNITY_LIST, "r1", "NEW", "communities", "65003:99"),
            edit(
                Kind.ADD_RM_CLAUSE,
                "r1",
                IMPORT,
                "seq",
                "10",
                "action",
                "DENY",
                "matchCommunityLists",
                "OLD"),
            edit(Kind.ADD_RM_CLAUSE, "r1", IMPORT, "seq", "20", "action", "PERMIT"),
            attach("r1", "r3", "in"));
    assertThat(routes(denied, "r1", DEST), empty());
    SimulationSnapshot rebound =
        replay(
            denied,
            edit(
                Kind.REBIND_RM_OBJECT,
                "r1",
                IMPORT,
                "seq",
                "10",
                "objectType",
                "community_list",
                "oldObject",
                "OLD",
                "newObject",
                "NEW"));
    assertThat(route(rebound, "r1"), equalTo(route(base, "r1")));
    SimulationSnapshot appended =
        replay(
            rebound,
            edit(
                Kind.ADD_COMMUNITY_LIST_ENTRY,
                "r1",
                "NEW",
                "communities",
                "65003:2",
                "action",
                "PERMIT"));
    assertThat(routes(appended, "r1", DEST), empty());
  }

  private static LineAction filter(Configuration cfg, String source, String destination) {
    IpAccessList acl = cfg.getAllInterfaces().get(DIRECT).getOutgoingFilter();
    Flow flow =
        Flow.builder()
            .setIngressNode("r1")
            .setSrcIp(Ip.parse(source))
            .setDstIp(Ip.parse(destination))
            .build();
    return acl.filter(flow, null, cfg.getIpAccessLists(), cfg.getIpSpaces()).getAction();
  }

  @Test
  public void testAclCombinedMatchDeleteAndDetach() throws IOException {
    SimulationSnapshot base = triangle(OSPF, "");
    SimulationSnapshot denied =
        replay(
            base,
            edit(Kind.CREATE_ACL, "r1", FILTER),
            edit(Kind.ATTACH_INTERFACE_ACL, "r1", DIRECT, "direction", "out", "aclName", FILTER),
            edit(
                Kind.ADD_ACL_LINE,
                "r1",
                FILTER,
                "index",
                "0",
                "action",
                "DENY",
                "srcPrefix",
                "10.0.13.0/30",
                "dstPrefix",
                DEST.toString()),
            edit(Kind.ADD_ACL_LINE, "r1", FILTER, "index", "1", "action", "PERMIT"));
    Configuration cfg = denied.getConfigurations().get("r1");
    assertThat(filter(cfg, "10.0.13.1", "3.3.3.3"), equalTo(LineAction.DENY));
    assertThat(filter(cfg, "10.0.12.1", "3.3.3.3"), equalTo(LineAction.PERMIT));
    assertThat(filter(cfg, "10.0.13.1", "2.2.2.2"), equalTo(LineAction.PERMIT));
    assertThat(nextHops(denied), empty());
    SimulationSnapshot deleted =
        replay(denied, edit(Kind.DELETE_ACL_LINE, "r1", FILTER, "index", "0"));
    assertThat(
        filter(deleted.getConfigurations().get("r1"), "10.0.13.1", "3.3.3.3"),
        equalTo(LineAction.PERMIT));
    assertThat(nextHops(deleted), contains("r3"));
    SimulationSnapshot detached =
        replay(denied, edit(Kind.DETACH_INTERFACE_ACL, "r1", DIRECT, "direction", "out"));
    assertThat(
        detached.getConfigurations().get("r1").getAllInterfaces().get(DIRECT).getOutgoingFilter(),
        nullValue());
    assertThat(nextHops(detached), contains("r3"));
    assertThat(filter(cfg, "10.0.13.1", "3.3.3.3"), equalTo(LineAction.DENY));
  }

  private static void reject(SimulationSnapshot base, String message, StarLoomEdit... edits) {
    try {
      apply(base, edits);
      fail("Expected edit rejection for " + edits[edits.length - 1]);
    } catch (IllegalArgumentException expected) {
      if (!message.isEmpty()) {
        assertThat(expected.getMessage(), containsString(message));
      }
    }
  }

  @Test
  public void testPeerPreconditions() throws IOException {
    SimulationSnapshot base = bgp("", "");
    reject(base, "distinct ASNs", edit(Kind.ADD_EBGP_PEER, "r1", "r2", "peerDevice", "r2"));
    reject(base, "No physical L3 link", edit(Kind.ADD_EBGP_PEER, "r2", "r3", "peerDevice", "r3"));
    reject(base, "identical ASNs", edit(Kind.ADD_IBGP_PEER, "r1", "r3", "peerDevice", "r3"));
  }

  @Test
  public void testPolicyAndAclPreconditions() throws IOException {
    SimulationSnapshot base = importPolicy();
    for (String[] range : new String[][] {{"23", "28"}, {"28", "24"}, {"28", "33"}}) {
      reject(
          base,
          "Invalid prefix-list length range",
          edit(
              Kind.ADD_PREFIX_LIST_ENTRY,
              "r1",
              "PL",
              "prefix",
              "192.0.2.0/24",
              "ge",
              range[0],
              "le",
              range[1]));
    }
    reject(
        base,
        "out of bounds",
        edit(Kind.CREATE_ACL, "r1", FILTER),
        edit(Kind.DELETE_ACL_LINE, "r1", FILTER, "index", "0"));
    reject(base, "Unsupported route-map attribute", attribute("unknown", "12"));
  }

  @Test
  public void testCanonicalKeyIgnoresParamInsertionOrder() {
    StarLoomEdit first = edit(Kind.ADD_ACL_LINE, "r1", FILTER, "action", "DENY", "index", "0");
    StarLoomEdit second = edit(Kind.ADD_ACL_LINE, "r1", FILTER, "index", "0", "action", "DENY");
    assertThat(first, equalTo(second));
    assertThat(StarLoomEdit.normalize(ImmutableList.of(first, second)), contains(first));
  }

  @Test
  public void testFrozenPeerMapIsEditableOnClone() throws IOException {
    SimulationSnapshot base = bgp("", "");
    BgpProcess process = base.getConfigurations().get("r1").getDefaultVrf().getBgpProcess();
    process.setNeighbors(ImmutableSortedMap.copyOf(process.getActiveNeighbors()));
    SimulationSnapshot edited = replay(base, ibgp(true));
    assertSelfRoute(edited);
    assertThat(process.getActiveNeighbors().keySet(), contains(Prefix.parse("10.0.13.2/32")));
  }

  @Test
  public void testImportAttachmentPreservesDefaultOriginate() throws IOException {
    SimulationSnapshot base = bgp("", " neighbor 10.0.13.1 default-originate\n");
    List<Bgpv4Route> before = routes(base, "r1", Prefix.ZERO);
    assertThat(before.size(), equalTo(1));
    SimulationSnapshot edited =
        replay(
            base,
            edit(Kind.CREATE_ROUTE_MAP, "r3", IMPORT),
            edit(Kind.ADD_RM_CLAUSE, "r3", IMPORT, "seq", "10", "action", "PERMIT"),
            attach("r3", "r1", "in"));
    assertThat(routes(edited, "r1", Prefix.ZERO), equalTo(before));
  }

  @Test
  public void testExportDetachPreservesDefaultOriginate() throws IOException {
    SimulationSnapshot base = bgp("", " neighbor 10.0.13.1 default-originate\n");
    List<Bgpv4Route> before = routes(base, "r1", Prefix.ZERO);
    assertThat(before.size(), equalTo(1));
    SimulationSnapshot edited =
        replay(
            base,
            edit(Kind.DETACH_PEER_POLICY, "r3", "TAG", "peerDevice", "r1", "direction", "out"));
    assertThat(route(edited, "r1").getStandardCommunities(), empty());
    assertThat(routes(edited, "r1", Prefix.ZERO), equalTo(before));
  }

  @Test
  public void testStaticDeleteMatchesBothNextHopFields() throws IOException {
    SimulationSnapshot base = triangle(OSPF, "");
    String prefix = "198.51.100.0/24";
    SimulationSnapshot pair =
        replay(
            base,
            edit(
                Kind.ADD_STATIC_ROUTE,
                "r1",
                "first",
                "prefix",
                prefix,
                "nextHopIp",
                "10.0.12.2",
                "nextHopInterface",
                "GigabitEthernet0/0"),
            edit(
                Kind.ADD_STATIC_ROUTE,
                "r1",
                "second",
                "prefix",
                prefix,
                "nextHopIp",
                "10.0.12.2",
                "nextHopInterface",
                DIRECT));
    assertThat(
        pair.getConfigurations().get("r1").getDefaultVrf().getStaticRoutes().size(), equalTo(2));
    Configuration edited =
        apply(
                pair,
                edit(
                    Kind.DELETE_STATIC_ROUTE,
                    "r1",
                    "second",
                    "prefix",
                    prefix,
                    "nextHopIp",
                    "10.0.12.2",
                    "nextHopInterface",
                    DIRECT))
            .get("r1");
    assertThat(
        edited.getDefaultVrf().getStaticRoutes().stream()
            .map(r -> r.getNextHopInterface())
            .collect(ImmutableList.toImmutableList()),
        contains("GigabitEthernet0/0"));
  }

  @Test
  public void testInvalidIsisLevelRejected() throws IOException {
    SimulationSnapshot base = triangle(ISIS, "");
    reject(base, "", edit(Kind.SET_ISIS_METRIC, "r1", DIRECT, "level", "l3", "metric", "20"));
  }

  @Test
  public void testAclInsertionOutsideBoundsRejected() throws IOException {
    SimulationSnapshot base = simulate(loopback(1, ""));
    reject(
        base,
        "",
        edit(Kind.CREATE_ACL, "r1", FILTER),
        edit(Kind.ADD_ACL_LINE, "r1", FILTER, "index", "1", "action", "DENY"));
  }

  @Test
  public void testAttributeReplacementPreservesStatementOrder() throws IOException {
    // Start with an input override followed by an additive operation. Editing the latter must
    // leave the replacement after the override, or the new community will be silently erased.
    SimulationSnapshot additive = replay(importPolicy(), attribute("addCommunity", "65001:12"));
    SimulationSnapshot base = replay(additive, attribute("setCommunity", "65001:10"));
    assertThat(
        route(base, "r1").getStandardCommunities(),
        equalTo(
            ImmutableSet.of(
                StandardCommunity.parse("65001:10"), StandardCommunity.parse("65001:12"))));
    SimulationSnapshot edited = replay(base, attribute("addCommunity", "65001:11"));
    assertThat(
        route(edited, "r1").getStandardCommunities(),
        equalTo(
            ImmutableSet.of(
                StandardCommunity.parse("65001:10"), StandardCommunity.parse("65001:11"))));
  }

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
        simulate(
            link(0, "10.0.12.1", "") + "router bgp 65001\n neighbor 10.0.12.2 remote-as 65002\n",
            link(0, "10.0.12.2", "") + "router bgp 65002\n neighbor 10.0.12.1 remote-as 65003\n");
    assertThat(base.getBgpTopology().getGraph().edges(), empty());
    assertThat(new PolicySliceInspector(base).getActivePeerDevices("r1"), empty());
  }

  @Test
  public void testBackingPrefixesIncludeSecondaryAddress() throws IOException {
    SimulationSnapshot base =
        simulate(link(0, "10.0.12.1", " ip address 192.0.2.1 255.255.255.0 secondary\n"));
    Prefix secondary = Prefix.parse("192.0.2.0/24");
    assertThat(base.getForwardingGraphs().containsKey(secondary), equalTo(true));
    assertThat(
        new PolicySliceInspector(base).getBackingConnectedPrefixes("r1").containsKey(secondary),
        equalTo(true));
  }

  @Test
  public void testAppendPreservesInvertedCommunityList() {
    Configuration cfg =
        Configuration.builder()
            .setHostname("r1")
            .setConfigurationFormat(ConfigurationFormat.CISCO_IOS)
            .build();
    StandardCommunity existing = StandardCommunity.parse("65001:1");
    CommunityList inverted =
        new CommunityList(
            "INVERTED",
            ImmutableList.of(
                new CommunityListLine(
                    LineAction.PERMIT, new LiteralCommunitySet(ImmutableSet.of(existing)))),
            true);
    cfg.getCommunityLists().put("INVERTED", inverted);
    assertThat(inverted.matchCommunity(null, existing), equalTo(false));
    Configuration edited =
        BatfishConfigEditor.applyEdits(
                ImmutableSortedMap.of("r1", cfg),
                Topology.EMPTY,
                ImmutableList.of(
                    edit(
                        Kind.ADD_COMMUNITY_LIST_ENTRY, "r1", "INVERTED", "communities", "65001:2")))
            .get("r1");
    assertThat(
        edited.getCommunityLists().get("INVERTED").matchCommunity(null, existing), equalTo(false));
  }

  @Test
  public void testStaticRouteInExplicitVrfWithoutDefault() {
    Configuration cfg =
        Configuration.builder()
            .setHostname("r1")
            .setConfigurationFormat(ConfigurationFormat.CISCO_IOS)
            .build();
    Vrf.builder().setName("blue").setOwner(cfg).build();
    Configuration edited =
        BatfishConfigEditor.applyEdits(
                ImmutableSortedMap.of("r1", cfg),
                Topology.EMPTY,
                ImmutableList.of(
                    edit(
                        Kind.ADD_STATIC_ROUTE,
                        "r1",
                        "discard",
                        "vrf",
                        "blue",
                        "prefix",
                        DEST.toString(),
                        "discard",
                        "true")))
            .get("r1");
    assertThat(edited.getVrfs().get("blue").getStaticRoutes().first().getNetwork(), equalTo(DEST));
  }

  @Test
  public void testEditParsedCatchAllClause() throws IOException {
    String policy =
        "router bgp 65001\n neighbor 10.0.13.2 route-map IMPORT in\n!\n"
            + "route-map IMPORT permit 10\n set local-preference 175\n!\n";
    SimulationSnapshot base = bgp(policy, "");
    assertThat(route(base, "r1").getLocalPreference(), equalTo(175L));
    SimulationSnapshot edited = replay(base, attribute("localPref", "215"));
    assertThat(route(edited, "r1").getLocalPreference(), equalTo(215L));
  }

  @Test
  public void testIbgpSelfPeeringRejected() throws IOException {
    SimulationSnapshot base = bgp("", "");
    reject(base, "", edit(Kind.ADD_IBGP_PEER, "r1", "r1", "peerDevice", "r1"));
  }

  @Test
  public void testInvalidOspfCostRejected() throws IOException {
    SimulationSnapshot base = triangle(OSPF, "");
    reject(base, "", edit(Kind.SET_OSPF_COST, "r1", DIRECT, "cost", "0"));
  }

  @Test
  public void testMalformedPassiveFlagRejected() throws IOException {
    SimulationSnapshot base = triangle(OSPF, "");
    reject(base, "", edit(Kind.SET_OSPF_PASSIVE, "r1", DIRECT, "passive", "treu"));
  }

  private static void checkMultiCommunityEntry(Kind kind) throws IOException {
    SimulationSnapshot base =
        simulate(loopback(1, "") + "ip community-list standard IOS permit 65001:1 65001:2\n");
    CommunityList ios = base.getConfigurations().get("r1").getCommunityLists().get("IOS");
    StandardCommunity first = StandardCommunity.parse("65001:1");
    StandardCommunity second = StandardCommunity.parse("65001:2");
    assertThat(ios.matchCommunities(null, ImmutableSet.of(first, second)), equalTo(true));
    assertThat(ios.matchCommunities(null, ImmutableSet.of(first)), equalTo(false));
    Configuration cfg =
        apply(
                base,
                edit(kind, "r1", "EDITED", "action", "PERMIT", "communities", "65001:1,65001:2"))
            .get("r1");
    CommunityList edited = cfg.getCommunityLists().get("EDITED");
    assertThat(edited.matchCommunities(null, ImmutableSet.of(first, second)), equalTo(true));
    assertThat(edited.matchCommunities(null, ImmutableSet.of(first)), equalTo(false));
  }

  @Test
  public void testCreateCommunityListMatchesIosConjunction() throws IOException {
    checkMultiCommunityEntry(Kind.CREATE_COMMUNITY_LIST);
  }

  @Test
  public void testAddCommunityEntryMatchesIosConjunction() throws IOException {
    checkMultiCommunityEntry(Kind.ADD_COMMUNITY_LIST_ENTRY);
  }
}
