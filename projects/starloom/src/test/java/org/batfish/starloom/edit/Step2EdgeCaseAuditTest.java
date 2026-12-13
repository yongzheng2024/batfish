package org.batfish.starloom.edit;

import static org.hamcrest.MatcherAssert.assertThat;
import static org.hamcrest.Matchers.contains;
import static org.hamcrest.Matchers.empty;
import static org.hamcrest.Matchers.equalTo;
import static org.hamcrest.Matchers.hasItem;
import static org.hamcrest.Matchers.hasSize;
import static org.hamcrest.Matchers.notNullValue;
import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertTrue;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableMap;
import com.google.common.collect.ImmutableSet;
import java.io.IOException;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.Arrays;
import java.util.List;
import java.util.Set;
import java.util.SortedMap;
import org.batfish.datamodel.AsPath;
import org.batfish.datamodel.BgpProcess;
import org.batfish.datamodel.Bgpv4Route;
import org.batfish.datamodel.Configuration;
import org.batfish.datamodel.ExprAclLine;
import org.batfish.datamodel.Interface;
import org.batfish.datamodel.Ip;
import org.batfish.datamodel.IpAccessList;
import org.batfish.datamodel.LineAction;
import org.batfish.datamodel.Names;
import org.batfish.datamodel.Prefix;
import org.batfish.datamodel.RipInternalRoute;
import org.batfish.datamodel.StaticRoute;
import org.batfish.datamodel.bgp.community.StandardCommunity;
import org.batfish.datamodel.isis.IsisInterfaceSettings;
import org.batfish.datamodel.ospf.OspfNeighborConfig;
import org.batfish.datamodel.routing_policy.Environment;
import org.batfish.datamodel.routing_policy.RoutingPolicy;
import org.batfish.starloom.model.StarLoomEdit;
import org.batfish.starloom.model.StarLoomEdit.Kind;
import org.batfish.starloom.sim.BatfishSimulationAdapter;
import org.batfish.starloom.sim.BatfishSimulationAdapter.SimulationSnapshot;
import org.batfish.starloom.sim.PolicySliceInspector;
import org.batfish.starloom.sim.PolicySliceInspector.ClauseTrace;
import org.junit.Test;

/** Interaction tests using local IOS configurations and Batfish policy and RIB results. */
public class Step2EdgeCaseAuditTest {
  private static final Prefix NET = Prefix.parse("192.0.2.0/24");
  private static final Prefix OTHER = Prefix.parse("198.51.100.0/24");
  private static final String PORT = "GigabitEthernet0/0";
  private static final String LAN = "interface Loopback0\n ip address 192.0.2.1 255.255.255.0\n!\n";
  private static final String NETWORK = " network 192.0.2.0 mask 255.255.255.0\n";
  private static final String SELECT = "ip prefix-list SELECT permit 192.0.2.0/24\n";
  private static final String MATCH = " match ip address prefix-list SELECT\n";
  private static final StandardCommunity TAG = StandardCommunity.parse("65001:7");

  private static SimulationSnapshot simulate(String... bodies) throws IOException {
    Path dir = Files.createTempDirectory("starloom-round2-");
    try {
      for (int i = 0; i < bodies.length; i++) {
        String host = "r" + (i + 1);
        String config = "version 15.2\nhostname " + host + "\n!\n" + bodies[i] + "end\n";
        Files.write(dir.resolve(host + ".cfg"), config.getBytes(StandardCharsets.UTF_8));
      }
      return BatfishSimulationAdapter.simulateFromConfigsDir(dir);
    } finally {
      for (int i = 1; i <= bodies.length; i++) {
        Files.deleteIfExists(dir.resolve("r" + i + ".cfg"));
      }
      Files.delete(dir);
    }
  }

  private static String link(int port, String address) {
    return "interface GigabitEthernet0/"
        + port
        + "\n ip address "
        + address
        + " 255.255.255.252\n!\n";
  }

  private static String bgp(int asn, String id, String commands) {
    return "router bgp " + asn + "\n bgp router-id " + id + "\n" + commands + "!\n";
  }

  private static String peer(String address, int asn) {
    return " neighbor " + address + " remote-as " + asn + "\n";
  }

  private static StarLoomEdit edit(Kind kind, String target, String... params) {
    ImmutableMap.Builder<String, String> values = ImmutableMap.builder();
    for (int i = 0; i < params.length; i += 2) {
      values.put(params[i], params[i + 1]);
    }
    return new StarLoomEdit(kind, "r1", target, values.build(), kind.name());
  }

  private static SortedMap<String, Configuration> apply(
      SimulationSnapshot snap, StarLoomEdit... edits) {
    return BatfishConfigEditor.applyEdits(
        snap.getConfigurations(), snap.getLayer3Topology(), ImmutableList.copyOf(edits));
  }

  private static SimulationSnapshot replay(SimulationSnapshot snap, StarLoomEdit... edits)
      throws IOException {
    return BatfishSimulationAdapter.simulateFromConfigurations(apply(snap, edits));
  }

  private static List<Bgpv4Route> routes(SimulationSnapshot snap, String node, Prefix network) {
    return snap.getBgpRoutes(node, Configuration.DEFAULT_VRF_NAME).stream()
        .filter(r -> network.equals(r.getNetwork()))
        .collect(ImmutableList.toImmutableList());
  }

  private static Bgpv4Route route(SimulationSnapshot snap, String node, Prefix network) {
    List<Bgpv4Route> matches = routes(snap, node, network);
    assertThat(node + " " + network, matches, hasSize(1));
    return matches.get(0);
  }

  // r3 contributes a private AS. The r1-r2 sender has three peer options and an existing map.
  private static SimulationSnapshot exportPeer(String map) throws IOException {
    String neighbor = " neighbor 10.0.12.2 ";
    return simulate(
        link(0, "10.0.12.1")
            + link(1, "10.0.13.1")
            + bgp(
                100,
                "1.1.1.1",
                peer("10.0.13.2", 65003)
                    + peer("10.0.12.2", 200)
                    + neighbor
                    + "default-originate\n"
                    + neighbor
                    + "next-hop-self\n"
                    + neighbor
                    + "remove-private-as\n"
                    + neighbor
                    + "route-map "
                    + map
                    + " out\n")
            + "route-map OLD_DEFAULT_ROUTE permit 10\n set metric 11\n!\n"
            + "route-map NEW permit 10\n set metric 42\n!\n",
        link(0, "10.0.12.2") + bgp(200, "2.2.2.2", peer("10.0.12.1", 100)),
        link(0, "10.0.13.2") + LAN + bgp(65003, "3.3.3.3", NETWORK + peer("10.0.13.1", 100)));
  }

  @Test
  public void testReplaceExportMapBesideDefaultOriginate() throws IOException {
    SimulationSnapshot base = exportPeer("OLD_DEFAULT_ROUTE");
    assertThat(route(base, "r2", NET).getMetric(), equalTo(11L));
    SimulationSnapshot ios = exportPeer("NEW");
    Bgpv4Route expected = route(ios, "r2", NET);
    assertThat(expected.getMetric(), equalTo(42L));
    assertThat(expected.getAsPath(), equalTo(AsPath.ofSingletonAsSets(100L)));
    assertThat(expected.getNextHopIp(), equalTo(Ip.parse("10.0.12.1")));
    SimulationSnapshot edited = replay(base, attachExport("NEW"));
    assertThat(route(edited, "r2", Prefix.ZERO), equalTo(route(ios, "r2", Prefix.ZERO)));
    assertThat(route(edited, "r2", NET), equalTo(expected));
  }

  private static StarLoomEdit attachExport(String map) {
    return edit(
        Kind.ATTACH_PEER_POLICY, map, "peerDevice", "r2", "direction", "out", "routeMap", map);
  }

  private static Set<String> exportSources(SimulationSnapshot snap) {
    return snap.getConfigurations()
        .get("r1")
        .getDefaultVrf()
        .getBgpProcess()
        .getActiveNeighbors()
        .get(Prefix.parse("10.0.12.2/32"))
        .getIpv4UnicastAddressFamily()
        .getExportPolicySources();
  }

  @Test
  public void testReplacedExportPolicySourcesFollowEffectiveMap() throws IOException {
    SimulationSnapshot base = exportPeer("NEW");
    assertThat(exportSources(base), contains("NEW"));
    SimulationSnapshot edited = replay(base, attachExport("OLD_DEFAULT_ROUTE"));
    assertThat(route(edited, "r2", NET).getMetric(), equalTo(11L));
    assertThat(exportSources(edited), contains("OLD_DEFAULT_ROUTE"));
  }

  private static SimulationSnapshot staticRedistribution(String network) throws IOException {
    return simulate(
        link(0, "10.0.12.1")
            + "ip route 192.0.2.0 255.255.255.0 Null0\n"
            + "ip route 198.51.100.0 255.255.255.0 Null0\n"
            + "route-map REDIST permit 10\n set metric 73\n!\n"
            + bgp(
                100,
                "1.1.1.1",
                network + " redistribute static route-map REDIST\n" + peer("10.0.12.2", 200)),
        link(0, "10.0.12.2") + bgp(200, "2.2.2.2", peer("10.0.12.1", 100)));
  }

  @Test
  public void testNetworkOverlappingStaticRedistributionMatchesIos() throws IOException {
    SimulationSnapshot expected = staticRedistribution(NETWORK);
    SimulationSnapshot edited =
        replay(
            staticRedistribution(""), edit(Kind.ADD_BGP_NETWORK, "NET", "prefix", NET.toString()));
    assertThat(route(edited, "r2", OTHER), equalTo(route(expected, "r2", OTHER)));
    assertThat(route(edited, "r2", NET), equalTo(route(expected, "r2", NET)));
  }

  @Test
  public void testFirstNetworkWithoutGeneratedPolicies() throws IOException {
    SimulationSnapshot base = simulate(LAN + bgp(100, "1.1.1.1", ""));
    SortedMap<String, Configuration> configs = apply(base);
    Configuration cfg = configs.get("r1");
    BgpProcess proc = cfg.getDefaultVrf().getBgpProcess();
    cfg.getRoutingPolicies().remove(Names.generatedBgpCommonExportPolicyName("default"));
    cfg.getRoutingPolicies().remove(proc.getRedistributionPolicy());
    proc.setRedistributionPolicy(null);
    SimulationSnapshot bare = BatfishSimulationAdapter.simulateFromConfigurations(configs);
    assertThat(routes(bare, "r1", NET), empty());
    SimulationSnapshot ios = simulate(LAN + bgp(100, "1.1.1.1", NETWORK));
    Bgpv4Route expected = route(ios, "r1", NET);
    SimulationSnapshot edited =
        replay(bare, edit(Kind.ADD_BGP_NETWORK, "NET", "prefix", NET.toString()));
    assertThat(route(edited, "r1", NET), equalTo(expected));
  }

  private static SimulationSnapshot emptyProcesses() throws IOException {
    return simulate(
        link(0, "10.0.12.1") + bgp(100, "1.1.1.1", ""),
        link(0, "10.0.12.2") + bgp(200, "2.2.2.2", ""),
        LAN + bgp(100, "3.3.3.3", ""));
  }

  @Test
  public void testNeighborlessProcessDiscovery() throws IOException {
    PolicySliceInspector inspector = new PolicySliceInspector(emptyProcesses());
    assertThat(inspector.getPhysicalL3Neighbors("r1"), contains("r2"));
    assertThat(
        Arrays.asList(
            inspector.getDeviceAsn("r1"),
            inspector.getCandidateEbgpNeighbors("r1"),
            inspector.getCandidateIbgpNeighbors("r1")),
        equalTo(Arrays.asList(100L, ImmutableList.of("r2"), ImmutableList.of("r3"))));
  }

  @Test
  public void testFirstEbgpSessionBetweenNeighborlessProcesses() throws IOException {
    SimulationSnapshot edited =
        replay(emptyProcesses(), edit(Kind.ADD_EBGP_PEER, "r2", "peerDevice", "r2"));
    assertThat(new PolicySliceInspector(edited).getActivePeerDevices("r1"), contains("r2"));
  }

  @Test
  public void testIbgpSkipsShutdownAndForeignVrfLoopbacksOnReplay() throws IOException {
    String placeholder = peer("203.0.113.254", 300);
    SimulationSnapshot base =
        simulate(
            link(0, "10.0.12.1")
                + "ip vrf BLUE\n rd 100:1\n!\n"
                + "interface Loopback0\n ip address 10.1.1.1 255.255.255.255\n shutdown\n!\n"
                + "interface Loopback1\n ip vrf forwarding BLUE\n"
                + " ip address 10.1.1.2 255.255.255.255\n!\n"
                + bgp(100, "1.1.1.1", placeholder),
            link(0, "10.0.12.2") + bgp(100, "2.2.2.2", placeholder));
    StarLoomEdit add = edit(Kind.ADD_IBGP_PEER, "r2", "peerDevice", "r2");
    SimulationSnapshot once = replay(base, add);
    SimulationSnapshot twice = replay(once, add);
    BgpProcess proc = twice.getConfigurations().get("r1").getDefaultVrf().getBgpProcess();
    assertThat(proc.getActiveNeighbors().values(), hasSize(2));
    assertThat(
        proc.getActiveNeighbors().get(Prefix.parse("10.0.12.2/32")).getLocalIp(),
        equalTo(Ip.parse("10.0.12.1")));
    assertThat(new PolicySliceInspector(twice).getActivePeerDevices("r1"), contains("r2"));
  }

  private static Bgpv4Route input(Prefix network) {
    return Bgpv4Route.testBuilder()
        .setNetwork(network)
        .setLocalPreference(100)
        .setCommunities(ImmutableSet.of(TAG))
        .build();
  }

  private static boolean permits(Configuration cfg, Bgpv4Route input) {
    return cfg.getRoutingPolicies()
        .get("POL")
        .process(input, input.toBuilder(), Environment.Direction.IN);
  }

  private static Bgpv4Route output(Configuration cfg, Bgpv4Route input) {
    RoutingPolicy policy = cfg.getRoutingPolicies().get("POL");
    Bgpv4Route.Builder out = input.toBuilder();
    assertTrue(policy.process(input, out, Environment.Direction.IN));
    return out.build();
  }

  private static StarLoomEdit attribute(String seq, String attribute, String value) {
    return edit(Kind.SET_RM_ATTRIBUTE, "POL", "seq", seq, "attribute", attribute, "value", value);
  }

  @Test
  public void testFlipParsedCatchAllByItsIosSequence() throws IOException {
    SimulationSnapshot base =
        simulate(
            LAN
                + SELECT
                + "route-map POL permit 10\n"
                + MATCH
                + " set metric 14\n!\nroute-map POL permit 90\n set metric 57\n!\n");
    assertThat(output(base.getConfigurations().get("r1"), input(OTHER)).getMetric(), equalTo(57L));
    Configuration edited = apply(base, edit(Kind.FLIP_RM_CLAUSE, "POL", "seq", "90")).get("r1");
    assertFalse(permits(edited, input(OTHER)));
    assertThat(output(edited, input(NET)).getMetric(), equalTo(14L));
  }

  @Test
  public void testClearParsedAttributesOnTrailingPermit() throws IOException {
    SimulationSnapshot base =
        simulate(
            LAN
                + SELECT
                + "route-map POL deny 10\n"
                + MATCH
                + "!\n"
                + "route-map POL permit 20\n"
                + " set local-preference 180\n"
                + " set community 65001:8\n"
                + "!\n");
    Bgpv4Route in = input(OTHER);
    Bgpv4Route before = output(base.getConfigurations().get("r1"), in);
    assertThat(before.getLocalPreference(), equalTo(180L));
    assertThat(before.getStandardCommunities(), contains(StandardCommunity.parse("65001:8")));
    Configuration cfg =
        apply(
                base,
                attribute("20", "setCommunity", ""),
                attribute("20", "localPref", ""),
                attribute("20", "med", "49"))
            .get("r1");
    assertFalse(permits(cfg, input(NET)));
    assertThat(output(cfg, in), equalTo(in.toBuilder().setMetric(49).build()));
  }

  @Test
  public void testReplaceExistingSequencePreservesTrailingCatchAll() throws IOException {
    SimulationSnapshot base =
        simulate(
            LAN
                + SELECT
                + "route-map POL permit 10\n"
                + MATCH
                + " set metric 17\n!\nroute-map POL permit 20\n set metric 29\n!\n");
    assertThat(output(base.getConfigurations().get("r1"), input(NET)).getMetric(), equalTo(17L));
    Configuration cfg =
        apply(
                base,
                edit(
                    Kind.ADD_RM_CLAUSE,
                    "POL",
                    "seq",
                    "10",
                    "action",
                    "DENY",
                    "matchPrefixLists",
                    "SELECT"))
            .get("r1");
    assertFalse(permits(cfg, input(NET)));
    assertThat(output(cfg, input(OTHER)).getMetric(), equalTo(29L));
  }

  @Test
  public void testRebindInsidePrefixDisjunctionAndCommunityConjunction() throws IOException {
    SimulationSnapshot base =
        simulate(
            LAN
                + SELECT
                + "ip prefix-list KEEP permit 203.0.113.0/24\n"
                + "ip prefix-list NEW permit 198.51.100.0/24\n"
                + "ip community-list standard TAG permit 65001:7\n"
                + "route-map POL permit 10\n"
                + " match ip address prefix-list SELECT KEEP\n"
                + " match community TAG\n"
                + "!\n");
    Configuration cfg =
        apply(
                base,
                edit(
                    Kind.REBIND_RM_OBJECT,
                    "POL",
                    "seq",
                    "10",
                    "oldObject",
                    "SELECT",
                    "newObject",
                    "NEW"))
            .get("r1");
    assertFalse(permits(cfg, input(NET)));
    assertTrue(permits(cfg, input(OTHER)));
    assertTrue(permits(cfg, input(Prefix.parse("203.0.113.0/24"))));
    assertFalse(permits(cfg, input(OTHER).toBuilder().setCommunities(ImmutableSet.of()).build()));
  }

  @Test
  public void testNetworkCanOriginateRipBackedPrefix() throws IOException {
    SimulationSnapshot base = simulate(link(0, "10.0.12.1") + bgp(100, "1.1.1.1", ""));
    Configuration ios =
        simulate(link(0, "10.0.12.1") + bgp(100, "1.1.1.1", NETWORK)).getConfigurations().get("r1");
    Configuration edited =
        apply(base, edit(Kind.ADD_BGP_NETWORK, "NET", "prefix", NET.toString())).get("r1");
    RipInternalRoute rip =
        RipInternalRoute.builder()
            .setNetwork(NET)
            .setNextHopIp(Ip.parse("10.0.12.2"))
            .setAdmin(120)
            .setMetric(1)
            .build();
    String policy = ios.getDefaultVrf().getBgpProcess().getRedistributionPolicy();
    assertTrue(
        "Parsed network statement must accept the RIP route",
        ios.getRoutingPolicies()
            .get(policy)
            .process(rip, input(NET).toBuilder(), Environment.Direction.OUT));
    String editedPolicy = edited.getDefaultVrf().getBgpProcess().getRedistributionPolicy();
    assertTrue(
        "Edited network statement must accept the same RIP route",
        edited
            .getRoutingPolicies()
            .get(editedPolicy)
            .process(rip, input(NET).toBuilder(), Environment.Direction.OUT));
  }

  @Test
  public void testOspfEditsAreScopedToInterfaceAndProcess() throws IOException {
    String ports =
        "interface "
            + PORT
            + "\n ip address 10.0.12.1 255.255.255.252\n"
            + " ip ospf 1 area 0\n ip ospf cost 13\n!\n"
            + "interface GigabitEthernet0/1\n ip address 10.0.13.1 255.255.255.252\n"
            + " ip ospf 2 area 0\n ip ospf cost 27\n!\n";
    SimulationSnapshot base =
        simulate(
            ports + "router ospf 1\n router-id 1.1.1.1\n!\nrouter ospf 2\n router-id 1.1.1.2\n!\n");
    Configuration cfg =
        apply(
                base,
                edit(Kind.SET_OSPF_COST, PORT, "cost", "31"),
                edit(Kind.SET_OSPF_PASSIVE, PORT, "passive", "true"))
            .get("r1");
    Interface target = cfg.getAllInterfaces().get(PORT);
    Interface other = cfg.getAllInterfaces().get("GigabitEthernet0/1");
    assertThat(target.getOspfProcess(), equalTo("1"));
    assertThat(target.getOspfCost(), equalTo(31));
    assertTrue(target.getOspfPassive());
    assertThat(other.getOspfProcess(), equalTo("2"));
    assertThat(other.getOspfCost(), equalTo(27));
    assertFalse(other.getOspfPassive());
    for (Interface iface : ImmutableList.of(target, other)) {
      assertThat(
          cfg
              .getDefaultVrf()
              .getOspfProcesses()
              .get(iface.getOspfProcess())
              .getOspfNeighborConfigs()
              .values()
              .stream()
              .map(OspfNeighborConfig::isPassive)
              .collect(ImmutableList.toImmutableList()),
          contains(iface.getOspfPassive()));
    }
  }

  @Test
  public void testIsisSelectiveMetricsOnDualLevelInterface() throws IOException {
    SimulationSnapshot base =
        simulate(
            "interface "
                + PORT
                + "\n ip address 10.0.12.1 255.255.255.252\n"
                + " ip router isis CORE\n isis metric 19\n!\n"
                + "router isis CORE\n net 49.0001.0000.0000.0001.00\n is-type level-1-2\n!\n");
    for (String level : ImmutableList.of("l1", "l2")) {
      Interface port =
          apply(base, edit(Kind.SET_ISIS_METRIC, PORT, "level", level, "metric", "37"))
              .get("r1")
              .getAllInterfaces()
              .get(PORT);
      IsisInterfaceSettings settings = port.getIsis();
      assertThat(settings.getLevel1().getCost(), equalTo(level.equals("l1") ? 37L : 19L));
      assertThat(settings.getLevel2().getCost(), equalTo(level.equals("l2") ? 37L : 19L));
    }
  }

  @Test
  public void testDeleteFloatingInterfaceStaticInNamedVrf() throws IOException {
    SimulationSnapshot base =
        simulate(
            "ip vrf BLUE\n rd 100:1\n!\n"
                + "interface "
                + PORT
                + "\n ip vrf forwarding BLUE\n ip address 10.1.0.1 255.255.255.0\n!\n"
                + "ip route vrf BLUE 192.0.2.0 255.255.255.0 "
                + PORT
                + " 7\n"
                + "ip route 192.0.2.0 255.255.255.0 Null0 7\n");
    SimulationSnapshot pair =
        replay(
            base,
            edit(
                Kind.ADD_STATIC_ROUTE,
                "floating",
                "vrf",
                "BLUE",
                "prefix",
                NET.toString(),
                "nextHopInterface",
                PORT,
                "admin",
                "200"));
    Configuration original = pair.getConfigurations().get("r1");
    assertThat(
        original.getVrfs().get("BLUE").getStaticRoutes().stream()
            .map(StaticRoute::getAdministrativeCost)
            .collect(ImmutableSet.toImmutableSet()),
        equalTo(ImmutableSet.of(7, 200)));
    Configuration edited =
        apply(
                pair,
                edit(
                    Kind.DELETE_STATIC_ROUTE,
                    "floating",
                    "vrf",
                    "BLUE",
                    "prefix",
                    NET.toString(),
                    "nextHopInterface",
                    PORT,
                    "admin",
                    "200"))
            .get("r1");
    assertThat(
        edited.getDefaultVrf().getStaticRoutes(),
        equalTo(original.getDefaultVrf().getStaticRoutes()));
    assertThat(
        edited.getVrfs().get("BLUE").getStaticRoutes().stream()
            .map(StaticRoute::getAdministrativeCost)
            .collect(ImmutableList.toImmutableList()),
        contains(7));
  }

  @Test
  public void testFlipAclSharedByBothDirectionsAndTwoInterfaces() throws IOException {
    String access = " ip access-group SHARED ";
    SimulationSnapshot base =
        simulate(
            "ip access-list extended SHARED\n permit ip any any\n!\n"
                + "interface "
                + PORT
                + "\n ip address 10.0.12.1 255.255.255.252\n"
                + access
                + "in\n"
                + access
                + "out\n!\n"
                + "interface GigabitEthernet0/1\n ip address 10.0.13.1 255.255.255.252\n"
                + access
                + "in\n!\n");
    Configuration cfg = apply(base, edit(Kind.FLIP_ACL_LINE, "SHARED", "index", "0")).get("r1");
    Interface first = cfg.getAllInterfaces().get(PORT);
    Interface second = cfg.getAllInterfaces().get("GigabitEthernet0/1");
    for (IpAccessList acl :
        ImmutableList.of(
            first.getIncomingFilter(), first.getOutgoingFilter(), second.getIncomingFilter())) {
      assertThat(((ExprAclLine) acl.getLines().get(0)).getAction(), equalTo(LineAction.DENY));
    }
    IpAccessList before = base.getConfigurations().get("r1").getIpAccessLists().get("SHARED");
    assertThat(((ExprAclLine) before.getLines().get(0)).getAction(), equalTo(LineAction.PERMIT));
  }

  @Test
  public void testTraceAttributesAcrossEbgpExportAndImport() throws IOException {
    SimulationSnapshot snap =
        simulate(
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
        simulate(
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
    return simulate(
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
