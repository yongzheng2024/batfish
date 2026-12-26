package org.batfish.minesweeper.smt;

import static org.batfish.datamodel.Configuration.DEFAULT_VRF_NAME;
import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertNull;
import static org.junit.Assert.assertSame;
import static org.junit.Assert.assertTrue;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableSet;
import com.google.common.collect.ImmutableSortedSet;
import com.microsoft.z3.BoolExpr;
import com.microsoft.z3.Context;
import com.microsoft.z3.Status;
import java.io.PrintWriter;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.Paths;
import java.util.ArrayList;
import java.util.List;
import java.util.Set;
import java.util.SortedMap;
import java.util.TreeMap;
import java.util.stream.Collectors;
import org.batfish.datamodel.AbstractRoute;
import org.batfish.datamodel.AsPath;
import org.batfish.datamodel.BgpActivePeerConfig;
import org.batfish.datamodel.BgpProcess;
import org.batfish.datamodel.Bgpv4Route;
import org.batfish.datamodel.ConcreteInterfaceAddress;
import org.batfish.datamodel.Configuration;
import org.batfish.datamodel.ConfigurationFormat;
import org.batfish.datamodel.DataPlane;
import org.batfish.datamodel.ExprAclLine;
import org.batfish.datamodel.HeaderSpace;
import org.batfish.datamodel.Ip;
import org.batfish.datamodel.IpAccessList;
import org.batfish.datamodel.IpProtocol;
import org.batfish.datamodel.IpWildcard;
import org.batfish.datamodel.NetworkConfigurations;
import org.batfish.datamodel.NetworkFactory;
import org.batfish.datamodel.Prefix;
import org.batfish.datamodel.PrefixRange;
import org.batfish.datamodel.PrefixSpace;
import org.batfish.datamodel.RoutingProtocol;
import org.batfish.datamodel.StaticRoute;
import org.batfish.datamodel.SubRange;
import org.batfish.datamodel.Vrf;
import org.batfish.datamodel.acl.MatchHeaderSpace;
import org.batfish.datamodel.acl.TrueExpr;
import org.batfish.datamodel.bgp.AddressFamilyCapabilities;
import org.batfish.datamodel.bgp.AllowRemoteAsOutMode;
import org.batfish.datamodel.bgp.Ipv4UnicastAddressFamily;
import org.batfish.datamodel.bgp.community.StandardCommunity;
import org.batfish.datamodel.ospf.OspfArea;
import org.batfish.datamodel.ospf.OspfInterfaceSettings;
import org.batfish.datamodel.ospf.OspfNetworkType;
import org.batfish.datamodel.ospf.OspfProcess;
import org.batfish.datamodel.ospf.OspfTopologyUtils;
import org.batfish.datamodel.routing_policy.RoutingPolicy;
import org.batfish.datamodel.routing_policy.expr.Conjunction;
import org.batfish.datamodel.routing_policy.expr.DestinationNetwork;
import org.batfish.datamodel.routing_policy.expr.ExplicitAs;
import org.batfish.datamodel.routing_policy.expr.ExplicitPrefixSet;
import org.batfish.datamodel.routing_policy.expr.IpNextHop;
import org.batfish.datamodel.routing_policy.expr.LiteralAsList;
import org.batfish.datamodel.routing_policy.expr.LiteralCommunity;
import org.batfish.datamodel.routing_policy.expr.LiteralLong;
import org.batfish.datamodel.routing_policy.expr.MatchCommunitySet;
import org.batfish.datamodel.routing_policy.expr.MatchPrefixSet;
import org.batfish.datamodel.routing_policy.expr.MatchProtocol;
import org.batfish.datamodel.routing_policy.expr.NextHopExpr;
import org.batfish.datamodel.routing_policy.expr.SelfNextHop;
import org.batfish.datamodel.routing_policy.statement.AddCommunity;
import org.batfish.datamodel.routing_policy.statement.If;
import org.batfish.datamodel.routing_policy.statement.PrependAsPath;
import org.batfish.datamodel.routing_policy.statement.SetMetric;
import org.batfish.datamodel.routing_policy.statement.SetNextHop;
import org.batfish.datamodel.routing_policy.statement.Statement;
import org.batfish.datamodel.routing_policy.statement.Statements;
import org.batfish.main.Batfish;
import org.batfish.main.BatfishTestUtils;
import org.batfish.minesweeper.BgpSession;
import org.batfish.minesweeper.CommunityVar;
import org.batfish.minesweeper.Graph;
import org.batfish.minesweeper.GraphEdge;
import org.batfish.minesweeper.Protocol;
import org.batfish.minesweeper.question.HeaderQuestion;
import org.junit.Rule;
import org.junit.Test;
import org.junit.rules.TemporaryFolder;

/** Differential tests: the same configured topology is evaluated by simulation and by SMT. */
public class IbgpEncodingTest {
  @Rule public TemporaryFolder folder = new TemporaryFolder();
  private final NetworkFactory _nf = new NetworkFactory();
  private static final Prefix DESTINATION = Prefix.parse("203.0.113.0/24");
  private static final Ip A = Ip.parse("10.0.0.1");
  private static final Ip B = Ip.parse("10.0.0.2");
  private static final Ip C = Ip.parse("10.0.0.3");

  private Configuration node(String name, Ip id) {
    Configuration c =
        _nf.configurationBuilder()
            .setHostname(name)
            .setConfigurationFormat(ConfigurationFormat.CISCO_IOS)
            .build();
    Vrf vrf = _nf.vrfBuilder().setOwner(c).setName(DEFAULT_VRF_NAME).build();
    _nf.bgpProcessBuilder()
        .setVrf(vrf)
        .setRouterId(id)
        .setAdminCostsToVendorDefaults(ConfigurationFormat.CISCO_IOS)
        .build();
    iface(c, "Loopback0", id + "/32");
    return c;
  }

  private void iface(Configuration c, String name, String address) {
    _nf.interfaceBuilder()
        .setOwner(c)
        .setVrf(c.getDefaultVrf())
        .setName(name)
        .setAddress(ConcreteInterfaceAddress.parse(address))
        .build();
  }

  private void route(Configuration c, Ip target, String nextHop) {
    c.getDefaultVrf()
        .setStaticRoutes(
            ImmutableSortedSet.<StaticRoute>naturalOrder()
                .addAll(c.getDefaultVrf().getStaticRoutes())
                .add(
                    StaticRoute.testBuilder()
                        .setNetwork(target.toPrefix())
                        .setAdministrativeCost(1)
                        .setNextHopIp(Ip.parse(nextHop))
                        .build())
                .build());
  }

  private void peer(
      Configuration local, Ip localIp, Ip remoteIp, boolean client, NextHopExpr nextHop) {
    List<Statement> accept = new ArrayList<>();
    if (nextHop != null) {
      // Nest the update inside a policy branch to exercise SSA joins as well as transfer defaults.
      accept.add(new SetNextHop(nextHop));
    }
    accept.add(Statements.ExitAccept.toStaticStatement());
    RoutingPolicy policy =
        _nf.routingPolicyBuilder()
            .setOwner(local)
            .setStatements(
                ImmutableList.of(
                    new If(
                        new Conjunction(
                            ImmutableList.of(
                                new MatchProtocol(
                                    RoutingProtocol.STATIC,
                                    RoutingProtocol.BGP,
                                    RoutingProtocol.IBGP),
                                new MatchPrefixSet(
                                    DestinationNetwork.instance(),
                                    new ExplicitPrefixSet(
                                        new PrefixSpace(PrefixRange.fromPrefix(DESTINATION)))))),
                        accept),
                    Statements.ExitReject.toStaticStatement()))
            .build();
    _nf.bgpNeighborBuilder()
        .setBgpProcess(local.getDefaultVrf().getBgpProcess())
        .setLocalAs(local.getHostname().equals("external") ? 65100L : 65000L)
        .setRemoteAs(remoteIp.equals(Ip.parse("192.0.2.2")) ? 65100L : 65000L)
        .setLocalIp(localIp)
        .setPeerAddress(remoteIp)
        .setClusterId(local.getDefaultVrf().getBgpProcess().getRouterId().asLong())
        .setIpv4UnicastAddressFamily(
            Ipv4UnicastAddressFamily.builder()
                .setRouteReflectorClient(client)
                .setExportPolicy(policy.getName())
                .build())
        .build();
  }

  /** Overlay A--B--C; underlay is a triangle, so C can resolve A without forwarding via RR B. */
  private SortedMap<String, Configuration> network(
      boolean fromClient, boolean toClient, NextHopExpr rrNextHop) {
    Configuration a = node("a", A);
    Configuration b = node("b", B);
    Configuration c = node("c", C);
    iface(a, "ab", "10.1.0.1/30");
    iface(b, "ba", "10.1.0.2/30");
    iface(b, "bc", "10.1.0.5/30");
    iface(c, "cb", "10.1.0.6/30");
    iface(a, "ac", "10.1.0.9/30");
    iface(c, "ca", "10.1.0.10/30");
    Configuration external = node("external", Ip.parse("10.0.0.4"));
    iface(a, "external", "192.0.2.1/30");
    iface(external, "a", "192.0.2.2/30");
    iface(external, "destination", "198.18.0.1/24");
    route(a, B, "10.1.0.2");
    route(a, C, "10.1.0.10");
    route(b, A, "10.1.0.1");
    route(b, C, "10.1.0.6");
    route(c, A, "10.1.0.9");
    route(c, B, "10.1.0.5");
    external
        .getDefaultVrf()
        .setStaticRoutes(
            ImmutableSortedSet.<StaticRoute>naturalOrder()
                .add(
                    StaticRoute.testBuilder()
                        .setNetwork(DESTINATION)
                        .setAdministrativeCost(1)
                        .setNextHopInterface("destination")
                        .build())
                .build());
    peer(external, Ip.parse("192.0.2.2"), Ip.parse("192.0.2.1"), false, null);
    peer(a, Ip.parse("192.0.2.1"), Ip.parse("192.0.2.2"), false, null);
    peer(a, A, B, false, SelfNextHop.getInstance());
    peer(b, B, A, fromClient, null);
    peer(b, B, C, toClient, rrNextHop);
    peer(c, C, B, false, null);
    SortedMap<String, Configuration> configs = new TreeMap<>();
    configs.put("a", a);
    configs.put("b", b);
    configs.put("c", c);
    configs.put("external", external);
    return configs;
  }

  private Encoder encode(Batfish batfish) throws Exception {
    return encode(batfish, false);
  }

  private Encoder encode(Batfish batfish, boolean failAb) throws Exception {
    Graph graph = new Graph(batfish, batfish.getSnapshot());
    HeaderQuestion question = new HeaderQuestion();
    question.setDstIps(ImmutableSet.of(IpWildcard.create(Ip.parse("203.0.113.9"))));
    question.setFailures(failAb ? 1 : 0);
    Encoder encoder = new Encoder(graph, question, folder.newFolder().toPath());
    encoder.computeEncoding();
    if (failAb) {
      encoder
          .getSolver()
          .add(
              encoder
                  .getCtx()
                  .mkEq(
                      encoder.getSymbolicFailures().getFailedInternalLinks().get("a", "b"),
                      encoder.getCtx().mkInt(1)));
    }
    assertEquals(
        "Encoding must admit a stable state", Status.SATISFIABLE, encoder.getSolver().check());
    return encoder;
  }

  @Test
  public void mixedRibUsesMedInsteadOfShorterAsPath() throws Exception {
    checkMixedRib(40, RoutingProtocol.STATIC);
  }

  @Test
  public void mixedRibPropagatesBgpOverBothIgps() throws Exception {
    checkMixedRib(2, RoutingProtocol.BGP);
  }

  @Test
  public void mixedRibConnectedWinsAndStartsAnEmptyPath() throws Exception {
    checkMixedRib(2, RoutingProtocol.CONNECTED);
  }

  /** A learns a length-3 eBGP route and has an equal-AD static route with metric 9. */
  private void checkMixedRib(int med, RoutingProtocol expected) throws Exception {
    SortedMap<String, Configuration> configs = network(true, true, null);
    configureOspfUnderlay(configs);
    configureIsisUnderlay(configs);
    Configuration a = configs.get("a");
    if (expected == RoutingProtocol.CONNECTED) {
      iface(a, "stub", "203.0.113.1/24");
      String export =
          a.getDefaultVrf()
              .getBgpProcess()
              .getActiveNeighbors()
              .get(B.toPrefix())
              .getIpv4UnicastAddressFamily()
              .getExportPolicy();
      a.getRoutingPolicies()
          .get(export)
          .setStatements(
              ImmutableList.of(
                  new If(
                      new MatchProtocol(RoutingProtocol.CONNECTED),
                      ImmutableList.of(
                          new SetNextHop(SelfNextHop.getInstance()),
                          Statements.ExitAccept.toStaticStatement())),
                  Statements.ExitReject.toStaticStatement()));
    }
    a.getDefaultVrf()
        .setStaticRoutes(
            ImmutableSortedSet.of(
                StaticRoute.testBuilder()
                    .setNetwork(DESTINATION)
                    .setAdministrativeCost(20)
                    .setMetric(9)
                    .setNextHopInterface("ac")
                    .build()));
    Configuration external = configs.get("external");
    external
        .getDefaultVrf()
        .setStaticRoutes(
            ImmutableSortedSet.of(
                StaticRoute.testBuilder()
                    .setNetwork(DESTINATION)
                    .setAdministrativeCost(1)
                    .setMetric(93)
                    .setNextHopInterface("destination")
                    .build()));
    String policy =
        external
            .getDefaultVrf()
            .getBgpProcess()
            .getActiveNeighbors()
            .get(Ip.parse("192.0.2.1").toPrefix())
            .getIpv4UnicastAddressFamily()
            .getExportPolicy();
    external
        .getRoutingPolicies()
        .get(policy)
        .setStatements(
            ImmutableList.of(
                new If(
                    new MatchProtocol(RoutingProtocol.STATIC),
                    ImmutableList.of(
                        new SetMetric(new LiteralLong(med)),
                        new PrependAsPath(
                            new LiteralAsList(
                                ImmutableList.of(new ExplicitAs(65101), new ExplicitAs(65101)))),
                        Statements.ExitAccept.toStaticStatement())),
                Statements.ExitReject.toStaticStatement()));

    Batfish bf = BatfishTestUtils.getBatfish(configs, folder);
    bf.computeDataPlane(bf.getSnapshot());
    DataPlane dp = bf.loadDataPlane(bf.getSnapshot());
    AbstractRoute installed =
        dp.getRibs().get("a").get(DEFAULT_VRF_NAME).getRoutes().stream()
            .filter(r -> r.getNetwork().equals(DESTINATION))
            .findFirst()
            .get()
            .getAbstractRoute();
    assertEquals(expected, installed.getProtocol());
    Bgpv4Route concrete =
        dp.getBgpRoutes().get("a", DEFAULT_VRF_NAME).stream()
            .filter(r -> r.getNetwork().equals(DESTINATION))
            .findFirst()
            .get();
    assertEquals(3, concrete.getAsPath().length());
    assertEquals(med, concrete.getMetric().longValue());

    Encoder e = encode(bf);
    try {
      EncoderSlice slice = e.getMainSlice();
      SymbolicRouteBV best = slice.getSymbolicDecisions().getBestNeighbor().get("a");
      SymbolicRouteBV bgp = slice.getBestNeighborPerProtocol("a", Protocol.BGP);
      SymbolicRouteBV ospf = slice.getBestNeighborPerProtocol("a", Protocol.OSPF);
      SymbolicRouteBV isis = slice.getBestNeighborPerProtocol("a", Protocol.ISIS_L2);
      assertSame(bgp.getMetricSlot(), bgp.getAsPathLength());
      assertSame(bgp.getMed(), bgp.getRibMetric());
      assertSame(ospf.getMetricSlot(), ospf.getOspfCost());
      assertSame(isis.getMetricSlot(), isis.getIsisMetric());
      assertNull(ospf.getMed());
      assertNull(isis.getAsPathLength());
      must(e, bgp.getPermitted());
      must(e, e.getCtx().mkEq(bgp.getAsPathLength(), e.getCtx().mkInt(3)));
      must(e, e.getCtx().mkEq(bgp.getMed(), e.getCtx().mkInt(med)));
      must(e, best.getProtocolHistory().checkIfValue(Protocol.fromRoutingProtocol(expected)));
      must(e, e.getCtx().mkEq(best.getRibMetric(), e.getCtx().mkInt(installed.getMetric())));
      must(e, e.getCtx().mkEq(best.getOspfCost(), e.getCtx().mkInt(0)));
      must(
          e,
          e.getCtx()
              .mkEq(
                  best.getAsPathLength(),
                  e.getCtx().mkInt(expected == RoutingProtocol.BGP ? 3 : 0)));

      // A exports its main RIB to B. C learns the same path through reflection.
      // Redistributed routes start with an empty path and use the installed metric as MED.
      Bgpv4Route reflected =
          dp.getBgpRoutes().get("c", DEFAULT_VRF_NAME).stream()
              .filter(r -> r.getNetwork().equals(DESTINATION))
              .findFirst()
              .get();
      assertEquals(expected == RoutingProtocol.BGP ? 3 : 0, reflected.getAsPath().length());
      assertEquals(installed.getMetric(), reflected.getMetric());
      SymbolicRouteBV received = slice.getBestNeighborPerProtocol("c", Protocol.BGP);
      must(e, received.getPermitted());
      must(
          e,
          e.getCtx()
              .mkEq(received.getAsPathLength(), e.getCtx().mkInt(reflected.getAsPath().length())));
      must(e, e.getCtx().mkEq(received.getMed(), e.getCtx().mkInt(reflected.getMetric())));
      must(e, e.getCtx().mkEq(received.getNextHopIgpCost(), e.getCtx().mkInt(7)));
    } finally {
      e.getCtx().close();
    }
  }

  @Test
  public void unmatchedNeighborDoesNotAllocateAnUnderlayButPolicyLiteralDoes() throws Exception {
    SortedMap<String, Configuration> configs = network(true, true, null);
    Ip unmatched = Ip.parse("203.0.120.99");
    Ip policyNextHop = Ip.parse("203.0.121.99");
    peer(configs.get("c"), C, unmatched, false, null);
    _nf.routingPolicyBuilder()
        .setOwner(configs.get("c"))
        .setStatements(
            ImmutableList.of(new SetNextHop(new IpNextHop(ImmutableList.of(policyNextHop)))))
        .build();
    Batfish batfish = BatfishTestUtils.getBatfish(configs, folder);
    Encoder encoder = encode(batfish);
    try {
      assertFalse(encoder.getNextHopSlices().containsKey(unmatched));
      assertTrue(
          encoder
              .getNextHopSlices()
              .keySet()
              .containsAll(ImmutableSet.of(A, B, C, Ip.parse("192.0.2.2"), policyNextHop)));
    } finally {
      encoder.getCtx().close();
    }
  }

  /** Export an actual simulation/SMT pair for the Python integration test when requested. */
  @Test
  public void testSpecLensExport() throws Exception {
    exportSpecLens(true, false);
  }

  @Test
  public void testSpecLensExportWithoutIbgp() throws Exception {
    exportSpecLens(false, false);
  }

  @Test
  public void testSpecLensExportOspfUnderlay() throws Exception {
    exportSpecLens(true, true);
  }

  private void exportSpecLens(boolean overlay, boolean ospfUnderlay) throws Exception {
    exportSpecLens(overlay, ospfUnderlay, false);
  }

  @Test
  public void exportIsisUnderlayForSpecLens() throws Exception {
    exportSpecLens(true, false, true);
  }

  private void exportSpecLens(boolean overlay, boolean ospfUnderlay, boolean isisUnderlay)
      throws Exception {
    SortedMap<String, Configuration> configs = network(true, false, null);
    if (ospfUnderlay) {
      configureOspfUnderlay(configs);
    }
    if (isisUnderlay) {
      configureIsisUnderlay(configs);
    }
    if (!overlay) {
      configs.remove("b");
      configs.remove("c");
      configs
          .get("a")
          .getDefaultVrf()
          .getBgpProcess()
          .getActiveNeighbors()
          .values()
          .removeIf(peer -> peer.getPeerAddress().equals(B));
    }
    Batfish batfish = BatfishTestUtils.getBatfish(configs, folder);
    String exportDir = System.getenv("SPECLENS_TEST_EXPORT_DIR");
    Path output = exportDir == null ? folder.newFolder().toPath() : Paths.get(exportDir);
    if (!overlay) {
      output = output.resolve("legacy");
    } else if (isisUnderlay) {
      output = output.resolve("isis");
    } else if (ospfUnderlay) {
      output = output.resolve("ospf");
    }
    Files.createDirectories(output);
    try (PrintWriter bgp = new PrintWriter(output.resolve("0_sim_bgp_routes.txt").toFile());
        PrintWriter ospf = new PrintWriter(output.resolve("0_sim_ospf_routes.txt").toFile());
        PrintWriter rib = new PrintWriter(output.resolve("0_sim_data_plane.txt").toFile())) {
      batfish.computeDataPlane(batfish.getSnapshot(), bgp, ospf);
      DataPlane dataplane = batfish.loadDataPlane(batfish.getSnapshot());
      rib.println("Node VRF Network Protocol NextHopIP NextHopInterface NextHop Metric AD Tag");
      for (String node : configs.keySet()) {
        for (AbstractRoute route :
            dataplane.getRibs().get(node).get(DEFAULT_VRF_NAME).getRoutes()) {
          if (!route.getNetwork().equals(DESTINATION)) {
            continue;
          }
          String peer =
              configs.values().stream()
                  .filter(
                      c ->
                          c.getAllInterfaces().values().stream()
                              .anyMatch(
                                  iface ->
                                      iface.getAllConcreteAddresses().stream()
                                          .anyMatch(
                                              address ->
                                                  address.getIp().equals(route.getNextHopIp()))))
                  .map(Configuration::getHostname)
                  .findFirst()
                  .orElse("null");
          rib.printf(
              "%s default %s %s %s %s %s %s %s -%n",
              node,
              route.getNetwork(),
              route.getProtocol(),
              route.getNextHopIp(),
              route.getNextHopInterface(),
              peer,
              route.getMetric(),
              route.getAdministrativeCost());
        }
      }
    }
    HeaderQuestion question = new HeaderQuestion();
    question.setDstIps(ImmutableSet.of(IpWildcard.create(Ip.parse("203.0.113.9"))));
    Encoder encoder = new Encoder(new Graph(batfish, batfish.getSnapshot()), question, output);
    encoder.computeEncoding();
    try {
      String peers =
          new String(
              Files.readAllBytes(output.resolve("0_sim_bgp_peers.txt")), StandardCharsets.UTF_8);
      assertEquals(overlay, peers.contains("c,BGP-SESSION-10.0.0.3-10.0.0.2 (65000)"));
      String attrs =
          new String(
              Files.readAllBytes(output.resolve("0_smt_overall_attributes.txt")),
              StandardCharsets.UTF_8);
      assertEquals(overlay, attrs.contains("_nextHop|"));
      assertEquals(overlay, attrs.contains("SLICE-MAIN_"));
      assertFalse(attrs.contains("NEXTHOP-"));
      BoolExpr reachable =
          new PropertyAdder(encoder.getMainSlice())
              .instrumentReachability("external")
              .get(overlay ? "c" : "a");
      BoolExpr property = encoder.getCtx().mkNot(reachable);
      encoder.getSolver().add(property);
      Files.write(
          output.resolve("smt_encoding.smt2"),
          encoder.getSolver().toString().getBytes(StandardCharsets.UTF_8));
      Files.write(
          output.resolve("0_smt_property.txt"),
          property.toString().getBytes(StandardCharsets.UTF_8));
      Files.write(
          output.resolve("0_smt_property_variables.txt"),
          reachable.toString().getBytes(StandardCharsets.UTF_8));
    } finally {
      encoder.getCtx().close();
    }
  }

  /** Assert a property in all solutions, not just the first arbitrary model. */
  private void must(Encoder e, BoolExpr property) {
    e.getSolver().push();
    e.getSolver().add(e.getCtx().mkNot(property));
    assertEquals(Status.UNSATISFIABLE, e.getSolver().check());
    e.getSolver().pop();
  }

  @Test
  public void verifyUsesActualSolverStatus() throws Exception {
    Batfish batfish = BatfishTestUtils.getBatfish(network(true, false, null), folder);
    Encoder encoder = encode(batfish);
    try {
      // A satisfiable counterexample query must never be reported as verified.
      assertFalse(encoder.verify().getFirst().isVerified());
      encoder.getSolver().add(encoder.getCtx().mkFalse());
      assertTrue(encoder.verify().getFirst().isVerified());
    } finally {
      encoder.getCtx().close();
    }
  }

  private void compareCommunityExport(boolean sendCommunity, boolean addInPolicy) throws Exception {
    SortedMap<String, Configuration> configs = network(true, false, null);
    StandardCommunity incoming = StandardCommunity.of(65000, 1);
    StandardCommunity added = StandardCommunity.of(65000, 2);
    Configuration external = configs.get("external");
    String sourcePolicyName =
        external
            .getDefaultVrf()
            .getBgpProcess()
            .getActiveNeighbors()
            .get(Ip.parse("192.0.2.1").toPrefix())
            .getIpv4UnicastAddressFamily()
            .getExportPolicy();
    RoutingPolicy sourcePolicy = external.getRoutingPolicies().get(sourcePolicyName);
    sourcePolicy.setStatements(
        ImmutableList.<Statement>builder()
            .add(new AddCommunity(new LiteralCommunity(incoming)))
            .addAll(sourcePolicy.getStatements())
            .build());

    Configuration a = configs.get("a");
    BgpActivePeerConfig peer =
        a.getDefaultVrf().getBgpProcess().getActiveNeighbors().get(B.toPrefix());
    String policyName = peer.getIpv4UnicastAddressFamily().getExportPolicy();
    List<Statement> accept = new ArrayList<>();
    accept.add(new SetNextHop(SelfNextHop.getInstance()));
    if (addInPolicy) {
      accept.add(new AddCommunity(new LiteralCommunity(added)));
    }
    accept.add(Statements.ExitAccept.toStaticStatement());
    a.getRoutingPolicies()
        .get(policyName)
        .setStatements(
            ImmutableList.of(
                new If(new MatchCommunitySet(new LiteralCommunity(incoming)), accept),
                Statements.ExitReject.toStaticStatement()));
    _nf.bgpNeighborBuilder()
        .setBgpProcess(a.getDefaultVrf().getBgpProcess())
        .setLocalAs(65000L)
        .setRemoteAs(65000L)
        .setLocalIp(A)
        .setPeerAddress(B)
        .setClusterId(A.asLong())
        .setIpv4UnicastAddressFamily(
            Ipv4UnicastAddressFamily.builder()
                .setExportPolicy(policyName)
                .setAddressFamilyCapabilities(
                    AddressFamilyCapabilities.builder().setSendCommunity(sendCommunity).build())
                .build())
        .build();
    Set<StandardCommunity> expected = new java.util.HashSet<>();
    if (sendCommunity) {
      expected.add(incoming);
    }
    if (addInPolicy) {
      expected.add(added);
    }
    Batfish batfish = BatfishTestUtils.getBatfish(configs, folder);
    batfish.computeDataPlane(batfish.getSnapshot());
    Set<Bgpv4Route> routes =
        batfish
            .loadDataPlane(batfish.getSnapshot())
            .getBgpRoutes()
            .get("b", DEFAULT_VRF_NAME)
            .stream()
            .filter(r -> r.getNetwork().equals(DESTINATION))
            .collect(Collectors.toSet());
    assertEquals(1, routes.size());
    assertEquals(expected, routes.iterator().next().getCommunities().getCommunities());
    Encoder encoder = encode(batfish);
    try {
      SymbolicRouteBV route = encoder.getMainSlice().getBestNeighborPerProtocol("b", Protocol.BGP);
      must(encoder, route.getPermitted());
      must(
          encoder,
          encoder
              .getCtx()
              .mkEq(
                  route.getCommunitiesBitVec(),
                  SymbolicRouteBV.communitiesMask(
                      encoder.getCtx(),
                      encoder.getGraph().getAllCommunitiesIndex(),
                      expected.stream().map(CommunityVar::from).collect(Collectors.toSet()))));
    } finally {
      encoder.getCtx().close();
    }
  }

  @Test
  public void exportWithoutSendCommunityStillMatchesInput() throws Exception {
    compareCommunityExport(false, false);
  }

  @Test
  public void exportWithSendCommunityPreservesInput() throws Exception {
    compareCommunityExport(true, false);
  }

  @Test
  public void exportPolicyCanAddAfterCommunityFiltering() throws Exception {
    compareCommunityExport(false, true);
  }

  private void compare(
      boolean fromClient,
      boolean toClient,
      NextHopExpr rewrite,
      Ip expectedNextHop,
      String expectedInterface)
      throws Exception {
    compare(network(fromClient, toClient, rewrite), expectedNextHop, expectedInterface);
  }

  private void compare(
      SortedMap<String, Configuration> configs, Ip expectedNextHop, String expectedInterface)
      throws Exception {
    Batfish batfish = BatfishTestUtils.getBatfish(configs, folder);
    batfish.computeDataPlane(batfish.getSnapshot());
    Set<Bgpv4Route> simulated =
        batfish
            .loadDataPlane(batfish.getSnapshot())
            .getBgpRoutes()
            .get("c", DEFAULT_VRF_NAME)
            .stream()
            .filter(r -> r.getNetwork().equals(DESTINATION))
            .collect(Collectors.toSet());
    assertEquals(expectedNextHop == null ? 0 : 1, simulated.size());
    if (expectedNextHop != null) {
      assertEquals(expectedNextHop, simulated.iterator().next().getNextHopIp());
    }
    Encoder e = encode(batfish);
    try {
      EncoderSlice slice = e.getMainSlice();
      SymbolicRouteBV route = slice.getBestNeighborPerProtocol("c", Protocol.BGP);
      must(
          e,
          expectedNextHop == null ? e.getCtx().mkNot(route.getPermitted()) : route.getPermitted());
      if (expectedNextHop != null) {
        must(
            e,
            e.getCtx()
                .mkEq(
                    route.getBgpState().getNextHop(),
                    e.getCtx().mkBV(expectedNextHop.asLong(), 32)));
        Bgpv4Route concrete = simulated.iterator().next();
        must(
            e,
            e.getCtx()
                .mkEq(route.getAsPathLength(), e.getCtx().mkInt(concrete.getAsPath().length())));
        must(
            e,
            e.getCtx()
                .mkEq(
                    route.getBgpState().getOriginator(),
                    e.getCtx().mkBV(concrete.getOriginatorIp().asLong(), 32)));
        must(
            e,
            e.getCtx()
                .mkEq(route.getBgpState().getClusters(), e.clusterMask(concrete.getClusterList())));
        // The IGP cost must be measured at c toward the route's NEXT_HOP.
        long igpCost =
            batfish
                .loadDataPlane(batfish.getSnapshot())
                .getRibs()
                .get("c")
                .get(DEFAULT_VRF_NAME)
                .longestPrefixMatch(expectedNextHop)
                .stream()
                .mapToLong(r -> r.getAbstractRoute().getMetric())
                .min()
                .getAsLong();
        must(e, e.getCtx().mkEq(route.getNextHopIgpCost(), e.getCtx().mkInt(igpCost)));
        for (GraphEdge edge : e.getGraph().getEdgeMap().get("c")) {
          if (!edge.isAbstract()) {
            BoolExpr forwards = slice.getSymbolicDecisions().getDataForwarding().get("c", edge);
            must(
                e,
                edge.getName().equals(expectedInterface) ? forwards : e.getCtx().mkNot(forwards));
          }
        }
      }
      for (GraphEdge edge : e.getGraph().getIbgpNeighbors().keySet()) {
        assertTrue(edge instanceof BgpSession);
        assertSame(
            e.getGraph()
                .getConfigurations()
                .get(edge.getRouter())
                .getAllInterfaces()
                .get("Loopback0"),
            edge.getStart());
        assertFalse(e.getGraph().getAllRealEdges().contains(edge));
        assertNull(slice.getSymbolicDecisions().getDataForwarding().get(edge.getRouter(), edge));
      }
    } finally {
      e.getCtx().close();
    }
  }

  @Test
  public void clientToNonClientPreservesNextHop() throws Exception {
    compare(true, false, null, A, "ca");
  }

  @Test
  public void nonClientToClientReflects() throws Exception {
    compare(false, true, null, A, "ca");
  }

  @Test
  public void nonClientToNonClientDoesNotReflect() throws Exception {
    compare(false, false, null, null, null);
  }

  @Test
  public void clientToClientReflects() throws Exception {
    compare(true, true, null, A, "ca");
  }

  @Test
  public void nextHopSelfUsesReflectorUnderlay() throws Exception {
    compare(true, false, SelfNextHop.getInstance(), B, "cb");
  }

  @Test
  public void reachableSessionDoesNotMakeUnresolvedNextHopEligible() throws Exception {
    compare(true, false, new IpNextHop(ImmutableList.of(Ip.parse("198.51.100.99"))), null, null);
  }

  @Test
  public void overlaySessionCanCrossMultipleUnderlayLinks() throws Exception {
    SortedMap<String, Configuration> configs = network(true, false, null);
    configs.get("b").getAllInterfaces().remove("bc");
    configs.get("c").getAllInterfaces().remove("cb");
    configs.get("b").getDefaultVrf().setStaticRoutes(ImmutableSortedSet.of());
    configs.get("c").getDefaultVrf().setStaticRoutes(ImmutableSortedSet.of());
    route(configs.get("b"), A, "10.1.0.1");
    route(configs.get("b"), C, "10.1.0.1");
    route(configs.get("c"), A, "10.1.0.9");
    route(configs.get("c"), B, "10.1.0.9");
    compare(configs, A, "ca");
  }

  @Test
  public void incompatibleLocalAsDoesNotEstablishOverlay() throws Exception {
    SortedMap<String, Configuration> configs = network(true, false, null);
    BgpProcess process = configs.get("c").getDefaultVrf().getBgpProcess();
    BgpActivePeerConfig old = process.getActiveNeighbors().get(B.toPrefix());
    // Both sides independently configure an iBGP peer, but belong to different ASes.
    _nf.bgpNeighborBuilder()
        .setBgpProcess(process)
        .setLocalAs(65001L)
        .setRemoteAs(65001L)
        .setLocalIp(C)
        .setPeerAddress(B)
        .setClusterId(C.asLong())
        .setIpv4UnicastAddressFamily(old.getIpv4UnicastAddressFamily())
        .build();
    compare(configs, null, null);
  }

  @Test
  public void missingIpv4AddressFamilyDoesNotEstablishOverlay() throws Exception {
    SortedMap<String, Configuration> configs = network(true, false, null);
    _nf.bgpNeighborBuilder()
        .setBgpProcess(configs.get("c").getDefaultVrf().getBgpProcess())
        .setLocalAs(65000L)
        .setRemoteAs(65000L)
        .setLocalIp(C)
        .setPeerAddress(B)
        .setIpv4UnicastAddressFamily(null)
        .build();
    compare(configs, null, null);
  }

  @Test
  public void oneWaySessionReachabilityDoesNotEstablishOverlay() throws Exception {
    SortedMap<String, Configuration> configs = network(true, false, null);
    configs.get("c").getDefaultVrf().setStaticRoutes(ImmutableSortedSet.of());
    route(configs.get("c"), A, "10.1.0.9");
    compare(configs, null, null);
  }

  @Test
  public void sharedEbgpExportRequiresMatchingCommunityFilters() {
    Configuration router = node("a", A);
    addExternalPeer(router, B, true, false);
    addExternalPeer(router, C, true, false);
    assertTrue(Optimizations.canShareBgpExport(router));

    addExternalPeer(router, C, false, false);
    assertFalse(Optimizations.canShareBgpExport(router));

    addExternalPeer(router, C, true, true);
    assertFalse(Optimizations.canShareBgpExport(router));
  }

  private void addExternalPeer(Configuration router, Ip ip, boolean standard, boolean extended) {
    _nf.bgpNeighborBuilder()
        .setBgpProcess(router.getDefaultVrf().getBgpProcess())
        .setLocalAs(65000L)
        .setRemoteAs(65100L)
        .setLocalIp(A)
        .setPeerAddress(ip)
        .setIpv4UnicastAddressFamily(
            Ipv4UnicastAddressFamily.builder()
                .setAddressFamilyCapabilities(
                    AddressFamilyCapabilities.builder()
                        .setAllowRemoteAsOut(AllowRemoteAsOutMode.ALWAYS)
                        .setSendCommunity(standard)
                        .setSendExtendedCommunity(extended)
                        .build())
                .build())
        .build();
  }

  private void configureAsChecks(
      Configuration router, Ip neighbor, boolean allowIn, AllowRemoteAsOutMode allowOut) {
    BgpProcess process = router.getDefaultVrf().getBgpProcess();
    BgpActivePeerConfig old = process.getActiveNeighbors().get(neighbor.toPrefix());
    Ipv4UnicastAddressFamily af = old.getIpv4UnicastAddressFamily();
    _nf.bgpNeighborBuilder()
        .setBgpProcess(process)
        .setLocalAs(old.getLocalAs())
        .setRemoteAs(old.getRemoteAsns().singletonValue())
        .setLocalIp(old.getLocalIp())
        .setPeerAddress(neighbor)
        .setClusterId(old.getClusterId())
        .setIpv4UnicastAddressFamily(
            Ipv4UnicastAddressFamily.builder()
                .setExportPolicy(af.getExportPolicy())
                .setRouteReflectorClient(af.getRouteReflectorClient())
                .setAddressFamilyCapabilities(
                    AddressFamilyCapabilities.builder()
                        .setAllowLocalAsIn(allowIn)
                        .setAllowRemoteAsOut(allowOut)
                        .build())
                .build())
        .build();
  }

  @Test
  public void ebgpRejectsLocalAsInsidePath() throws Exception {
    checkLocalAsIn(0);
  }

  @Test
  public void ibgpRechecksLocalAsAfterEbgpException() throws Exception {
    checkLocalAsIn(1);
  }

  @Test
  public void reflectedPathRetainsLocalAsAndRepetitions() throws Exception {
    checkLocalAsIn(3);
  }

  /** External advertises [65100, 42, 65000, 65000]. Each receiver needs its own exception. */
  private void checkLocalAsIn(int exceptions) throws Exception {
    SortedMap<String, Configuration> configs = network(true, true, null);
    Configuration external = configs.get("external");
    String policy =
        external
            .getDefaultVrf()
            .getBgpProcess()
            .getActiveNeighbors()
            .get(Ip.parse("192.0.2.1").toPrefix())
            .getIpv4UnicastAddressFamily()
            .getExportPolicy();
    external
        .getRoutingPolicies()
        .get(policy)
        .setStatements(
            ImmutableList.of(
                new If(
                    new MatchProtocol(RoutingProtocol.STATIC),
                    ImmutableList.of(
                        new PrependAsPath(
                            new LiteralAsList(
                                ImmutableList.of(
                                    new ExplicitAs(42),
                                    new ExplicitAs(65000),
                                    new ExplicitAs(65000)))),
                        Statements.ExitAccept.toStaticStatement())),
                Statements.ExitReject.toStaticStatement()));
    List<String> nodes = ImmutableList.of("a", "b", "c");
    List<Ip> peers = ImmutableList.of(Ip.parse("192.0.2.2"), A, B);
    for (int i = 0; i < exceptions; i++) {
      configureAsChecks(configs.get(nodes.get(i)), peers.get(i), true, AllowRemoteAsOutMode.NEVER);
    }
    Batfish bf = BatfishTestUtils.getBatfish(configs, folder);
    bf.computeDataPlane(bf.getSnapshot());
    DataPlane dp = bf.loadDataPlane(bf.getSnapshot());
    Encoder encoder = encode(bf);
    try {
      for (int i = 0; i < nodes.size(); i++) {
        String node = nodes.get(i);
        Set<Bgpv4Route> routes =
            dp.getBgpRoutes().get(node, DEFAULT_VRF_NAME).stream()
                .filter(r -> r.getNetwork().equals(DESTINATION))
                .collect(Collectors.toSet());
        assertEquals(node, i < exceptions ? 1 : 0, routes.size());
        SymbolicRouteBV bgp = encoder.getMainSlice().getBestNeighborPerProtocol(node, Protocol.BGP);
        assertNull(bgp.getFirstAs());
        if (routes.isEmpty()) {
          must(encoder, encoder.getCtx().mkNot(bgp.getPermitted()));
        } else {
          assertEquals(4, routes.iterator().next().getAsPath().length());
          must(encoder, bgp.getPermitted());
          must(encoder, encoder.getCtx().mkEq(bgp.getAsPathLength(), encoder.getCtx().mkInt(4)));
          must(encoder, encoder.getCtx().mkEq(bgp.getAsPathMembers(), encoder.getCtx().mkBV(3, 2)));
        }
      }
    } finally {
      encoder.getCtx().close();
    }
  }

  @Test
  public void externalPathHasConsistentLengthMembershipAndFirstAs() throws Exception {
    SortedMap<String, Configuration> configs = network(true, true, null);
    configureAsChecks(
        configs.get("a"), Ip.parse("192.0.2.2"), false, AllowRemoteAsOutMode.EXCEPT_FIRST);
    Encoder encoder = encode(BatfishTestUtils.getBatfish(configs, folder));
    Context ctx = encoder.getCtx();
    try {
      AsPathLayout layout = encoder.getAsPathLayout();
      // A length-one sequence cannot include two ASNs, or omit its own leading AS.
      must(encoder, ctx.mkNot(layout.validInput(ctx, ctx.mkInt(1), ctx.mkBV(3, 2), null)));
      must(
          encoder,
          ctx.mkNot(layout.validInput(ctx, ctx.mkInt(2), ctx.mkBV(2, 2), ctx.mkBV(65000, 32))));
      must(
          encoder,
          ctx.mkNot(layout.validInput(ctx, ctx.mkInt(1), ctx.mkBV(2, 2), ctx.mkBV(42, 32))));
      must(encoder, layout.validInput(ctx, ctx.mkInt(2), ctx.mkBV(2, 2), ctx.mkBV(42, 32)));
      SymbolicRouteBV input =
          encoder.getMainSlice().getBestNeighborPerProtocol("a", Protocol.BGP).copy();
      input.setFirstAs(ctx.mkBV(42, 32));
      input.setAsPathMembers(ctx.mkBV(2, 2));
      assertEquals(Status.SATISFIABLE, encoder.getSolver().check());
      AsPath path = layout.witness(encoder.getSolver().getModel(), input, 3);
      assertEquals(3, path.length());
      assertTrue(path.getAsSets().get(0).containsAs(42L));
      assertTrue(path.containsAs(65100L));
      assertFalse(path.containsAs(65000L));
    } finally {
      ctx.close();
    }
  }

  @Test
  public void remoteAsOutChecksThePrePolicyPath() throws Exception {
    for (AllowRemoteAsOutMode mode : AllowRemoteAsOutMode.values()) {
      SortedMap<String, Configuration> configs = network(true, true, null);
      configureAsChecks(configs.get("a"), Ip.parse("192.0.2.2"), false, mode);
      Encoder encoder = encode(BatfishTestUtils.getBatfish(configs, folder));
      try {
        Graph graph = encoder.getMainSlice().getGraph();
        GraphEdge edge =
            graph.getEbgpNeighbors().keySet().stream()
                .filter(g -> g.getRouter().equals("a"))
                .findFirst()
                .get();
        SymbolicRouteBV route =
            encoder.getMainSlice().getBestNeighborPerProtocol("a", Protocol.BGP);
        AsPathLayout layout = encoder.getAsPathLayout();
        BoolExpr allowed = layout.exportAllowed(encoder.getCtx(), graph, edge, route);
        must(encoder, route.getPermitted());
        must(
            encoder,
            mode == AllowRemoteAsOutMode.ALWAYS ? allowed : encoder.getCtx().mkNot(allowed));
        if (mode == AllowRemoteAsOutMode.EXCEPT_FIRST) {
          // Peer AS 65100 is still in the set, but no longer leading.
          SymbolicRouteBV later = route.copy();
          later.setFirstAs(encoder.getCtx().mkBV(42, 32));
          must(encoder, layout.exportAllowed(encoder.getCtx(), graph, edge, later));
        }
      } finally {
        encoder.getCtx().close();
      }
    }
  }

  @Test
  public void rejectsOriginatorLoop() throws Exception {
    SortedMap<String, Configuration> configs = network(true, false, null);
    Vrf vrf = configs.get("c").getDefaultVrf();
    BgpProcess original = vrf.getBgpProcess();
    _nf.bgpProcessBuilder()
        .setVrf(vrf)
        .setRouterId(A)
        .setAdminCostsToVendorDefaults(ConfigurationFormat.CISCO_IOS)
        .build()
        .getActiveNeighbors()
        .putAll(original.getActiveNeighbors());
    compare(configs, null, null);
  }

  @Test
  public void rejectsClusterLoop() throws Exception {
    SortedMap<String, Configuration> configs = network(true, false, null);
    BgpProcess process = configs.get("c").getDefaultVrf().getBgpProcess();
    BgpActivePeerConfig old = process.getActiveNeighbors().get(B.toPrefix());
    _nf.bgpNeighborBuilder()
        .setBgpProcess(process)
        .setLocalAs(65000L)
        .setRemoteAs(65000L)
        .setLocalIp(C)
        .setPeerAddress(B)
        .setClusterId(B.asLong())
        .setIpv4UnicastAddressFamily(old.getIpv4UnicastAddressFamily())
        .build();
    compare(configs, null, null);
  }

  @Test
  public void igpCostResolvesNextHopAtReceiverOverOspf() throws Exception {
    SortedMap<String, Configuration> configs = network(true, false, null);
    configureOspfUnderlay(configs);
    compare(configs, A, "ca");
  }

  @Test
  public void igpCostResolvesNextHopAtReceiverOverIsis() throws Exception {
    SortedMap<String, Configuration> configs = network(true, false, null);
    configureIsisUnderlay(configs);
    compare(configs, A, "ca");
  }

  private void configureIsisUnderlay(SortedMap<String, Configuration> configs) {
    int id = 1;
    for (String router : ImmutableList.of("a", "b", "c")) {
      Configuration c = configs.get(router);
      c.getDefaultVrf().setStaticRoutes(ImmutableSortedSet.of());
      org.batfish.datamodel.isis.IsisProcess.builder()
          .setVrf(c.getDefaultVrf())
          .setNetAddress(
              new org.batfish.datamodel.IsoAddress(
                  String.format("49.0001.0000.0000.%04d.00", id++)))
          .setLevel2(
              org.batfish.datamodel.isis.IsisLevelSettings.builder()
                  .setWideMetricsOnly(true)
                  .build())
          .build();
      c.getAllInterfaces()
          .values()
          .forEach(
              iface -> {
                if (iface.getName().equals("external")) {
                  return;
                }
                String name = iface.getName();
                long cost =
                    name.equals("ac") || name.equals("ca")
                        ? 7
                        : name.equals("ab") || name.equals("ba") ? 3 : 11;
                iface.setIsis(
                    org.batfish.datamodel.isis.IsisInterfaceSettings.builder()
                        .setPointToPoint(true)
                        .setLevel2(
                            org.batfish.datamodel.isis.IsisInterfaceLevelSettings.builder()
                                .setCost(cost)
                                .setMode(
                                    name.equals("Loopback0")
                                        ? org.batfish.datamodel.isis.IsisInterfaceMode.PASSIVE
                                        : org.batfish.datamodel.isis.IsisInterfaceMode.ACTIVE)
                                .build())
                        .build());
              });
    }
  }

  private void configureOspfUnderlay(SortedMap<String, Configuration> configs) {
    for (String router : ImmutableList.of("a", "b", "c")) {
      Configuration c = configs.get(router);
      c.getDefaultVrf().setStaticRoutes(ImmutableSortedSet.of());
      OspfProcess process =
          _nf.ospfProcessBuilder()
              .setVrf(c.getDefaultVrf())
              .setProcessId("1")
              .setReferenceBandwidth(1e8)
              .setRouterId(c.getDefaultVrf().getBgpProcess().getRouterId())
              .setExportPolicy(
                  _nf.routingPolicyBuilder()
                      .setOwner(c)
                      .setStatements(ImmutableList.of(Statements.ExitReject.toStaticStatement()))
                      .build())
              .build();
      OspfArea.Builder area = _nf.ospfAreaBuilder().setOspfProcess(process).setNumber(0L);
      c.getAllInterfaces()
          .values()
          .forEach(
              iface -> {
                if (iface.getName().equals("external")) {
                  return;
                }
                String name = iface.getName();
                int cost =
                    name.equals("Loopback0")
                        ? 0
                        : name.equals("ac") || name.equals("ca")
                            ? 7
                            : name.equals("ab") || name.equals("ba") ? 3 : 11;
                iface.setOspfSettings(
                    OspfInterfaceSettings.builder()
                        .setProcess("1")
                        .setAreaName(0L)
                        .setCost(cost)
                        .setEnabled(true)
                        .setPassive(name.equals("Loopback0"))
                        .setHelloInterval(10)
                        .setDeadInterval(40)
                        .setNetworkType(OspfNetworkType.POINT_TO_POINT)
                        .build());
                area.addInterface(name);
              });
      area.build();
    }
    OspfTopologyUtils.initNeighborConfigs(NetworkConfigurations.of(configs));
  }

  @Test
  public void underlayFailureWithdrawsOverlayLearnedRoute() throws Exception {
    SortedMap<String, Configuration> failed = network(true, false, null);
    failed.get("a").getAllInterfaces().get("ab").setActive(false);
    failed.get("b").getAllInterfaces().get("ba").setActive(false);
    Batfish simulation = BatfishTestUtils.getBatfish(failed, folder);
    simulation.computeDataPlane(simulation.getSnapshot());
    assertTrue(
        simulation
            .loadDataPlane(simulation.getSnapshot())
            .getBgpRoutes()
            .get("c", DEFAULT_VRF_NAME)
            .stream()
            .noneMatch(r -> r.getNetwork().equals(DESTINATION)));
    Batfish intact = BatfishTestUtils.getBatfish(network(true, false, null), folder);
    Encoder e = encode(intact, true);
    try {
      must(
          e,
          e.getCtx()
              .mkNot(
                  e.getMainSlice().getBestNeighborPerProtocol("c", Protocol.BGP).getPermitted()));
      for (GraphEdge session : e.getGraph().getIbgpNeighbors().keySet()) {
        assertEquals(e.getCtx().mkInt(0), e.getSymbolicFailures().getFailedVariable(session));
      }
    } finally {
      e.getCtx().close();
    }
  }

  @Test
  public void eitherPeerCanInitiateSessionThroughAcl() throws Exception {
    SortedMap<String, Configuration> configs = network(true, false, null);
    Configuration b = configs.get("b");
    IpAccessList acl =
        IpAccessList.builder()
            .setOwner(b)
            .setName("deny-b-initiated-syn")
            .setLines(
                ImmutableList.of(
                    ExprAclLine.rejecting(
                        new MatchHeaderSpace(
                            HeaderSpace.builder()
                                .setIpProtocols(ImmutableList.of(IpProtocol.TCP))
                                .setDstPorts(ImmutableList.of(SubRange.singleton(179)))
                                .build())),
                    ExprAclLine.accepting(TrueExpr.INSTANCE)))
            .build();
    b.getAllInterfaces().get("bc").setOutgoingFilter(acl);
    compare(configs, A, "ca");
  }
}
