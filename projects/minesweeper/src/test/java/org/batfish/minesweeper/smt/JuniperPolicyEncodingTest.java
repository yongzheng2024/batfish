package org.batfish.minesweeper.smt;

import static org.batfish.datamodel.Configuration.DEFAULT_VRF_NAME;
import static org.junit.Assert.assertEquals;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableSet;
import com.google.common.collect.ImmutableSortedMap;
import com.google.common.collect.ImmutableSortedSet;
import com.microsoft.z3.Status;
import java.util.Set;
import java.util.stream.Collectors;
import org.batfish.datamodel.Bgpv4Route;
import org.batfish.datamodel.ConcreteInterfaceAddress;
import org.batfish.datamodel.Configuration;
import org.batfish.datamodel.ConfigurationFormat;
import org.batfish.datamodel.Ip;
import org.batfish.datamodel.IpWildcard;
import org.batfish.datamodel.NetworkFactory;
import org.batfish.datamodel.Prefix;
import org.batfish.datamodel.PrefixRange;
import org.batfish.datamodel.PrefixSpace;
import org.batfish.datamodel.RoutingProtocol;
import org.batfish.datamodel.StaticRoute;
import org.batfish.datamodel.Vrf;
import org.batfish.datamodel.bgp.Ipv4UnicastAddressFamily;
import org.batfish.datamodel.bgp.community.StandardCommunity;
import org.batfish.datamodel.routing_policy.expr.BooleanExprs;
import org.batfish.datamodel.routing_policy.expr.CallExpr;
import org.batfish.datamodel.routing_policy.expr.DestinationNetwork;
import org.batfish.datamodel.routing_policy.expr.ExplicitAs;
import org.batfish.datamodel.routing_policy.expr.ExplicitPrefixSet;
import org.batfish.datamodel.routing_policy.expr.FirstMatchChain;
import org.batfish.datamodel.routing_policy.expr.LiteralAsList;
import org.batfish.datamodel.routing_policy.expr.LiteralCommunity;
import org.batfish.datamodel.routing_policy.expr.LiteralLong;
import org.batfish.datamodel.routing_policy.expr.MatchCommunitySet;
import org.batfish.datamodel.routing_policy.expr.MatchPrefixSet;
import org.batfish.datamodel.routing_policy.expr.MatchProtocol;
import org.batfish.datamodel.routing_policy.statement.AddCommunity;
import org.batfish.datamodel.routing_policy.statement.If;
import org.batfish.datamodel.routing_policy.statement.PrependAsPath;
import org.batfish.datamodel.routing_policy.statement.SetDefaultPolicy;
import org.batfish.datamodel.routing_policy.statement.SetLocalPreference;
import org.batfish.datamodel.routing_policy.statement.Statement;
import org.batfish.datamodel.routing_policy.statement.Statements;
import org.batfish.main.Batfish;
import org.batfish.main.BatfishTestUtils;
import org.batfish.minesweeper.CommunityVar;
import org.batfish.minesweeper.Graph;
import org.batfish.minesweeper.Protocol;
import org.batfish.minesweeper.question.HeaderQuestion;
import org.junit.Rule;
import org.junit.Test;
import org.junit.rules.TemporaryFolder;

/** Independent concrete/SMT checks for policy constructs used by the Internet2 snapshot. */
public class JuniperPolicyEncodingTest {
  @Rule public TemporaryFolder folder = new TemporaryFolder();
  private final NetworkFactory _nf = new NetworkFactory();
  private static final Prefix DESTINATION = Prefix.parse("203.0.113.0/24");
  private static final StandardCommunity TAG = StandardCommunity.of(65000, 1);

  private Configuration node(String name, String address, ConfigurationFormat format) {
    Configuration c =
        _nf.configurationBuilder().setHostname(name).setConfigurationFormat(format).build();
    Vrf vrf = _nf.vrfBuilder().setOwner(c).setName(DEFAULT_VRF_NAME).build();
    _nf.interfaceBuilder()
        .setOwner(c)
        .setVrf(vrf)
        .setName("link")
        .setAddress(ConcreteInterfaceAddress.parse(address + "/30"))
        .build();
    _nf.bgpProcessBuilder()
        .setVrf(vrf)
        .setRouterId(Ip.parse(address))
        .setAdminCostsToVendorDefaults(format)
        .build();
    return c;
  }

  private void policy(Configuration c, String name, Statement... statements) {
    _nf.routingPolicyBuilder()
        .setOwner(c)
        .setName(name)
        .setStatements(ImmutableList.copyOf(statements))
        .build();
  }

  private void peer(
      Configuration c,
      String local,
      String remote,
      long localAs,
      long remoteAs,
      String importPolicy,
      String exportPolicy) {
    _nf.bgpNeighborBuilder()
        .setBgpProcess(c.getDefaultVrf().getBgpProcess())
        .setLocalIp(Ip.parse(local))
        .setPeerAddress(Ip.parse(remote))
        .setLocalAs(localAs)
        .setRemoteAs(remoteAs)
        .setIpv4UnicastAddressFamily(
            Ipv4UnicastAddressFamily.builder()
                .setImportPolicy(importPolicy)
                .setExportPolicy(exportPolicy)
                .build())
        .build();
  }

  private Configuration core() {
    return node("core", "10.0.0.1", ConfigurationFormat.JUNIPER);
  }

  private void chain(Configuration c, String... names) {
    policy(c, "default", Statements.ReturnTrue.toStaticStatement());
    policy(
        c,
        "import",
        new SetDefaultPolicy("default"),
        Statements.SetDefaultActionAccept.toStaticStatement(),
        new If(
            new FirstMatchChain(
                java.util.Arrays.stream(names).map(CallExpr::new).collect(Collectors.toList())),
            ImmutableList.of(Statements.ExitAccept.toStaticStatement()),
            ImmutableList.of(Statements.ExitReject.toStaticStatement())));
  }

  private void compare(
      Configuration core, boolean expectedPermitted, Set<StandardCommunity> communities)
      throws Exception {
    Configuration external = node("external", "10.0.0.2", ConfigurationFormat.CISCO_IOS);
    _nf.interfaceBuilder()
        .setOwner(external)
        .setVrf(external.getDefaultVrf())
        .setName("destination")
        .setAddress(ConcreteInterfaceAddress.parse("198.18.0.1/24"))
        .build();
    external
        .getDefaultVrf()
        .setStaticRoutes(
            ImmutableSortedSet.of(
                StaticRoute.testBuilder()
                    .setNetwork(DESTINATION)
                    .setAdministrativeCost(1)
                    .setNextHopInterface("destination")
                    .build()));
    policy(
        external,
        "export",
        new If(
            new MatchProtocol(RoutingProtocol.STATIC),
            ImmutableList.of(Statements.ExitAccept.toStaticStatement())),
        Statements.ExitReject.toStaticStatement());
    policy(core, "export", Statements.ExitReject.toStaticStatement());
    peer(core, "10.0.0.1", "10.0.0.2", 65000, 65100, "import", "export");
    peer(external, "10.0.0.2", "10.0.0.1", 65100, 65000, null, "export");
    Batfish bf =
        BatfishTestUtils.getBatfish(
            ImmutableSortedMap.of("core", core, "external", external), folder);
    bf.computeDataPlane(bf.getSnapshot());
    Set<Bgpv4Route> routes =
        bf.loadDataPlane(bf.getSnapshot()).getBgpRoutes().get("core", DEFAULT_VRF_NAME).stream()
            .filter(r -> r.getNetwork().equals(DESTINATION))
            .collect(Collectors.toSet());
    assertEquals(expectedPermitted ? 1 : 0, routes.size());
    if (expectedPermitted) {
      assertEquals(communities, routes.iterator().next().getCommunities().getCommunities());
    }
    HeaderQuestion q = new HeaderQuestion();
    q.setDstIps(ImmutableSet.of(IpWildcard.create(Ip.parse("203.0.113.9"))));
    Encoder e = new Encoder(new Graph(bf, bf.getSnapshot()), q, folder.newFolder().toPath());
    try {
      e.computeEncoding();
      assertEquals(Status.SATISFIABLE, e.getSolver().check());
      SymbolicRouteBV route = e.getMainSlice().getBestNeighborPerProtocol("core", Protocol.BGP);
      e.getSolver().push();
      e.getSolver()
          .add(expectedPermitted ? e.getCtx().mkNot(route.getPermitted()) : route.getPermitted());
      assertEquals(
          "SMT acceptance differs from simulation", Status.UNSATISFIABLE, e.getSolver().check());
      e.getSolver().pop();
      if (expectedPermitted) {
        if (route.getLocalPref() != null) {
          e.getSolver().push();
          e.getSolver()
              .add(
                  e.getCtx()
                      .mkNot(
                          e.getCtx()
                              .mkEq(
                                  route.getLocalPref(),
                                  e.getCtx()
                                      .mkInt(routes.iterator().next().getLocalPreference()))));
          assertEquals(
              "SMT local preference differs from simulation",
              Status.UNSATISFIABLE,
              e.getSolver().check());
          e.getSolver().pop();
        }
        if (route.getCommunitiesBitVec() == null) {
          assertEquals(ImmutableSet.of(), communities);
          return;
        }
        e.getSolver()
            .add(
                e.getCtx()
                    .mkNot(
                        e.getCtx()
                            .mkEq(
                                route.getCommunitiesBitVec(),
                                SymbolicRouteBV.communitiesMask(
                                    e.getCtx(),
                                    e.getGraph().getAllCommunitiesIndex(),
                                    communities.stream()
                                        .map(CommunityVar::from)
                                        .collect(Collectors.toSet())))));
        assertEquals(
            "SMT communities differ from simulation", Status.UNSATISFIABLE, e.getSolver().check());
      }
    } finally {
      e.getCtx().close();
    }
  }

  @Test
  public void distinctBranchConstantsDoNotMakeEncodingUnsatisfiable() throws Exception {
    Configuration c = core();
    policy(
        c,
        "unused",
        new If(
            BooleanExprs.TRUE,
            ImmutableList.of(
                new PrependAsPath(new LiteralAsList(ImmutableList.of(new ExplicitAs(65000L))))),
            ImmutableList.of(
                new PrependAsPath(
                    new LiteralAsList(
                        ImmutableList.of(new ExplicitAs(65000L), new ExplicitAs(65000L)))))));
    policy(c, "import", Statements.ExitAccept.toStaticStatement());
    compare(c, true, ImmutableSet.of());
  }

  @Test
  public void importMatchesBgpAfterStaticRedistribution() throws Exception {
    Configuration c = core();
    policy(
        c,
        "import",
        new If(
            new MatchProtocol(RoutingProtocol.BGP),
            ImmutableList.of(Statements.ExitAccept.toStaticStatement()),
            ImmutableList.of(Statements.ExitReject.toStaticStatement())));
    compare(c, true, ImmutableSet.of());
  }

  @Test
  public void chainFallsThroughAtEndOfPolicy() throws Exception {
    Configuration c = core();
    policy(c, "tag", new AddCommunity(new LiteralCommunity(TAG)));
    policy(c, "accept", Statements.ReturnTrue.toStaticStatement());
    chain(c, "tag", "accept");
    compare(c, true, ImmutableSet.of(TAG));
  }

  @Test
  public void chainFallsThroughWhenConditionalRejectDoesNotMatch() throws Exception {
    Configuration c = core();
    policy(
        c,
        "filter",
        new If(
            new MatchPrefixSet(
                DestinationNetwork.instance(),
                new ExplicitPrefixSet(
                    new PrefixSpace(PrefixRange.fromPrefix(Prefix.parse("10.0.0.0/8"))))),
            ImmutableList.of(Statements.ReturnFalse.toStaticStatement())));
    policy(
        c,
        "tag",
        new AddCommunity(new LiteralCommunity(TAG)),
        Statements.ReturnTrue.toStaticStatement());
    chain(c, "filter", "tag");
    compare(c, true, ImmutableSet.of(TAG));
  }

  @Test
  public void constantFalseBranchRejectsDespiteDefaultAccept() throws Exception {
    Configuration c = core();
    policy(
        c,
        "import",
        Statements.SetDefaultActionAccept.toStaticStatement(),
        new If(
            BooleanExprs.FALSE,
            ImmutableList.of(Statements.ExitAccept.toStaticStatement()),
            ImmutableList.of(Statements.ExitReject.toStaticStatement())));
    compare(c, false, ImmutableSet.of());
  }

  @Test
  public void constantFalseBranchAppliesCommunityWrites() throws Exception {
    Configuration c = core();
    policy(
        c,
        "import",
        new If(
            BooleanExprs.FALSE,
            ImmutableList.of(),
            ImmutableList.of(new AddCommunity(new LiteralCommunity(TAG)))),
        Statements.ExitAccept.toStaticStatement());
    compare(c, true, ImmutableSet.of(TAG));
  }

  @Test
  public void chainPreservesCommunityWritesBeforeNextPolicy() throws Exception {
    Configuration c = core();
    policy(
        c,
        "tag",
        new AddCommunity(new LiteralCommunity(TAG)),
        Statements.FallThrough.toStaticStatement());
    policy(
        c,
        "match",
        new If(
            new MatchCommunitySet(new LiteralCommunity(TAG)),
            ImmutableList.of(Statements.ReturnTrue.toStaticStatement()),
            ImmutableList.of(Statements.ReturnFalse.toStaticStatement())));
    chain(c, "tag", "match");
    compare(c, true, ImmutableSet.of(TAG));
  }

  @Test
  public void chainStopsAttributeWritesAfterFirstAccept() throws Exception {
    Configuration c = core();
    policy(c, "accept", Statements.ReturnTrue.toStaticStatement());
    policy(
        c,
        "tag",
        new AddCommunity(new LiteralCommunity(TAG)),
        Statements.ReturnTrue.toStaticStatement());
    chain(c, "accept", "tag");
    compare(c, true, ImmutableSet.of());
  }

  @Test
  public void chainUsesLastExecutedLocalPreferenceWrite() throws Exception {
    Configuration c = core();
    policy(
        c,
        "first",
        new SetLocalPreference(new LiteralLong(150)),
        new AddCommunity(new LiteralCommunity(TAG)),
        Statements.FallThrough.toStaticStatement());
    policy(
        c,
        "second",
        new SetLocalPreference(new LiteralLong(200)),
        Statements.ReturnTrue.toStaticStatement());
    chain(c, "first", "second");
    compare(c, true, ImmutableSet.of(TAG));
  }

  @Test
  public void policyDoesNotWriteCommunityAfterReturn() throws Exception {
    Configuration c = core();
    policy(
        c,
        "first",
        Statements.ReturnTrue.toStaticStatement(),
        new AddCommunity(new LiteralCommunity(TAG)));
    chain(c, "first");
    compare(c, true, ImmutableSet.of());
  }

  @Test
  public void conditionalChainExitGuardsSubsequentWrites() throws Exception {
    Configuration c = core();
    policy(
        c,
        "first",
        new If(
            new MatchPrefixSet(
                DestinationNetwork.instance(),
                new ExplicitPrefixSet(new PrefixSpace(PrefixRange.fromPrefix(DESTINATION)))),
            ImmutableList.of(Statements.ReturnTrue.toStaticStatement()),
            ImmutableList.of(Statements.FallThrough.toStaticStatement())));
    policy(
        c,
        "tag",
        new AddCommunity(new LiteralCommunity(TAG)),
        Statements.ReturnTrue.toStaticStatement());
    chain(c, "first", "tag");
    compare(c, true, ImmutableSet.of());
  }
}
