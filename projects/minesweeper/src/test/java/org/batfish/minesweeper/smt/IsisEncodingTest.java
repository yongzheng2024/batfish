package org.batfish.minesweeper.smt;

import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertTrue;
import static org.junit.Assert.fail;

import com.google.common.collect.ImmutableSet;
import com.microsoft.z3.BoolExpr;
import com.microsoft.z3.Status;
import java.util.SortedMap;
import java.util.TreeMap;
import org.batfish.datamodel.AbstractRoute;
import org.batfish.datamodel.ConcreteInterfaceAddress;
import org.batfish.datamodel.Configuration;
import org.batfish.datamodel.ConfigurationFormat;
import org.batfish.datamodel.Interface;
import org.batfish.datamodel.Ip;
import org.batfish.datamodel.IpWildcard;
import org.batfish.datamodel.IsoAddress;
import org.batfish.datamodel.NetworkFactory;
import org.batfish.datamodel.Prefix;
import org.batfish.datamodel.RoutingProtocol;
import org.batfish.datamodel.isis.IsisInterfaceLevelSettings;
import org.batfish.datamodel.isis.IsisInterfaceMode;
import org.batfish.datamodel.isis.IsisInterfaceSettings;
import org.batfish.datamodel.isis.IsisLevelSettings;
import org.batfish.datamodel.isis.IsisProcess;
import org.batfish.main.Batfish;
import org.batfish.main.BatfishTestUtils;
import org.batfish.minesweeper.Graph;
import org.batfish.minesweeper.GraphEdge;
import org.batfish.minesweeper.Protocol;
import org.batfish.minesweeper.question.HeaderQuestion;
import org.junit.Rule;
import org.junit.Test;
import org.junit.rules.TemporaryFolder;

/** Independent metric expectations plus simulation differential checks; no refined guarantees. */
public class IsisEncodingTest {
  @Rule public TemporaryFolder folder = new TemporaryFolder();
  private final NetworkFactory _nf = new NetworkFactory();
  private static final Prefix DEST = Prefix.parse("203.0.113.0/24");

  private Configuration node(String name, int id, boolean l1, int area, boolean overload) {
    return node(name, id, l1, area, overload, ConfigurationFormat.CISCO_IOS);
  }

  private Configuration node(
      String name, int id, boolean l1, int area, boolean overload, ConfigurationFormat format) {
    Configuration c =
        _nf.configurationBuilder().setHostname(name).setConfigurationFormat(format).build();
    _nf.vrfBuilder().setOwner(c).setName(Configuration.DEFAULT_VRF_NAME).build();
    IsisProcess.Builder p =
        IsisProcess.builder()
            .setVrf(c.getDefaultVrf())
            .setNetAddress(new IsoAddress(String.format("49.%04d.0000.0000.%04d.00", area, id)))
            .setOverload(overload);
    IsisLevelSettings level = IsisLevelSettings.builder().setWideMetricsOnly(true).build();
    if (l1) {
      p.setLevel1(level);
    } else {
      p.setLevel2(level);
    }
    p.build();
    return c;
  }

  private Interface iface(
      Configuration c, String name, String address, long cost, boolean passive) {
    IsisInterfaceLevelSettings ls =
        IsisInterfaceLevelSettings.builder()
            .setCost(cost)
            .setMode(passive ? IsisInterfaceMode.PASSIVE : IsisInterfaceMode.ACTIVE)
            .build();
    IsisInterfaceSettings.Builder settings = IsisInterfaceSettings.builder().setPointToPoint(true);
    if (c.getDefaultVrf().getIsisProcess().getLevel1() != null) {
      settings.setLevel1(ls);
    } else {
      settings.setLevel2(ls);
    }
    return _nf.interfaceBuilder()
        .setOwner(c)
        .setVrf(c.getDefaultVrf())
        .setName(name)
        .setAddress(ConcreteInterfaceAddress.parse(address))
        .setIsis(settings.build())
        .build();
  }

  private SortedMap<String, Configuration> triangle(boolean l1, int bArea, boolean overload) {
    Configuration a = node("a", 1, l1, 1, false);
    Configuration b = node("b", 2, l1, bArea, overload);
    Configuration c = node("c", 3, l1, 1, false);
    iface(a, "ab", "10.0.1.1/30", 10, false);
    iface(b, "ba", "10.0.1.2/30", 30, false);
    iface(b, "bc", "10.0.2.1/30", 20, false);
    iface(c, "cb", "10.0.2.2/30", 40, false);
    iface(a, "ac", "10.0.3.1/30", 50, false);
    iface(c, "ca", "10.0.3.2/30", 60, false);
    iface(c, "Loopback0", "203.0.113.1/24", 1, true);
    SortedMap<String, Configuration> configs = new TreeMap<>();
    for (Configuration n : new Configuration[] {a, b, c}) {
      configs.put(n.getHostname(), n);
    }
    return configs;
  }

  private Encoder encode(SortedMap<String, Configuration> configs, int failures) throws Exception {
    return encode(configs, failures, 0);
  }

  private Encoder encode(SortedMap<String, Configuration> configs, int failures, int nodeFailures)
      throws Exception {
    Batfish bf = BatfishTestUtils.getBatfish(configs, folder);
    HeaderQuestion q = new HeaderQuestion();
    q.setDstIps(ImmutableSet.of(IpWildcard.create(Ip.parse("203.0.113.9"))));
    q.setFailures(failures);
    q.setNodeFailures(nodeFailures);
    Encoder e = new Encoder(new Graph(bf, bf.getSnapshot()), q, folder.newFolder().toPath());
    e.computeEncoding();
    assertEquals("global encoding must be satisfiable", Status.SATISFIABLE, e.getSolver().check());
    return e;
  }

  private void must(Encoder e, BoolExpr condition) {
    e.getSolver().push();
    e.getSolver().add(e.getCtx().mkNot(condition));
    assertEquals(Status.UNSATISFIABLE, e.getSolver().check());
    e.getSolver().pop();
  }

  private SymbolicRouteBV best(Encoder e, String router) {
    return e.getMainSlice().getSymbolicDecisions().getBestNeighbor().get(router);
  }

  private void metric(Encoder e, String router, int value) {
    must(
        e,
        e.getCtx()
            .mkAnd(
                best(e, router).getPermitted(),
                e.getCtx().mkEq(best(e, router).getIsisMetric(), e.getCtx().mkInt(value))));
  }

  private void hop(Encoder e, String router, String peer, boolean expected) {
    GraphEdge edge =
        e.getMainSlice().getGraph().getEdgeMap().get(router).stream()
            .filter(x -> peer.equals(x.getPeer()) && !x.isAbstract())
            .findFirst()
            .get();
    BoolExpr forward =
        e.getMainSlice().getSymbolicDecisions().getDataForwarding().get(router, edge);
    must(e, expected ? forward : e.getCtx().mkNot(forward));
  }

  private void differential(SortedMap<String, Configuration> configs, int aMetric)
      throws Exception {
    Batfish bf = BatfishTestUtils.getBatfish(configs, folder);
    bf.computeDataPlane(bf.getSnapshot());
    AbstractRoute route =
        bf.loadDataPlane(bf.getSnapshot()).getRibs().get("a").get("default").getRoutes().stream()
            .filter(r -> r.getNetwork().equals(DEST))
            .findFirst()
            .get();
    assertEquals((long) aMetric, route.getMetric().longValue());
    assertTrue(
        route.getProtocol() == RoutingProtocol.ISIS_L1
            || route.getProtocol() == RoutingProtocol.ISIS_L2);
    Encoder e = encode(configs, 0);
    try {
      metric(e, "a", aMetric);
    } finally {
      e.getCtx().close();
    }
  }

  @Test
  public void l2AsymmetricCostsAcrossAreas() throws Exception {
    differential(triangle(false, 2, false), 30);
  }

  @Test
  public void l1SameArea() throws Exception {
    differential(triangle(true, 1, false), 30);
  }

  @Test
  public void l1AreaMismatch() throws Exception {
    differential(triangle(true, 2, false), 50);
  }

  @Test
  public void linkFailuresRerouteOrWithdrawWithoutInventingRoutes() throws Exception {
    Encoder e = encode(triangle(false, 1, false), 2);
    try {
      e.getSolver()
          .add(
              e.getCtx()
                  .mkEq(
                      e.getSymbolicFailures().getFailedInternalLinks().get("b", "c"),
                      e.getCtx().mkInt(1)));
      e.getSolver()
          .add(
              e.getCtx()
                  .mkEq(
                      e.getSymbolicFailures().getFailedInternalLinks().get("a", "c"),
                      e.getCtx().mkInt(0)));
      assertEquals(Status.SATISFIABLE, e.getSolver().check());
      metric(e, "a", 50);
      hop(e, "a", "c", true);
    } finally {
      e.getCtx().close();
    }
    e = encode(triangle(false, 1, false), 2);
    try {
      for (String n : new String[] {"a", "b"}) {
        e.getSolver()
            .add(
                e.getCtx()
                    .mkEq(
                        e.getSymbolicFailures().getFailedInternalLinks().get(n, "c"),
                        e.getCtx().mkInt(1)));
      }
      assertEquals(Status.SATISFIABLE, e.getSolver().check());
      must(e, e.getCtx().mkNot(best(e, "a").getPermitted()));
      must(e, e.getCtx().mkNot(best(e, "b").getPermitted()));
    } finally {
      e.getCtx().close();
    }
  }

  @Test
  public void ecmpUsesAllEqualCostPhysicalHops() throws Exception {
    SortedMap<String, Configuration> configs = triangle(false, 1, false);
    iface(configs.get("a"), "ac", "10.0.3.1/30", 30, false);
    Encoder e = encode(configs, 0);
    try {
      metric(e, "a", 30);
      hop(e, "a", "b", true);
      hop(e, "a", "c", true);
    } finally {
      e.getCtx().close();
    }
  }

  @Test
  public void wideMetricsExceedSixteenBits() throws Exception {
    SortedMap<String, Configuration> configs = triangle(false, 1, false);
    iface(configs.get("a"), "ab", "10.0.1.1/30", 90000, false);
    iface(configs.get("a"), "ac", "10.0.3.1/30", 100000, false);
    differential(configs, 90020);
  }

  private SortedMap<String, Configuration> isolatedCompatibilityL1(long cost, boolean passive) {
    SortedMap<String, Configuration> configs = hierarchy(false, 2, ConfigurationFormat.JUNIPER);
    configs.remove("a");
    configs.get("c").getAllInterfaces().get("Loopback0").setActive(false);
    configs.get("b").getDefaultVrf().getIsisProcess().getLevel1().setWideMetricsOnly(false);
    Interface stub = iface(configs.get("b"), "stub", "203.0.113.1/24", cost, passive);
    stub.setIsis(
        IsisInterfaceSettings.builder()
            .setPointToPoint(true)
            .setLevel1(stub.getIsis().getLevel1())
            .build());
    iface(configs.get("c"), "cb", "10.0.2.2/30", 2000, false);
    return configs;
  }

  @Test
  public void isolatedJuniperL1OriginUsesItsMetricInWideL2() throws Exception {
    for (long cost : new long[] {10, 63}) {
      for (boolean passive : new boolean[] {false, true}) {
        SortedMap<String, Configuration> configs = isolatedCompatibilityL1(cost, passive);
        int expected = 2000 + (passive ? 0 : (int) cost);
        simulationRoute(configs, "c", DEST, RoutingProtocol.ISIS_L2, expected);
        Encoder e = encode(configs, 0);
        try {
          metric(e, "c", expected);
        } finally {
          e.getCtx().close();
        }
      }
    }
  }

  @Test
  public void isolatedCompatibilityMetricDomainSurvivesUnpinning() throws Exception {
    Encoder e = encode(isolatedCompatibilityL1(10, false), 0);
    try {
      com.microsoft.z3.ArithExpr cost =
          (com.microsoft.z3.ArithExpr)
              e.getAllVariables().get(IsisSpfEncoder.costName("b", "stub", Protocol.ISIS_L1));
      BoolExpr pin = e.getCtx().mkEq(cost, e.getCtx().mkInt(10));
      com.microsoft.z3.Solver unpinned = e.getCtx().mkSolver();
      int removed = 0;
      for (BoolExpr assertion : e.getSolver().getAssertions()) {
        if (assertion.equals(pin)) {
          removed++;
        } else {
          unpinned.add(assertion);
        }
      }
      assertEquals(1, removed);
      for (int value : new int[] {0, 1, 63, 64}) {
        unpinned.push();
        unpinned.add(e.getCtx().mkEq(cost, e.getCtx().mkInt(value)));
        assertEquals(
            value == 1 || value == 63 ? Status.SATISFIABLE : Status.UNSATISFIABLE,
            unpinned.check());
        unpinned.pop();
      }
    } finally {
      e.getCtx().close();
    }
  }

  @Test
  public void isolatedCompatibilityExportUsesWideL2WithoutNarrowTransit() throws Exception {
    for (long exportedMetric : new long[] {0, 5, 63}) {
      SortedMap<String, Configuration> configs = isolatedCompatibilityL1(10, false);
      configs.get("b").getAllInterfaces().get("stub").setIsis(null);
      exportPolicy(configs.get("b"), RoutingProtocol.CONNECTED, exportedMetric);
      simulationRoute(configs, "c", DEST, RoutingProtocol.ISIS_EL2, 2000 + exportedMetric);
      Encoder e = encode(configs, 0);
      try {
        metric(e, "c", (int) (2000 + exportedMetric));
        must(e, best(e, "c").getProtocolHistory().checkIfValue(Protocol.ISIS_EL2));
      } finally {
        e.getCtx().close();
      }
    }
  }

  @Test
  public void isolatedCompatibilityOriginWithdrawsOnInterfaceFailure() throws Exception {
    Encoder e = encode(isolatedCompatibilityL1(10, false), 1);
    try {
      GraphEdge stub =
          e.getGraph().getEdgeMap().get("b").stream()
              .filter(edge -> edge.getStart().getName().equals("stub"))
              .findFirst()
              .get();
      e.getSolver()
          .add(
              e.getCtx()
                  .mkEq(e.getSymbolicFailures().getFailedVariable(stub), e.getCtx().mkInt(1)));
      assertEquals(Status.SATISFIABLE, e.getSolver().check());
      must(e, e.getCtx().mkNot(best(e, "c").getPermitted()));
    } finally {
      e.getCtx().close();
    }
  }

  @Test
  public void compatibilityWithPotentialL1NeighborRemainsRejected() throws Exception {
    SortedMap<String, Configuration> configs = hierarchy(true, 2, ConfigurationFormat.JUNIPER);
    configs.get("b").getDefaultVrf().getIsisProcess().getLevel1().setWideMetricsOnly(false);
    try {
      encode(configs, 1);
      fail("failures cannot justify removing a potential L1 adjacency");
    } catch (org.batfish.common.BatfishException expected) {
      assertTrue(expected.getMessage().contains("TLV-aware SPF"));
    }
  }

  @Test
  public void otherCompatibilityModesAndInvalidEffectiveCostRemainRejected() throws Exception {
    for (int mode = 0; mode < 4; mode++) {
      SortedMap<String, Configuration> configs =
          isolatedCompatibilityL1(mode == 0 ? 64 : 10, false);
      String message;
      if (mode == 0) {
        message = "out-of-range circuit cost";
      } else if (mode == 1) {
        configs.get("c").getDefaultVrf().getIsisProcess().getLevel2().setWideMetricsOnly(false);
        message = "isolated Juniper L1";
      } else if (mode == 2) {
        configs = hierarchy(true, 2);
        configs.get("b").getDefaultVrf().getIsisProcess().getLevel1().setWideMetricsOnly(false);
        message = "isolated Juniper L1";
      } else {
        exportPolicy(configs.get("b"), RoutingProtocol.CONNECTED, 64);
        message = "redistribution into narrow/mixed L1";
      }
      try {
        encode(configs, 0);
        fail("unsupported compatibility case " + mode);
      } catch (org.batfish.common.BatfishException expected) {
        assertTrue(expected.getMessage(), expected.getMessage().contains(message));
      }
    }
  }

  private Interface secondaryLoopback(Configuration node) {
    Interface loopback = iface(node, "Loopback0", "198.51.100.1/32", 1, true);
    loopback.setAllAddresses(
        ImmutableSet.of(
            loopback.getConcreteAddress(), ConcreteInterfaceAddress.parse("203.0.113.9/32")));
    return loopback;
  }

  @Test
  public void policyPrefixAnnotationsDoNotChangeFixedRouteMembership() throws Exception {
    Encoder e = encode(triangle(false, 1, false), 0);
    try {
      Prefix annotated =
          Prefix.create(
              DEST.getStartIp(),
              DEST.getPrefixLength(),
              e.getCtx().mkBVConst("Config_policy_match_ip", 32),
              e.getCtx().mkBVConst("Config_policy_match_mask", 32),
              e.getCtx().mkIntConst("Config_policy_match_length"));
      e.add(
          e.getCtx()
              .mkEq(
                  annotated.getConfigVarIp(),
                  e.getCtx().mkBV(Ip.parse("198.51.100.0").asLong(), 32)));
      e.add(e.getCtx().mkEq(annotated.getConfigVarMask(), e.getCtx().mkBV(0xFFFFFF00L, 32)));
      must(
          e,
          e.getMainSlice()
              .isRelevantFor(annotated, e.getCtx().mkBV(Ip.parse("203.0.113.9").asLong(), 32)));
      must(
          e,
          e.getCtx()
              .mkNot(
                  e.getMainSlice()
                      .isRelevantFor(
                          annotated, e.getCtx().mkBV(Ip.parse("198.51.100.9").asLong(), 32))));
    } finally {
      e.getCtx().close();
    }
  }

  @Test
  public void routerWithoutRelevantProtocolsStillExportsNoRouteRoot() throws Exception {
    SortedMap<String, Configuration> configs = triangle(false, 1, false);
    Configuration idle =
        _nf.configurationBuilder()
            .setHostname("idle")
            .setConfigurationFormat(ConfigurationFormat.CISCO_IOS)
            .build();
    _nf.vrfBuilder().setOwner(idle).setName(Configuration.DEFAULT_VRF_NAME).build();
    configs.put("idle", idle);
    Encoder e = encode(configs, 0);
    try {
      BoolExpr permitted = best(e, "idle").getPermitted();
      must(e, e.getCtx().mkNot(permitted));
      assertTrue(e.getMainSlice().getOverallBestAttrs().contains(permitted.toString()));
    } finally {
      e.getCtx().close();
    }
  }

  @Test
  public void secondaryLoopbackIsAdvertisedSelectedAndLocallyReceived() throws Exception {
    SortedMap<String, Configuration> configs = triangle(false, 1, false);
    secondaryLoopback(configs.get("c"));
    Prefix destination = Prefix.parse("203.0.113.9/32");
    simulationRoute(configs, "a", destination, RoutingProtocol.ISIS_L2, 30);
    simulationRoute(configs, "c", destination, RoutingProtocol.CONNECTED, 0);
    Encoder e = encode(configs, 0);
    try {
      metric(e, "a", 30);
      metric(e, "c", 0);
      must(e, e.getCtx().mkEq(best(e, "c").getPrefixLength(), e.getCtx().mkInt(32)));
      GraphEdge loopback =
          e.getGraph().getEdgeMap().get("c").stream()
              .filter(edge -> edge.getStart().getName().equals("Loopback0"))
              .findFirst()
              .get();
      must(e, e.getMainSlice().ownsDestination(loopback.getStart()));
      must(
          e,
          e.getCtx()
              .mkNot(
                  e.getMainSlice()
                      .getSymbolicDecisions()
                      .getControlForwarding()
                      .get("c", loopback)));
      assertEquals("0", e.getSymbolicFailures().getFailedVariable(loopback).toString());
    } finally {
      e.getCtx().close();
    }
  }

  @Test
  public void duplicateSecondaryOriginUsesNearestAndWithdrawsOnNodeFailure() throws Exception {
    SortedMap<String, Configuration> configs = triangle(false, 1, false);
    secondaryLoopback(configs.get("b"));
    secondaryLoopback(configs.get("c"));
    simulationRoute(configs, "a", Prefix.parse("203.0.113.9/32"), RoutingProtocol.ISIS_L2, 10);
    Encoder e = encode(configs, 0, 1);
    try {
      e.getSolver().push();
      for (com.microsoft.z3.ArithExpr variable :
          e.getSymbolicFailures().getFailedNodes().values()) {
        e.getSolver().add(e.getCtx().mkEq(variable, e.getCtx().mkInt(0)));
      }
      metric(e, "a", 10);
      e.getSolver().pop();
      e.getSolver()
          .add(
              e.getCtx()
                  .mkEq(e.getSymbolicFailures().getFailedNodes().get("b"), e.getCtx().mkInt(1)));
      assertEquals(Status.SATISFIABLE, e.getSolver().check());
      metric(e, "a", 50);
      hop(e, "a", "c", true);
    } finally {
      e.getCtx().close();
    }
  }

  @Test
  public void secondarySupportDoesNotAdmitUnmodeledInterfaceForms() throws Exception {
    for (boolean loopback : new boolean[] {false, true}) {
      SortedMap<String, Configuration> configs = triangle(false, 1, false);
      Interface iface =
          iface(configs.get("c"), loopback ? "Loopback0" : "extra", "198.51.100.1/24", 1, true);
      iface.setAllAddresses(
          ImmutableSet.of(
              iface.getConcreteAddress(), ConcreteInterfaceAddress.parse("203.0.113.9/32")));
      try {
        encode(configs, 0);
        fail("unsupported secondary form");
      } catch (org.batfish.common.BatfishException expected) {
        assertTrue(expected.getMessage().contains("passive loopback /32"));
      }
    }
  }

  @Test
  public void overloadCannotTransitButOwnPrefixesRemainReachable() throws Exception {
    SortedMap<String, Configuration> configs = triangle(false, 1, true);
    Encoder e = encode(configs, 0);
    try {
      metric(e, "a", 50);
      hop(e, "a", "b", false);
    } finally {
      e.getCtx().close();
    }
    iface(configs.get("b"), "Loopback0", "203.0.113.2/24", 1, true);
    e = encode(configs, 0);
    try {
      metric(e, "a", 10);
      hop(e, "a", "b", true);
    } finally {
      e.getCtx().close();
    }
  }

  @Test
  public void maximumWideLinkMetricIsNotAForwardingLink() throws Exception {
    SortedMap<String, Configuration> configs = triangle(false, 1, false);
    iface(configs.get("a"), "ab", "10.0.1.1/30", IsisSpfEncoder.MAX_LINK_METRIC, false);
    Encoder e = encode(configs, 0);
    try {
      metric(e, "a", 50);
      hop(e, "a", "b", false);
    } finally {
      e.getCtx().close();
    }
  }

  @Test
  public void unsupportedZeroCircuitCostIsExplicit() throws Exception {
    SortedMap<String, Configuration> configs = triangle(false, 1, false);
    iface(configs.get("a"), "ab", "10.0.1.1/30", 0, false);
    try {
      encode(configs, 0);
      fail("unsupported metric must be rejected");
    } catch (org.batfish.common.BatfishException ex) {
      assertTrue(ex.getMessage().contains("non-positive"));
    }
  }

  @Test
  public void nodeFailureWithdrawsOriginOrAvoidsTransit() throws Exception {
    Encoder e = encode(triangle(false, 1, false), 0, 1);
    try {
      e.getSolver().push();
      e.getSolver()
          .add(
              e.getCtx()
                  .mkEq(e.getSymbolicFailures().getFailedNodes().get("b"), e.getCtx().mkInt(1)));
      assertEquals(Status.SATISFIABLE, e.getSolver().check());
      metric(e, "a", 50);
      e.getSolver().pop();
      e.getSolver()
          .add(
              e.getCtx()
                  .mkEq(e.getSymbolicFailures().getFailedNodes().get("c"), e.getCtx().mkInt(1)));
      assertEquals(Status.SATISFIABLE, e.getSolver().check());
      must(e, e.getCtx().mkNot(best(e, "a").getPermitted()));
    } finally {
      e.getCtx().close();
    }
  }

  @Test
  public void spfDoesNotExportNeighborsMainRib() throws Exception {
    SortedMap<String, Configuration> configs = triangle(false, 1, false);
    configs
        .get("b")
        .getDefaultVrf()
        .setStaticRoutes(
            com.google.common.collect.ImmutableSortedSet.of(
                org.batfish.datamodel.StaticRoute.testBuilder()
                    .setNetwork(DEST)
                    .setAdministrativeCost(1)
                    .setNextHopInterface(Interface.NULL_INTERFACE_NAME)
                    .build()));
    differential(configs, 30);
    Encoder e = encode(configs, 0);
    try {
      SymbolicRouteBV isis = e.getMainSlice().getBestNeighborPerProtocol("b", Protocol.ISIS_L2);
      must(e, isis.getPermitted());
      must(e, e.getCtx().mkEq(isis.getIsisMetric(), e.getCtx().mkInt(20)));
      must(e, best(e, "b").getProtocolHistory().checkIfValue(Protocol.STATIC));
    } finally {
      e.getCtx().close();
    }
  }

  @Test
  public void overloadOnlyTransitRecordsSimulationDisagreement() throws Exception {
    // RFC 3787 forbids overload transit. The legacy simulator instead uses it as a fallback.
    // This assertion records that difference rather than teaching SMT the simulator's bug.
    SortedMap<String, Configuration> configs = triangle(false, 1, true);
    configs.get("a").getAllInterfaces().get("ac").setIsis(null);
    configs.get("c").getAllInterfaces().get("ca").setIsis(null);
    Batfish bf = BatfishTestUtils.getBatfish(configs, folder);
    bf.computeDataPlane(bf.getSnapshot());
    assertTrue(
        bf.loadDataPlane(bf.getSnapshot()).getRibs().get("a").get("default").getRoutes().stream()
            .anyMatch(r -> r.getNetwork().equals(DEST)));
    Encoder e = encode(configs, 0);
    try {
      must(e, e.getCtx().mkNot(best(e, "a").getPermitted()));
    } finally {
      e.getCtx().close();
    }
  }

  @Test
  public void activePrefixIncludesItsAttachmentMetric() throws Exception {
    SortedMap<String, Configuration> configs = triangle(false, 1, false);
    iface(configs.get("c"), "Loopback0", "203.0.113.1/24", 7, false);
    differential(configs, 37);
  }

  @Test
  public void moreSpecificPrefixWinsBeforeMetric() throws Exception {
    SortedMap<String, Configuration> configs = triangle(false, 1, false);
    iface(configs.get("b"), "Loopback0", "203.0.113.2/25", 1, true);
    Batfish bf = BatfishTestUtils.getBatfish(configs, folder);
    bf.computeDataPlane(bf.getSnapshot());
    assertEquals(
        Prefix.parse("203.0.113.0/25"),
        bf.loadDataPlane(bf.getSnapshot())
            .getRibs()
            .get("a")
            .get("default")
            .longestPrefixMatch(Ip.parse("203.0.113.9"))
            .iterator()
            .next()
            .getAbstractRoute()
            .getNetwork());
    Encoder e = encode(configs, 0);
    try {
      metric(e, "a", 10);
      must(e, e.getCtx().mkEq(best(e, "a").getPrefixLength(), e.getCtx().mkInt(25)));
    } finally {
      e.getCtx().close();
    }
  }

  @Test
  public void ospfAdministrativeDistanceWinsWithoutSuppressingIsisSpf() throws Exception {
    SortedMap<String, Configuration> configs = triangle(false, 1, false);
    int id = 1;
    for (Configuration c : configs.values()) {
      org.batfish.datamodel.ospf.OspfProcess process =
          _nf.ospfProcessBuilder()
              .setVrf(c.getDefaultVrf())
              .setProcessId("1")
              .setRouterId(Ip.create(id++))
              .setReferenceBandwidth(1e8)
              .setExportPolicy(
                  _nf.routingPolicyBuilder()
                      .setOwner(c)
                      .setStatements(
                          com.google.common.collect.ImmutableList.of(
                              org.batfish.datamodel.routing_policy.statement.Statements.ExitReject
                                  .toStaticStatement()))
                      .build())
              .build();
      org.batfish.datamodel.ospf.OspfArea.Builder area =
          _nf.ospfAreaBuilder().setOspfProcess(process).setNumber(0L);
      c.getAllInterfaces()
          .values()
          .forEach(
              iface -> {
                iface.setOspfSettings(
                    org.batfish.datamodel.ospf.OspfInterfaceSettings.builder()
                        .setProcess("1")
                        .setAreaName(0L)
                        .setCost(iface.isLoopback() ? 0 : 100)
                        .setEnabled(true)
                        .setPassive(iface.isLoopback())
                        .setHelloInterval(10)
                        .setDeadInterval(40)
                        .setNetworkType(org.batfish.datamodel.ospf.OspfNetworkType.POINT_TO_POINT)
                        .build());
                area.addInterface(iface.getName());
              });
      area.build();
    }
    org.batfish.datamodel.ospf.OspfTopologyUtils.initNeighborConfigs(
        org.batfish.datamodel.NetworkConfigurations.of(configs));
    Batfish bf = BatfishTestUtils.getBatfish(configs, folder);
    bf.computeDataPlane(bf.getSnapshot());
    assertEquals(
        RoutingProtocol.OSPF,
        bf.loadDataPlane(bf.getSnapshot()).getRibs().get("a").get("default").getRoutes().stream()
            .filter(r -> r.getNetwork().equals(DEST))
            .findFirst()
            .get()
            .getProtocol());
    Encoder e = encode(configs, 0);
    try {
      must(e, best(e, "a").getProtocolHistory().checkIfValue(Protocol.OSPF));
      SymbolicRouteBV isis = e.getMainSlice().getBestNeighborPerProtocol("a", Protocol.ISIS_L2);
      must(e, isis.getPermitted());
      must(e, e.getCtx().mkEq(isis.getIsisMetric(), e.getCtx().mkInt(30)));
    } finally {
      e.getCtx().close();
    }
  }

  private SortedMap<String, Configuration> hierarchy(boolean originAtLeaf, int coreArea) {
    return hierarchy(originAtLeaf, coreArea, ConfigurationFormat.CISCO_IOS);
  }

  private SortedMap<String, Configuration> hierarchy(
      boolean originAtLeaf, int coreArea, ConfigurationFormat format) {
    Configuration a = node("a", 1, true, 1, false, format);
    Configuration b = node("b", 2, true, 1, false, format);
    IsisProcess old = b.getDefaultVrf().getIsisProcess();
    IsisProcess.builder()
        .setVrf(b.getDefaultVrf())
        .setNetAddress(old.getNetAddress())
        .setLevel1(old.getLevel1())
        .setLevel2(IsisLevelSettings.builder().setWideMetricsOnly(true).build())
        .build();
    Configuration c = node("c", 3, false, coreArea, false, format);
    iface(a, "ab", "10.0.1.1/30", 10, false);
    iface(b, "ba", "10.0.1.2/30", 15, false);
    Interface bc = iface(b, "bc", "10.0.2.1/30", 25, false);
    bc.setIsis(
        IsisInterfaceSettings.builder()
            .setPointToPoint(true)
            .setLevel2(
                IsisInterfaceLevelSettings.builder()
                    .setMode(IsisInterfaceMode.ACTIVE)
                    .setCost(25L)
                    .build())
            .build());
    iface(c, "cb", "10.0.2.2/30", 20, false);
    iface(originAtLeaf ? a : c, "Loopback0", "203.0.113.1/24", 1, true);
    SortedMap<String, Configuration> configs = new TreeMap<>();
    for (Configuration n : new Configuration[] {a, b, c}) {
      configs.put(n.getHostname(), n);
    }
    return configs;
  }

  private void simulationRoute(
      SortedMap<String, Configuration> configs,
      String router,
      Prefix prefix,
      RoutingProtocol protocol,
      long metric)
      throws Exception {
    Batfish bf = BatfishTestUtils.getBatfish(configs, folder);
    bf.computeDataPlane(bf.getSnapshot());
    java.util.List<AbstractRoute> routes =
        bf.loadDataPlane(bf.getSnapshot()).getRibs().get(router).get("default").getRoutes().stream()
            .filter(r -> r.getNetwork().equals(prefix))
            .collect(java.util.stream.Collectors.toList());
    if (protocol == null) {
      assertTrue(routes.isEmpty());
    } else {
      assertEquals(1, routes.size());
      assertEquals(protocol, routes.get(0).getProtocol());
      assertEquals(metric, routes.get(0).getMetric().longValue());
    }
  }

  @Test
  public void l1RouteLeakedIntoL2WithAccumulatedMetric() throws Exception {
    SortedMap<String, Configuration> configs = hierarchy(true, 2);
    simulationRoute(configs, "c", DEST, RoutingProtocol.ISIS_L2, 35);
    Encoder e = encode(configs, 0);
    try {
      metric(e, "c", 35);
      hop(e, "c", "b", true);
      metric(e, "b", 15);
      must(e, best(e, "b").getProtocolHistory().checkIfValue(Protocol.ISIS_L1));
      hop(e, "b", "a", true);
    } finally {
      e.getCtx().close();
    }
  }

  @Test
  public void attachedDefaultRequiresReachableOtherArea() throws Exception {
    SortedMap<String, Configuration> configs = hierarchy(false, 2);
    simulationRoute(configs, "a", Prefix.ZERO, RoutingProtocol.ISIS_L1, 10);
    simulationRoute(configs, "b", Prefix.ZERO, null, 0);
    simulationRoute(configs, "c", Prefix.ZERO, null, 0);
    Encoder e = encode(configs, 0);
    try {
      metric(e, "a", 10);
      must(e, e.getCtx().mkEq(best(e, "a").getPrefixLength(), e.getCtx().mkInt(0)));
      hop(e, "a", "b", true);
      metric(e, "b", 25);
      must(e, best(e, "b").getProtocolHistory().checkIfValue(Protocol.ISIS_L2));
    } finally {
      e.getCtx().close();
    }
  }

  @Test
  public void sameAreaL2DoesNotCreateAttachedDefault() throws Exception {
    SortedMap<String, Configuration> configs = hierarchy(false, 1);
    simulationRoute(configs, "a", Prefix.ZERO, null, 0);
    Encoder e = encode(configs, 0);
    try {
      must(e, e.getCtx().mkNot(best(e, "a").getPermitted()));
    } finally {
      e.getCtx().close();
    }
  }

  @Test
  public void backboneFailureWithdrawsAttachedDefault() throws Exception {
    SortedMap<String, Configuration> configs = hierarchy(false, 2);
    Encoder e = encode(configs, 1);
    try {
      e.getSolver()
          .add(
              e.getCtx()
                  .mkEq(
                      e.getSymbolicFailures().getFailedInternalLinks().get("b", "c"),
                      e.getCtx().mkInt(1)));
      assertEquals(Status.SATISFIABLE, e.getSolver().check());
      must(e, e.getCtx().mkNot(best(e, "a").getPermitted()));
    } finally {
      e.getCtx().close();
    }
    configs.get("b").getAllInterfaces().get("bc").setActive(false);
    configs.get("c").getAllInterfaces().get("cb").setActive(false);
    simulationRoute(configs, "a", Prefix.ZERO, null, 0);
  }

  @Test
  public void l1FailureWithdrawsL2Contribution() throws Exception {
    SortedMap<String, Configuration> configs = hierarchy(true, 2);
    Encoder e = encode(configs, 1);
    try {
      e.getSolver()
          .add(
              e.getCtx()
                  .mkEq(
                      e.getSymbolicFailures().getFailedInternalLinks().get("a", "b"),
                      e.getCtx().mkInt(1)));
      assertEquals(Status.SATISFIABLE, e.getSolver().check());
      must(e, e.getCtx().mkNot(best(e, "c").getPermitted()));
    } finally {
      e.getCtx().close();
    }
    configs.get("a").getAllInterfaces().get("ab").setActive(false);
    configs.get("b").getAllInterfaces().get("ba").setActive(false);
    simulationRoute(configs, "c", DEST, null, 0);
  }

  @Test
  public void l1PreferredBeforeL2MetricOnEqualPrefix() throws Exception {
    SortedMap<String, Configuration> configs = hierarchy(true, 2);
    iface(configs.get("c"), "Loopback0", "203.0.113.2/24", 1, true);
    configs
        .get("b")
        .getAllInterfaces()
        .get("bc")
        .setIsis(
            IsisInterfaceSettings.builder()
                .setPointToPoint(true)
                .setLevel2(
                    IsisInterfaceLevelSettings.builder()
                        .setCost(1L)
                        .setMode(IsisInterfaceMode.ACTIVE)
                        .build())
                .build());
    simulationRoute(configs, "b", DEST, RoutingProtocol.ISIS_L1, 15);
    Encoder e = encode(configs, 0);
    try {
      metric(e, "b", 15);
      hop(e, "b", "a", true);
      hop(e, "b", "c", false);
    } finally {
      e.getCtx().close();
    }
  }

  @Test
  public void attachedDefaultUsesMultiHopL2AndExcludesOverloadedTransit() throws Exception {
    for (boolean overloaded : new boolean[] {false, true}) {
      SortedMap<String, Configuration> configs = hierarchy(false, 1);
      Configuration c = configs.get("c");
      IsisProcess old = c.getDefaultVrf().getIsisProcess();
      IsisProcess.builder()
          .setVrf(c.getDefaultVrf())
          .setNetAddress(old.getNetAddress())
          .setLevel2(old.getLevel2())
          .setOverload(overloaded)
          .build();
      Configuration d = node("d", 4, false, 2, false);
      iface(c, "cd", "10.0.3.1/30", 7, false);
      iface(d, "dc", "10.0.3.2/30", 8, false);
      configs.put("d", d);
      simulationRoute(configs, "a", Prefix.ZERO, overloaded ? null : RoutingProtocol.ISIS_L1, 10);
      Encoder e = encode(configs, 0);
      try {
        if (overloaded) {
          must(e, e.getCtx().mkNot(best(e, "a").getPermitted()));
        } else {
          metric(e, "a", 10);
          must(e, e.getCtx().mkEq(best(e, "a").getPrefixLength(), e.getCtx().mkInt(0)));
        }
      } finally {
        e.getCtx().close();
      }
    }
  }

  @Test
  public void staticMainWinnerSuppressesUpwardAndWithdrawRestoresIt() throws Exception {
    SortedMap<String, Configuration> configs = hierarchy(true, 2);
    Configuration b = configs.get("b");
    Interface exit = iface(b, "exit", "192.0.2.1/24", 1, false);
    exit.setIsis(null);
    b.getDefaultVrf()
        .setStaticRoutes(
            com.google.common.collect.ImmutableSortedSet.of(
                org.batfish.datamodel.StaticRoute.testBuilder()
                    .setNetwork(DEST)
                    .setNextHopInterface("exit")
                    .setAdministrativeCost(1)
                    .build()));
    simulationRoute(configs, "c", DEST, null, 0);
    Encoder e = encode(configs, 0);
    try {
      must(e, e.getCtx().mkNot(best(e, "c").getPermitted()));
    } finally {
      e.getCtx().close();
    }
    e = encode(configs, 1);
    try {
      GraphEdge edge =
          e.getMainSlice().getGraph().getEdgeMap().get("b").stream()
              .filter(x -> x.getStart().getName().equals("exit"))
              .findFirst()
              .get();
      e.getSolver()
          .add(
              e.getCtx()
                  .mkEq(e.getSymbolicFailures().getFailedVariable(edge), e.getCtx().mkInt(1)));
      assertEquals(Status.SATISFIABLE, e.getSolver().check());
      metric(e, "c", 35);
    } finally {
      e.getCtx().close();
    }
    exit.setActive(false);
    simulationRoute(configs, "c", DEST, RoutingProtocol.ISIS_L2, 35);
  }

  @Test
  public void moreSpecificStaticDoesNotSuppressUpwardAggregate() throws Exception {
    SortedMap<String, Configuration> configs = hierarchy(true, 2);
    configs
        .get("b")
        .getDefaultVrf()
        .setStaticRoutes(
            com.google.common.collect.ImmutableSortedSet.of(
                org.batfish.datamodel.StaticRoute.testBuilder()
                    .setNetwork(Prefix.parse("203.0.113.128/25"))
                    .setNextHopInterface("null_interface")
                    .setAdministrativeCost(1)
                    .build()));
    simulationRoute(configs, "c", DEST, RoutingProtocol.ISIS_L2, 35);
    Encoder e = encode(configs, 0);
    try {
      metric(e, "c", 35);
    } finally {
      e.getCtx().close();
    }
  }

  @Test
  public void nonIsisConnectedMainWinnerSuppressesRemoteL1Upward() throws Exception {
    SortedMap<String, Configuration> configs = hierarchy(true, 2);
    iface(configs.get("b"), "local", "203.0.113.2/24", 1, false).setIsis(null);
    simulationRoute(configs, "c", DEST, null, 0);
    Encoder e = encode(configs, 0);
    try {
      must(e, e.getCtx().mkNot(best(e, "c").getPermitted()));
    } finally {
      e.getCtx().close();
    }
  }

  @Test
  public void localConnectedOriginOverridesCheaperRemoteL1Advertisement() throws Exception {
    SortedMap<String, Configuration> configs = hierarchy(true, 2);
    iface(configs.get("b"), "local", "203.0.113.2/24", 80, false);
    simulationRoute(configs, "c", DEST, RoutingProtocol.ISIS_L2, 100);
    Encoder e = encode(configs, 0);
    try {
      metric(e, "c", 100);
    } finally {
      e.getCtx().close();
    }
  }

  @Test
  public void mixedBgpBoundaryUsesPreferenceProofOrExplicitlyRejects() throws Exception {
    for (int admin : new int[] {170, 20}) {
      SortedMap<String, Configuration> configs = hierarchy(true, 2);
      org.batfish.datamodel.BgpProcess.builder()
          .setVrf(configs.get("b").getDefaultVrf())
          .setRouterId(Ip.parse("10.255.0.2"))
          .setEbgpAdminCost(admin)
          .setIbgpAdminCost(200)
          .build();
      if (admin == 20) {
        try {
          encode(configs, 0);
          fail("unmodeled competitive dynamic route");
        } catch (org.batfish.common.BatfishException expected) {
          assertTrue(expected.getMessage().contains("dynamic MAIN-route competition"));
        }
      } else {
        simulationRoute(configs, "c", DEST, RoutingProtocol.ISIS_L2, 35);
        Encoder e = encode(configs, 0);
        try {
          metric(e, "c", 35);
        } finally {
          e.getCtx().close();
        }
      }
    }
  }

  @Test
  public void redistributedExternalL1CrossesBoundaryAndWithdrawsWithOrigin() throws Exception {
    SortedMap<String, Configuration> configs = hierarchy(true, 2);
    configs.get("a").getAllInterfaces().get("Loopback0").setIsis(null);
    exportPolicy(configs.get("a"), RoutingProtocol.CONNECTED, 5);
    simulationRoute(configs, "c", DEST, RoutingProtocol.ISIS_EL2, 40);
    Encoder e = encode(configs, 0, 1);
    try {
      e.getSolver().push();
      for (com.microsoft.z3.ArithExpr v : e.getSymbolicFailures().getFailedNodes().values()) {
        e.getSolver().add(e.getCtx().mkEq(v, e.getCtx().mkInt(0)));
      }
      assertEquals(Status.SATISFIABLE, e.getSolver().check());
      metric(e, "c", 40);
      e.getSolver().pop();
      e.getSolver()
          .add(
              e.getCtx()
                  .mkEq(e.getSymbolicFailures().getFailedNodes().get("a"), e.getCtx().mkInt(1)));
      assertEquals(Status.SATISFIABLE, e.getSolver().check());
      must(e, e.getCtx().mkNot(best(e, "c").getPermitted()));
    } finally {
      e.getCtx().close();
    }
  }

  @Test
  public void externalL1CompetesWithNativeL2UsingVendorPreference() throws Exception {
    for (ConfigurationFormat format :
        new ConfigurationFormat[] {ConfigurationFormat.CISCO_IOS, ConfigurationFormat.JUNIPER}) {
      SortedMap<String, Configuration> configs = hierarchy(true, 2, format);
      configs.get("a").getAllInterfaces().get("Loopback0").setIsis(null);
      exportPolicy(configs.get("a"), RoutingProtocol.CONNECTED, 5);
      iface(configs.get("c"), "Loopback0", "203.0.113.2/24", 1, true);
      boolean nativeWins = format == ConfigurationFormat.JUNIPER;
      simulationRoute(
          configs,
          "b",
          DEST,
          nativeWins ? RoutingProtocol.ISIS_L2 : RoutingProtocol.ISIS_EL1,
          nativeWins ? 25 : 20);
      Encoder e = encode(configs, 0);
      try {
        metric(e, "b", nativeWins ? 25 : 20);
      } finally {
        e.getCtx().close();
      }
    }
  }

  private void circuitHop(Encoder e, String router, String iface, String peer, boolean expected) {
    GraphEdge edge =
        e.getMainSlice().getGraph().getEdgeMap().get(router).stream()
            .filter(x -> iface.equals(x.getStart().getName()) && peer.equals(x.getPeer()))
            .findFirst()
            .get();
    BoolExpr forward =
        e.getMainSlice().getSymbolicDecisions().getDataForwarding().get(router, edge);
    must(e, expected ? forward : e.getCtx().mkNot(forward));
  }

  @Test
  public void parallelCircuitsHaveIndependentCostAndFailure() throws Exception {
    SortedMap<String, Configuration> configs = new TreeMap<>();
    Configuration a = node("a", 1, false, 1, false);
    Configuration b = node("b", 2, false, 1, false);
    configs.put("a", a);
    configs.put("b", b);
    iface(a, "fast", "10.0.1.1/30", 10, false);
    iface(b, "fast", "10.0.1.2/30", 10, false);
    iface(a, "slow", "10.0.2.1/30", 30, false);
    iface(b, "slow", "10.0.2.2/30", 30, false);
    iface(b, "Loopback0", "203.0.113.1/24", 1, true);
    simulationRoute(configs, "a", DEST, RoutingProtocol.ISIS_L2, 10);
    Encoder e = encode(configs, 1);
    try {
      GraphEdge fast =
          e.getMainSlice().getGraph().getEdgeMap().get("a").stream()
              .filter(x -> x.getStart().getName().equals("fast"))
              .findFirst()
              .get();
      e.getSolver().push();
      for (com.microsoft.z3.ArithExpr v :
          new java.util.HashSet<>(e.getSymbolicFailures().getFailedEdgeLinks().values())) {
        e.getSolver().add(e.getCtx().mkEq(v, e.getCtx().mkInt(0)));
      }
      assertEquals(Status.SATISFIABLE, e.getSolver().check());
      metric(e, "a", 10);
      circuitHop(e, "a", "fast", "b", true);
      circuitHop(e, "a", "slow", "b", false);
      e.getSolver().pop();
      e.getSolver()
          .add(
              e.getCtx()
                  .mkEq(e.getSymbolicFailures().getFailedVariable(fast), e.getCtx().mkInt(1)));
      assertEquals(Status.SATISFIABLE, e.getSolver().check());
      metric(e, "a", 30);
      circuitHop(e, "a", "fast", "b", false);
      circuitHop(e, "a", "slow", "b", true);
    } finally {
      e.getCtx().close();
    }
    a.getAllInterfaces().get("fast").setActive(false);
    b.getAllInterfaces().get("fast").setActive(false);
    simulationRoute(configs, "a", DEST, RoutingProtocol.ISIS_L2, 30);
  }

  @Test
  public void broadcastLanKeepsRealNeighborsAndSharesAttachmentFailure() throws Exception {
    SortedMap<String, Configuration> configs = new TreeMap<>();
    for (int id = 1; id <= 4; id++) {
      String name = String.valueOf((char) ('a' + id - 1));
      Configuration c = node(name, id, false, 1, false);
      Interface lan = iface(c, "lan", "10.0.0." + id + "/24", id * 10, false);
      lan.setIsis(
          IsisInterfaceSettings.builder()
              .setPointToPoint(false)
              .setLevel2(lan.getIsis().getLevel2())
              .build());
      configs.put(name, c);
    }
    iface(configs.get("d"), "Loopback0", "203.0.113.1/24", 1, true);
    simulationRoute(configs, "a", DEST, RoutingProtocol.ISIS_L2, 10);
    Encoder e = encode(configs, 1);
    try {
      e.getSolver()
          .add(
              e.getCtx()
                  .mkEq(
                      e.getSymbolicFailures().getInterfaceFailure("b", "lan"),
                      e.getCtx().mkInt(1)));
      assertEquals(Status.SATISFIABLE, e.getSolver().check());
      metric(e, "a", 10);
      circuitHop(e, "a", "lan", "d", true);
      circuitHop(e, "a", "lan", "b", false);
      circuitHop(e, "a", "lan", "c", false);
      must(e, e.getCtx().mkNot(best(e, "b").getPermitted()));
    } finally {
      e.getCtx().close();
    }
    configs.get("b").getAllInterfaces().get("lan").setActive(false);
    simulationRoute(configs, "a", DEST, RoutingProtocol.ISIS_L2, 10);
  }

  private void exportPolicy(Configuration c, RoutingProtocol source, long metric) {
    org.batfish.datamodel.routing_policy.RoutingPolicy.builder()
        .setOwner(c)
        .setName("export")
        .setStatements(
            java.util.List.of(
                new org.batfish.datamodel.routing_policy.statement.If(
                    new org.batfish.datamodel.routing_policy.expr.MatchProtocol(source),
                    java.util.List.of(
                        new org.batfish.datamodel.routing_policy.statement.SetMetric(
                            new org.batfish.datamodel.routing_policy.expr.LiteralLong(metric)),
                        org.batfish.datamodel.routing_policy.statement.Statements.ExitAccept
                            .toStaticStatement()),
                    java.util.List.of(
                        org.batfish.datamodel.routing_policy.statement.Statements.ExitReject
                            .toStaticStatement()))))
        .build();
    IsisProcess old = c.getDefaultVrf().getIsisProcess();
    IsisProcess.builder()
        .setVrf(c.getDefaultVrf())
        .setNetAddress(old.getNetAddress())
        .setLevel1(old.getLevel1())
        .setLevel2(old.getLevel2())
        .setExportPolicy("export")
        .build();
  }

  @Test
  public void staticRedistributionUsesExportMetricAndExternalProtocol() throws Exception {
    SortedMap<String, Configuration> configs = triangle(false, 1, false);
    Configuration c = configs.get("c");
    c.getAllInterfaces().remove("Loopback0");
    c.getDefaultVrf()
        .setStaticRoutes(
            com.google.common.collect.ImmutableSortedSet.of(
                org.batfish.datamodel.StaticRoute.testBuilder()
                    .setNetwork(DEST)
                    .setNextHopInterface("null_interface")
                    .setAdministrativeCost(1)
                    .setMetric(7)
                    .build()));
    exportPolicy(c, RoutingProtocol.STATIC, 20);
    simulationRoute(configs, "a", DEST, RoutingProtocol.ISIS_EL2, 50);
    Encoder e = encode(configs, 0);
    try {
      metric(e, "a", 50);
      must(e, best(e, "a").getProtocolHistory().checkIfValue(Protocol.ISIS_EL2));
      hop(e, "a", "b", true);
      hop(e, "a", "c", false);
    } finally {
      e.getCtx().close();
    }
  }

  @Test
  public void connectedRedistributionAndSourceWithdrawal() throws Exception {
    SortedMap<String, Configuration> configs = triangle(false, 1, false);
    Configuration c = configs.get("c");
    Interface source = c.getAllInterfaces().get("Loopback0");
    source.setIsis(null);
    exportPolicy(c, RoutingProtocol.CONNECTED, 5);
    simulationRoute(configs, "a", DEST, RoutingProtocol.ISIS_EL2, 35);
    Encoder e = encode(configs, 0);
    try {
      metric(e, "a", 35);
    } finally {
      e.getCtx().close();
    }
    source.setActive(false);
    simulationRoute(configs, "a", DEST, null, 0);
    e = encode(configs, 0);
    try {
      must(e, e.getCtx().mkNot(best(e, "a").getPermitted()));
    } finally {
      e.getCtx().close();
    }
  }

  @Test
  public void redistributionUsesExactPrefixMainSelection() throws Exception {
    for (String address : new String[] {"203.0.113.1/24", "203.0.113.1/25"}) {
      SortedMap<String, Configuration> configs = triangle(false, 1, false);
      Configuration c = configs.get("c");
      Interface local = c.getAllInterfaces().get("Loopback0");
      local.setIsis(null);
      local.setAddress(ConcreteInterfaceAddress.parse(address));
      local.setAllAddresses(ImmutableSet.of(ConcreteInterfaceAddress.parse(address)));
      c.getDefaultVrf()
          .setStaticRoutes(
              com.google.common.collect.ImmutableSortedSet.of(
                  org.batfish.datamodel.StaticRoute.testBuilder()
                      .setNetwork(DEST)
                      .setNextHopInterface("null_interface")
                      .setAdministrativeCost(1)
                      .build()));
      exportPolicy(c, RoutingProtocol.STATIC, 20);
      boolean samePrefix = address.endsWith("/24");
      simulationRoute(configs, "a", DEST, samePrefix ? null : RoutingProtocol.ISIS_EL2, 50);
      Encoder e = encode(configs, 0);
      try {
        if (samePrefix) {
          must(e, e.getCtx().mkNot(best(e, "a").getPermitted()));
        } else {
          metric(e, "a", 50);
        }
      } finally {
        e.getCtx().close();
      }
    }
  }

  @Test
  public void dynamicRedistributionIsRejectedBeforeSimulationCanHideIt() throws Exception {
    SortedMap<String, Configuration> configs = triangle(false, 1, false);
    exportPolicy(configs.get("c"), RoutingProtocol.BGP, 20);
    // The unsafe export applies only to an otherwise unseen /32; sampling current routes
    // or just 0.0.0.0/0 would miss it. The prefix partition must find this exact cell.
    org.batfish.datamodel.routing_policy.statement.If branch =
        (org.batfish.datamodel.routing_policy.statement.If)
            configs.get("c").getRoutingPolicies().get("export").getStatements().get(0);
    branch.setGuard(
        new org.batfish.datamodel.routing_policy.expr.Conjunction(
            java.util.List.of(
                branch.getGuard(),
                new org.batfish.datamodel.routing_policy.expr.MatchPrefixSet(
                    org.batfish.datamodel.routing_policy.expr.DestinationNetwork.instance(),
                    new org.batfish.datamodel.routing_policy.expr.ExplicitPrefixSet(
                        new org.batfish.datamodel.PrefixSpace(
                            org.batfish.datamodel.PrefixRange.fromPrefix(
                                Prefix.parse("77.201.123.51/32"))))))));
    try {
      encode(configs, 0);
      fail("No current BGP routes does not prove export safety");
    } catch (org.batfish.common.BatfishException expected) {
      assertTrue(expected.getMessage().toLowerCase().contains("policy can redistribute bgp"));
    }
  }

  @Test
  public void addresslessIsolatedInterfaceHasNoIpv4Contribution() throws Exception {
    SortedMap<String, Configuration> configs = triangle(false, 1, false);
    Interface empty = iface(configs.get("c"), "empty", "192.0.2.1/30", 10, false);
    empty.setAddress(null);
    empty.setAllAddresses(ImmutableSet.of());
    simulationRoute(configs, "a", DEST, RoutingProtocol.ISIS_L2, 30);
    Encoder e = encode(configs, 0);
    try {
      metric(e, "a", 30);
      assertFalse(
          e.getAllVariables().containsKey(IsisSpfEncoder.costName("c", "empty", Protocol.ISIS_L2)));
      Graph graph = e.getMainSlice().getGraph();
      graph
          .getEdgeMap()
          .get("c")
          .add(
              new GraphEdge(
                  empty, configs.get("a").getAllInterfaces().get("ac"), "c", "a", false, false));
      try {
        IsisSpfEncoder.initCosts(e.getCtx(), e.getSolver(), new java.util.HashMap<>(), graph);
        fail("An addressless interface with an explicit topology edge needs unnumbered support");
      } catch (org.batfish.common.BatfishException expected) {
        assertTrue(expected.getMessage().contains("unnumbered IPv4 adjacency"));
      }
    } finally {
      e.getCtx().close();
    }
  }

  @Test
  public void fixedTagPolicyMatchesSimulation() throws Exception {
    for (long tag : new long[] {910, 911, 912}) {
      SortedMap<String, Configuration> configs = triangle(false, 1, false);
      Configuration c = configs.get("c");
      c.getAllInterfaces().remove("Loopback0");
      c.getDefaultVrf()
          .setStaticRoutes(
              com.google.common.collect.ImmutableSortedSet.of(
                  org.batfish.datamodel.StaticRoute.testBuilder()
                      .setNetwork(DEST)
                      .setNextHopInterface("null_interface")
                      .setAdministrativeCost(1)
                      .setTag(tag)
                      .build()));
      exportPolicy(c, RoutingProtocol.STATIC, 20);
      org.batfish.datamodel.routing_policy.statement.If branch =
          (org.batfish.datamodel.routing_policy.statement.If)
              c.getRoutingPolicies().get("export").getStatements().get(0);
      branch.setGuard(
          new org.batfish.datamodel.routing_policy.expr.Conjunction(
              java.util.List.of(
                  branch.getGuard(),
                  new org.batfish.datamodel.routing_policy.expr.MatchTag(
                      org.batfish.datamodel.routing_policy.expr.IntComparator.EQ,
                      new org.batfish.datamodel.routing_policy.expr.LiteralLong(911)))));
      simulationRoute(configs, "a", DEST, tag == 911 ? RoutingProtocol.ISIS_EL2 : null, 50);
      Encoder e = encode(configs, 0);
      try {
        if (tag == 911) {
          metric(e, "a", 50);
          must(e, best(e, "a").getProtocolHistory().checkIfValue(Protocol.ISIS_EL2));
        } else {
          must(e, e.getCtx().mkNot(best(e, "a").getPermitted()));
        }
      } finally {
        e.getCtx().close();
      }
    }
  }

  @Test
  public void tagPartitionFindsUnseenDynamicSources() throws Exception {
    for (org.batfish.datamodel.routing_policy.expr.IntComparator cmp :
        org.batfish.datamodel.routing_policy.expr.IntComparator.values()) {
      for (long tag : new long[] {Long.MIN_VALUE, 123456789L, Long.MAX_VALUE}) {
        SortedMap<String, Configuration> configs = triangle(false, 1, false);
        Configuration c = configs.get("c");
        exportPolicy(c, RoutingProtocol.BGP, 20);
        org.batfish.datamodel.routing_policy.statement.If branch =
            (org.batfish.datamodel.routing_policy.statement.If)
                c.getRoutingPolicies().get("export").getStatements().get(0);
        branch.setGuard(
            new org.batfish.datamodel.routing_policy.expr.Conjunction(
                java.util.List.of(
                    branch.getGuard(),
                    new org.batfish.datamodel.routing_policy.expr.MatchTag(
                        cmp, new org.batfish.datamodel.routing_policy.expr.LiteralLong(tag)))));
        boolean satisfiable =
            !(cmp == org.batfish.datamodel.routing_policy.expr.IntComparator.LT
                    && tag == Long.MIN_VALUE)
                && !(cmp == org.batfish.datamodel.routing_policy.expr.IntComparator.GT
                    && tag == Long.MAX_VALUE);
        try {
          new IsisRedistributionPolicy(c).validateSources();
          assertFalse("A hidden dynamic source must be rejected: " + cmp + " " + tag, satisfiable);
        } catch (org.batfish.common.BatfishException expected) {
          assertTrue(satisfiable);
          assertTrue(expected.getMessage().toLowerCase().contains("policy can redistribute bgp"));
        }
      }
    }
  }

  @Test
  public void staticSourceLinkFailureWithdrawsAdvertisement() throws Exception {
    SortedMap<String, Configuration> configs = triangle(false, 1, false);
    Configuration c = configs.get("c");
    c.getAllInterfaces().remove("Loopback0");
    Interface exit = iface(c, "exit", "198.51.100.1/24", 1, false);
    exit.setIsis(null);
    c.getDefaultVrf()
        .setStaticRoutes(
            com.google.common.collect.ImmutableSortedSet.of(
                org.batfish.datamodel.StaticRoute.testBuilder()
                    .setNetwork(DEST)
                    .setNextHopInterface("exit")
                    .setAdministrativeCost(1)
                    .build()));
    exportPolicy(c, RoutingProtocol.STATIC, 20);
    Encoder e = encode(configs, 1);
    try {
      GraphEdge edge =
          e.getMainSlice().getGraph().getEdgeMap().get("c").stream()
              .filter(x -> x.getStart().getName().equals("exit"))
              .findFirst()
              .get();
      e.getSolver()
          .add(
              e.getCtx()
                  .mkEq(e.getSymbolicFailures().getFailedVariable(edge), e.getCtx().mkInt(1)));
      assertEquals(Status.SATISFIABLE, e.getSolver().check());
      must(e, e.getCtx().mkNot(best(e, "a").getPermitted()));
    } finally {
      e.getCtx().close();
    }
    exit.setActive(false);
    simulationRoute(configs, "a", DEST, null, 0);
  }

  @Test
  public void connectedRedistributionSupportsL1AndExplicitL2Policy() throws Exception {
    for (boolean l1 : new boolean[] {true, false}) {
      SortedMap<String, Configuration> configs = triangle(l1, 1, false);
      Configuration c = configs.get("c");
      c.getAllInterfaces().get("Loopback0").setIsis(null);
      exportPolicy(c, RoutingProtocol.CONNECTED, 5);
      if (!l1) {
        IsisProcess old = c.getDefaultVrf().getIsisProcess();
        IsisProcess.builder()
            .setVrf(c.getDefaultVrf())
            .setNetAddress(old.getNetAddress())
            .setLevel1(IsisLevelSettings.builder().setWideMetricsOnly(true).build())
            .setLevel2(old.getLevel2())
            .setExportPolicy("export")
            .build();
        java.util.List<org.batfish.datamodel.routing_policy.statement.Statement> statements =
            new java.util.ArrayList<>(c.getRoutingPolicies().get("export").getStatements());
        statements.add(
            0,
            new org.batfish.datamodel.routing_policy.statement.SetIsisLevel(
                new org.batfish.datamodel.routing_policy.expr.LiteralIsisLevel(
                    org.batfish.datamodel.isis.IsisLevel.LEVEL_2)));
        c.getRoutingPolicies().get("export").setStatements(statements);
      }
      simulationRoute(
          configs, "a", DEST, l1 ? RoutingProtocol.ISIS_EL1 : RoutingProtocol.ISIS_EL2, 35);
      Encoder e = encode(configs, 0);
      try {
        metric(e, "a", 35);
        must(
            e,
            best(e, "a")
                .getProtocolHistory()
                .checkIfValue(l1 ? Protocol.ISIS_EL1 : Protocol.ISIS_EL2));
      } finally {
        e.getCtx().close();
      }
    }
  }
}
