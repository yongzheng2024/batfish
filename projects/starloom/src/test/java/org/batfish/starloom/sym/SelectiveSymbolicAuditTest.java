package org.batfish.starloom.sym;

import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertNotNull;
import static org.junit.Assert.assertNull;
import static org.junit.Assert.assertTrue;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableMap;
import com.google.common.collect.ImmutableSet;
import java.io.IOException;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.List;
import java.util.Map;
import java.util.SortedMap;
import java.util.stream.Collectors;
import org.batfish.datamodel.AsPath;
import org.batfish.datamodel.Bgpv4Route;
import org.batfish.datamodel.ConcreteInterfaceAddress;
import org.batfish.datamodel.Configuration;
import org.batfish.datamodel.Flow;
import org.batfish.datamodel.Interface;
import org.batfish.datamodel.Ip;
import org.batfish.datamodel.IpAccessList;
import org.batfish.datamodel.IpProtocol;
import org.batfish.datamodel.LineAction;
import org.batfish.datamodel.OriginType;
import org.batfish.datamodel.OspfExternalRoute;
import org.batfish.datamodel.Prefix;
import org.batfish.datamodel.RoutingProtocol;
import org.batfish.datamodel.bgp.community.StandardCommunity;
import org.batfish.datamodel.ospf.OspfMetricType;
import org.batfish.datamodel.route.nh.NextHopDiscard;
import org.batfish.datamodel.routing_policy.Environment;
import org.batfish.datamodel.routing_policy.RoutingPolicy;
import org.batfish.datamodel.routing_policy.expr.BooleanExpr;
import org.batfish.datamodel.routing_policy.expr.Conjunction;
import org.batfish.datamodel.routing_policy.expr.Disjunction;
import org.batfish.datamodel.routing_policy.expr.ExplicitAsPathSet;
import org.batfish.datamodel.routing_policy.expr.MatchAsPath;
import org.batfish.datamodel.routing_policy.expr.NamedAsPathSet;
import org.batfish.datamodel.routing_policy.expr.Not;
import org.batfish.datamodel.routing_policy.expr.RegexAsPathSetElem;
import org.batfish.datamodel.routing_policy.statement.If;
import org.batfish.datamodel.routing_policy.statement.Statements;
import org.batfish.starloom.edit.BatfishConfigEditor;
import org.batfish.starloom.model.DeviceContract;
import org.batfish.starloom.model.NetworkIntent;
import org.batfish.starloom.model.PrefixTarget;
import org.batfish.starloom.model.ReactiveMessage.Option;
import org.batfish.starloom.model.StarLoomEdit;
import org.batfish.starloom.model.StarLoomEdit.Kind;
import org.batfish.starloom.model.SymbolicConstraint;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintOp;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintValue;
import org.batfish.starloom.model.SymbolicConstraint.ObservationPoint;
import org.batfish.starloom.model.SymbolicConstraint.ObservationStage;
import org.batfish.starloom.model.SymbolicConstraint.RouteField;
import org.batfish.starloom.reactive.ConstraintEvaluator;
import org.batfish.starloom.sim.BatfishSimulationAdapter;
import org.batfish.starloom.sim.BatfishSimulationAdapter.SimulationSnapshot;
import org.batfish.starloom.sim.PolicySliceInspector;
import org.batfish.starloom.sym.SelectiveSymbolicSimulator.SymbolicSimulationResult;
import org.batfish.starloom.sym.SymbolicRepairPlan.NodeSelectionDirective;
import org.batfish.starloom.sym.SymbolicRepairPlan.SelectionMode;
import org.batfish.starloom.sym.SymbolicRepairPlan.SymbolicAclLineEdit;
import org.batfish.starloom.sym.SymbolicRepairPlan.SymbolicEdgeDirective;
import org.batfish.starloom.sym.SymbolicRepairPlan.SymbolicFlowSpec;
import org.batfish.starloom.sym.SymbolicRepairPlan.SymbolicGeneratedRoute;
import org.batfish.starloom.sym.SymbolicRepairPlan.SymbolicRedistribution;
import org.batfish.starloom.sym.SymbolicRepairPlan.SyntheticClause;
import org.junit.Rule;
import org.junit.Test;
import org.junit.rules.TemporaryFolder;

/** Semantic regression oracles for the selective simulator and its concrete edit counterparts. */
public final class SelectiveSymbolicAuditTest {
  private static final String VRF = Configuration.DEFAULT_VRF_NAME;
  private static final Prefix P = Prefix.parse("192.0.2.0/24");
  private static final Prefix Q = Prefix.parse("198.51.100.0/24");
  private static final String OSPF = "ip ospf 1 area 0";
  private static final String ISIS = "ip router isis CORE";
  private static final Ip SRC = Ip.parse("203.0.113.9");
  private static final String TAGS = "set community 65001:1 65001:2";

  @Rule public TemporaryFolder temp = new TemporaryFolder();

  /** Directly addressed IOS peers. Interface Ethernet0/N connects to rN. */
  private static final class Router {
    final int id;
    final long asn;
    final List<String> config = new ArrayList<>();
    final List<String> bgp = new ArrayList<>();

    Router(int id, long asn) {
      this.id = id;
      this.asn = asn;
    }

    Router lines(String... lines) {
      config.addAll(ImmutableList.copyOf(lines));
      config.add("!");
      return this;
    }

    Router iface(String name, String address, String... options) {
      ConcreteInterfaceAddress addr = ConcreteInterfaceAddress.parse(address);
      config.add("interface " + name);
      config.add(
          " ip address "
              + addr.getIp()
              + " "
              + Ip.numSubnetBitsToSubnetMask(addr.getNetworkBits()));
      for (String option : options) {
        config.add(" " + option);
      }
      config.add("!");
      return this;
    }

    Router link(int other, String... options) {
      return iface("Ethernet0/" + other, linkIp(id, other) + "/30", options);
    }

    Router originate(Prefix prefix, int loopback) {
      Ip local = Ip.create(prefix.getStartIp().asLong() + (prefix.getPrefixLength() == 32 ? 0 : 1));
      iface("Loopback" + loopback, local + "/" + prefix.getPrefixLength());
      bgp.add(
          " network "
              + prefix.getStartIp()
              + " mask "
              + Ip.numSubnetBitsToSubnetMask(prefix.getPrefixLength()));
      return this;
    }

    Router peer(int other, long remoteAs, String... options) {
      String neighbor = " neighbor " + linkIp(other, id) + " ";
      bgp.add(neighbor + "remote-as " + remoteAs);
      for (String option : options) {
        bgp.add(neighbor + option);
      }
      return this;
    }

    Router ospf(String... commands) {
      config.add("router ospf 1");
      config.add(" router-id " + routerId(id));
      return lines(commands);
    }

    Router isis() {
      return lines(
          "router isis CORE", " net 49.0001.0000.0000.000" + id + ".00", " is-type level-2-only");
    }

    String render() {
      List<String> lines = new ArrayList<>();
      lines.add("hostname r" + id);
      lines.addAll(config);
      if (asn != 0) {
        lines.add("router bgp " + asn);
        lines.add(" bgp router-id " + routerId(id));
        lines.addAll(bgp);
        lines.add("!");
      }
      return String.join("\n", lines) + "\n";
    }
  }

  private static Ip routerId(int id) {
    return Ip.parse("10.255.0." + id);
  }

  private static Ip linkIp(int owner, int other) {
    return Ip.parse(
        "10."
            + Math.min(owner, other)
            + "."
            + Math.max(owner, other)
            + (owner < other ? ".1" : ".2"));
  }

  private SimulationSnapshot snapshot(Router... routers) throws IOException {
    Path directory = temp.newFolder().toPath();
    for (Router router : routers) {
      Files.write(
          directory.resolve("r" + router.id + ".cfg"),
          router.render().getBytes(StandardCharsets.UTF_8));
    }
    return BatfishSimulationAdapter.simulateFromConfigsDir(directory);
  }

  private static Router origin(String... peerOptions) {
    return new Router(1, 65001).link(2).originate(P, 0).originate(Q, 1).peer(2, 65002, peerOptions);
  }

  private static Router receiver(String... peerOptions) {
    return new Router(2, 65002).link(1).peer(1, 65001, peerOptions);
  }

  private static SymbolicRepairPlan.Builder scope(Prefix... prefixes) {
    return SymbolicRepairPlan.builder().addTargetPrefixes(ImmutableList.copyOf(prefixes));
  }

  private static SymbolicSimulationResult run(
      SimulationSnapshot base, SymbolicRepairPlan plan, NetworkIntent... goals) {
    List<NetworkIntent> requested = ImmutableList.copyOf(goals);
    return SelectiveSymbolicSimulator.simulate(
        base, new PolicySliceInspector(base), plan, requested, requested);
  }

  private static SymbolicConstraint present(String dev, String vrf, Prefix p, boolean value) {
    return new SymbolicConstraint(
        ObservationPoint.bestRoute(vrf, dev, PrefixTarget.of(p), RouteField.PRESENT),
        ConstraintOp.EQ,
        ConstraintValue.ofBool(value));
  }

  private static NetworkIntent intent(SymbolicConstraint... goals) {
    ObservationPoint point = goals[0].getLhs();
    return NetworkIntent.ofConstraints(
        goals[0].canonicalKey(),
        "audit",
        point.getDevice(),
        point.getVrf(),
        point.getTarget(),
        ImmutableList.copyOf(goals));
  }

  private static NetworkIntent reach(String dev, Prefix p) {
    return intent(
        new SymbolicConstraint(
            ObservationPoint.forwarding(VRF, dev, PrefixTarget.of(p), RouteField.PRESENT),
            ConstraintOp.EQ,
            ConstraintValue.ofBool(true)));
  }

  private static SymbolicRouteState best(SymbolicSimulationResult result, String dev, Prefix p) {
    String key = SymbolicRepairPlan.nodeKey(dev, VRF, p);
    SymbolicRouteState route = result.getConvergedRoutes().get(key);
    assertNotNull(
        "Expected installed route at " + key + ", conflicts " + result.getConflicts(), route);
    return route;
  }

  private static SymbolicRouteState edge(
      SymbolicSimulationResult result, int from, int to, Prefix p) {
    String key = SymbolicRepairPlan.edgeKey(VRF, "r" + from, "r" + to, p);
    SymbolicRouteState route = result.getEdgeRoutes().get(key);
    assertNotNull("Missing session observation " + key, route);
    return route;
  }

  private static SymbolicRouteState received(
      SymbolicSimulationResult result, int from, int to, Prefix p) {
    SymbolicRouteState route = edge(result, from, to, p);
    assertTrue(
        "Expected advertisement r" + from + " -> r" + to + " for " + p,
        route.isReachableCandidate());
    return route;
  }

  private static StarLoomEdit edit(Kind kind, String owner, String object, String... params) {
    ImmutableMap.Builder<String, String> map = ImmutableMap.builder();
    for (int i = 0; i < params.length; i += 2) {
      map.put(params[i], params[i + 1]);
    }
    return new StarLoomEdit(kind, owner, object, map.build(), kind.name());
  }

  private static SymbolicRepairPlan edits(
      SimulationSnapshot base, List<StarLoomEdit> changes, NetworkIntent... goals) {
    Option option =
        new Option(
            "audit",
            ImmutableList.of(),
            ImmutableList.of(),
            changes,
            ImmutableList.of(),
            ImmutableList.of(),
            ImmutableList.of());
    return SymbolicRepairPlan.fromReactivePlan(
        base,
        new PolicySliceInspector(base),
        ImmutableList.copyOf(goals),
        ImmutableList.of(option),
        ImmutableList.of());
  }

  private static void assertPresenceClosure(SymbolicSimulationResult result) {
    for (DeviceContract consumer : result.getContracts().values()) {
      for (SymbolicConstraint a : consumer.getAssumptions()) {
        ObservationPoint point = a.getLhs();
        assertEquals(ObservationStage.BEST_ROUTE, point.getStage());
        if (point.getField() != RouteField.PRESENT) {
          continue;
        }
        DeviceContract provider =
            result
                .getContracts()
                .get(DeviceContract.contractKey(point.getDevice(), point.getVrf()));
        assertNotNull(a.canonicalKey(), provider);
        assertTrue(a.canonicalKey(), provider.getGuarantees().contains(a));
        for (Prefix p : point.getTarget().getMembers()) {
          SymbolicRouteState actual =
              result
                  .getConvergedRoutes()
                  .get(SymbolicRepairPlan.nodeKey(point.getDevice(), point.getVrf(), p));
          assertEquals(
              consumer.getContractKey() + " assumes " + a.canonicalKey(),
              a.getRhs().getBoolValue().booleanValue(),
              actual != null && actual.isReachableCandidate());
        }
      }
    }
  }

  @Test
  public void affineCancellationAndTouchingDomains() {
    SymInt x = SymInt.symbolicVar("cost", -2, 4);
    SymInt y = SymInt.symbolicVar("delay", 1, 3);
    SymInt a = x.add(y).addConstant(7);
    SymInt b = SymInt.withSymbolicDelta(7, "delay", 1, 3).add(x);
    assertEquals(6L, a.getMinValue());
    assertEquals(14L, a.getMaxValue());
    assertEquals(SymInt.Order.DEFINITELY_EQUAL, a.compareDomain(b));
    assertFalse(a.canBeGreaterThan(b));
    assertFalse(a.canBeLessThan(b));
    assertFalse(a.canEqual(b.addConstant(1)));
    SymInt z = SymInt.symbolicVar("other", 14, 20);
    assertEquals(SymInt.Order.MAY_BE_LESS_OR_EQUAL, a.compareDomain(z));
    assertTrue(a.canEqual(z));
    assertTrue(a.canBeLessThan(z));
    assertFalse(a.canBeGreaterThan(z));
  }

  @Test
  public void partiallySharedTermsAndIntegerHolesRequireAWitness() {
    SymInt x = SymInt.symbolicVar("x", 0, 3);
    SymInt y = SymInt.symbolicVar("y", 1, 2);
    SymInt sum = x.add(y);
    SymInt fixed = x.clampBounds(2, 2);
    // Every valuation has x+y > x. The only values of 2*x are 0, 2, 4 and 6.
    assertEquals(
        "ordering, strict inequalities, equality, parity, and singleton equality",
        ImmutableList.of(
            SymInt.Order.DEFINITELY_GREATER,
            false,
            true,
            false,
            false,
            SymInt.Order.DEFINITELY_EQUAL),
        ImmutableList.of(
            sum.compareDomain(x),
            sum.canBeLessThan(x),
            sum.canBeGreaterThan(x),
            sum.canEqual(x),
            x.add(x).canEqual(SymInt.concrete(3)),
            fixed.compareDomain(SymInt.concrete(2))));
  }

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

  private static SymbolicRedistribution redistribute(
      int router, RoutingProtocol from, RoutingProtocol to, String policy, long metric) {
    return new SymbolicRedistribution("r" + router, VRF, from, to, policy, null, metric);
  }

  @Test
  public void staticRedistributionContractsUseInstalledRouteAttributes() throws IOException {
    Router source =
        new Router(1, 0)
            .link(2)
            .iface("Loopback0", "192.0.2.1/24")
            .iface("Loopback1", "198.51.100.1/24");
    Router border =
        new Router(2, 65002)
            .link(1)
            .link(3)
            .peer(3, 65003, "send-community")
            .lines(
                "ip route 192.0.2.0 255.255.255.0 " + linkIp(1, 2),
                "ip route 198.51.100.0 255.255.255.0 " + linkIp(1, 2),
                "ip prefix-list TARGET permit " + P)
            .lines(
                "route-map RED permit 10",
                " match ip address prefix-list TARGET",
                " set metric 41",
                " set community 65002:41")
            .lines("route-map RED deny 20");
    Router sink =
        new Router(3, 65003)
            .link(2)
            .peer(2, 65002, "route-map IMPORT in")
            .lines("ip community-list standard TAGGED permit 65002:41")
            .lines("route-map IMPORT permit 10", " match community TAGGED");
    SimulationSnapshot before = snapshot(source, border, sink);
    assertNull(new PolicySliceInspector(before).getBgpBest("r3", P));
    border.bgp.add(" redistribute static route-map RED");
    SimulationSnapshot after = snapshot(source, border, sink);
    PolicySliceInspector reference = new PolicySliceInspector(after);
    assertEquals(41L, reference.getBgpBest("r3", P).getMetric().longValue());
    assertNull(reference.getBgpBest("r3", Q));
    ConstraintEvaluator installed = new ConstraintEvaluator(after);
    List<String> invalid = new ArrayList<>();

    SymbolicRepairPlan overlay =
        scope(P, Q)
            .addSymbolicRedistribution(
                redistribute(2, RoutingProtocol.STATIC, RoutingProtocol.BGP, "RED", 5))
            .build();
    Map<String, SymbolicSimulationResult> results =
        ImmutableMap.of(
            "symbolic rule", run(before, overlay, reach("r3", P)),
            "concrete rule", run(after, scope(P, Q).build(), reach("r3", P)));
    for (Map.Entry<String, SymbolicSimulationResult> entry : results.entrySet()) {
      SymbolicSimulationResult result = entry.getValue();
      assertTrue(result.getConflicts().toString(), result.isFeasible());
      assertEquals(RoutingProtocol.STATIC, best(result, "r2", P).getProtocol());
      assertEquals(41L, received(result, 2, 3, P).getMed().getConstant());
      assertFalse(edge(result, 2, 3, Q).isReachableCandidate());
      assertTrue(
          result
              .getContracts()
              .get("r3|default")
              .getAssumptions()
              .contains(present("r2", VRF, P, true)));
      assertPresenceClosure(result);
      for (SymbolicConstraint assumption :
          result.getContracts().get("r3|default").getAssumptions()) {
        if (!installed.evaluate(assumption)) {
          invalid.add(entry.getKey() + " assumes " + assumption.canonicalKey());
        }
      }
      long distance = best(result, "r3", P).getAdminDistance().getConstant();
      if (distance != reference.getBgpBest("r3", P).getAdministrativeCost()) {
        invalid.add(entry.getKey() + " installed eBGP at distance " + distance);
      }
    }
    assertEquals(
        "The redistribution policy sets the tag on BGP output at r2. Its installed route"
            + " is static. Both the concrete and symbolic rule must yield valid assumptions.",
        ImmutableList.of(),
        invalid);
  }

  @Test
  public void mutualRedistributionClosesAcrossOspfBgpAndIsis() throws IOException {
    Prefix loop = Prefix.parse("192.0.2.7/32");
    Router r1 = new Router(1, 0).link(2, OSPF).iface("Loopback0", loop.toString(), OSPF).ospf();
    Router r2 = new Router(2, 65002).link(1, OSPF).link(3).ospf().peer(3, 65003);
    Router r3 = new Router(3, 65003).link(2).link(4, ISIS).isis().peer(2, 65002);
    Router r4 = new Router(4, 65004).link(3, ISIS).link(5).isis().peer(5, 65005);
    Router r5 = new Router(5, 65005).link(4).peer(4, 65004);
    SimulationSnapshot base = snapshot(r1, r2, r3, r4, r5);
    assertNull(new PolicySliceInspector(base).getBgpBest("r5", loop));
    SymbolicRepairPlan.Builder plan =
        scope(loop, Q)
            .addSymbolicRedistribution(
                redistribute(2, RoutingProtocol.OSPF, RoutingProtocol.BGP, null, 7))
            .addSymbolicRedistribution(
                redistribute(3, RoutingProtocol.BGP, RoutingProtocol.ISIS_L2, null, 12))
            .addSymbolicRedistribution(
                redistribute(4, RoutingProtocol.ISIS_L2, RoutingProtocol.BGP, null, 9));
    assertRedistributionChain(run(base, plan.build(), reach("r5", loop)), loop);
    plan.addSymbolicRedistribution(
        redistribute(3, RoutingProtocol.ISIS_L2, RoutingProtocol.BGP, null, 7));
    assertRedistributionChain(run(base, plan.build(), reach("r5", loop)), loop);
  }

  private static void assertRedistributionChain(SymbolicSimulationResult result, Prefix loop) {
    RoutingProtocol[] installed = {
      RoutingProtocol.CONNECTED,
      RoutingProtocol.OSPF,
      RoutingProtocol.BGP,
      RoutingProtocol.ISIS_EL2,
      RoutingProtocol.BGP
    };
    for (int i = 1; i <= 5; i++) {
      String dev = "r" + i;
      SymbolicRouteState route = best(result, dev, loop);
      assertEquals(dev + " " + route, installed[i - 1], route.getProtocol());
      if (i > 1) {
        assertEquals(dev + " " + route, "r" + (i - 1), route.getNextHopPeer());
      }
    }
    assertTrue(result.getConflicts().toString(), result.isFeasible());
    assertTrue(result.isDependencyGraphAcyclic());
    for (int i = 1; i <= 5; i++) {
      assertNull(result.getConvergedRoutes().get(SymbolicRepairPlan.nodeKey("r" + i, VRF, Q)));
      if (i > 1) {
        assertTrue(
            "Missing upstream prerequisite on r" + i,
            result
                .getContracts()
                .get("r" + i + "|default")
                .getAssumptions()
                .contains(present("r" + (i - 1), VRF, loop, true)));
      }
    }
    assertEquals(9L, received(result, 4, 5, loop).getMed().getConstant());
    assertPresenceClosure(result);
  }

  @Test
  public void ospfRedistributionHonorsE2TieE1PrecedenceAndPolicyMetric() throws IOException {
    Router source = origin().link(3).peer(3, 65003);
    Router far = receiver().link(4, OSPF).ospf().lines("route-map COST permit 10", " set metric 3");
    Router near = new Router(3, 65003).link(1).link(4, OSPF).peer(1, 65001).ospf();
    Router core =
        new Router(4, 0).link(2, OSPF, "ip ospf cost 40").link(3, OSPF, "ip ospf cost 3").ospf();
    SimulationSnapshot base = snapshot(source, far, near, core);
    SymbolicRedistribution cheapInternal =
        redistribute(3, RoutingProtocol.BGP, RoutingProtocol.OSPF_E2, null, 20);
    for (RoutingProtocol farType :
        ImmutableList.of(RoutingProtocol.OSPF_E2, RoutingProtocol.OSPF_E1)) {
      SymbolicSimulationResult result =
          run(
              base,
              scope(P)
                  .addSymbolicRedistribution(cheapInternal)
                  .addSymbolicRedistribution(
                      redistribute(2, RoutingProtocol.BGP, farType, null, 20))
                  .build());
      SymbolicRouteState winner = best(result, "r4", P);
      assertEquals(farType, winner.getProtocol());
      assertEquals(farType == RoutingProtocol.OSPF_E1 ? "r2" : "r3", winner.getNextHopPeer());
      assertEquals(
          farType == RoutingProtocol.OSPF_E1 ? 60 : 3, winner.getIgpMetric().getConstant());
    }
    SymbolicSimulationResult result =
        run(
            base,
            scope(P)
                .addSymbolicRedistribution(cheapInternal)
                .addSymbolicRedistribution(
                    redistribute(2, RoutingProtocol.BGP, RoutingProtocol.OSPF_E2, "COST", 20))
                .build());
    Bgpv4Route input = new PolicySliceInspector(base).getBgpBest("r2", P);
    assertNotNull(input);
    OspfExternalRoute.Builder external = OspfExternalRoute.builder().setMetric(20);
    RoutingPolicy policy = base.getConfigurations().get("r2").getRoutingPolicies().get("COST");
    assertTrue(policy.process(input, external, Environment.Direction.OUT));
    assertEquals(3L, external.getMetric());
    assertEquals(
        "route-map metric takes precedence over the redistribution seed",
        external.getMetric(),
        best(result, "r4", P).getOspfExternalMetric().getConstant());
    assertEquals("r2", best(result, "r4", P).getNextHopPeer());
  }

  @Test
  public void alternatingDomainsReachTheLastRedistributionBoundary() throws IOException {
    // Four distinct OSPF islands separated by eBGP, with no path back to a previous AS.
    Router[] chain = new Router[10];
    SymbolicRepairPlan.Builder plan = scope(P);
    for (int i = 0; i < chain.length; i++) {
      chain[i] = new Router(i + 1, 65001 + i);
    }
    chain[0].originate(P, 0);
    for (int i = 0; i + 1 < chain.length; i++) {
      Router left = chain[i];
      Router right = chain[i + 1];
      if (i % 2 == 0) {
        left.link(right.id).peer(right.id, right.asn);
        right.link(left.id).peer(left.id, left.asn);
      } else {
        left.link(right.id, OSPF).ospf();
        right.link(left.id, OSPF).ospf();
        plan.addSymbolicRedistribution(
            redistribute(left.id, RoutingProtocol.BGP, RoutingProtocol.OSPF_E2, null, 20));
        plan.addSymbolicRedistribution(
            redistribute(right.id, RoutingProtocol.OSPF, RoutingProtocol.BGP, null, 20));
      }
    }
    SimulationSnapshot base = snapshot(chain);
    SymbolicSimulationResult result = run(base, plan.build());
    for (int i = 1; i < chain.length - 1; i += 2) {
      chain[i].ospf(" redistribute bgp " + chain[i].asn + " subnets");
      chain[i + 1].bgp.add(" redistribute ospf 1 match external 2");
    }
    SimulationSnapshot wired = snapshot(chain);
    assertNotNull(
        "Concrete Batfish must reach the last AS",
        new PolicySliceInspector(wired).getBgpBest("r10", P));
    assertEquals("r9", best(result, "r10", P).getNextHopPeer());
  }

  @Test
  public void concreteDefaultOriginateFindsAnUntargetedContributor() throws IOException {
    Router border =
        new Router(1, 65001)
            .link(2)
            .link(3)
            .lines("ip prefix-list TRIGGER permit " + Q)
            .lines("route-map GEN permit 10", " match ip address prefix-list TRIGGER")
            .peer(2, 65002, "default-originate")
            .peer(3, 65003, "default-originate route-map GEN");
    Router r2 = receiver();
    Router r3 = new Router(3, 65003).link(1).peer(1, 65001);
    SimulationSnapshot before = snapshot(border, r2, r3);
    assertNull(new PolicySliceInspector(before).getBgpBest("r3", Prefix.ZERO));
    SymbolicSimulationResult blocked = run(before, scope(Prefix.ZERO).build());
    received(blocked, 1, 2, Prefix.ZERO);
    assertFalse(edge(blocked, 1, 3, Prefix.ZERO).isReachableCandidate());
    border.lines("ip route " + Q.getStartIp() + " 255.255.255.0 Null0");
    SimulationSnapshot after = snapshot(border, r2, r3);
    assertNotNull(
        "Conditional generated default in concrete Adj-RIB-In",
        new PolicySliceInspector(after).getBgpBest("r3", Prefix.ZERO));
    received(run(after, scope(Prefix.ZERO, Q).build()), 1, 3, Prefix.ZERO);
    received(run(after, scope(Prefix.ZERO).build()), 1, 3, Prefix.ZERO);
  }

  @Test
  public void peerGeneratedDefaultHasSatisfiableUpstreamAssumptions() throws IOException {
    Router border =
        new Router(1, 65001)
            .link(2)
            .link(3)
            .lines("route-map ATTR permit 10", " set metric 37", " set community 65001:9")
            .peer(2, 65002, "send-community")
            .peer(3, 65003);
    Router sibling = new Router(3, 65003).link(1).peer(1, 65001);
    SimulationSnapshot base = snapshot(border, receiver(), sibling);
    SymbolicRepairPlan plan =
        scope(Prefix.ZERO)
            .addSymbolicGeneratedRoute(
                new SymbolicGeneratedRoute("r1", VRF, "r2", Prefix.ZERO, null, "ATTR"))
            .build();
    NetworkIntent consumer = intent(present("r2", VRF, Prefix.ZERO, true));
    SymbolicSimulationResult result = run(base, plan, consumer);
    SymbolicRouteState advertised = received(result, 1, 2, Prefix.ZERO);
    assertEquals(37L, advertised.getMed().getConstant());
    assertEquals(
        ImmutableSet.of(StandardCommunity.parse("65001:9")), advertised.getConcreteCommunities());
    assertFalse(edge(result, 1, 3, Prefix.ZERO).isReachableCandidate());
    assertNull(result.getConvergedRoutes().get(SymbolicRepairPlan.nodeKey("r1", VRF, Prefix.ZERO)));
    assertTrue(result.getConflicts().toString(), result.isFeasible());
    assertTrue(
        result
            .getContracts()
            .get("r2|default")
            .getGuarantees()
            .containsAll(consumer.getGoalConstraints()));
    border.bgp.add(" neighbor " + linkIp(2, 1) + " default-originate");
    SimulationSnapshot enabled = snapshot(border, receiver(), sibling);
    ConstraintEvaluator real = new ConstraintEvaluator(enabled);
    assertTrue(real.evaluateIntent(consumer));
    assertTrue(real.evaluate(present("r1", VRF, Prefix.ZERO, false)));
    Map<String, SymbolicSimulationResult> generated =
        ImmutableMap.of(
            "symbolic", result, "configured", run(enabled, scope(Prefix.ZERO).build(), consumer));
    List<String> invalid = new ArrayList<>();
    for (Map.Entry<String, SymbolicSimulationResult> entry : generated.entrySet()) {
      SymbolicSimulationResult replay = entry.getValue();
      assertTrue(replay.getConflicts().toString(), replay.isFeasible());
      received(replay, 1, 2, Prefix.ZERO);
      for (DeviceContract c : replay.getContracts().values()) {
        for (SymbolicConstraint premise : c.getAssumptions()) {
          if (!real.evaluate(premise)) {
            invalid.add(
                entry.getKey() + " " + c.getDevice() + " assumes " + premise.canonicalKey());
          }
        }
        for (SymbolicConstraint guarantee : c.getGuarantees()) {
          if (!real.evaluate(guarantee)) {
            invalid.add(
                entry.getKey() + " " + c.getDevice() + " promises " + guarantee.canonicalKey());
          }
        }
      }
    }
    assertEquals("Every A and G must hold for the generated default", ImmutableList.of(), invalid);
  }

  private static MatchAsPath named(String name) {
    return new MatchAsPath(new NamedAsPathSet(name));
  }

  private static MatchAsPath explicit(String regex) {
    return new MatchAsPath(new ExplicitAsPathSet(new RegexAsPathSetElem(regex)));
  }

  private static RoutingPolicy guardPolicy(Configuration cfg, String name, BooleanExpr guard) {
    If clause =
        new If(
            "~10~",
            guard,
            ImmutableList.of(Statements.ReturnTrue.toStaticStatement()),
            ImmutableList.of(Statements.ReturnLocalDefaultAction.toStaticStatement()));
    return RoutingPolicy.builder()
        .setName(name)
        .setOwner(cfg)
        .setStatements(ImmutableList.of(clause))
        .build();
  }

  private static Bgpv4Route probe(AsPath path) {
    return Bgpv4Route.testBuilder()
        .setNetwork(P)
        .setReceivedFromIp(Ip.ZERO)
        .setOriginType(OriginType.IGP)
        .setAsPath(path)
        .build();
  }

  @Test
  public void orderedPrependsAndEmptyPathAgreeWithBatfishRegexes() throws IOException {
    Router r1 =
        origin("route-map OUT out")
            .lines("ip as-path access-list 10 permit ^$")
            .lines(
                "route-map OUT permit 10",
                " match as-path 10",
                " set as-path prepend 65110 65120 65110");
    SimulationSnapshot base = snapshot(r1, receiver());
    SortedMap<String, Configuration> configs =
        BatfishConfigEditor.cloneMutableConfigurations(base.getConfigurations());
    // ExplicitAsPathSet matches non-empty paths with a leading space in Batfish IR.
    guardPolicy(configs.get("r2"), "ORDERED", explicit("^ 65001 65110 65120 65110$"));
    guardPolicy(configs.get("r2"), "WRONG", explicit("^ 65001 65120 65110 65110$"));
    base = BatfishSimulationAdapter.simulateFromConfigurations(configs);
    AsPath reference = new PolicySliceInspector(base).getBgpBest("r2", P).getAsPath();
    assertEquals(AsPath.ofSingletonAsSets(65001L, 65110L, 65120L, 65110L), reference);
    SymbolicRepairPlan.Builder plan =
        scope(P)
            .putClauseAttrOverride("r1|route_map|OUT", 10, "aspathprepend", "65110,65120,65110");
    for (String name : ImmutableList.of("ORDERED", "WRONG")) {
      plan.putAttachedPeerPolicy(VRF, "r2", "r1", "import", name);
      SymbolicRouteState route = edge(run(base, plan.build()), 1, 2, P);
      assertEquals(name, name.equals("ORDERED"), route.isReachableCandidate());
      if (route.isReachableCandidate()) {
        assertEquals(reference, route.toBatfishAsPath());
        assertEquals(reference.length(), route.getAsPathLen().getConstant());
      }
    }
  }

  @Test
  public void compoundAsPathGuardsRetainTheirBooleanStructure() throws IOException {
    Router sink =
        receiver()
            .lines(
                "ip as-path access-list 10 permit ^65001$",
                "ip as-path access-list 20 permit ^65099$");
    SimulationSnapshot base = snapshot(origin(), sink);
    SortedMap<String, Configuration> configs =
        BatfishConfigEditor.cloneMutableConfigurations(base.getConfigurations());
    BooleanExpr yes = named("10");
    BooleanExpr no = named("20");
    BooleanExpr either = new Disjunction(ImmutableList.of(yes, no));
    List<BooleanExpr> guards =
        ImmutableList.of(
            new Conjunction(ImmutableList.of(yes, no)),
            either,
            new Not(yes),
            new Not(no),
            new Conjunction(ImmutableList.of(either, new Not(no))));
    List<Boolean> reference = new ArrayList<>();
    Bgpv4Route input = probe(AsPath.ofSingletonAsSets(65001L));
    for (int i = 0; i < guards.size(); i++) {
      RoutingPolicy policy = guardPolicy(configs.get("r2"), "GUARD" + i, guards.get(i));
      reference.add(policy.process(input, input.toBuilder(), Environment.Direction.IN));
    }
    assertEquals(ImmutableList.of(false, true, false, true, true), reference);
    base = BatfishSimulationAdapter.simulateFromConfigurations(configs);
    List<Boolean> observed = new ArrayList<>();
    for (int i = 0; i < guards.size(); i++) {
      String name = "GUARD" + i;
      SymbolicRepairPlan plan =
          scope(P)
              .putAttachedPeerPolicy(VRF, "r2", "r1", "import", name)
              .putClauseAttrOverride("r2|route_map|" + name, 10, "localpref", "150")
              .build();
      observed.add(edge(run(base, plan), 1, 2, P).isReachableCandidate());
    }
    assertEquals("AND, OR, NOT true, NOT false, nested AND/OR/NOT", reference, observed);
  }

  @Test
  public void asPathListRebindCanBeMaterialized() throws IOException {
    Router r2 =
        receiver("route-map IN in")
            .lines(
                "ip as-path access-list 10 permit ^$", "ip as-path access-list 20 permit ^65001$")
            .lines("route-map IN permit 10", " match as-path 10");
    SimulationSnapshot base = snapshot(origin(), r2);
    assertNull(new PolicySliceInspector(base).getBgpBest("r2", P));
    List<StarLoomEdit> changes =
        ImmutableList.of(
            edit(
                Kind.REBIND_RM_OBJECT,
                "r2",
                "IN",
                "seq",
                "10",
                "objectType",
                "as_path_list",
                "oldObject",
                "10",
                "newObject",
                "20"));
    NetworkIntent goal = intent(present("r2", VRF, P, true));
    received(run(base, edits(base, changes, goal), goal), 1, 2, P);
    SortedMap<String, Configuration> concrete =
        BatfishConfigEditor.applyEdits(base.getConfigurations(), base.getLayer3Topology(), changes);
    Bgpv4Route input = probe(AsPath.ofSingletonAsSets(65001L));
    assertTrue(
        concrete
            .get("r2")
            .getRoutingPolicies()
            .get("IN")
            .process(input, input.toBuilder(), Environment.Direction.IN));
  }

  @Test
  public void jointLocalPreferenceRequirementsNeedOneAssignment() throws IOException {
    SimulationSnapshot base = snapshot(origin(), receiver());
    SymbolicEdgeDirective tune =
        SymbolicEdgeDirective.symbolicTune(
            100L, 200L, null, null, null, null, ImmutableSet.of(), ImmutableSet.of(), false, false);
    SymbolicRepairPlan plan = scope(P).putEdgeDirective(VRF, "r1", "r2", P, tune).build();
    ObservationPoint lp =
        ObservationPoint.bestRoute(VRF, "r2", PrefixTarget.of(P), RouteField.LOCAL_PREF);
    SymbolicConstraint low =
        new SymbolicConstraint(lp, ConstraintOp.LE, ConstraintValue.ofLong(120));
    SymbolicConstraint high =
        new SymbolicConstraint(lp, ConstraintOp.GE, ConstraintValue.ofLong(180));
    assertTrue(run(base, plan, intent(low)).isFeasible());
    assertTrue(run(base, plan, intent(high)).isFeasible());
    NetworkIntent both = intent(low, high);
    SymbolicSimulationResult result = run(base, plan, both);
    assertEquals(ImmutableList.of(both), result.getUnsatisfiedViolatedIntents());
    assertFalse(result.isFeasible());
    assertFalse(result.getConflicts().isEmpty());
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

  private static StarLoomEdit attribute(
      String owner, String policy, int seq, String attr, String value) {
    return edit(
        Kind.SET_RM_ATTRIBUTE,
        owner,
        policy,
        "seq",
        Integer.toString(seq),
        "attribute",
        attr,
        "value",
        value);
  }

  @Test
  public void clonedPolicyDeletesCommunitiesUsingTheNewList() throws IOException {
    Router source =
        origin("route-map TAG out", "send-community")
            .link(3)
            .peer(3, 65003, "route-map TAG out", "send-community")
            .lines("route-map TAG permit 10", " " + TAGS);
    Router r2 =
        receiver("route-map ORIGINAL in")
            .lines("route-map ORIGINAL permit 20")
            .lines("ip prefix-list TARGET permit " + P);
    SimulationSnapshot base = snapshot(source, r2, new Router(3, 65003).link(1).peer(1, 65001));
    List<StarLoomEdit> changes =
        ImmutableList.of(
            edit(Kind.CREATE_COMMUNITY_LIST, "r2", "REMOVE", "communities", "65001:1"),
            edit(Kind.CREATE_ROUTE_MAP, "r2", "COPY"),
            edit(
                Kind.ATTACH_PEER_POLICY,
                "r2",
                "COPY",
                "direction",
                "in",
                "peerDevice",
                "r1",
                "routeMap",
                "COPY"),
            edit(
                Kind.ADD_RM_CLAUSE,
                "r2",
                "COPY",
                "seq",
                "10",
                "action",
                "PERMIT",
                "matchPrefixLists",
                "TARGET"),
            edit(Kind.ADD_RM_CLAUSE, "r2", "COPY", "seq", "20", "action", "PERMIT"),
            attribute("r2", "COPY", 10, "deleteCommunityList", "REMOVE"),
            attribute("r2", "COPY", 20, "deleteAllCommunities", "true"));
    NetworkIntent p = intent(present("r2", VRF, P, true));
    NetworkIntent q = intent(present("r2", VRF, Q, true));
    SimulationSnapshot after =
        BatfishSimulationAdapter.simulateFromConfigurations(
            BatfishConfigEditor.applyEdits(
                base.getConfigurations(), base.getLayer3Topology(), changes));
    PolicySliceInspector ref = new PolicySliceInspector(after);
    StandardCommunity keep = StandardCommunity.parse("65001:2");
    assertEquals(ImmutableSet.of(keep), ref.getBgpBest("r2", P).getStandardCommunities());
    SymbolicSimulationResult result = run(base, edits(base, changes, p, q), p, q);
    assertTrue(result.getSharedObjectSliceOverlaps().isEmpty());
    assertEquals(
        ImmutableSet.of(StandardCommunity.parse("65001:1"), keep),
        best(result, "r3", P).getConcreteCommunities());
    assertTrue(best(result, "r2", Q).getConcreteCommunities().isEmpty());
    assertEquals(
        ref.getBgpBest("r2", P).getStandardCommunities(),
        best(result, "r2", P).getConcreteCommunities());
  }

  @Test
  public void insertReplaceAndAsPathGuardAgreeAcrossEditAppliers() throws IOException {
    Router sink =
        receiver("route-map IN in")
            .lines("ip as-path access-list 20 permit ^65099$")
            .lines("route-map IN deny 20");
    SimulationSnapshot base = snapshot(origin(), sink);
    NetworkIntent p = intent(present("r2", VRF, P, true));
    Bgpv4Route wire = probe(AsPath.ofSingletonAsSets(65001L));
    List<Boolean> decisions = new ArrayList<>();
    for (StarLoomEdit add :
        ImmutableList.of(
            edit(Kind.ADD_RM_CLAUSE, "r2", "IN", "seq", "15", "action", "PERMIT"),
            edit(Kind.ADD_RM_CLAUSE, "r2", "IN", "seq", "20", "action", "PERMIT"),
            edit(
                Kind.ADD_RM_CLAUSE,
                "r2",
                "IN",
                "seq",
                "15",
                "action",
                "PERMIT",
                "matchAsPathLists",
                "20"))) {
      List<StarLoomEdit> change = ImmutableList.of(add);
      decisions.add(edge(run(base, edits(base, change, p)), 1, 2, P).isReachableCandidate());
      Configuration concrete =
          BatfishConfigEditor.applyEdits(base.getConfigurations(), base.getLayer3Topology(), change)
              .get("r2");
      decisions.add(
          concrete
              .getRoutingPolicies()
              .get("IN")
              .process(wire, wire.toBuilder(), Environment.Direction.IN));
    }
    assertEquals(
        "Symbolic/concrete pairs for insertion, replacement, and a nonmatching AS list",
        ImmutableList.of(true, true, true, true, false, false),
        decisions);
  }

  private static Flow packet(IpProtocol protocol, Integer srcPort, Integer dstPort) {
    Flow.Builder builder =
        Flow.builder()
            .setIngressNode("r2")
            .setSrcIp(SRC)
            .setDstIp(Ip.parse("192.0.2.1"))
            .setIpProtocol(protocol)
            .setSrcPort(srcPort)
            .setDstPort(dstPort);
    if (protocol == IpProtocol.ICMP) {
      builder.setIcmpType(8).setIcmpCode(0);
    }
    return builder.build();
  }

  private static boolean permits(Configuration config, String ifaceName, boolean ingress, Flow f) {
    Interface iface = config.getAllInterfaces().get(ifaceName);
    IpAccessList acl = ingress ? iface.getIncomingFilter() : iface.getOutgoingFilter();
    return acl == null
        || acl.filter(f, ifaceName, config.getIpAccessLists(), config.getIpSpaces()).getAction()
            == LineAction.PERMIT;
  }

  // The reactive entry point translates the edits but has no packet argument. Replay its exact
  // bindings and ordered line edits in the builder that accepts a per-prefix flow.
  private static void copyFilter(
      SymbolicRepairPlan changes,
      SymbolicRepairPlan.Builder probe,
      String owner,
      String iface,
      String direction,
      String acl) {
    if (changes.hasIfaceAclBinding(owner, iface, direction)) {
      probe.putIfaceAclBinding(
          owner, iface, direction, changes.getIfaceAclBinding(owner, iface, direction));
    }
    for (SymbolicAclLineEdit line : changes.getAclLineEdits(owner, acl)) {
      probe.addAclLineEdit(PolicySliceInspector.configKey(owner, "acl", acl), line);
    }
  }

  @Test
  public void udpTcpPortBoundariesAndSequentialAclEdits() throws IOException {
    Router r1 = origin();
    Router r2 =
        receiver()
            .lines(
                "ip access-list extended OUT",
                " deny tcp any 192.0.2.0 0.0.0.255 eq 443",
                " permit tcp any 192.0.2.0 0.0.0.255 eq 8443",
                " deny ip any 192.0.2.0 0.0.0.255",
                " permit ip any any");
    SimulationSnapshot base = snapshot(r1, r2);
    List<StarLoomEdit> changes =
        ImmutableList.of(
            edit(Kind.CREATE_ACL, "r1", "IN"),
            edit(
                Kind.ATTACH_INTERFACE_ACL, "r1", "Ethernet0/2", "direction", "in", "aclName", "IN"),
            edit(
                Kind.ATTACH_INTERFACE_ACL,
                "r2",
                "Ethernet0/1",
                "direction",
                "out",
                "aclName",
                "OUT"),
            edit(
                Kind.ADD_ACL_LINE,
                "r1",
                "IN",
                "action",
                "PERMIT",
                "ipProtocol",
                "UDP",
                "srcPrefix",
                "203.0.113.0/24",
                "dstPrefix",
                P.toString(),
                "srcPort",
                "40000-40002",
                "dstPort",
                "53,1000-1002"),
            edit(
                Kind.ADD_ACL_LINE,
                "r1",
                "IN",
                "action",
                "PERMIT",
                "ipProtocol",
                "TCP",
                "srcPort",
                "40000-40002",
                "dstPort",
                "443,8443"),
            edit(
                Kind.ADD_ACL_LINE,
                "r2",
                "OUT",
                "index",
                "0",
                "action",
                "PERMIT",
                "ipProtocol",
                "17",
                "dstPort",
                "53,1000-1002"),
            edit(Kind.DELETE_ACL_LINE, "r2", "OUT", "index", "2"),
            edit(Kind.FLIP_ACL_LINE, "r2", "OUT", "index", "1"));
    NetworkIntent goal = reach("r2", P);
    SymbolicRepairPlan translated = edits(base, changes, goal);
    SortedMap<String, Configuration> real =
        BatfishConfigEditor.applyEdits(base.getConfigurations(), base.getLayer3Topology(), changes);
    SymbolicRepairPlan.Builder plan =
        scope(P).addLocalizedTargets(translated.getLocalizedTargets());
    copyFilter(translated, plan, "r1", "Ethernet0/2", "in", "IN");
    copyFilter(translated, plan, "r2", "Ethernet0/1", "out", "OUT");
    List<Boolean> oracle = new ArrayList<>();
    List<Boolean> observed = new ArrayList<>();
    for (Flow flow :
        ImmutableList.of(
            packet(IpProtocol.UDP, 40000, 53),
            packet(IpProtocol.UDP, 40002, 1002),
            packet(IpProtocol.UDP, 40003, 1002),
            packet(IpProtocol.UDP, 40001, 999),
            packet(IpProtocol.TCP, 40001, 443),
            packet(IpProtocol.TCP, 40001, 8443),
            packet(IpProtocol.TCP, 40001, 53))) {
      oracle.add(
          permits(real.get("r2"), "Ethernet0/1", false, flow)
              && permits(real.get("r1"), "Ethernet0/2", true, flow));
      plan.putFlowSpec(
          P, new SymbolicFlowSpec(SRC, flow.getIpProtocol(), flow.getSrcPort(), flow.getDstPort()));
      SymbolicSimulationResult result = run(base, plan.build(), goal);
      assertEquals(RoutingProtocol.BGP, best(result, "r2", P).getProtocol());
      observed.add(result.getSatisfiedViolatedIntents().contains(goal));
    }
    assertEquals(ImmutableList.of(true, true, false, false, true, false, false), oracle);
    assertEquals(oracle, observed);
    assertFalse(base.getConfigurations().get("r1").getIpAccessLists().containsKey("IN"));
  }

  @Test
  public void explicitAclBindingsDoNotFreeTheOppositeDirection() throws IOException {
    Router r1 = new Router(1, 65001).originate(P, 0).link(2).peer(2, 65002);
    Router r2 =
        new Router(2, 65002)
            .originate(Q, 0)
            .link(1, "ip access-group BLOCK in", "ip access-group BLOCK out")
            .peer(1, 65001);
    for (String name : ImmutableList.of("BLOCK", "OTHER")) {
      r2.lines(
          "ip access-list extended " + name,
          " deny ip any 192.0.2.0 0.0.0.255",
          " deny ip any 198.51.100.0 0.0.0.255",
          " permit ip any any");
    }
    SimulationSnapshot base = snapshot(r1, r2);
    NetworkIntent out = reach("r2", P);
    NetworkIntent in = reach("r1", Q);
    SymbolicRepairPlan.Builder coarse = scope(P).addLocalizedTarget("r2|acl|BLOCK");
    assertTrue(run(base, coarse.build(), out).isFeasible());
    coarse.addAclLineEdit(
        "r2|acl|BLOCK",
        new SymbolicAclLineEdit(
            SymbolicAclLineEdit.Op.ADD,
            null,
            LineAction.PERMIT,
            null,
            null,
            null,
            null,
            null,
            "after-deny"));
    assertFalse(run(base, coarse.build(), out).isFeasible());

    List<Boolean> expected = new ArrayList<>();
    List<Boolean> observed = new ArrayList<>();
    for (StarLoomEdit e :
        ImmutableList.of(
            edit(
                Kind.ATTACH_INTERFACE_ACL,
                "r2",
                "Ethernet0/1",
                "direction",
                "out",
                "aclName",
                "OTHER"),
            edit(Kind.DETACH_INTERFACE_ACL, "r2", "Ethernet0/1", "direction", "out"))) {
      List<StarLoomEdit> change = ImmutableList.of(e);
      Configuration applied =
          BatfishConfigEditor.applyEdits(base.getConfigurations(), base.getLayer3Topology(), change)
              .get("r2");
      Flow p = packet(IpProtocol.UDP, 40000, 53);
      expected.add(permits(applied, "Ethernet0/1", false, p));
      expected.add(
          permits(
              applied,
              "Ethernet0/1",
              true,
              p.toBuilder().setDstIp(Ip.parse("198.51.100.1")).build()));
      SymbolicSimulationResult result = run(base, edits(base, change, out, in), out, in);
      observed.add(result.getSatisfiedViolatedIntents().contains(out));
      observed.add(result.getSatisfiedViolatedIntents().contains(in));
    }
    assertEquals(ImmutableList.of(false, false, true, false), expected);
    assertEquals("attach out / retain in, detach out / retain in", expected, observed);
  }

  @Test
  public void protocolOnlyIcmpPermitAcceptsEcho() throws IOException {
    Router sink =
        new Router(2, 65002)
            .link(1, "ip access-group OUT out")
            .peer(1, 65001)
            .lines(
                "ip access-list extended OUT",
                " deny ip any 192.0.2.0 0.0.0.255",
                " permit ip any any");
    SimulationSnapshot base = snapshot(origin(), sink);
    NetworkIntent goal = reach("r2", P);
    List<StarLoomEdit> changes =
        ImmutableList.of(
            edit(
                Kind.ADD_ACL_LINE,
                "r2",
                "OUT",
                "index",
                "0",
                "action",
                "PERMIT",
                "ipProtocol",
                "ICMP",
                "dstPrefix",
                P.toString()));
    Configuration concrete =
        BatfishConfigEditor.applyEdits(base.getConfigurations(), base.getLayer3Topology(), changes)
            .get("r2");
    assertTrue(permits(concrete, "Ethernet0/1", false, packet(IpProtocol.ICMP, null, null)));
    SymbolicRepairPlan.Builder audit =
        scope(P).putFlowSpec(P, new SymbolicFlowSpec(SRC, IpProtocol.ICMP, null, null));
    copyFilter(edits(base, changes, goal), audit, "r2", "Ethernet0/1", "out", "OUT");
    assertTrue(run(base, audit.build(), goal).isFeasible());
  }

  private SimulationSnapshot sharedExport() throws IOException {
    Router source =
        origin("route-map SHARED out")
            .link(3)
            .peer(3, 65003, "route-map SHARED out")
            .lines("ip prefix-list P permit " + P, "ip prefix-list Q permit " + Q)
            .lines("route-map SHARED permit 10", " match ip address prefix-list Q")
            .lines("route-map SHARED deny 20");
    return snapshot(source, receiver(), new Router(3, 65003).link(1).peer(1, 65001));
  }

  private static SyntheticClause matchPrefix(int seq, LineAction action, String list) {
    return new SyntheticClause(
        seq, action, ImmutableList.of(list), ImmutableList.of(), ImmutableList.of());
  }

  @Test
  public void tierTwoProtectedPrefixIsCheckedOutsideRepairTargets() throws IOException {
    SimulationSnapshot base = sharedExport();
    NetworkIntent target = reach("r2", P);
    NetworkIntent intact = reach("r3", Q);
    ConstraintEvaluator reference = new ConstraintEvaluator(base);
    assertFalse(reference.evaluateIntent(target));
    assertTrue(reference.evaluateIntent(intact));
    List<NetworkIntent> all = ImmutableList.of(target, intact);
    SymbolicRepairPlan.Builder plan =
        scope(P)
            .addLocalizedTarget("r1|route_map|SHARED")
            .addInsertedClause("r1|route_map|SHARED", matchPrefix(5, LineAction.PERMIT, "P"))
            .addInsertedClause("r1|route_map|SHARED", matchPrefix(6, LineAction.DENY, "Q"));
    PolicySliceInspector inspector = new PolicySliceInspector(base);
    SymbolicSimulationResult narrow =
        SelectiveSymbolicSimulator.simulate(
            base, inspector, plan.build(), all, ImmutableList.of(target));
    DeviceContract sibling = narrow.getContracts().get("r3|default");
    assertNotNull(sibling);
    assertTrue(sibling.getProtectedPrefixes().contains(Q));
    assertTrue(sibling.getGuarantees().containsAll(intact.getGoalConstraints()));
    SymbolicSimulationResult expanded =
        SelectiveSymbolicSimulator.simulate(
            base, inspector, plan.addTargetPrefix(Q).build(), all, ImmutableList.of(target));
    assertEquals(ImmutableList.of(intact), expanded.getRegressedIntactIntents());
    assertEquals(
        "Protecting Q must detect the same regression without manually targeting Q",
        expanded.getRegressedIntactIntents(),
        narrow.getRegressedIntactIntents());
    assertFalse(narrow.isFeasible());
  }

  @Test
  public void unrelatedPeerSplitPreservesSharedObjectOverlap() throws IOException {
    SimulationSnapshot base = sharedExport();
    NetworkIntent target = reach("r2", P);
    NetworkIntent sibling = intent(present("r3", VRF, P, false));
    String shared = "r1|route_map|SHARED";
    SymbolicRepairPlan.Builder plan =
        scope(P)
            .addLocalizedTarget(shared)
            .addInsertedClause(shared, matchPrefix(5, LineAction.PERMIT, "P"));
    List<NetworkIntent> all = ImmutableList.of(target, sibling);
    PolicySliceInspector inspector = new PolicySliceInspector(base);
    SymbolicSimulationResult before =
        SelectiveSymbolicSimulator.simulate(
            base, inspector, plan.build(), all, ImmutableList.of(target));
    assertEquals(
        ImmutableSet.of("r2|default", "r3|default"),
        before.getSharedObjectSliceOverlaps().get(shared));
    // The split concerns r2's reverse export. Both consumers still share r1's export.
    plan.putEdgeDirective(VRF, "r2", "r1", Q, SymbolicEdgeDirective.allow(true));
    SymbolicSimulationResult after =
        SelectiveSymbolicSimulator.simulate(
            base, inspector, plan.build(), all, ImmutableList.of(target));
    assertEquals(ImmutableList.of(sibling), after.getRegressedIntactIntents());
    assertFalse(after.getSiblingLeakages().isEmpty());
    assertEquals(before.getSharedObjectSliceOverlaps(), after.getSharedObjectSliceOverlaps());
  }

  @Test
  public void newPolicyBelongsToItsAttachedVrf() throws IOException {
    Router source = origin();
    Router sink = receiver();
    for (Router router : ImmutableList.of(source, sink)) {
      int other = 3 - router.id;
      String peer = "172.16.12." + other;
      router
          .lines(
              "vrf definition BLUE",
              " rd " + router.id + ":1",
              " address-family ipv4",
              " exit-address-family")
          .lines(
              "interface Ethernet1/0",
              " vrf forwarding BLUE",
              " ip address 172.16.12." + router.id + " 255.255.255.252");
      router.bgp.add(" address-family ipv4 vrf BLUE");
      router.bgp.add("  neighbor " + peer + " remote-as " + (65000 + other));
      router.bgp.add("  neighbor " + peer + " activate");
      if (router == source) {
        router.lines(
            "interface Loopback10", " vrf forwarding BLUE", " ip address 192.0.2.11 255.255.255.0");
        router.bgp.add("  network 192.0.2.0 mask 255.255.255.0");
      }
      router.bgp.add(" exit-address-family");
    }
    SimulationSnapshot base = snapshot(source, sink);
    ConstraintEvaluator ref = new ConstraintEvaluator(base);
    assertTrue(ref.evaluate(present("r2", VRF, P, true)));
    assertTrue(ref.evaluate(present("r2", "BLUE", P, true)));
    String map = "BLUE_ONLY";
    List<StarLoomEdit> changes =
        ImmutableList.of(
            edit(Kind.CREATE_ROUTE_MAP, "r1", map),
            edit(
                Kind.ATTACH_PEER_POLICY,
                "r1",
                map,
                "direction",
                "out",
                "peerDevice",
                "r2",
                "routeMap",
                map,
                "vrf",
                "BLUE"),
            edit(Kind.ADD_RM_CLAUSE, "r1", map, "seq", "10", "action", "DENY"));
    NetworkIntent blue = intent(present("r2", "BLUE", P, false));
    SymbolicSimulationResult result = run(base, edits(base, changes, blue), blue);
    assertTrue(result.getConflicts().toString(), result.isFeasible());
    best(result, "r2", P);
    assertNull(result.getConvergedRoutes().get(SymbolicRepairPlan.nodeKey("r2", "BLUE", P)));
    String object = PolicySliceInspector.configKey("r1", "route_map", map);
    assertEquals(
        ImmutableSet.of("r1|BLUE"),
        result.getContracts().values().stream()
            .filter(c -> c.getRepairedObjects().contains(object))
            .map(DeviceContract::getContractKey)
            .collect(Collectors.toSet()));
  }

  @Test
  public void fixedSinglePathProcessCannotPromiseEcmp() throws IOException {
    Router a = new Router(1, 65100).originate(P, 0).link(3).peer(3, 65300);
    Router b = new Router(2, 65100).originate(P, 0).link(3).peer(3, 65300);
    Router client = new Router(3, 65300).link(1).link(2).peer(1, 65100).peer(2, 65100);
    SimulationSnapshot single = snapshot(a, b, client);
    SymbolicRepairPlan request =
        scope(P)
            .putNodeSelection(
                "r3",
                VRF,
                P,
                new NodeSelectionDirective(
                    SelectionMode.PREFER_PEERS,
                    ImmutableSet.of("r1", "r2"),
                    ImmutableSet.of(),
                    null,
                    ImmutableList.of()))
            .build();
    String key = SymbolicRepairPlan.nodeKey("r3", VRF, P);
    assertEquals(1, run(single, scope(P).build()).getSelectedNextHops().get(key).size());
    client.bgp.add(" maximum-paths 2");
    SimulationSnapshot multi = snapshot(a, b, client);
    SymbolicSimulationResult allowed = run(multi, request);
    assertEquals(
        ImmutableSet.of("r1", "r2"), run(multi, scope(P).build()).getSelectedNextHops().get(key));
    assertTrue(allowed.getConflicts().toString(), allowed.isFeasible());
    SymbolicSimulationResult impossible = run(single, request);
    assertFalse("Two winners on a fixed single-path process", impossible.isFeasible());
    assertFalse(impossible.getConflicts().isEmpty());
  }

  @Test
  public void kahnIncludesBothProvidersOfRelativeAssumptions() throws IOException {
    // r2 and r3 each prefer their directly attached origin. The opposite border offers a longer
    // backup. Both chosen paths are acyclic, but their relative preference assumptions cross.
    Router a = new Router(1, 65001).originate(P, 0).link(2).peer(2, 65002);
    Router b = new Router(2, 65002).link(1).link(3).peer(1, 65001).peer(3, 65003);
    Router c = new Router(3, 65003).link(2).link(4).peer(2, 65002).peer(4, 65004);
    Router d = new Router(4, 65004).originate(P, 0).link(3).peer(3, 65003);
    SimulationSnapshot base = snapshot(a, b, c, d);
    SymbolicSimulationResult result = run(base, scope(P).build(), reach("r2", P), reach("r3", P));
    assertEquals("r1", best(result, "r2", P).getNextHopPeer());
    assertEquals("r4", best(result, "r3", P).getNextHopPeer());
    assertTrue(result.getContracts().get("r1|default").getAssumptions().isEmpty());
    assertTrue(result.getContracts().get("r4|default").getAssumptions().isEmpty());
    DeviceContract r2 = result.getContracts().get("r2|default");
    DeviceContract r3 = result.getContracts().get("r3|default");
    boolean cycle =
        r2.getReferencedNeighbors().contains("r3") && r3.getReferencedNeighbors().contains("r2");
    assertEquals(
        "Kahn result for " + r2.getReferencedNeighbors() + " and " + r3.getReferencedNeighbors(),
        !cycle,
        result.isDependencyGraphAcyclic());
    if (cycle) {
      assertFalse(result.isFeasible());
    }
  }
}
