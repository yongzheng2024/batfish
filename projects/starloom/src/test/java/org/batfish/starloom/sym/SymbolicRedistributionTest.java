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
import static org.batfish.starloom.sym.SymbolicFixtures.origin;
import static org.batfish.starloom.sym.SymbolicFixtures.present;
import static org.batfish.starloom.sym.SymbolicFixtures.reach;
import static org.batfish.starloom.sym.SymbolicFixtures.received;
import static org.batfish.starloom.sym.SymbolicFixtures.receiver;
import static org.batfish.starloom.sym.SymbolicFixtures.run;
import static org.batfish.starloom.sym.SymbolicFixtures.scope;
import static org.batfish.starloom.sym.SymbolicFixtures.snapshot;
import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertNotNull;
import static org.junit.Assert.assertNull;
import static org.junit.Assert.assertTrue;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableMap;
import com.google.common.collect.ImmutableSet;
import java.io.IOException;
import java.util.ArrayList;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import org.batfish.datamodel.Bgpv4Route;
import org.batfish.datamodel.OspfExternalRoute;
import org.batfish.datamodel.Prefix;
import org.batfish.datamodel.RoutingProtocol;
import org.batfish.datamodel.bgp.community.StandardCommunity;
import org.batfish.datamodel.ospf.OspfMetricType;
import org.batfish.datamodel.routing_policy.Environment;
import org.batfish.datamodel.routing_policy.RoutingPolicy;
import org.batfish.starloom.model.DeviceContract;
import org.batfish.starloom.model.NetworkIntent;
import org.batfish.starloom.model.SymbolicConstraint;
import org.batfish.starloom.model.SymbolicConstraint.ObservationPoint;
import org.batfish.starloom.model.SymbolicConstraint.ObservationStage;
import org.batfish.starloom.model.SymbolicConstraint.RouteField;
import org.batfish.starloom.reactive.ConstraintEvaluator;
import org.batfish.starloom.sim.BatfishSimulationAdapter.SimulationSnapshot;
import org.batfish.starloom.sim.PolicySliceInspector;
import org.batfish.starloom.sym.SelectiveSymbolicSimulator.SymbolicSimulationResult;
import org.batfish.starloom.sym.SymbolicRepairPlan.SymbolicGeneratedRoute;
import org.batfish.starloom.sym.SymbolicRepairPlan.SymbolicRedistribution;
import org.junit.Test;

/** Cross-protocol route propagation, generated defaults and external metrics. */
public final class SymbolicRedistributionTest {
  private static final String ISIS = "ip router isis CORE";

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

  /**
   * Bidirectional cross-protocol redistribution: verifies (a) concrete {@code redistribute ospf ->
   * bgp} keeping OSPF AD=110 in the ASBR's main RIB while advertising BGP to peers, and (b) {@code
   * BGP -> OSPF E1 vs E2} RFC 2328 precedence (E1 strictly beats E2 even with higher total metric).
   */
  @Test
  public void testCrossProtocolRedistributionOspfBgpAndE1VsE2() throws IOException {
    Prefix pOspf = Prefix.parse("10.88.0.0/24");
    Prefix pBgp = Prefix.parse("198.51.100.0/24");
    Map<String, String> cfgs = new LinkedHashMap<>();
    cfgs.put(
        "ospf_src",
        "hostname ospf_src\n"
            + "interface Loopback0\n ip address 10.88.0.1 255.255.255.0\n ip ospf 1 area 0\n!\n"
            + "interface Ethernet0/0\n ip address 10.0.10.1 255.255.255.252\n ip ospf 1 area 0\n!\n"
            + "router ospf 1\n router-id 1.1.1.1\n!\n");
    cfgs.put(
        "asbr1",
        "hostname asbr1\n"
            + "interface Ethernet0/0\n ip address 10.0.10.2 255.255.255.252\n ip ospf 1 area 0\n!\n"
            + "interface Ethernet0/1\n ip address 10.0.12.1 255.255.255.252\n!\n"
            + "interface Ethernet0/2\n ip address 10.0.14.1 255.255.255.252\n"
            + " ip ospf 1 area 0\n ip ospf cost 30\n!\n"
            + "route-map OSPF_TO_BGP permit 10\n set metric 50\n!\n"
            + "router ospf 1\n router-id 2.2.2.2\n!\n"
            + "router bgp 65001\n bgp router-id 2.2.2.2\n"
            + " redistribute ospf 1 route-map OSPF_TO_BGP\n"
            + " neighbor 10.0.12.2 remote-as 65002\n!\n");
    cfgs.put(
        "asbr2",
        "hostname asbr2\n"
            + "interface Ethernet0/0\n ip address 10.0.23.1 255.255.255.252\n!\n"
            + "interface Ethernet0/1\n ip address 10.0.24.1 255.255.255.252\n"
            + " ip ospf 1 area 0\n ip ospf cost 5\n!\n"
            + "router ospf 1\n router-id 3.3.3.3\n!\n"
            + "router bgp 65003\n bgp router-id 3.3.3.3\n"
            + " neighbor 10.0.23.2 remote-as 65002\n!\n");
    cfgs.put(
        "isp",
        "hostname isp\n"
            + "interface Loopback0\n ip address 198.51.100.1 255.255.255.0\n!\n"
            + "interface Ethernet0/0\n ip address 10.0.12.2 255.255.255.252\n!\n"
            + "interface Ethernet0/1\n ip address 10.0.23.2 255.255.255.252\n!\n"
            + "router bgp 65002\n bgp router-id 4.4.4.4\n"
            + " network 198.51.100.0 mask 255.255.255.0\n"
            + " neighbor 10.0.12.1 remote-as 65001\n"
            + " neighbor 10.0.23.1 remote-as 65003\n!\n");
    cfgs.put(
        "core",
        "hostname core\n"
            + "interface Ethernet0/0\n ip address 10.0.14.2 255.255.255.252\n"
            + " ip ospf 1 area 0\n ip ospf cost 30\n!\n"
            + "interface Ethernet0/1\n ip address 10.0.24.2 255.255.255.252\n"
            + " ip ospf 1 area 0\n ip ospf cost 5\n!\n"
            + "router ospf 1\n router-id 5.5.5.5\n!\n");

    SimulationSnapshot base = simulateConfigs(cfgs);
    PolicySliceInspector insp = new PolicySliceInspector(base);
    NetworkIntent ispReachOspf = reach("isp", "default", pOspf);
    NetworkIntent coreReachBgp = reach("core", "default", pBgp);

    // Inject symbolic BGP -> OSPF redistribution: asbr1 as E1 (seed 20, total 50) vs asbr2 as E2
    // (seed 10, internal 5). Per RFC 2328, E1 strictly beats E2 at core!
    SymbolicRepairPlan plan =
        SymbolicRepairPlan.builder()
            .addTargetPrefix(pOspf)
            .addTargetPrefix(pBgp)
            .addSymbolicRedistribution(
                new SymbolicRedistribution(
                    "asbr1",
                    "default",
                    RoutingProtocol.BGP,
                    RoutingProtocol.OSPF_E1,
                    null,
                    OspfMetricType.E1,
                    20L))
            .addSymbolicRedistribution(
                new SymbolicRedistribution(
                    "asbr2",
                    "default",
                    RoutingProtocol.BGP,
                    RoutingProtocol.OSPF_E2,
                    null,
                    OspfMetricType.E2,
                    10L))
            .build();

    SymbolicSimulationResult res =
        SelectiveSymbolicSimulator.simulate(
            base,
            insp,
            plan,
            ImmutableList.of(ispReachOspf, coreReachBgp),
            ImmutableList.of(coreReachBgp));

    assertTrue("Conflicts: " + res.getConflicts(), res.isFeasible());
    assertTrue(res.isDependencyGraphAcyclic());

    // OSPF -> BGP check: asbr1 keeps OSPF in main RIB (forwarding to ospf_src), isp learns BGP
    // with MED=50 from asbr1.
    SymbolicRouteState asbr1Ospf = res.getConvergedRoutes().get("asbr1|default|" + pOspf);
    assertNotNull(asbr1Ospf);
    assertEquals(RoutingProtocol.OSPF, asbr1Ospf.getProtocol());
    assertEquals("ospf_src", asbr1Ospf.getNextHopPeer());
    SymbolicRouteState ispBgp = res.getConvergedRoutes().get("isp|default|" + pOspf);
    assertNotNull(ispBgp);
    assertEquals(RoutingProtocol.BGP, ispBgp.getProtocol());
    assertEquals("asbr1", ispBgp.getNextHopPeer());
    assertEquals(50L, ispBgp.getMed().getConstant());

    // BGP -> OSPF E1 vs E2 check: core must select asbr1 (OSPF_E1 total cost 50) over asbr2
    // (OSPF_E2 external metric 10).
    SymbolicRouteState coreRoute = res.getConvergedRoutes().get("core|default|" + pBgp);
    assertNotNull(coreRoute);
    assertEquals(RoutingProtocol.OSPF_E1, coreRoute.getProtocol());
    assertEquals("asbr1", coreRoute.getNextHopPeer());
    assertEquals(50L, coreRoute.getIgpMetric().getConstant());
  }

  /**
   * BGP {@code default-originate} ({@code GeneratedRoute} with conditional generation policy) AND
   * {@code MatchAsPath} regex evaluation inside clause-level policy overlay.
   */
  @Test
  public void testBgpDefaultOriginateAndMatchAsPathRegex() throws IOException {
    Prefix defaultPfx = Prefix.parse("0.0.0.0/0");
    Prefix upstreamPfx = Prefix.parse("198.51.100.0/24");
    Map<String, String> cfgs = new LinkedHashMap<>();
    cfgs.put(
        "isp",
        "hostname isp\n"
            + "interface Loopback0\n ip address 198.51.100.1 255.255.255.0\n!\n"
            + "interface Ethernet0/0\n ip address 10.0.12.1 255.255.255.252\n!\n"
            + "route-map BLOCK_ALL deny 10\n!\n"
            + "router bgp 65001\n bgp router-id 1.1.1.1\n"
            + " network 198.51.100.0 mask 255.255.255.0\n"
            + " neighbor 10.0.12.2 remote-as 65002\n"
            + " neighbor 10.0.12.2 route-map BLOCK_ALL out\n!\n");
    cfgs.put(
        "border",
        "hostname border\n"
            + "interface Ethernet0/0\n ip address 10.0.12.2 255.255.255.252\n!\n"
            + "interface Ethernet0/1\n ip address 10.0.23.1 255.255.255.252\n!\n"
            + "ip prefix-list PL_UPSTREAM seq 5 permit 198.51.100.0/24\n!\n"
            + "route-map GEN_DEF permit 10\n match ip address prefix-list PL_UPSTREAM\n!\n"
            + "router bgp 65002\n bgp router-id 2.2.2.2\n"
            + " neighbor 10.0.12.1 remote-as 65001\n"
            + " neighbor 10.0.23.2 remote-as 65003\n!\n");
    cfgs.put(
        "edge",
        "hostname edge\n"
            + "interface Ethernet0/0\n ip address 10.0.23.2 255.255.255.252\n!\n"
            + "ip as-path access-list 10 permit ^65002 65001$\n"
            + "ip as-path access-list 20 permit ^65002$\n!\n"
            + "route-map EDGE_IN permit 10\n match as-path 10\n set local-preference 250\n!\n"
            + "route-map EDGE_IN permit 20\n match as-path 20\n set local-preference 180\n!\n"
            + "route-map EDGE_IN deny 30\n!\n"
            + "router bgp 65003\n bgp router-id 3.3.3.3\n"
            + " neighbor 10.0.23.1 remote-as 65002\n"
            + " neighbor 10.0.23.1 route-map EDGE_IN in\n!\n");

    SimulationSnapshot base = simulateConfigs(cfgs);
    PolicySliceInspector insp = new PolicySliceInspector(base);
    NetworkIntent edgeDefault = reach("edge", "default", defaultPfx);
    NetworkIntent edgeUpstream = reach("edge", "default", upstreamPfx);

    // Case A: default-originate with GEN_DEF while isp still blocks 198.51.100.0/24 -> NOT
    // generated, so edge has NO 0.0.0.0/0.
    SymbolicRepairPlan blockedPlan =
        SymbolicRepairPlan.builder()
            .addTargetPrefix(defaultPfx)
            .addTargetPrefix(upstreamPfx)
            .addSymbolicGeneratedRoute(
                new SymbolicGeneratedRoute(
                    "border", "default", "edge", defaultPfx, "GEN_DEF", null))
            .build();
    SymbolicSimulationResult blockedRes =
        SelectiveSymbolicSimulator.simulate(
            base, insp, blockedPlan, ImmutableList.of(edgeDefault), ImmutableList.of(edgeDefault));
    assertFalse(blockedRes.isFeasible());
    assertFalse(blockedRes.getConvergedRoutes().containsKey("edge|default|" + defaultPfx));

    // Case B: unblock isp -> border for 198.51.100.0/24 -> GEN_DEF fires on border, originating
    // 0.0.0.0/0 (AS path ^65002$ -> LP=180 via clause 20) AND propagating 198.51.100.0/24 (AS path
    // ^65002 65001$ -> LP=250 via clause 10)!
    SymbolicRepairPlan unblockedPlan =
        SymbolicRepairPlan.builder()
            .addTargetPrefix(defaultPfx)
            .addTargetPrefix(upstreamPfx)
            .addLocalizedTarget("isp|route_map|BLOCK_ALL")
            .addFlippedClause("isp|route_map|BLOCK_ALL", 10)
            .addSymbolicGeneratedRoute(
                new SymbolicGeneratedRoute(
                    "border", "default", "edge", defaultPfx, "GEN_DEF", null))
            .build();
    SymbolicSimulationResult okRes =
        SelectiveSymbolicSimulator.simulate(
            base,
            insp,
            unblockedPlan,
            ImmutableList.of(edgeDefault, edgeUpstream),
            ImmutableList.of(edgeDefault, edgeUpstream));

    assertTrue("Conflicts: " + okRes.getConflicts(), okRes.isFeasible());
    SymbolicRouteState rDef = okRes.getConvergedRoutes().get("edge|default|" + defaultPfx);
    SymbolicRouteState rUp = okRes.getConvergedRoutes().get("edge|default|" + upstreamPfx);
    assertNotNull(rDef);
    assertNotNull(rUp);
    assertEquals(180L, rDef.getLocalPref().getConstant());
    assertEquals(250L, rUp.getLocalPref().getConstant());
    assertEquals(ImmutableList.of(65002L), rDef.getAsPathSequence());
    assertEquals(ImmutableList.of(65002L, 65001L), rUp.getAsPathSequence());
  }
}
