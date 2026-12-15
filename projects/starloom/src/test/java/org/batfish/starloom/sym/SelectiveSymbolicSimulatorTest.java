package org.batfish.starloom.sym;

import static org.batfish.starloom.fixtures.BgpFixtures.P;
import static org.batfish.starloom.fixtures.BgpFixtures.Q;
import static org.batfish.starloom.fixtures.BgpFixtures.VRF;
import static org.batfish.starloom.fixtures.CornettoScenario.CORNETTO_MAIN;
import static org.batfish.starloom.fixtures.IosFixtures.simulateConfigs;
import static org.batfish.starloom.sym.SymbolicFixtures.reach;
import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertNotNull;
import static org.junit.Assert.assertTrue;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableSet;
import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Collections;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import org.batfish.datamodel.AsPath;
import org.batfish.datamodel.AsSet;
import org.batfish.datamodel.Bgpv4Route;
import org.batfish.datamodel.Ip;
import org.batfish.datamodel.OriginType;
import org.batfish.datamodel.Prefix;
import org.batfish.datamodel.RoutingProtocol;
import org.batfish.starloom.fixtures.CornettoScenario;
import org.batfish.starloom.model.DeviceContract;
import org.batfish.starloom.model.NetworkIntent;
import org.batfish.starloom.model.ReactiveMessage.MessageScope;
import org.batfish.starloom.model.ReactiveMessage.Option;
import org.batfish.starloom.model.ReactiveMessage.ReactiveQuery;
import org.batfish.starloom.model.ReactiveMessage.ReactiveReply;
import org.batfish.starloom.model.ReactiveMessage.ReplyStatus;
import org.batfish.starloom.model.SpecPredicate;
import org.batfish.starloom.model.SymbolicConstraint;
import org.batfish.starloom.model.SymbolicConstraint.RouteField;
import org.batfish.starloom.reactive.ConstraintEvaluator;
import org.batfish.starloom.reactive.ReactiveDeviceHandler;
import org.batfish.starloom.reactive.ReactiveMessenger;
import org.batfish.starloom.reactive.TriggerLocalizer;
import org.batfish.starloom.reactive.TriggerLocalizer.DeviceTrigger;
import org.batfish.starloom.reactive.TriggerLocalizer.LocalizationResult;
import org.batfish.starloom.sim.BatfishSimulationAdapter.SimulationSnapshot;
import org.batfish.starloom.sim.PolicySliceInspector;
import org.batfish.starloom.sym.SelectiveSymbolicSimulator.SymbolicSimulationResult;
import org.batfish.starloom.sym.SymbolicRepairPlan.NodeSelectionDirective;
import org.batfish.starloom.sym.SymbolicRepairPlan.SelectionMode;
import org.batfish.starloom.sym.SymbolicRepairPlan.SymbolicBgpSession;
import org.batfish.starloom.sym.SymbolicRepairPlan.SymbolicEdgeDirective;
import org.batfish.starloom.sym.SymbolicRepairPlan.SymbolicIgpOverride;
import org.batfish.starloom.sym.SymbolicRepairPlan.SymbolicOrigination;
import org.junit.Test;

/** Multi-fault simulation, VRF isolation and the handoff from reactive plans to symbolic runs. */
public final class SelectiveSymbolicSimulatorTest {

  /**
   * Severely broken 4-router chain ({@code r4 -- r3 -- r2 -- r1}) with four simultaneous faults:
   * missing BGP origination on r4, missing eBGP session r4--r3, blocking export route-map on
   * r3->r2, and blocking ingress ACL on r1. Simulates directly on the broken snapshot without
   * applying any concrete edits.
   */
  @Test
  public void testSeverelyBrokenFourFaultCascadeWithoutConcreteEdits() throws IOException {
    Map<String, String> cfgs = new LinkedHashMap<>();
    cfgs.put(
        "r4",
        "hostname r4\n"
            + "interface Loopback0\n ip address 192.0.2.1 255.255.255.0\n!\n"
            + "interface Ethernet0/0\n ip address 10.0.34.2 255.255.255.252\n!\n"
            + "router bgp 65004\n bgp router-id 4.4.4.4\n!\n");
    cfgs.put(
        "r3",
        "hostname r3\n"
            + "interface Ethernet0/0\n ip address 10.0.34.1 255.255.255.252\n!\n"
            + "interface Ethernet0/1\n ip address 10.0.23.2 255.255.255.252\n!\n"
            + "route-map BLOCK_ALL deny 10\n!\n"
            + "router bgp 65003\n bgp router-id 3.3.3.3\n"
            + " neighbor 10.0.23.1 remote-as 65002\n"
            + " neighbor 10.0.23.1 route-map BLOCK_ALL out\n!\n");
    cfgs.put(
        "r2",
        "hostname r2\n"
            + "interface Ethernet0/0\n ip address 10.0.23.1 255.255.255.252\n!\n"
            + "interface Ethernet0/1\n ip address 10.0.12.2 255.255.255.252\n!\n"
            + "router bgp 65002\n bgp router-id 2.2.2.2\n"
            + " neighbor 10.0.23.2 remote-as 65003\n"
            + " neighbor 10.0.12.1 remote-as 65001\n!\n");
    cfgs.put(
        "r1",
        "hostname r1\n"
            + "ip access-list extended DROP_P\n"
            + " deny ip any 192.0.2.0 0.0.0.255\n"
            + " permit ip any any\n!\n"
            + "interface Ethernet0/0\n ip address 10.0.12.1 255.255.255.252\n"
            + " ip access-group DROP_P out\n!\n"
            + "router bgp 65001\n bgp router-id 1.1.1.1\n"
            + " neighbor 10.0.12.2 remote-as 65002\n!\n");

    SimulationSnapshot base = simulateConfigs(cfgs);
    PolicySliceInspector insp = new PolicySliceInspector(base);
    NetworkIntent r1Reach = reach("r1", VRF, P);
    assertFalse(new ConstraintEvaluator(base).evaluateIntent(r1Reach));

    SymbolicRepairPlan plan =
        SymbolicRepairPlan.builder()
            .addTargetPrefix(P)
            .addLocalizedTarget("r4|bgp|default")
            .addLocalizedTarget("r3|bgp|default")
            .addLocalizedTarget("r3|route_map|BLOCK_ALL")
            .addLocalizedTarget("r1|acl|DROP_P")
            .addSymbolicOrigination(
                new SymbolicOrigination(
                    "r4", VRF, P, RoutingProtocol.BGP, null, null, 20L, 0L, false))
            .addSymbolicSession(new SymbolicBgpSession(VRF, "r4", "r3", false, false, false))
            .putEdgeDirective(VRF, "r3", "r2", P, SymbolicEdgeDirective.allow(false))
            .putAclOverride("r1", VRF, "Ethernet0/0", P, true)
            .build();

    SymbolicSimulationResult res =
        SelectiveSymbolicSimulator.simulate(
            base, insp, plan, ImmutableList.of(r1Reach), ImmutableList.of(r1Reach));

    assertTrue("Conflicts: " + res.getConflicts(), res.isFeasible());
    assertTrue(res.isDependencyGraphAcyclic());
    assertEquals(1, res.getSatisfiedViolatedIntents().size());
    assertTrue(res.getUnsatisfiedViolatedIntents().isEmpty());
    SymbolicRouteState r1Best =
        res.getConvergedRoutes().get(SymbolicRepairPlan.nodeKey("r1", VRF, P));
    assertNotNull(r1Best);
    assertEquals(RoutingProtocol.BGP, r1Best.getProtocol());
    assertEquals("r2", r1Best.getNextHopPeer());
    assertEquals(3L, r1Best.getAsPathLen().getConstant());
    assertTrue(res.getContracts().containsKey("r1|default"));
    assertTrue(res.getContracts().containsKey("r2|default"));
    assertTrue(res.getContracts().containsKey("r3|default"));
    assertTrue(res.getContracts().containsKey("r4|default"));
  }

  /**
   * Cross-protocol iBGP + broken OSPF underlay: without OSPF recovery the simulator detects the
   * unresolvable iBGP next-hop and reports a CEGAR conflict; with symbolic OSPF passive-interface
   * recovery, Phase 1 restores the underlay and Phase 2 unlocks iBGP recursion on r3.
   */
  @Test
  public void testCrossProtocolIbgpUnderlayOspfRecovery() throws IOException {
    Map<String, String> cfgs = new LinkedHashMap<>();
    cfgs.put(
        "r1",
        "hostname r1\n"
            + "interface Loopback0\n ip address 192.0.2.1 255.255.255.0\n!\n"
            + "interface Ethernet0/0\n ip address 10.0.12.1 255.255.255.252\n!\n"
            + "router bgp 65001\n bgp router-id 1.1.1.1\n"
            + " network 192.0.2.0 mask 255.255.255.0\n"
            + " neighbor 10.0.12.2 remote-as 65002\n!\n");
    cfgs.put(
        "r2",
        "hostname r2\n"
            + "interface Loopback0\n ip address 2.2.2.2 255.255.255.255\n ip ospf 1 area 0\n!\n"
            + "interface Ethernet0/0\n ip address 10.0.12.2 255.255.255.252\n ip ospf 1 area 0\n!\n"
            + "interface Ethernet0/1\n ip address 10.0.23.1 255.255.255.252\n ip ospf 1 area 0\n!\n"
            + "router ospf 1\n passive-interface Ethernet0/1\n!\n"
            + "router bgp 65002\n bgp router-id 2.2.2.2\n"
            + " neighbor 10.0.12.1 remote-as 65001\n"
            + " neighbor 10.0.23.2 remote-as 65002\n!\n");
    cfgs.put(
        "r3",
        "hostname r3\n"
            + "interface Loopback0\n ip address 3.3.3.3 255.255.255.255\n ip ospf 1 area 0\n!\n"
            + "interface Ethernet0/0\n ip address 10.0.23.2 255.255.255.252\n ip ospf 1 area 0\n!\n"
            + "router ospf 1\n!\n"
            + "router bgp 65002\n bgp router-id 3.3.3.3\n"
            + " neighbor 10.0.23.1 remote-as 65002\n!\n");

    SimulationSnapshot base = simulateConfigs(cfgs);
    PolicySliceInspector insp = new PolicySliceInspector(base);
    NetworkIntent r3Reach = reach("r3", VRF, P);
    assertFalse(new ConstraintEvaluator(base).evaluateIntent(r3Reach));

    // 1. Without OSPF recovery: r3 cannot resolve iBGP next-hop 10.0.12.1 -> infeasible!
    SymbolicRepairPlan brokenPlan =
        SymbolicRepairPlan.builder()
            .addTargetPrefix(P)
            .putNodeSelection(
                "r3",
                VRF,
                P,
                new NodeSelectionDirective(
                    SelectionMode.REQUIRE_PRESENT,
                    Collections.emptyList(),
                    Collections.emptyList(),
                    null,
                    Collections.emptyList()))
            .build();
    SymbolicSimulationResult failRes =
        SelectiveSymbolicSimulator.simulate(
            base, insp, brokenPlan, ImmutableList.of(r3Reach), ImmutableList.of(r3Reach));
    assertFalse(failRes.isFeasible());
    assertTrue(
        "Expected unreachable iBGP next-hop conflict, got: " + failRes.getConflicts(),
        failRes.getConflicts().stream()
            .anyMatch(c -> c.contains("unreachable next-hop 10.0.12.1")));

    // 2. With symbolic OSPF passive-interface recovery on r2:Ethernet0/1 -> feasible!
    SymbolicRepairPlan fixedPlan =
        SymbolicRepairPlan.builder()
            .addTargetPrefix(P)
            .addLocalizedTarget("r2|ospf|default")
            .addSymbolicIgpOverride(
                new SymbolicIgpOverride(
                    "r2", VRF, "Ethernet0/1", RoutingProtocol.OSPF, null, false))
            .putNodeSelection(
                "r3",
                VRF,
                P,
                new NodeSelectionDirective(
                    SelectionMode.REQUIRE_PRESENT,
                    Collections.emptyList(),
                    Collections.emptyList(),
                    null,
                    Collections.emptyList()))
            .build();
    SymbolicSimulationResult okRes =
        SelectiveSymbolicSimulator.simulate(
            base, insp, fixedPlan, ImmutableList.of(r3Reach), ImmutableList.of(r3Reach));
    assertTrue("Conflicts: " + okRes.getConflicts(), okRes.isFeasible());
    assertTrue(okRes.isDependencyGraphAcyclic());
    SymbolicRouteState r3Best =
        okRes.getConvergedRoutes().get(SymbolicRepairPlan.nodeKey("r3", VRF, P));
    assertNotNull(r3Best);
    assertEquals(RoutingProtocol.IBGP, r3Best.getProtocol());
    DeviceContract r3Contract = okRes.getContracts().get("r3|default");
    assertNotNull(r3Contract);
    assertTrue(
        "r3 contract should close underlay next-hop 10.0.12.0/30",
        r3Contract.getRepairPrefixes().contains(Prefix.parse("10.0.12.0/30")));
  }

  /**
   * Direct end-to-end handoff: {@code REQUEST / OFFER / REPLY} on real Cornetto {@code
   * scenario-305} -> {@link SymbolicRepairPlan#fromReactivePlan} -> {@link
   * SelectiveSymbolicSimulator#simulate} (without applying any concrete edits to {@code
   * scenario-305}).
   */
  @Test
  public void testReactiveExchangeToSelectiveSymbolicSimulationOnScenario305() throws IOException {
    Path scenDir = CORNETTO_MAIN.resolve("scenario-305");
    if (!Files.isDirectory(scenDir)) {
      return;
    }
    CornettoScenario scenario = CornettoScenario.load("scenario-305");
    SimulationSnapshot base = scenario.getBaseline();
    PolicySliceInspector insp = new PolicySliceInspector(base);
    List<SpecPredicate> preds = scenario.getSpecs();
    ConstraintEvaluator eval = new ConstraintEvaluator(base);
    List<NetworkIntent> allIntents = new ArrayList<>();
    List<NetworkIntent> violated = new ArrayList<>();
    for (SpecPredicate sp : preds) {
      NetworkIntent ni = NetworkIntent.fromSpecPredicate(sp);
      allIntents.add(ni);
      if (!eval.evaluateIntent(ni)) {
        violated.add(ni);
      }
    }
    assertFalse("Expected violated intents on scenario-305", violated.isEmpty());

    // Run TriggerLocalizer + reactive REQUEST / OFFER / REPLY directly on unmodified scenario-305
    // (no concrete edits applied!), collecting options per violated local goal.
    LocalizationResult loc = TriggerLocalizer.localizeIntents(base, insp, allIntents);
    ReactiveDeviceHandler handler = new ReactiveDeviceHandler(base, insp, loc.getIntactIntents());
    ReactiveMessenger messenger = new ReactiveMessenger("sym-305", 4, 64, handler);

    Map<String, List<Option>> optionsByPrefixGroup = new LinkedHashMap<>();
    for (DeviceTrigger trigger : loc.getTriggers()) {
      for (SymbolicConstraint goal : trigger.getLocalGoals()) {
        ReactiveQuery q =
            ReactiveQuery.request(
                messenger.nextQueryId(),
                "sym-305",
                "localizer",
                trigger.getDevice(),
                new MessageScope(
                    trigger.getVrf(), "ipv4-unicast", ImmutableList.of(goal.getLhs().getTarget())),
                ImmutableList.of(goal),
                0);
        ReactiveReply reply = messenger.dispatch(q);
        if (reply.getStatus() == ReplyStatus.CONDITIONAL && !reply.getOptions().isEmpty()) {
          String key =
              trigger.getDevice()
                  + "|"
                  + goal.getLhs().getField()
                  + "|"
                  + goal.getLhs().getTarget().canonicalKey();
          optionsByPrefixGroup.putIfAbsent(key, reply.getOptions());
        }
      }
    }
    List<Option> firstBatch =
        optionsByPrefixGroup.get("r3|WAYPOINT_ALL_PATHS|SINGLE|203.0.116.0/24|[203.0.116.0/24]");
    List<Option> secondBatch =
        optionsByPrefixGroup.get("r3|LOAD_BALANCING_MATCH|SINGLE|203.0.113.0/24|[203.0.113.0/24]");
    assertNotNull("Expected r3 waypoint options: " + optionsByPrefixGroup.keySet(), firstBatch);
    assertNotNull(
        "Expected r3 load-balancing options: " + optionsByPrefixGroup.keySet(), secondBatch);

    // Find a joint combination across the two fault clusters (waypointing + load_balancing) whose
    // selective symbolic simulation passes ALL 130 intents on unmodified scenario-305 with an
    // acyclic A_R => G_R contract DAG!
    boolean foundFeasible = false;
    StringBuilder diag = new StringBuilder();
    for (Option o1 : firstBatch) {
      for (Option o2 : secondBatch) {
        List<Option> joint = new ArrayList<>();
        joint.add(o1);
        if (o2 != null) {
          joint.add(o2);
        }
        SymbolicRepairPlan plan =
            SymbolicRepairPlan.fromReactivePlan(
                base, insp, violated, joint, Collections.emptyList());
        SymbolicSimulationResult res =
            SelectiveSymbolicSimulator.simulate(base, insp, plan, allIntents, violated);
        if (diag.length() < 600) {
          diag.append("(")
              .append(o1.getTrialId())
              .append("+")
              .append(o2 == null ? "none" : o2.getTrialId())
              .append("->")
              .append(res.getConflicts())
              .append(") ");
        }
        if (res.isFeasible() && res.isDependencyGraphAcyclic()) {
          foundFeasible = true;
          assertFalse(res.getContracts().isEmpty());
          assertEquals(violated.size(), res.getSatisfiedViolatedIntents().size());
          assertTrue(res.getRegressedIntactIntents().isEmpty());
          break;
        }
      }
      if (foundFeasible) {
        break;
      }
    }
    assertTrue(
        "Joint reactive plan on scenario-305 should pass selective symbolic simulation: " + diag,
        foundFeasible);
  }

  /**
   * Multi-VRF ({@code BLUE}) selective symbolic simulation: verifies non-default VRF export
   * unblocking, sibling intact protection in {@code BLUE}, exact {@code BLUE} overlap reporting,
   * and zero spurious {@code default} contracts.
   */
  @Test
  public void testMultiVrfBlueSelectiveSymbolicSimulation() throws IOException {
    String blue = "BLUE";
    Map<String, String> cfgs = new LinkedHashMap<>();
    cfgs.put(
        "r1",
        "hostname r1\n"
            + "vrf definition BLUE\n rd 1:1\n address-family ipv4\n exit-address-family\n!\n"
            + "interface Ethernet0/0\n vrf forwarding BLUE\n"
            + " ip address 10.0.12.1 255.255.255.252\n!\n"
            + "router bgp 65001\n bgp router-id 1.1.1.1\n"
            + " address-family ipv4 vrf BLUE\n"
            + "  neighbor 10.0.12.2 remote-as 65002\n"
            + "  neighbor 10.0.12.2 activate\n exit-address-family\n!\n");
    cfgs.put(
        "r2",
        "hostname r2\n"
            + "vrf definition BLUE\n rd 2:2\n address-family ipv4\n exit-address-family\n!\n"
            + "interface Loopback0\n vrf forwarding BLUE\n"
            + " ip address 192.0.2.1 255.255.255.0\n!\n"
            + "interface Loopback1\n vrf forwarding BLUE\n"
            + " ip address 198.51.100.1 255.255.255.0\n!\n"
            + "interface Ethernet0/0\n vrf forwarding BLUE\n"
            + " ip address 10.0.12.2 255.255.255.252\n!\n"
            + "interface Ethernet0/1\n vrf forwarding BLUE\n"
            + " ip address 10.0.23.1 255.255.255.252\n!\n"
            + "ip prefix-list PL_Q seq 5 permit 198.51.100.0/24\n!\n"
            + "route-map RM_BLUE permit 5\n match ip address prefix-list PL_Q\n!\n"
            + "route-map RM_BLUE deny 10\n!\n"
            + "router bgp 65002\n bgp router-id 2.2.2.2\n"
            + " address-family ipv4 vrf BLUE\n"
            + "  network 192.0.2.0 mask 255.255.255.0\n"
            + "  network 198.51.100.0 mask 255.255.255.0\n"
            + "  neighbor 10.0.12.1 remote-as 65001\n"
            + "  neighbor 10.0.12.1 activate\n"
            + "  neighbor 10.0.12.1 route-map RM_BLUE out\n"
            + "  neighbor 10.0.23.2 remote-as 65003\n"
            + "  neighbor 10.0.23.2 activate\n"
            + "  neighbor 10.0.23.2 route-map RM_BLUE out\n exit-address-family\n!\n");
    cfgs.put(
        "r3",
        "hostname r3\n"
            + "vrf definition BLUE\n rd 3:3\n address-family ipv4\n exit-address-family\n!\n"
            + "interface Ethernet0/0\n vrf forwarding BLUE\n"
            + " ip address 10.0.23.2 255.255.255.252\n!\n"
            + "router bgp 65003\n bgp router-id 3.3.3.3\n"
            + " address-family ipv4 vrf BLUE\n"
            + "  neighbor 10.0.23.1 remote-as 65002\n"
            + "  neighbor 10.0.23.1 activate\n exit-address-family\n!\n");

    SimulationSnapshot base = simulateConfigs(cfgs);
    PolicySliceInspector insp = new PolicySliceInspector(base);
    NetworkIntent r1ReachP = reach("r1", blue, P);
    NetworkIntent r3ReachQ = reach("r3", blue, Q);
    SymbolicRepairPlan plan =
        SymbolicRepairPlan.builder()
            .addTargetPrefix(P)
            .addLocalizedTarget("r2|route_map|RM_BLUE")
            .build();

    SymbolicSimulationResult res =
        SelectiveSymbolicSimulator.simulate(
            base, insp, plan, ImmutableList.of(r1ReachP, r3ReachQ), ImmutableList.of(r1ReachP));

    assertTrue("Conflicts: " + res.getConflicts(), res.isFeasible());
    assertTrue(res.isDependencyGraphAcyclic());
    assertEquals(ImmutableSet.of("r1|BLUE", "r2|BLUE", "r3|BLUE"), res.getContracts().keySet());
    assertEquals(
        ImmutableSet.of("r1|BLUE", "r3|BLUE"),
        res.getSharedObjectSliceOverlaps().get("r2|route_map|RM_BLUE"));
    assertTrue(res.getContracts().get("r3|BLUE").getProtectedPrefixes().contains(Q));
  }

  /**
   * Regression coverage for SymInt saturation/empty-clamp, multi-member AS_SET preservation,
   * out-of-range ACL edit rejection, and extended intent fields (ADMIN_DISTANCE, NEXT_HOP_COUNT,
   * DATA_PLANE_PERMITTED, and RELATIVE_REF).
   */
  @Test
  public void testSourceInspectionHardeningEdgeCases() throws IOException {
    // 1. SymInt saturation & empty clamp contradiction.
    assertEquals(Long.MAX_VALUE, SymInt.concrete(Long.MAX_VALUE).addConstant(1L).getConstant());
    assertEquals(Long.MIN_VALUE, SymInt.concrete(Long.MIN_VALUE).addConstant(-1L).getConstant());
    boolean threw = false;
    try {
      SymInt.symbolicVar("v", 10L, 20L).clampBounds(30L, 40L);
    } catch (IllegalArgumentException expected) {
      threw = true;
    }
    assertTrue("Empty SymInt clamp intersection must throw", threw);

    // 2. Multi-member AS_SET preservation in SymbolicRouteState.
    AsPath aggPath = AsPath.of(ImmutableList.of(AsSet.of(65001L), AsSet.of(65100L, 65200L)));
    Bgpv4Route aggRoute =
        Bgpv4Route.testBuilder()
            .setNetwork(P)
            .setOriginType(OriginType.IGP)
            .setOriginatorIp(Ip.parse("1.1.1.1"))
            .setProtocol(RoutingProtocol.BGP)
            .setReceivedFromIp(Ip.parse("10.0.12.2"))
            .setNextHopIp(Ip.parse("10.0.12.2"))
            .setAsPath(aggPath)
            .build();
    SymbolicRouteState symAgg = SymbolicRouteState.fromConcreteRoute(aggRoute, "r2", "r2");
    assertEquals(aggPath, symAgg.toBatfishAsPath());

    // 3. Out-of-range ACL index conflict + ADMIN_DISTANCE / NEXT_HOP_COUNT / RELATIVE_REF.
    Map<String, String> cfgs = new LinkedHashMap<>();
    cfgs.put(
        "r1",
        "hostname r1\n"
            + "interface Ethernet0/0\n ip address 10.0.12.1 255.255.255.252\n"
            + " ip access-group F out\n!\n"
            + "ip access-list extended F\n permit ip any any\n!\n"
            + "router bgp 65001\n bgp router-id 1.1.1.1\n"
            + " neighbor 10.0.12.2 remote-as 65002\n!\n");
    cfgs.put(
        "r2",
        "hostname r2\n"
            + "interface Loopback0\n ip address 192.0.2.1 255.255.255.0\n!\n"
            + "interface Ethernet0/0\n ip address 10.0.12.2 255.255.255.252\n!\n"
            + "router bgp 65002\n bgp router-id 2.2.2.2\n"
            + " network 192.0.2.0 mask 255.255.255.0\n"
            + " neighbor 10.0.12.1 remote-as 65001\n!\n");
    SimulationSnapshot base = simulateConfigs(cfgs);
    PolicySliceInspector insp = new PolicySliceInspector(base);
    NetworkIntent r1ReachP = reach("r1", VRF, P);

    SymbolicRepairPlan badIdxPlan =
        SymbolicRepairPlan.builder()
            .addTargetPrefix(P)
            .addAclLineEdit(
                "r1|acl|F",
                new SymbolicRepairPlan.SymbolicAclLineEdit(
                    SymbolicRepairPlan.SymbolicAclLineEdit.Op.DELETE,
                    99,
                    null,
                    null,
                    null,
                    null,
                    null,
                    null,
                    null))
            .build();
    SymbolicSimulationResult badRes =
        SelectiveSymbolicSimulator.simulate(
            base, insp, badIdxPlan, ImmutableList.of(r1ReachP), ImmutableList.of(r1ReachP));
    assertFalse("Out-of-range ACL DELETE must fail feasibility", badRes.isFeasible());
    assertFalse(badRes.getConflicts().isEmpty());

    // Relative numeric reference & ADMIN_DISTANCE / NEXT_HOP_COUNT / DATA_PLANE_PERMITTED.
    NetworkIntent wrongAd =
        NetworkIntent.ofConstraints(
            "wrong_ad",
            "custom",
            "r1",
            VRF,
            org.batfish.starloom.model.PrefixTarget.of(P),
            ImmutableList.of(
                new SymbolicConstraint(
                    SymbolicConstraint.ObservationPoint.bestRoute(
                        VRF,
                        "r1",
                        org.batfish.starloom.model.PrefixTarget.of(P),
                        RouteField.ADMIN_DISTANCE),
                    SymbolicConstraint.ConstraintOp.EQ,
                    SymbolicConstraint.ConstraintValue.ofLong(110L))));
    SymbolicSimulationResult adRes =
        SelectiveSymbolicSimulator.simulate(
            base,
            insp,
            SymbolicRepairPlan.builder().addTargetPrefix(P).build(),
            ImmutableList.of(wrongAd),
            ImmutableList.of(wrongAd));
    assertFalse("eBGP AD=20 must not satisfy AD==110", adRes.isFeasible());

    NetworkIntent badRel =
        NetworkIntent.ofConstraints(
            "bad_rel",
            "custom",
            "r1",
            VRF,
            org.batfish.starloom.model.PrefixTarget.of(P),
            ImmutableList.of(
                new SymbolicConstraint(
                    SymbolicConstraint.ObservationPoint.bestRoute(
                        VRF,
                        "r1",
                        org.batfish.starloom.model.PrefixTarget.of(P),
                        RouteField.AS_PATH_LEN),
                    SymbolicConstraint.ConstraintOp.EQ,
                    SymbolicConstraint.ConstraintValue.relativeRef(
                        SymbolicConstraint.ObservationPoint.bestRoute(
                            VRF,
                            "r2",
                            org.batfish.starloom.model.PrefixTarget.of(P),
                            RouteField.AS_PATH_LEN),
                        5L))));
    SymbolicSimulationResult relRes =
        SelectiveSymbolicSimulator.simulate(
            base,
            insp,
            SymbolicRepairPlan.builder().addTargetPrefix(P).build(),
            ImmutableList.of(badRel),
            ImmutableList.of(badRel));
    assertFalse("r1 AS_PATH_LEN=1 must not equal r2 AS_PATH_LEN(0)+5", relRes.isFeasible());
  }
}
