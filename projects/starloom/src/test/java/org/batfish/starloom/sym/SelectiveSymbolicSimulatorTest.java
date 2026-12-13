package org.batfish.starloom.sym;

import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertNotNull;
import static org.junit.Assert.assertTrue;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableMap;
import com.google.common.collect.ImmutableSet;
import java.io.IOException;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.Paths;
import java.util.ArrayList;
import java.util.Collections;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import org.batfish.datamodel.AsPath;
import org.batfish.datamodel.AsSet;
import org.batfish.datamodel.Bgpv4Route;
import org.batfish.datamodel.Configuration;
import org.batfish.datamodel.Ip;
import org.batfish.datamodel.IpProtocol;
import org.batfish.datamodel.OriginType;
import org.batfish.datamodel.Prefix;
import org.batfish.datamodel.RoutingProtocol;
import org.batfish.datamodel.bgp.community.StandardCommunity;
import org.batfish.datamodel.ospf.OspfMetricType;
import org.batfish.starloom.model.DeviceContract;
import org.batfish.starloom.model.NetworkIntent;
import org.batfish.starloom.model.ReactiveMessage.MessageScope;
import org.batfish.starloom.model.ReactiveMessage.Option;
import org.batfish.starloom.model.ReactiveMessage.ReactiveQuery;
import org.batfish.starloom.model.ReactiveMessage.ReactiveReply;
import org.batfish.starloom.model.ReactiveMessage.ReplyStatus;
import org.batfish.starloom.model.SpecPredicate;
import org.batfish.starloom.model.SpecPredicate.SourceLabel;
import org.batfish.starloom.model.StarLoomEdit;
import org.batfish.starloom.model.SymbolicConstraint;
import org.batfish.starloom.model.SymbolicConstraint.RouteField;
import org.batfish.starloom.reactive.ConstraintEvaluator;
import org.batfish.starloom.reactive.ReactiveDeviceHandler;
import org.batfish.starloom.reactive.ReactiveMessenger;
import org.batfish.starloom.reactive.TriggerLocalizer;
import org.batfish.starloom.reactive.TriggerLocalizer.DeviceTrigger;
import org.batfish.starloom.reactive.TriggerLocalizer.LocalizationResult;
import org.batfish.starloom.sim.BatfishSimulationAdapter;
import org.batfish.starloom.sim.BatfishSimulationAdapter.SimulationSnapshot;
import org.batfish.starloom.sim.PolicySliceInspector;
import org.batfish.starloom.sym.SelectiveSymbolicSimulator.SymbolicSimulationResult;
import org.batfish.starloom.sym.SymbolicRepairPlan.NodeSelectionDirective;
import org.batfish.starloom.sym.SymbolicRepairPlan.SelectionMode;
import org.batfish.starloom.sym.SymbolicRepairPlan.SymbolicBgpSession;
import org.batfish.starloom.sym.SymbolicRepairPlan.SymbolicEdgeDirective;
import org.batfish.starloom.sym.SymbolicRepairPlan.SymbolicFlowSpec;
import org.batfish.starloom.sym.SymbolicRepairPlan.SymbolicGeneratedRoute;
import org.batfish.starloom.sym.SymbolicRepairPlan.SymbolicIgpOverride;
import org.batfish.starloom.sym.SymbolicRepairPlan.SymbolicOrigination;
import org.batfish.starloom.sym.SymbolicRepairPlan.SymbolicRedistribution;
import org.junit.Rule;
import org.junit.Test;
import org.junit.rules.TemporaryFolder;

/**
 * End-to-end tests for {@link SelectiveSymbolicSimulator}, verifying multi-protocol selective
 * symbolic simulation directly on unmodified broken snapshots (multi-fault cascades, cross-protocol
 * iBGP/OSPF recursion, shared-export sibling leak detection, multi-VRF, infeasible CEGAR conflicts,
 * and direct reactive-plan handoff on real Cornetto scenarios).
 */
public class SelectiveSymbolicSimulatorTest {

  private static final String DEFAULT_CORNETTO_DIR =
      "/home/deza/codes/codex/netx/benchmarks/cornetto/cornetto-benchmark/main_dataset";
  private static final Path CORNETTO_MAIN =
      Paths.get(System.getenv().getOrDefault("CORNETTO_DATASET_DIR", DEFAULT_CORNETTO_DIR));

  private static final String VRF = Configuration.DEFAULT_VRF_NAME;
  private static final Prefix P = Prefix.parse("192.0.2.0/24");
  private static final Prefix Q = Prefix.parse("198.51.100.0/24");

  @Rule public TemporaryFolder _tmp = new TemporaryFolder();

  private SimulationSnapshot simulateConfigs(Map<String, String> configs) throws IOException {
    Path dir = _tmp.newFolder().toPath();
    for (Map.Entry<String, String> e : configs.entrySet()) {
      Files.write(dir.resolve(e.getKey() + ".cfg"), e.getValue().getBytes(StandardCharsets.UTF_8));
    }
    return BatfishSimulationAdapter.simulateFromConfigsDir(dir);
  }

  private static NetworkIntent reach(String dev, String vrf, Prefix p) {
    return NetworkIntent.fromSpecPredicate(
        new SpecPredicate(
            SpecPredicate.Type.REACHABILITY, dev, p, null, null, SourceLabel.BROKEN_REMOVED),
        vrf);
  }

  private static NetworkIntent isolate(String dev, String vrf, Prefix p) {
    return NetworkIntent.fromSpecPredicate(
        new SpecPredicate(SpecPredicate.Type.ISOLATION, dev, p, null, null, SourceLabel.INTACT),
        vrf);
  }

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
   * Shared upstream export object: whitelisting {@code r2|route_map|RM_SHARED} in-place detects the
   * sibling isolation leak on r3 AND flags {@code sharedObjectSliceOverlaps}; using per-peer split
   * preserves r3's isolation + Q Fixed Propagation guardrail with zero overlap.
   */
  @Test
  public void testSharedExportSiblingLeakDetectionAndTier2FixedPropagation() throws IOException {
    Map<String, String> cfgs = new LinkedHashMap<>();
    cfgs.put(
        "r1",
        "hostname r1\n"
            + "interface Ethernet0/0\n ip address 10.0.12.1 255.255.255.252\n!\n"
            + "router bgp 65001\n bgp router-id 1.1.1.1\n"
            + " neighbor 10.0.12.2 remote-as 65002\n!\n");
    cfgs.put(
        "r2",
        "hostname r2\n"
            + "interface Loopback0\n ip address 192.0.2.1 255.255.255.0\n!\n"
            + "interface Loopback1\n ip address 198.51.100.1 255.255.255.0\n!\n"
            + "interface Ethernet0/0\n ip address 10.0.12.2 255.255.255.252\n!\n"
            + "interface Ethernet0/1\n ip address 10.0.23.1 255.255.255.252\n!\n"
            + "ip prefix-list PL_Q seq 5 permit 198.51.100.0/24\n!\n"
            + "route-map RM_SHARED permit 5\n match ip address prefix-list PL_Q\n!\n"
            + "route-map RM_SHARED deny 10\n!\n"
            + "router bgp 65002\n bgp router-id 2.2.2.2\n"
            + " network 192.0.2.0 mask 255.255.255.0\n"
            + " network 198.51.100.0 mask 255.255.255.0\n"
            + " neighbor 10.0.12.1 remote-as 65001\n"
            + " neighbor 10.0.12.1 route-map RM_SHARED out\n"
            + " neighbor 10.0.23.2 remote-as 65003\n"
            + " neighbor 10.0.23.2 route-map RM_SHARED out\n!\n");
    cfgs.put(
        "r3",
        "hostname r3\n"
            + "interface Ethernet0/0\n ip address 10.0.23.2 255.255.255.252\n!\n"
            + "router bgp 65003\n bgp router-id 3.3.3.3\n"
            + " neighbor 10.0.23.1 remote-as 65002\n!\n");

    SimulationSnapshot base = simulateConfigs(cfgs);
    PolicySliceInspector insp = new PolicySliceInspector(base);
    NetworkIntent r1ReachP = reach("r1", VRF, P);
    NetworkIntent r3IsoP = isolate("r3", VRF, P);
    NetworkIntent r3ReachQ = reach("r3", VRF, Q);
    List<NetworkIntent> all = ImmutableList.of(r1ReachP, r3IsoP, r3ReachQ);

    // 1. In-place whitelisting of RM_SHARED leaks P to r3!
    SymbolicRepairPlan inPlacePlan =
        SymbolicRepairPlan.builder()
            .addTargetPrefix(P)
            .addLocalizedTarget("r2|route_map|RM_SHARED")
            .build();
    SymbolicSimulationResult leakRes =
        SelectiveSymbolicSimulator.simulate(
            base, insp, inPlacePlan, all, ImmutableList.of(r1ReachP));
    assertFalse("In-place edit must be flagged infeasible due to r3 leak", leakRes.isFeasible());
    assertFalse("Sibling leak must be explicitly reported", leakRes.getSiblingLeakages().isEmpty());
    assertEquals(ImmutableList.of(r3IsoP), leakRes.getRegressedIntactIntents());
    assertEquals(
        ImmutableSet.of("r1|default", "r3|default"),
        leakRes.getSharedObjectSliceOverlaps().get("r2|route_map|RM_SHARED"));

    // 2. Per-peer split onto dedicated RM_SHARED_R1 isolates r3 and pins Q in Tier-2 guardrails!
    SymbolicRepairPlan splitPlan =
        SymbolicRepairPlan.builder()
            .addTargetPrefix(P)
            .addLocalizedTarget("r2|route_map|RM_SHARED_R1")
            .putEdgeDirective(VRF, "r2", "r1", P, SymbolicEdgeDirective.allow(true))
            .build();
    SymbolicSimulationResult splitRes =
        SelectiveSymbolicSimulator.simulate(base, insp, splitPlan, all, ImmutableList.of(r1ReachP));
    assertTrue("Conflicts: " + splitRes.getConflicts(), splitRes.isFeasible());
    assertTrue(splitRes.getSiblingLeakages().isEmpty());
    assertTrue(splitRes.getSharedObjectSliceOverlaps().isEmpty());
  }

  /**
   * Symbolic attribute tuning ({@link SymInt} domain) + infeasible preference detection (CEGAR): r1
   * prefers r2 (concrete AS len 3) over r3 (concrete AS len 1). Without a localized knob the
   * preference is rejected as infeasible; with a symbolic LP knob on r2->r1 import, it succeeds and
   * emits a relative LOCAL_PREF assumption.
   */
  @Test
  public void testSymbolicAttributeTuningAndInfeasiblePreferenceCegar() throws IOException {
    Map<String, String> cfgs = new LinkedHashMap<>();
    cfgs.put(
        "r4",
        "hostname r4\n"
            + "interface Loopback0\n ip address 192.0.2.1 255.255.255.0\n!\n"
            + "interface Ethernet0/0\n ip address 10.0.24.2 255.255.255.252\n!\n"
            + "interface Ethernet0/1\n ip address 10.0.34.2 255.255.255.252\n!\n"
            + "route-map PREP2 permit 10\n set as-path prepend 65004 65004\n!\n"
            + "router bgp 65004\n bgp router-id 4.4.4.4\n"
            + " network 192.0.2.0 mask 255.255.255.0\n"
            + " neighbor 10.0.24.1 remote-as 65002\n"
            + " neighbor 10.0.24.1 route-map PREP2 out\n"
            + " neighbor 10.0.34.1 remote-as 65003\n!\n");
    cfgs.put(
        "r2",
        "hostname r2\n"
            + "interface Ethernet0/0\n ip address 10.0.24.1 255.255.255.252\n!\n"
            + "interface Ethernet0/1\n ip address 10.0.12.2 255.255.255.252\n!\n"
            + "router bgp 65002\n bgp router-id 2.2.2.2\n"
            + " neighbor 10.0.24.2 remote-as 65004\n"
            + " neighbor 10.0.12.1 remote-as 65001\n!\n");
    cfgs.put(
        "r3",
        "hostname r3\n"
            + "interface Ethernet0/0\n ip address 10.0.34.1 255.255.255.252\n!\n"
            + "interface Ethernet0/1\n ip address 10.0.13.2 255.255.255.252\n!\n"
            + "router bgp 65003\n bgp router-id 3.3.3.3\n"
            + " neighbor 10.0.34.2 remote-as 65004\n"
            + " neighbor 10.0.13.1 remote-as 65001\n!\n");
    cfgs.put(
        "r1",
        "hostname r1\n"
            + "interface Ethernet0/0\n ip address 10.0.12.1 255.255.255.252\n!\n"
            + "interface Ethernet0/1\n ip address 10.0.13.1 255.255.255.252\n!\n"
            + "router bgp 65001\n bgp router-id 1.1.1.1\n"
            + " neighbor 10.0.12.2 remote-as 65002\n"
            + " neighbor 10.0.13.2 remote-as 65003\n!\n");

    SimulationSnapshot base = simulateConfigs(cfgs);
    PolicySliceInspector insp = new PolicySliceInspector(base);
    NetworkIntent wpR2 =
        NetworkIntent.fromSpecPredicate(
            new SpecPredicate(
                SpecPredicate.Type.WAYPOINTING, "r1", P, "r2", null, SourceLabel.BROKEN_REMOVED),
            VRF);
    assertFalse(new ConstraintEvaluator(base).evaluateIntent(wpR2));

    // 1. Infeasible plan: prefer r2 without any symbolic tuning knob.
    SymbolicRepairPlan infeasiblePlan =
        SymbolicRepairPlan.builder()
            .addTargetPrefix(P)
            .putNodeSelection(
                "r1",
                VRF,
                P,
                new NodeSelectionDirective(
                    SelectionMode.PREFER_PEERS,
                    ImmutableSet.of("r2"),
                    Collections.emptyList(),
                    null,
                    Collections.emptyList()))
            .build();
    SymbolicSimulationResult infRes =
        SelectiveSymbolicSimulator.simulate(
            base, insp, infeasiblePlan, ImmutableList.of(wpR2), ImmutableList.of(wpR2));
    assertFalse(infRes.isFeasible());
    assertTrue(
        infRes.getConflicts().stream().anyMatch(c -> c.contains("cannot beat competitor r3")));

    // 2. Feasible symbolic LP tuning on r2 -> r1 import!
    SymbolicRepairPlan lpPlan =
        SymbolicRepairPlan.builder()
            .addTargetPrefix(P)
            .addLocalizedTarget("r1|bgp|default")
            .putEdgeDirective(
                VRF,
                "r2",
                "r1",
                P,
                SymbolicEdgeDirective.symbolicTune(
                    100L,
                    500L,
                    null,
                    null,
                    null,
                    null,
                    Collections.emptyList(),
                    Collections.emptyList(),
                    false,
                    false))
            .putNodeSelection(
                "r1",
                VRF,
                P,
                new NodeSelectionDirective(
                    SelectionMode.PREFER_PEERS,
                    ImmutableSet.of("r2"),
                    Collections.emptyList(),
                    null,
                    Collections.emptyList()))
            .build();
    SymbolicSimulationResult okRes =
        SelectiveSymbolicSimulator.simulate(
            base, insp, lpPlan, ImmutableList.of(wpR2), ImmutableList.of(wpR2));
    assertTrue("Conflicts: " + okRes.getConflicts(), okRes.isFeasible());
    assertTrue(okRes.isDependencyGraphAcyclic());
    assertEquals(
        ImmutableSet.of("r2"),
        okRes.getSelectedNextHops().get(SymbolicRepairPlan.nodeKey("r1", VRF, P)));
    assertTrue(
        okRes.getContracts().get("r1|default").getAssumptions().stream()
            .anyMatch(a -> a.getLhs().getField() == RouteField.LOCAL_PREF));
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
    SimulationSnapshot base =
        BatfishSimulationAdapter.simulateFromConfigsDir(scenDir.resolve("final_configs/configs"));
    PolicySliceInspector insp = new PolicySliceInspector(base);
    List<SpecPredicate> preds =
        SpecPredicate.loadCornettoCsv(scenDir.resolve("specifications/specifications_100pct.csv"));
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
   * Gap 1 — Bidirectional cross-protocol redistribution: verifies (a) concrete {@code redistribute
   * ospf -> bgp} keeping OSPF AD=110 in the ASBR's main RIB while advertising BGP to peers, and (b)
   * {@code BGP -> OSPF E1 vs E2} RFC 2328 precedence (E1 strictly beats E2 even with higher total
   * metric).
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
   * Gap 2 — BGP {@code default-originate} ({@code GeneratedRoute} with conditional generation
   * policy) AND {@code MatchAsPath} regex evaluation inside clause-level policy overlay.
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

  /**
   * Gap 3 — Complex multi-RR iBGP cluster: verifies RFC 4456 Client-&gt;NonClient and
   * NonClient-&gt;Client reflection, {@code ORIGINATOR_ID} and {@code CLUSTER_LIST} loop
   * prevention, and deterministic single-path {@code CLUSTER_LIST} length tie-breaking.
   */
  @Test
  public void testMultiRrClusterLoopPreventionAndTieBreak() throws IOException {
    Prefix pRr = Prefix.parse("10.77.0.0/24");
    Map<String, String> cfgs = new LinkedHashMap<>();
    cfgs.put(
        "c1",
        "hostname c1\n"
            + "interface Loopback0\n ip address 1.1.1.1 255.255.255.255\n ip ospf 1 area 0\n!\n"
            + "interface Loopback1\n ip address 10.77.0.1 255.255.255.0\n!\n"
            + "interface Ethernet0/0\n ip address 10.0.12.1 255.255.255.252\n ip ospf 1 area 0\n!\n"
            + "router ospf 1\n router-id 1.1.1.1\n!\n"
            + "router bgp 65000\n bgp router-id 1.1.1.1\n"
            + " network 10.77.0.0 mask 255.255.255.0\n"
            + " neighbor 2.2.2.2 remote-as 65000\n"
            + " neighbor 2.2.2.2 update-source Loopback0\n!\n");
    cfgs.put(
        "rr1",
        "hostname rr1\n"
            + "interface Loopback0\n ip address 2.2.2.2 255.255.255.255\n ip ospf 1 area 0\n!\n"
            + "interface Ethernet0/0\n ip address 10.0.12.2 255.255.255.252\n ip ospf 1 area 0\n!\n"
            + "interface Ethernet0/1\n ip address 10.0.23.1 255.255.255.252\n ip ospf 1 area 0\n!\n"
            + "interface Ethernet0/2\n ip address 10.0.24.1 255.255.255.252\n ip ospf 1 area 0\n!\n"
            + "router ospf 1\n router-id 2.2.2.2\n!\n"
            + "router bgp 65000\n bgp router-id 2.2.2.2\n bgp cluster-id 100\n"
            + " neighbor 1.1.1.1 remote-as 65000\n"
            + " neighbor 1.1.1.1 update-source Loopback0\n"
            + " neighbor 1.1.1.1 route-reflector-client\n"
            + " neighbor 3.3.3.3 remote-as 65000\n"
            + " neighbor 3.3.3.3 update-source Loopback0\n"
            + " neighbor 4.4.4.4 remote-as 65000\n"
            + " neighbor 4.4.4.4 update-source Loopback0\n"
            + " neighbor 4.4.4.4 route-reflector-client\n!\n");
    cfgs.put(
        "rr2",
        "hostname rr2\n"
            + "interface Loopback0\n ip address 3.3.3.3 255.255.255.255\n ip ospf 1 area 0\n!\n"
            + "interface Ethernet0/0\n ip address 10.0.23.2 255.255.255.252\n ip ospf 1 area 0\n!\n"
            + "interface Ethernet0/1\n ip address 10.0.34.1 255.255.255.252\n ip ospf 1 area 0\n!\n"
            + "router ospf 1\n router-id 3.3.3.3\n!\n"
            + "router bgp 65000\n bgp router-id 3.3.3.3\n bgp cluster-id 200\n"
            + " neighbor 2.2.2.2 remote-as 65000\n"
            + " neighbor 2.2.2.2 update-source Loopback0\n"
            + " neighbor 4.4.4.4 remote-as 65000\n"
            + " neighbor 4.4.4.4 update-source Loopback0\n"
            + " neighbor 4.4.4.4 route-reflector-client\n!\n");
    cfgs.put(
        "c2",
        "hostname c2\n"
            + "interface Loopback0\n ip address 4.4.4.4 255.255.255.255\n ip ospf 1 area 0\n!\n"
            + "interface Ethernet0/0\n ip address 10.0.24.2 255.255.255.252\n ip ospf 1 area 0\n!\n"
            + "interface Ethernet0/1\n ip address 10.0.34.2 255.255.255.252\n ip ospf 1 area 0\n!\n"
            + "router ospf 1\n router-id 4.4.4.4\n!\n"
            + "router bgp 65000\n bgp router-id 4.4.4.4\n"
            + " neighbor 2.2.2.2 remote-as 65000\n"
            + " neighbor 2.2.2.2 update-source Loopback0\n"
            + " neighbor 3.3.3.3 remote-as 65000\n"
            + " neighbor 3.3.3.3 update-source Loopback0\n!\n");

    SimulationSnapshot base = simulateConfigs(cfgs);
    PolicySliceInspector insp = new PolicySliceInspector(base);
    NetworkIntent c2Reach = reach("c2", "default", pRr);

    SymbolicRepairPlan plan = SymbolicRepairPlan.builder().addTargetPrefix(pRr).build();
    SymbolicSimulationResult res =
        SelectiveSymbolicSimulator.simulate(
            base, insp, plan, ImmutableList.of(c2Reach), ImmutableList.of(c2Reach));

    assertTrue("Conflicts: " + res.getConflicts(), res.isFeasible());

    // rr1 -> rr2 (Client -> Non-Client reflection): ORIGINATOR_ID=1.1.1.1, CLUSTER_LIST=[100].
    SymbolicRouteState rr1ToRr2 = res.getEdgeRoutes().get("default|rr1|rr2|" + pRr);
    assertNotNull(rr1ToRr2);
    assertTrue(rr1ToRr2.isReachableCandidate());
    assertEquals(Ip.parse("1.1.1.1"), rr1ToRr2.getOriginatorId());
    assertEquals(ImmutableSet.of(100L), rr1ToRr2.getClusterList());

    // rr2 -> c2 (Non-Client -> Client reflection): CLUSTER_LIST=[100, 200].
    SymbolicRouteState rr2ToC2 = res.getEdgeRoutes().get("default|rr2|c2|" + pRr);
    assertNotNull(rr2ToC2);
    assertTrue(rr2ToC2.isReachableCandidate());
    assertEquals(ImmutableSet.of(100L, 200L), rr2ToC2.getClusterList());

    // Loop prevention: rr2 reflecting back to rr1 must be dropped because 100 is in CLUSTER_LIST,
    // and rr1 reflecting back to c1 must be dropped because ORIGINATOR_ID == 1.1.1.1!
    SymbolicRouteState rr2ToRr1 = res.getEdgeRoutes().get("default|rr2|rr1|" + pRr);
    assertTrue(rr2ToRr1 == null || !rr2ToRr1.isReachableCandidate());
    SymbolicRouteState rr1ToC1 = res.getEdgeRoutes().get("default|rr1|c1|" + pRr);
    assertTrue(rr1ToC1 == null || !rr1ToC1.isReachableCandidate());

    // Single-path RFC 4456 tie-break: c2 receives equal IGP metric to 1.1.1.1 from rr1 (1 cluster)
    // and rr2 (2 clusters) -> deterministically selects rr1 (shorter CLUSTER_LIST)!
    SymbolicRouteState c2Best = res.getConvergedRoutes().get("c2|default|" + pRr);
    assertNotNull(c2Best);
    assertEquals("rr1", c2Best.getNextHopPeer());
    assertEquals(ImmutableSet.of("rr1"), res.getSelectedNextHops().get("c2|default|" + pRr));
  }

  /**
   * Gap 4 — Clause-by-clause replay of newly created / cloned route-map ({@code CREATE_ROUTE_MAP} +
   * {@code ATTACH_PEER_POLICY} + {@code ADD_RM_CLAUSE} + {@code SET_RM_ATTRIBUTE}): verifies target
   * {@code P} is denied on {@code r1 -> r2}, intact {@code Q} passes through the cloned clause with
   * original community &amp; AS-path prepend preserved, sibling {@code r1 -> r3} is unaffected, and
   * {@code sharedObjectSliceOverlaps} is empty.
   */
  @Test
  public void testClonedNewRouteMapMultiClauseReplay() throws IOException {
    Map<String, String> cfgs = new LinkedHashMap<>();
    cfgs.put(
        "r1",
        "hostname r1\n"
            + "interface Loopback0\n ip address 192.0.2.1 255.255.255.0\n!\n"
            + "interface Loopback1\n ip address 198.51.100.1 255.255.255.0\n!\n"
            + "interface Ethernet0/0\n ip address 10.0.12.1 255.255.255.252\n!\n"
            + "interface Ethernet0/1\n ip address 10.0.13.1 255.255.255.252\n!\n"
            + "ip prefix-list PL_ALL seq 5 permit 192.0.2.0/24\n"
            + "ip prefix-list PL_ALL seq 10 permit 198.51.100.0/24\n!\n"
            + "route-map EXPORT_SHARED permit 10\n"
            + " match ip address prefix-list PL_ALL\n"
            + " set community 500:200\n"
            + " set as-path prepend 65001\n!\n"
            + "router bgp 65001\n bgp router-id 1.1.1.1\n"
            + " network 192.0.2.0 mask 255.255.255.0\n"
            + " network 198.51.100.0 mask 255.255.255.0\n"
            + " neighbor 10.0.12.2 remote-as 65002\n"
            + " neighbor 10.0.12.2 route-map EXPORT_SHARED out\n"
            + " neighbor 10.0.13.2 remote-as 65003\n"
            + " neighbor 10.0.13.2 route-map EXPORT_SHARED out\n!\n");
    cfgs.put(
        "r2",
        "hostname r2\n"
            + "interface Ethernet0/0\n ip address 10.0.12.2 255.255.255.252\n!\n"
            + "router bgp 65002\n bgp router-id 2.2.2.2\n"
            + " neighbor 10.0.12.1 remote-as 65001\n!\n");
    cfgs.put(
        "r3",
        "hostname r3\n"
            + "interface Ethernet0/0\n ip address 10.0.13.2 255.255.255.252\n!\n"
            + "router bgp 65003\n bgp router-id 3.3.3.3\n"
            + " neighbor 10.0.13.1 remote-as 65001\n!\n");

    SimulationSnapshot base = simulateConfigs(cfgs);
    PolicySliceInspector insp = new PolicySliceInspector(base);
    NetworkIntent r2IsoP = isolate("r2", "default", P);
    NetworkIntent r2ReachQ = reach("r2", "default", Q);
    NetworkIntent r3ReachP = reach("r3", "default", P);

    // Construct the exact reactive Option emitted by PolicyObjectRepairHelper for per-peer split.
    List<StarLoomEdit> splitEdits =
        ImmutableList.of(
            new StarLoomEdit(
                StarLoomEdit.Kind.CREATE_PREFIX_LIST,
                "r1",
                "PL_DENY_P",
                ImmutableMap.of("prefixes", P.toString()),
                "create deny prefix list"),
            new StarLoomEdit(
                StarLoomEdit.Kind.CREATE_ROUTE_MAP,
                "r1",
                "EXPORT_SHARED_R2",
                ImmutableMap.of(),
                "clone shared route-map"),
            new StarLoomEdit(
                StarLoomEdit.Kind.ATTACH_PEER_POLICY,
                "r1",
                "EXPORT_SHARED_R2",
                ImmutableMap.of(
                    "vrf", "default",
                    "peerDevice", "r2",
                    "direction", "out",
                    "routeMap", "EXPORT_SHARED_R2"),
                "attach cloned route-map to r2"),
            new StarLoomEdit(
                StarLoomEdit.Kind.ADD_RM_CLAUSE,
                "r1",
                "EXPORT_SHARED_R2",
                ImmutableMap.of("seq", "5", "action", "DENY", "matchPrefixLists", "PL_DENY_P"),
                "deny P"),
            new StarLoomEdit(
                StarLoomEdit.Kind.ADD_RM_CLAUSE,
                "r1",
                "EXPORT_SHARED_R2",
                ImmutableMap.of("seq", "10", "action", "PERMIT", "matchPrefixLists", "PL_ALL"),
                "cloned permit clause"),
            new StarLoomEdit(
                StarLoomEdit.Kind.SET_RM_ATTRIBUTE,
                "r1",
                "EXPORT_SHARED_R2",
                ImmutableMap.of("seq", "10", "attribute", "setCommunity", "value", "500:200"),
                "preserve set community"),
            new StarLoomEdit(
                StarLoomEdit.Kind.SET_RM_ATTRIBUTE,
                "r1",
                "EXPORT_SHARED_R2",
                ImmutableMap.of("seq", "10", "attribute", "asPathPrepend", "value", "65001"),
                "preserve prepend"));

    Option splitOpt =
        new Option(
            "split_clone_r2",
            ImmutableList.of(),
            r2IsoP.getGoalConstraints(),
            splitEdits,
            ImmutableList.of("r1:route_map:EXPORT_SHARED"),
            ImmutableList.of(
                "r1:prefix_list:PL_DENY_P", "r1:route_map:EXPORT_SHARED_R2", "r1:bgp:default"),
            ImmutableList.of());

    SymbolicSimulationResult res =
        SelectiveSymbolicSimulator.simulate(
            base,
            insp,
            SymbolicRepairPlan.fromReactivePlan(
                base,
                insp,
                ImmutableList.of(r2IsoP, r2ReachQ),
                ImmutableList.of(splitOpt),
                Collections.emptyList()),
            ImmutableList.of(r2IsoP, r2ReachQ, r3ReachP),
            ImmutableList.of(r2IsoP));

    assertTrue("Conflicts: " + res.getConflicts(), res.isFeasible());
    assertTrue(res.getSharedObjectSliceOverlaps().isEmpty());
    // P is blocked on r2, still reachable on r3.
    assertFalse(res.getConvergedRoutes().containsKey("r2|default|" + P));
    assertTrue(res.getConvergedRoutes().containsKey("r3|default|" + P));
    // Q passed through cloned clause 10 on EXPORT_SHARED_R2 preserving 500:200 AND prepend!
    SymbolicRouteState r2Q = res.getConvergedRoutes().get("r2|default|" + Q);
    assertNotNull(r2Q);
    assertTrue(r2Q.getConcreteCommunities().contains(StandardCommunity.parse("500:200")));
    assertEquals(2L, r2Q.getAsPathLen().getConstant());
  }

  /**
   * Gap 5 — Fine-grained line-level L3/L4 ACL overlay ({@code FLIP_ACL_LINE} and {@code
   * ADD_ACL_LINE} with srcPrefix, dstPrefix, TCP protocol, and dstPort): verifies flipping line 0
   * unblocks HTTPS (443) to {@code P} without falsely unblocking {@code Q} (still caught by line 2
   * {@code DENY any}), and inserting a port-specific line unblocks port 8443 while keeping port 22
   * denied.
   */
  @Test
  public void testFineGrainedLineLevelL4AclOverlay() throws IOException {
    Map<String, String> cfgs = new LinkedHashMap<>();
    cfgs.put(
        "r1",
        "hostname r1\n"
            + "interface Ethernet0/0\n ip address 10.0.12.1 255.255.255.252\n"
            + " ip access-group EDGE_OUT out\n!\n"
            + "ip access-list extended EDGE_OUT\n"
            + " deny tcp 10.1.0.0 0.0.0.255 192.0.2.0 0.0.0.255 eq 443\n"
            + " permit tcp 10.1.0.0 0.0.0.255 192.0.2.0 0.0.0.255 eq 80\n"
            + " deny ip 10.1.0.0 0.0.0.255 any\n"
            + " permit ip any any\n!\n"
            + "router bgp 65001\n bgp router-id 1.1.1.1\n"
            + " neighbor 10.0.12.2 remote-as 65002\n!\n");
    cfgs.put(
        "r2",
        "hostname r2\n"
            + "interface Loopback0\n ip address 192.0.2.1 255.255.255.0\n!\n"
            + "interface Loopback1\n ip address 198.51.100.1 255.255.255.0\n!\n"
            + "interface Ethernet0/0\n ip address 10.0.12.2 255.255.255.252\n!\n"
            + "router bgp 65002\n bgp router-id 2.2.2.2\n"
            + " network 192.0.2.0 mask 255.255.255.0\n"
            + " network 198.51.100.0 mask 255.255.255.0\n"
            + " neighbor 10.0.12.1 remote-as 65001\n!\n");

    SimulationSnapshot base = simulateConfigs(cfgs);
    PolicySliceInspector insp = new PolicySliceInspector(base);
    NetworkIntent r1ReachP = reach("r1", "default", P);
    NetworkIntent r1ReachQ = reach("r1", "default", Q);

    // 1. Flip line 0 (deny tcp ... 192.0.2.0/24 eq 443 -> permit): HTTPS 443 to P succeeds, while
    // HTTPS 443 to Q still hits line 2 (deny ip any any) and fails!
    SymbolicRepairPlan flipPlan =
        SymbolicRepairPlan.builder()
            .addTargetPrefix(P)
            .addTargetPrefix(Q)
            .addLocalizedTarget("r1|acl|EDGE_OUT")
            .addAclLineEdit(
                "r1|acl|EDGE_OUT",
                new SymbolicRepairPlan.SymbolicAclLineEdit(
                    SymbolicRepairPlan.SymbolicAclLineEdit.Op.FLIP,
                    0,
                    null,
                    null,
                    null,
                    null,
                    null,
                    null,
                    null))
            .putFlowSpec(P, new SymbolicFlowSpec(Ip.parse("10.1.0.5"), IpProtocol.TCP, 50000, 443))
            .putFlowSpec(Q, new SymbolicFlowSpec(Ip.parse("10.1.0.5"), IpProtocol.TCP, 50000, 443))
            .build();

    SymbolicSimulationResult flipRes =
        SelectiveSymbolicSimulator.simulate(
            base,
            insp,
            flipPlan,
            ImmutableList.of(r1ReachP, r1ReachQ),
            ImmutableList.of(r1ReachP, r1ReachQ));

    assertEquals(ImmutableList.of(r1ReachP), flipRes.getSatisfiedViolatedIntents());
    assertEquals(ImmutableList.of(r1ReachQ), flipRes.getUnsatisfiedViolatedIntents());

    // 2. Insert port-specific permit line (index 0: permit tcp 10.1.0.0/24 -> Q dstPort 8443):
    // port 8443 passes while port 22 remains blocked!
    SymbolicRepairPlan.Builder addLineBase =
        SymbolicRepairPlan.builder()
            .addTargetPrefix(Q)
            .addLocalizedTarget("r1|acl|EDGE_OUT")
            .addAclLineEdit(
                "r1|acl|EDGE_OUT",
                new SymbolicRepairPlan.SymbolicAclLineEdit(
                    SymbolicRepairPlan.SymbolicAclLineEdit.Op.ADD,
                    0,
                    org.batfish.datamodel.LineAction.PERMIT,
                    "10.1.0.0/24",
                    Q.toString(),
                    "TCP",
                    null,
                    "8443",
                    "allow_q_8443"));

    SymbolicSimulationResult res8443 =
        SelectiveSymbolicSimulator.simulate(
            base,
            insp,
            addLineBase
                .putFlowSpec(
                    Q, new SymbolicFlowSpec(Ip.parse("10.1.0.5"), IpProtocol.TCP, 50000, 8443))
                .build(),
            ImmutableList.of(r1ReachQ),
            ImmutableList.of(r1ReachQ));
    assertTrue("Port 8443 should be permitted: " + res8443.getConflicts(), res8443.isFeasible());

    SymbolicSimulationResult res22 =
        SelectiveSymbolicSimulator.simulate(
            base,
            insp,
            addLineBase
                .putFlowSpec(
                    Q, new SymbolicFlowSpec(Ip.parse("10.1.0.5"), IpProtocol.TCP, 50000, 22))
                .build(),
            ImmutableList.of(r1ReachQ),
            ImmutableList.of(r1ReachQ));
    assertFalse("Port 22 must remain denied", res22.isFeasible());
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
