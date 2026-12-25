package org.batfish.starloom.slice;

import static org.hamcrest.Matchers.containsInAnyOrder;
import static org.hamcrest.Matchers.empty;
import static org.hamcrest.Matchers.greaterThan;
import static org.hamcrest.Matchers.is;
import static org.hamcrest.Matchers.not;
import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertNotNull;
import static org.junit.Assert.assertThat;
import static org.junit.Assert.assertTrue;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableMap;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.Collections;
import java.util.List;
import java.util.Map;
import org.batfish.datamodel.Prefix;
import org.batfish.datamodel.bgp.community.StandardCommunity;
import org.batfish.starloom.core.CertifiedContract;
import org.batfish.starloom.core.CertifiedContract.SynthesisBundle;
import org.batfish.starloom.core.ObservationRef;
import org.batfish.starloom.core.ObservationRef.Field;
import org.batfish.starloom.core.SymbolicExpr.AffineConstraint;
import org.batfish.starloom.core.SymbolicExpr.ConstantSource;
import org.batfish.starloom.core.SymbolicExpr.Op;
import org.batfish.starloom.core.SymbolicExpr.Value;
import org.batfish.starloom.fixtures.IosFixtures;
import org.batfish.starloom.model.SpecPredicate;
import org.batfish.starloom.model.SpecPredicate.SourceLabel;
import org.batfish.starloom.model.SpecPredicate.Type;
import org.batfish.starloom.sim.BatfishSimulationAdapter;
import org.batfish.starloom.sim.BatfishSimulationAdapter.SimulationSnapshot;
import org.batfish.starloom.slice.SlicePartitioner.PartitionObject;
import org.batfish.starloom.slice.SlicePartitioner.RepairPartition;
import org.batfish.starloom.slice.SliceModel.LocalIntent;
import org.batfish.starloom.slice.SliceModel.OfferMessage;
import org.batfish.starloom.slice.SliceModel.SliceAction;
import org.batfish.starloom.slice.SliceModel.SliceAction.EdgeOp;
import org.batfish.starloom.slice.SliceNegotiator.SearchConfig;
import org.batfish.starloom.slice.SliceStarLoom.SliceResult;
import org.junit.Rule;
import org.junit.Test;
import org.junit.rules.TemporaryFolder;

/**
 * End-to-end tests for the minimal eBGP {@code SlicePE + REQUEST | OFFER(side-effect) | REPLY}
 * core covering {@code example2}, missing configurations, missing neighbors with intact filters,
 * and multi-hop upstream {@code REQUEST} cascades.
 */
public final class SliceStarLoomTest {

  @Rule public TemporaryFolder _tmp = new TemporaryFolder();

  @Test
  public void testExample2MotivatingScenarioMinimalContracts() throws Exception {
    Prefix p129 = Prefix.parse("192.168.129.0/24");
    Prefix p203 = Prefix.parse("203.0.113.0/24");
    Prefix p192 = Prefix.parse("192.0.2.0/24");
    Prefix p198 = Prefix.parse("198.51.100.0/24");
    Prefix p128 = Prefix.parse("192.168.128.0/24");

    String r3Cfg =
        "interface GigabitEthernet0/0\n ip address 192.18.1.6 255.255.255.252\n!\n"
            + "interface GigabitEthernet1/0\n ip address 192.18.2.2 255.255.255.252\n!\n"
            + "interface GigabitEthernet2/0\n ip address 192.18.3.1 255.255.255.252\n!\n"
            + "interface GigabitEthernet3/0\n ip address 192.18.3.5 255.255.255.252\n!\n"
            + "ip prefix-list private_ips seq 5 permit 192.168.128.0/24 ge 24\n"
            + "ip community-list expanded isp1_comm permit 400:100\n"
            + "ip community-list expanded isp2_comm permit 500:200\n"
            + "route-map R3_IN_FROM_R2 permit 10\n match community isp1_comm\n!\n"
            + "route-map R3_IN_FROM_R2 permit 20\n match community isp2_comm\n!\n"
            + "route-map R3_IN_FROM_R2 deny 100\n!\n"
            + "route-map R3_IN_FROM_Customer deny 10\n match ip address prefix-list private_ips\n!\n"
            + "route-map R3_IN_FROM_Customer permit 100\n!\n"
            + "router bgp 300\n bgp router-id 192.18.3.101\n bgp bestpath as-path multipath-relax\n"
            + " neighbor 192.18.1.5 remote-as 100\n neighbor 192.18.1.5 send-community both\n"
            + " neighbor 192.18.2.1 remote-as 200\n neighbor 192.18.2.1 send-community both\n"
            + " neighbor 192.18.2.1 route-map R3_IN_FROM_R2 in\n"
            + " neighbor 192.18.3.2 remote-as 600\n neighbor 192.18.3.2 send-community both\n"
            + " neighbor 192.18.3.2 route-map R3_IN_FROM_Customer in\n"
            + " neighbor 192.18.3.6 remote-as 700\n neighbor 192.18.3.6 send-community both\n"
            + " neighbor 192.18.3.6 route-map R3_IN_FROM_Customer in\n"
            + " maximum-paths 4\n!\n";
    String r1Cfg =
        "interface GigabitEthernet0/0\n ip address 192.18.1.1 255.255.255.252\n!\n"
            + "interface GigabitEthernet1/0\n ip address 192.18.1.5 255.255.255.252\n!\n"
            + "interface GigabitEthernet2/0\n ip address 192.18.4.2 255.255.255.252\n!\n"
            + "ip community-list expanded isp2_comm permit 500:200\n"
            + "route-map R1_IN_FROM_ISP1 permit 10\n set community 400:100 additive\n!\n"
            + "route-map R1_OUT_TO_ISP1 deny 10\n match community isp2_comm\n!\n"
            + "route-map R1_OUT_TO_ISP1 permit 100\n!\n"
            + "router bgp 100\n bgp router-id 192.18.1.101\n bgp bestpath as-path multipath-relax\n"
            + " neighbor 192.18.1.2 remote-as 200\n neighbor 192.18.1.2 send-community both\n"
            + " neighbor 192.18.1.6 remote-as 300\n neighbor 192.18.1.6 send-community both\n"
            + " neighbor 192.18.4.1 remote-as 400\n neighbor 192.18.4.1 send-community both\n"
            + " neighbor 192.18.4.1 route-map R1_IN_FROM_ISP1 in\n"
            + " neighbor 192.18.4.1 route-map R1_OUT_TO_ISP1 out\n"
            + " maximum-paths 4\n!\n";
    String r2Cfg =
        "interface GigabitEthernet0/0\n ip address 192.18.1.2 255.255.255.252\n!\n"
            + "interface GigabitEthernet1/0\n ip address 192.18.2.1 255.255.255.252\n!\n"
            + "interface GigabitEthernet2/0\n ip address 192.18.5.2 255.255.255.252\n!\n"
            + "route-map R2_IN_FROM_ISP2 permit 10\n set community 500:200 additive\n!\n"
            + "router bgp 200\n bgp router-id 192.18.2.101\n bgp bestpath as-path multipath-relax\n"
            + " neighbor 192.18.1.1 remote-as 100\n neighbor 192.18.1.1 send-community both\n"
            + " neighbor 192.18.2.2 remote-as 300\n neighbor 192.18.2.2 send-community both\n"
            + " neighbor 192.18.5.1 remote-as 500\n neighbor 192.18.5.1 send-community both\n"
            + " neighbor 192.18.5.1 route-map R2_IN_FROM_ISP2 in\n"
            + " maximum-paths 4\n!\n";
    String isp1Cfg =
        "interface GigabitEthernet0/0\n ip address 192.18.4.1 255.255.255.252\n!\n"
            + "interface Loopback100\n ip address 192.0.2.1 255.255.255.0\n!\n"
            + "interface Loopback101\n ip address 198.51.100.1 255.255.255.0\n!\n"
            + "router bgp 400\n bgp router-id 192.18.4.101\n"
            + " network 192.0.2.0 mask 255.255.255.0\n"
            + " network 198.51.100.0 mask 255.255.255.0\n"
            + " neighbor 192.18.4.2 remote-as 100\n neighbor 192.18.4.2 send-community both\n!\n";
    String isp2Cfg =
        "interface GigabitEthernet0/0\n ip address 192.18.5.1 255.255.255.252\n!\n"
            + "interface Loopback100\n ip address 192.0.2.1 255.255.255.0\n!\n"
            + "interface Loopback101\n ip address 198.51.100.1 255.255.255.0\n!\n"
            + "interface Loopback102\n ip address 203.0.113.1 255.255.255.0\n!\n"
            + "router bgp 500\n bgp router-id 192.18.5.101\n"
            + " network 192.0.2.0 mask 255.255.255.0\n"
            + " network 198.51.100.0 mask 255.255.255.0\n"
            + " network 203.0.113.0 mask 255.255.255.0\n"
            + " neighbor 192.18.5.2 remote-as 200\n neighbor 192.18.5.2 send-community both\n!\n";
    String c1Cfg =
        "interface GigabitEthernet0/0\n ip address 192.18.3.2 255.255.255.252\n!\n"
            + "interface Loopback100\n ip address 192.168.128.1 255.255.255.0\n!\n"
            + "router bgp 600\n bgp router-id 192.18.6.101\n"
            + " network 192.168.128.0 mask 255.255.255.0\n"
            + " neighbor 192.18.3.1 remote-as 300\n neighbor 192.18.3.1 send-community both\n!\n";
    String c2Cfg =
        "interface GigabitEthernet0/0\n ip address 192.18.3.6 255.255.255.252\n!\n"
            + "interface Loopback100\n ip address 192.168.128.1 255.255.255.0\n!\n"
            + "interface Loopback101\n ip address 192.168.129.1 255.255.255.0\n!\n"
            + "router bgp 700\n bgp router-id 192.18.7.101\n"
            + " network 192.168.128.0 mask 255.255.255.0\n"
            + " network 192.168.129.0 mask 255.255.255.0\n"
            + " neighbor 192.18.3.5 remote-as 300\n neighbor 192.18.3.5 send-community both\n!\n";

    SimulationSnapshot snap =
        IosFixtures.routers(
            ImmutableMap.<String, String>builder()
                .put("r3", r3Cfg)
                .put("r1", r1Cfg)
                .put("r2", r2Cfg)
                .put("isp1", isp1Cfg)
                .put("isp2", isp2Cfg)
                .put("customer1", c1Cfg)
                .put("customer2", c2Cfg)
                .build());
    List<SpecPredicate> specs =
        ImmutableList.of(
            new SpecPredicate(Type.ISOLATION, "customer1", p129, null, null, SourceLabel.BROKEN_REMOVED),
            new SpecPredicate(Type.ISOLATION, "isp1", p129, null, null, SourceLabel.BROKEN_REMOVED),
            new SpecPredicate(Type.ISOLATION, "isp2", p129, null, null, SourceLabel.BROKEN_REMOVED),
            new SpecPredicate(Type.ISOLATION, "r1", p129, null, null, SourceLabel.BROKEN_REMOVED),
            new SpecPredicate(Type.ISOLATION, "r2", p129, null, null, SourceLabel.BROKEN_REMOVED),
            new SpecPredicate(Type.ISOLATION, "r3", p129, null, null, SourceLabel.BROKEN_REMOVED),
            new SpecPredicate(Type.LOAD_BALANCING, "r3", p203, null, 2, SourceLabel.BROKEN_REMOVED),
            new SpecPredicate(Type.REACHABILITY, "customer1", p192, null, null, SourceLabel.INTACT),
            new SpecPredicate(Type.REACHABILITY, "customer2", p192, null, null, SourceLabel.INTACT),
            new SpecPredicate(Type.REACHABILITY, "r1", p192, null, null, SourceLabel.INTACT),
            new SpecPredicate(Type.REACHABILITY, "r2", p192, null, null, SourceLabel.INTACT),
            new SpecPredicate(Type.LOAD_BALANCING, "r3", p192, null, 2, SourceLabel.INTACT),
            new SpecPredicate(Type.REACHABILITY, "r3", p192, null, null, SourceLabel.INTACT),
            new SpecPredicate(Type.ISOLATION, "isp1", p128, null, null, SourceLabel.INTACT),
            new SpecPredicate(Type.ISOLATION, "isp2", p128, null, null, SourceLabel.INTACT),
            new SpecPredicate(Type.ISOLATION, "r1", p128, null, null, SourceLabel.INTACT),
            new SpecPredicate(Type.ISOLATION, "r2", p128, null, null, SourceLabel.INTACT),
            new SpecPredicate(Type.ISOLATION, "r3", p128, null, null, SourceLabel.INTACT),
            new SpecPredicate(Type.REACHABILITY, "customer1", p198, null, null, SourceLabel.INTACT),
            new SpecPredicate(Type.REACHABILITY, "customer2", p198, null, null, SourceLabel.INTACT),
            new SpecPredicate(Type.REACHABILITY, "r1", p198, null, null, SourceLabel.INTACT),
            new SpecPredicate(Type.REACHABILITY, "r2", p198, null, null, SourceLabel.INTACT),
            new SpecPredicate(Type.LOAD_BALANCING, "r3", p198, null, 2, SourceLabel.INTACT),
            new SpecPredicate(Type.REACHABILITY, "r3", p198, null, null, SourceLabel.INTACT),
            new SpecPredicate(Type.REACHABILITY, "customer1", p203, null, null, SourceLabel.INTACT),
            new SpecPredicate(Type.REACHABILITY, "customer2", p203, null, null, SourceLabel.INTACT),
            new SpecPredicate(Type.ISOLATION, "isp1", p203, null, null, SourceLabel.INTACT),
            new SpecPredicate(Type.REACHABILITY, "r1", p203, null, null, SourceLabel.INTACT),
            new SpecPredicate(Type.REACHABILITY, "r2", p203, null, null, SourceLabel.INTACT),
            new SpecPredicate(Type.REACHABILITY, "r3", p203, null, null, SourceLabel.INTACT));

    SliceResult res = SliceStarLoom.solvePredicates(snap, specs, SearchConfig.defaults());
    assertTrue("example2 must be solved", res.solved);
    assertNotNull(res.contracts);
    SynthesisBundle bundle = res.contracts;
    assertTrue("bundle must be fully certified: " + bundle.getCertificationErrors(), bundle.isFullyCertified());
    assertTrue("FIB must be acyclic", bundle.isFibAcyclic());

    // Optimal cost = 2: DENY(customer2->r3, 192.168.129.0/24) + PREPEND(r2->r3, 203.0.113.0/24, +1).
    assertThat(res.negotiation.solution.plan.totalCost(), is(2));
    assertThat(bundle.getModifiedSlices(), containsInAnyOrder("r3"));

    // Verify REQUEST and OFFER[side-effect] protocol messages were genuinely exercised!
    assertThat(res.negotiation.requestsTrace.size(), greaterThan(0));
    boolean sawSideEffectOffer = false;
    for (OfferMessage offer : res.negotiation.offersTrace) {
      if (offer.isSideEffect) {
        sawSideEffectOffer = true;
        break;
      }
    }
    assertTrue("Negotiation must emit side-effect OFFERs on fan-out", sawSideEffectOffer);

    StandardCommunity comm500 = StandardCommunity.parse("500:200");

    // 1. G_r3 must be minimal: ZERO unconsumed as_path_len or communities constraints!
    CertifiedContract r3 = bundle.getContractsByDevice().get("r3");
    assertNotNull(r3);
    assertTrue(r3.isModified());
    for (AffineConstraint g : r3.getGuarantees()) {
      assertFalse("G_r3 must not emit unconsumed AS_PATH_LEN: " + g, g.getLhs().getField() == Field.AS_PATH_LEN);
      assertFalse("G_r3 must not emit unconsumed COMMUNITIES: " + g, g.getLhs().getField() == Field.COMMUNITIES);
    }
    // G_r3 guarantees 2-way ECMP on 203.0.113.0/24 and ABSENT on 192.168.129.0/24!
    assertThat(r3.getBehaviorContract().getGuaranteedRouteCases().get(p203).size(), is(2));
    assertThat(r3.getBehaviorContract().getGuaranteedRouteCases().get(p129), is(empty()));
    // A_r3 assumes strictly 1-hop concrete forward-propagated lengths & communities on ALL
    // unchanged upstream peers (isp2=0/{} -> r2=1/{500:200} -> r1=2/{500:200}; customer2=0/{})!
    assertTrue(
        "A_r3 must assume concrete r1.best[203].len == 2",
        r3.getAssumptions()
            .contains(
                new AffineConstraint(
                    ObservationRef.bestRoute("r1", p203, Field.AS_PATH_LEN),
                    Op.EQ,
                    Value.ofLong(2L, ConstantSource.PROTOCOL_SEMANTICS))));
    assertTrue(
        "A_r3 must assume concrete r2.best[203].len == 1",
        r3.getAssumptions()
            .contains(
                new AffineConstraint(
                    ObservationRef.bestRoute("r2", p203, Field.AS_PATH_LEN),
                    Op.EQ,
                    Value.ofLong(1L, ConstantSource.PROTOCOL_SEMANTICS))));
    assertTrue(
        "A_r3 must assume concrete r2.best[203].communities == [500:200]",
        r3.getAssumptions()
            .contains(
                new AffineConstraint(
                    ObservationRef.bestRoute("r2", p203, Field.COMMUNITIES),
                    Op.EQ,
                    Value.ofCommunitySet(Collections.singleton(comm500)))));
    assertTrue(
        "A_r3 must assume concrete customer2.best[129].len == 0",
        r3.getAssumptions()
            .contains(
                new AffineConstraint(
                    ObservationRef.bestRoute("customer2", p129, Field.AS_PATH_LEN),
                    Op.EQ,
                    Value.ofLong(0L, ConstantSource.PROTOCOL_SEMANTICS))));
    assertTrue(
        "A_r3 must assume concrete customer2.best[129].communities == []",
        r3.getAssumptions()
            .contains(
                new AffineConstraint(
                    ObservationRef.bestRoute("customer2", p129, Field.COMMUNITIES),
                    Op.EQ,
                    Value.ofCommunitySet(Collections.emptySet()))));

    // 2. G_r1[203] discharges concrete r1.best == 2 and COMM_SET:[500:200]!
    CertifiedContract r1 = bundle.getContractsByDevice().get("r1");
    assertFalse(r1.isModified());
    assertTrue(
        r1.getGuarantees()
            .contains(
                new AffineConstraint(
                    ObservationRef.bestRoute("r1", p203, Field.AS_PATH_LEN),
                    Op.EQ,
                    Value.ofLong(2L, ConstantSource.PROTOCOL_SEMANTICS))));
    assertTrue(
        r1.getGuarantees()
            .contains(
                new AffineConstraint(
                    ObservationRef.bestRoute("r1", p203, Field.COMMUNITIES),
                    Op.EQ,
                    Value.ofCommunitySet(Collections.singleton(comm500)))));

    // 3. G_r2[203] discharges concrete r2.best == 1 and COMM_SET:[500:200]!
    CertifiedContract r2 = bundle.getContractsByDevice().get("r2");
    assertFalse(r2.isModified());
    assertTrue(
        r2.getGuarantees()
            .contains(
                new AffineConstraint(
                    ObservationRef.bestRoute("r2", p203, Field.COMMUNITIES),
                    Op.EQ,
                    Value.ofCommunitySet(Collections.singleton(comm500)))));
    assertTrue(
        r2.getGuarantees()
            .contains(
                new AffineConstraint(
                    ObservationRef.bestRoute("r2", p203, Field.AS_PATH_LEN),
                    Op.EQ,
                    Value.ofLong(1L, ConstantSource.PROTOCOL_SEMANTICS))));

    // 4. G_isp2[203] discharges local origination concrete len == 0 and COMM_SET:[]!
    CertifiedContract isp2 = bundle.getContractsByDevice().get("isp2");
    assertFalse(isp2.isModified());
    assertTrue(
        isp2.getGuarantees()
            .contains(
                new AffineConstraint(
                    ObservationRef.bestRoute("isp2", p203, Field.AS_PATH_LEN),
                    Op.EQ,
                    Value.ofLong(0L, ConstantSource.PROTOCOL_SEMANTICS))));
    assertTrue(
        isp2.getGuarantees()
            .contains(
                new AffineConstraint(
                    ObservationRef.bestRoute("isp2", p203, Field.COMMUNITIES),
                    Op.EQ,
                    Value.ofCommunitySet(Collections.emptySet()))));

    // 5. StarLoom Component 3: Independent Repair Partitioning on r3!
    //    Must partition r3 cleanly into 2 strictly disjoint repair partitions:
    //    - Customer Partition: {192.168.128.0/24 [P], 192.168.129.0/24 [R]} <-> {customer1->r3, customer2->r3}
    //    - ISP Partition:      {192.0.2.0/24 [P], 198.51.100.0/24 [P], 203.0.113.0/24 [R]} <-> {r1->r3, r2->r3}
    ImmutableList<RepairPartition> r3Parts = res.partitionsByDevice.get("r3");
    assertNotNull(r3Parts);
    assertThat("r3 must partition into exactly 2 independent repair partitions", r3Parts.size(), is(2));
    RepairPartition partA = r3Parts.get(0);
    RepairPartition partB = r3Parts.get(1);
    assertTrue(partA.hasRepair);
    assertTrue(partB.hasRepair);
    // Strictly disjoint prefixes, edges, and objects!
    for (Prefix p : partA.allPrefixes) {
      assertFalse("Partitions must have disjoint prefixes", partB.allPrefixes.contains(p));
    }
    for (String e : partA.activeEdges) {
      assertFalse("Partitions must have disjoint active edges", partB.activeEdges.contains(e));
    }
    for (PartitionObject o : partA.objects) {
      assertFalse("Partitions must have disjoint objects", partB.objects.contains(o));
    }
    RepairPartition custPart = partA.allPrefixes.contains(p129) ? partA : partB;
    RepairPartition ispPart = custPart == partA ? partB : partA;
    assertThat(custPart.repairPrefixes, containsInAnyOrder(p129));
    assertThat(custPart.protectedPrefixes, containsInAnyOrder(p128));
    assertThat(custPart.activeEdges, containsInAnyOrder("customer1->r3", "customer2->r3"));
    assertThat(custPart.affectedEdges, containsInAnyOrder("customer2->r3"));
    assertTrue(
        "Customer partition must detect shared private_ips",
        custPart.sharedObjects.contains(new PartitionObject("r3", "prefix_list", "private_ips")));
    assertThat(ispPart.repairPrefixes, containsInAnyOrder(p203));
    assertThat(ispPart.protectedPrefixes, containsInAnyOrder(p192, p198));
    assertThat(ispPart.activeEdges, containsInAnyOrder("r1->r3", "r2->r3"));
    assertThat(ispPart.affectedEdges, containsInAnyOrder("r2->r3"));
    assertTrue(
        "ISP partition must contain R3_IN_FROM_R2",
        ispPart.objects.contains(new PartitionObject("r3", "route_map", "R3_IN_FROM_R2")));
  }

  @Test
  public void testIntactOnlyRepairPartitionIsSeparatedFromBrokenPartition() throws Exception {
    // r3 has two completely independent peers:
    // - p1 (broken: leaks 192.168.10.0/24 that r3 must isolate)
    // - p2 (intact: advertises 198.51.100.0/24 that r3 already reaches)
    // SlicePartitioner must split them into 1 REPAIR partition and 1 INTACT_ONLY partition!
    Map<String, String> cfgs =
        ImmutableMap.of(
            "p1.cfg",
            String.join(
                "\n",
                "hostname p1",
                "interface GigabitEthernet0/0",
                " ip address 10.0.1.1 255.255.255.252",
                "interface Loopback0",
                " ip address 192.168.10.1 255.255.255.0",
                "router bgp 65001",
                " bgp router-id 1.1.1.1",
                " network 192.168.10.0 mask 255.255.255.0",
                " neighbor 10.0.1.2 remote-as 65003",
                "!"),
            "p2.cfg",
            String.join(
                "\n",
                "hostname p2",
                "interface GigabitEthernet0/0",
                " ip address 10.0.2.1 255.255.255.252",
                "interface Loopback0",
                " ip address 198.51.100.1 255.255.255.0",
                "router bgp 65002",
                " bgp router-id 2.2.2.2",
                " network 198.51.100.0 mask 255.255.255.0",
                " neighbor 10.0.2.2 remote-as 65003",
                "!"),
            "r3.cfg",
            String.join(
                "\n",
                "hostname r3",
                "interface GigabitEthernet0/0",
                " ip address 10.0.1.2 255.255.255.252",
                "interface GigabitEthernet0/1",
                " ip address 10.0.2.2 255.255.255.252",
                "route-map IN_P1 permit 10",
                "route-map IN_P2 permit 10",
                "router bgp 65003",
                " bgp router-id 3.3.3.3",
                " neighbor 10.0.1.1 remote-as 65001",
                " neighbor 10.0.1.1 route-map IN_P1 in",
                " neighbor 10.0.2.1 remote-as 65002",
                " neighbor 10.0.2.1 route-map IN_P2 in",
                "!"));

    SimulationSnapshot snap = simulateFromStrings(cfgs);
    Prefix pBroken = Prefix.parse("192.168.10.0/24");
    Prefix pIntact = Prefix.parse("198.51.100.0/24");
    SliceResult res =
        SliceStarLoom.solveIntents(
            snap,
            ImmutableList.of(
                LocalIntent.isolated("r3", pBroken), LocalIntent.reachable("r3", pIntact)),
            SearchConfig.defaults());
    assertTrue(res.solved);
    ImmutableList<RepairPartition> parts = res.partitionsByDevice.get("r3");
    assertNotNull(parts);
    assertThat(parts.size(), is(2));
    assertTrue("First partition must be the REPAIR partition", parts.get(0).hasRepair);
    assertThat(parts.get(0).repairPrefixes, containsInAnyOrder(pBroken));
    assertThat(parts.get(0).objects, containsInAnyOrder(new PartitionObject("r3", "route_map", "IN_P1")));
    assertFalse("Second partition must be INTACT_ONLY (skippable by SpecLoom)", parts.get(1).hasRepair);
    assertThat(parts.get(1).protectedPrefixes, containsInAnyOrder(pIntact));
    assertThat(parts.get(1).objects, containsInAnyOrder(new PartitionObject("r3", "route_map", "IN_P2")));
  }

  @Test
  public void testMissingPolicySlotAndMissingOrigination() throws Exception {
    // r1 has connected 198.51.100.0/24 (missing `network` statement!), and r2 has NO route-map on r1->r2
    // while r1 leaks 192.168.50.0/24 that r2 must isolate.
    Map<String, String> cfgs =
        ImmutableMap.of(
            "r1.cfg",
            String.join(
                "\n",
                "hostname r1",
                "interface GigabitEthernet0/0",
                " ip address 10.0.12.1 255.255.255.252",
                "interface Loopback0",
                " ip address 198.51.100.1 255.255.255.0",
                "interface Loopback1",
                " ip address 192.168.50.1 255.255.255.0",
                "router bgp 65001",
                " bgp router-id 1.1.1.1",
                " network 192.168.50.0 mask 255.255.255.0",
                " neighbor 10.0.12.2 remote-as 65002",
                " neighbor 10.0.12.2 send-community",
                "!"),
            "r2.cfg",
            String.join(
                "\n",
                "hostname r2",
                "interface GigabitEthernet0/0",
                " ip address 10.0.12.2 255.255.255.252",
                "router bgp 65002",
                " bgp router-id 2.2.2.2",
                " neighbor 10.0.12.1 remote-as 65001",
                " neighbor 10.0.12.1 send-community",
                "!"));

    SimulationSnapshot snap = simulateFromStrings(cfgs);
    Prefix pPub = Prefix.parse("198.51.100.0/24");
    Prefix pPriv = Prefix.parse("192.168.50.0/24");
    List<LocalIntent> intents =
        ImmutableList.of(LocalIntent.reachable("r2", pPub), LocalIntent.isolated("r2", pPriv));

    SliceResult res = SliceStarLoom.solveIntents(snap, intents, SearchConfig.defaults());
    assertTrue("Missing policy slot + missing origination must be solved", res.solved);
    assertNotNull(res.contracts);
    assertTrue(res.contracts.isFullyCertified());

    boolean sawMissingOrig = false;
    boolean sawMissingPolicyDeny = false;
    for (SliceAction a : res.negotiation.solution.plan.actions) {
      if (a.kind == SliceAction.Kind.ORIGINATE_PREFIX && "r1".equals(a.sliceOwner) && pPub.equals(a.prefix)) {
        sawMissingOrig = true;
      }
      if (a.kind == SliceAction.Kind.MODIFY_EDGE_TRANSFER
          && "r2".equals(a.sliceOwner)
          && a.edgeOp == EdgeOp.DENY
          && pPriv.equals(a.prefix)
          && a.missingPolicySlot) {
        sawMissingPolicyDeny = true;
      }
    }
    assertTrue("Must fix missing origination via upstream REQUEST -> ORIGINATE_PREFIX", sawMissingOrig);
    assertTrue("Must fix leak on missing policy slot", sawMissingPolicyDeny);
  }

  @Test
  public void testMissingNeighborWithIntactPrefixProtection() throws Exception {
    // r1 and r2 are L3-connected on 10.0.12.0/30, but the eBGP neighbor is MISSING on both!
    // r1 originates BOTH public 203.0.113.0/24 (r2 wants REACHABLE) AND private 10.99.0.0/24 (r2 wants ISOLATED).
    Map<String, String> cfgs =
        ImmutableMap.of(
            "r1.cfg",
            String.join(
                "\n",
                "hostname r1",
                "interface GigabitEthernet0/0",
                " ip address 10.0.12.1 255.255.255.252",
                "interface Loopback0",
                " ip address 203.0.113.1 255.255.255.0",
                "interface Loopback1",
                " ip address 10.99.0.1 255.255.255.0",
                "router bgp 65001",
                " bgp router-id 1.1.1.1",
                " network 203.0.113.0 mask 255.255.255.0",
                " network 10.99.0.0 mask 255.255.255.0",
                "!"),
            "r2.cfg",
            String.join(
                "\n",
                "hostname r2",
                "interface GigabitEthernet0/0",
                " ip address 10.0.12.2 255.255.255.252",
                "router bgp 65002",
                " bgp router-id 2.2.2.2",
                "!"));

    SimulationSnapshot snap = simulateFromStrings(cfgs);
    Prefix pPub = Prefix.parse("203.0.113.0/24");
    Prefix pPriv = Prefix.parse("10.99.0.0/24");
    List<LocalIntent> intents =
        ImmutableList.of(LocalIntent.reachable("r2", pPub), LocalIntent.isolated("r2", pPriv));

    SliceResult res = SliceStarLoom.solveIntents(snap, intents, SearchConfig.defaults());
    assertTrue("Missing neighbor + intact isolation must be solved", res.solved);
    assertNotNull(res.contracts);
    assertTrue(res.contracts.isFullyCertified());

    boolean opened = false;
    boolean filteredPriv = false;
    for (SliceAction a : res.negotiation.solution.plan.actions) {
      if (a.kind == SliceAction.Kind.OPEN_NEIGHBOR) {
        opened = true;
      }
      if (a.kind == SliceAction.Kind.MODIFY_EDGE_TRANSFER
          && "r2".equals(a.sliceOwner)
          && a.edgeOp == EdgeOp.DENY
          && pPriv.equals(a.prefix)) {
        filteredPriv = true;
      }
    }
    assertTrue("Must open missing L3 candidate eBGP neighbor", opened);
    assertTrue("Must automatically filter leaked intact private prefix on new neighbor", filteredPriv);

    CertifiedContract r2 = res.contracts.getContractsByDevice().get("r2");
    assertThat(r2.getBehaviorContract().getGuaranteedRouteCases().get(pPub), is(not(empty())));
    assertThat(r2.getBehaviorContract().getGuaranteedRouteCases().get(pPriv), is(empty()));
  }

  @Test
  public void testMissingMultipathKnobFor2WayEcmp() throws Exception {
    // r3 receives equal-length 203.0.113.0/24 from r1 (AS 65001) and r2 (AS 65002),
    // but r3 forgot `maximum-paths` / `multipath-relax`!
    Map<String, String> cfgs =
        ImmutableMap.of(
            "r1.cfg",
            String.join(
                "\n",
                "hostname r1",
                "interface GigabitEthernet0/0",
                " ip address 10.0.13.1 255.255.255.252",
                "interface Loopback0",
                " ip address 203.0.113.1 255.255.255.0",
                "router bgp 65001",
                " bgp router-id 1.1.1.1",
                " network 203.0.113.0 mask 255.255.255.0",
                " neighbor 10.0.13.2 remote-as 65003",
                "!"),
            "r2.cfg",
            String.join(
                "\n",
                "hostname r2",
                "interface GigabitEthernet0/0",
                " ip address 10.0.23.1 255.255.255.252",
                "interface Loopback0",
                " ip address 203.0.113.2 255.255.255.0",
                "router bgp 65002",
                " bgp router-id 2.2.2.2",
                " network 203.0.113.0 mask 255.255.255.0",
                " neighbor 10.0.23.2 remote-as 65003",
                "!"),
            "r3.cfg",
            String.join(
                "\n",
                "hostname r3",
                "interface GigabitEthernet0/0",
                " ip address 10.0.13.2 255.255.255.252",
                "interface GigabitEthernet0/1",
                " ip address 10.0.23.2 255.255.255.252",
                "router bgp 65003",
                " bgp router-id 3.3.3.3",
                " neighbor 10.0.13.1 remote-as 65001",
                " neighbor 10.0.23.1 remote-as 65002",
                "!"));

    SimulationSnapshot snap = simulateFromStrings(cfgs);
    Prefix p203 = Prefix.parse("203.0.113.0/24");
    SliceResult res =
        SliceStarLoom.solveIntents(
            snap, ImmutableList.of(LocalIntent.loadBalancing("r3", p203, 2)), SearchConfig.defaults());
    assertTrue("Missing multipath must be solved in 1 action", res.solved);
    assertThat(res.negotiation.solution.plan.totalCost(), is(1));
    assertThat(res.negotiation.solution.plan.actions.get(0).kind, is(SliceAction.Kind.SET_MULTIPATH));
  }

  @Test
  public void testMultiHopUpstreamRequestCascade() throws Exception {
    // Chain: isp -> r1 (DENIES 192.0.2.0/24!) -> r2 -> c1 (needs REACHABLE 192.0.2.0/24).
    // c1 sends REQUEST to r2, r2 cascades REQUEST to r1, r1 resolves via PERMIT(isp->r1)!
    Map<String, String> cfgs =
        ImmutableMap.of(
            "isp.cfg",
            String.join(
                "\n",
                "hostname isp",
                "interface GigabitEthernet0/0",
                " ip address 10.0.0.1 255.255.255.252",
                "interface Loopback0",
                " ip address 192.0.2.1 255.255.255.0",
                "router bgp 65000",
                " bgp router-id 10.0.0.1",
                " network 192.0.2.0 mask 255.255.255.0",
                " neighbor 10.0.0.2 remote-as 65001",
                "!"),
            "r1.cfg",
            String.join(
                "\n",
                "hostname r1",
                "interface GigabitEthernet0/0",
                " ip address 10.0.0.2 255.255.255.252",
                "interface GigabitEthernet0/1",
                " ip address 10.0.1.1 255.255.255.252",
                "route-map DENY_ALL deny 10",
                "router bgp 65001",
                " bgp router-id 1.1.1.1",
                " neighbor 10.0.0.1 remote-as 65000",
                " neighbor 10.0.0.1 route-map DENY_ALL in",
                " neighbor 10.0.1.2 remote-as 65002",
                "!"),
            "r2.cfg",
            String.join(
                "\n",
                "hostname r2",
                "interface GigabitEthernet0/0",
                " ip address 10.0.1.2 255.255.255.252",
                "interface GigabitEthernet0/1",
                " ip address 10.0.2.1 255.255.255.252",
                "router bgp 65002",
                " bgp router-id 2.2.2.2",
                " neighbor 10.0.1.1 remote-as 65001",
                " neighbor 10.0.2.2 remote-as 65003",
                "!"),
            "c1.cfg",
            String.join(
                "\n",
                "hostname c1",
                "interface GigabitEthernet0/0",
                " ip address 10.0.2.2 255.255.255.252",
                "router bgp 65003",
                " bgp router-id 3.3.3.3",
                " neighbor 10.0.2.1 remote-as 65002",
                "!"));

    SimulationSnapshot snap = simulateFromStrings(cfgs);
    Prefix p192 = Prefix.parse("192.0.2.0/24");
    SliceResult res =
        SliceStarLoom.solveIntents(
            snap, ImmutableList.of(LocalIntent.reachable("c1", p192)), SearchConfig.defaults());
    assertTrue("Multi-hop upstream REQUEST must reach r1 and permit route", res.solved);
    assertThat(res.negotiation.solution.plan.totalCost(), is(1));
    assertThat(res.contracts.getModifiedSlices(), containsInAnyOrder("r1"));
    assertTrue(res.contracts.isFullyCertified());
  }

  private SimulationSnapshot simulateFromStrings(Map<String, String> files) throws Exception {
    Path dir = _tmp.newFolder().toPath();
    for (Map.Entry<String, String> e : files.entrySet()) {
      Files.write(dir.resolve(e.getKey()), e.getValue().getBytes(java.nio.charset.StandardCharsets.UTF_8));
    }
    return BatfishSimulationAdapter.simulateFromConfigsDir(dir);
  }
}
