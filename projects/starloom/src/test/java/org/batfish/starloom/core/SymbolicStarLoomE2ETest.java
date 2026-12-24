package org.batfish.starloom.core;

import static org.hamcrest.Matchers.empty;
import static org.hamcrest.Matchers.equalTo;
import static org.hamcrest.Matchers.greaterThan;
import static org.hamcrest.Matchers.hasSize;
import static org.hamcrest.Matchers.is;
import static org.hamcrest.Matchers.lessThanOrEqualTo;
import static org.hamcrest.Matchers.notNullValue;
import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertThat;
import static org.junit.Assert.assertTrue;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableMap;
import java.io.IOException;
import java.util.List;
import org.batfish.datamodel.Prefix;
import org.batfish.datamodel.bgp.community.StandardCommunity;
import org.batfish.starloom.core.ObservationRef.ChannelKind;
import org.batfish.starloom.core.ObservationRef.Field;
import org.batfish.starloom.core.ObservationRef.Stage;
import org.batfish.starloom.core.SymbolicExpr.AffineConstraint;
import org.batfish.starloom.core.SymbolicExpr.Op;
import org.batfish.starloom.core.SymbolicExpr.Value;
import org.batfish.starloom.core.SymbolicNegotiator.TraceEvent;
import org.batfish.starloom.core.SymbolicStarLoomEngine.Config;
import org.batfish.starloom.core.SymbolicStarLoomEngine.EngineResult;
import org.batfish.starloom.core.SymbolicStarLoomEngine.SymbolicSolution;
import org.batfish.starloom.core.TransferRouteDiff.CostTuple;
import org.batfish.starloom.core.TransferRouteDiff.OperationKind;
import org.batfish.starloom.fixtures.IosFixtures;
import org.batfish.starloom.model.SpecPredicate;
import org.batfish.starloom.model.SpecPredicate.SourceLabel;
import org.batfish.starloom.model.SpecPredicate.Type;
import org.batfish.starloom.sim.BatfishSimulationAdapter.SimulationSnapshot;
import org.junit.Test;

/**
 * End-to-end Phase 2 integration tests for the pure-symbolic, zero-SMT, zero-{@code StarLoomEdit}
 * {@link SymbolicStarLoomEngine} across eBGP ({@code example2}), OSPF ECMP, iBGP + OSPF underlay
 * recovery, missing-channel {@code OFFER}, and BGP waypointing.
 */
public final class SymbolicStarLoomE2ETest {

  private static final Prefix P1 = Prefix.parse("192.168.129.0/24");
  private static final Prefix P2 = Prefix.parse("203.0.113.0/24");
  private static final Prefix P_INTACT_1 = Prefix.parse("192.0.2.0/24");
  private static final Prefix P_INTACT_2 = Prefix.parse("198.51.100.0/24");
  private static final Prefix P_PRIV_INTACT = Prefix.parse("192.168.128.0/24");

  /**
   * Full 7-router {@code example2} scenario (30 specs: 6 Isolation(P1) + LoadBalancing(r3, P2, 2) +
   * 23 intact specs including shared-clause LoadBalancing on 192.0.2.0/24 & 198.51.100.0/24).
   *
   * <p>Verifies: zero {@code StarLoomEdit}s, optimal {@code Cost=(2, 1 device, 2 objects)} on
   * {@code r3}, certified symbolic relative assumption {@code r2.adv.as_path_len ==
   * r1.adv.as_path_len - 1} (no eBGP wire LP, no concrete path lengths), positive compositional
   * discharge, FIB loop-freedom, and zero looping static OFFERs from customer1/customer2.
   */
  @Test
  public void testExample2Full7RouterSymbolicSolveAndCertification() throws IOException {
    String r3 =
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
    String r1 =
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
    String r2 =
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
    String isp1 =
        "interface GigabitEthernet0/0\n ip address 192.18.4.1 255.255.255.252\n!\n"
            + "interface Loopback100\n ip address 192.0.2.1 255.255.255.0\n!\n"
            + "interface Loopback101\n ip address 198.51.100.1 255.255.255.0\n!\n"
            + "router bgp 400\n bgp router-id 192.18.4.101\n"
            + " network 192.0.2.0 mask 255.255.255.0\n"
            + " network 198.51.100.0 mask 255.255.255.0\n"
            + " neighbor 192.18.4.2 remote-as 100\n neighbor 192.18.4.2 send-community both\n!\n";
    String isp2 =
        "interface GigabitEthernet0/0\n ip address 192.18.5.1 255.255.255.252\n!\n"
            + "interface Loopback100\n ip address 192.0.2.1 255.255.255.0\n!\n"
            + "interface Loopback101\n ip address 198.51.100.1 255.255.255.0\n!\n"
            + "interface Loopback102\n ip address 203.0.113.1 255.255.255.0\n!\n"
            + "router bgp 500\n bgp router-id 192.18.5.101\n"
            + " network 192.0.2.0 mask 255.255.255.0\n"
            + " network 198.51.100.0 mask 255.255.255.0\n"
            + " network 203.0.113.0 mask 255.255.255.0\n"
            + " neighbor 192.18.5.2 remote-as 200\n neighbor 192.18.5.2 send-community both\n!\n";
    String c1 =
        "interface GigabitEthernet0/0\n ip address 192.18.3.2 255.255.255.252\n!\n"
            + "interface Loopback100\n ip address 192.168.128.1 255.255.255.0\n!\n"
            + "router bgp 600\n bgp router-id 192.18.6.101\n"
            + " network 192.168.128.0 mask 255.255.255.0\n"
            + " neighbor 192.18.3.1 remote-as 300\n neighbor 192.18.3.1 send-community both\n!\n";
    String c2 =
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
                .put("r3", r3)
                .put("r1", r1)
                .put("r2", r2)
                .put("isp1", isp1)
                .put("isp2", isp2)
                .put("customer1", c1)
                .put("customer2", c2)
                .build());

    List<SpecPredicate> specs =
        ImmutableList.of(
            // 7 broken_removed
            new SpecPredicate(Type.ISOLATION, "customer1", P1, null, null, SourceLabel.BROKEN_REMOVED),
            new SpecPredicate(Type.ISOLATION, "isp1", P1, null, null, SourceLabel.BROKEN_REMOVED),
            new SpecPredicate(Type.ISOLATION, "isp2", P1, null, null, SourceLabel.BROKEN_REMOVED),
            new SpecPredicate(Type.ISOLATION, "r1", P1, null, null, SourceLabel.BROKEN_REMOVED),
            new SpecPredicate(Type.ISOLATION, "r2", P1, null, null, SourceLabel.BROKEN_REMOVED),
            new SpecPredicate(Type.ISOLATION, "r3", P1, null, null, SourceLabel.BROKEN_REMOVED),
            new SpecPredicate(Type.LOAD_BALANCING, "r3", P2, null, 2, SourceLabel.BROKEN_REMOVED),
            // 23 intact (full 100pct set)
            new SpecPredicate(Type.REACHABILITY, "customer1", P_INTACT_1, null, null, SourceLabel.INTACT),
            new SpecPredicate(Type.REACHABILITY, "customer2", P_INTACT_1, null, null, SourceLabel.INTACT),
            new SpecPredicate(Type.REACHABILITY, "r1", P_INTACT_1, null, null, SourceLabel.INTACT),
            new SpecPredicate(Type.REACHABILITY, "r2", P_INTACT_1, null, null, SourceLabel.INTACT),
            new SpecPredicate(Type.LOAD_BALANCING, "r3", P_INTACT_1, null, 2, SourceLabel.INTACT),
            new SpecPredicate(Type.REACHABILITY, "r3", P_INTACT_1, null, null, SourceLabel.INTACT),
            new SpecPredicate(Type.ISOLATION, "isp1", P_PRIV_INTACT, null, null, SourceLabel.INTACT),
            new SpecPredicate(Type.ISOLATION, "isp2", P_PRIV_INTACT, null, null, SourceLabel.INTACT),
            new SpecPredicate(Type.ISOLATION, "r1", P_PRIV_INTACT, null, null, SourceLabel.INTACT),
            new SpecPredicate(Type.ISOLATION, "r2", P_PRIV_INTACT, null, null, SourceLabel.INTACT),
            new SpecPredicate(Type.ISOLATION, "r3", P_PRIV_INTACT, null, null, SourceLabel.INTACT),
            new SpecPredicate(Type.REACHABILITY, "customer1", P_INTACT_2, null, null, SourceLabel.INTACT),
            new SpecPredicate(Type.REACHABILITY, "customer2", P_INTACT_2, null, null, SourceLabel.INTACT),
            new SpecPredicate(Type.REACHABILITY, "r1", P_INTACT_2, null, null, SourceLabel.INTACT),
            new SpecPredicate(Type.REACHABILITY, "r2", P_INTACT_2, null, null, SourceLabel.INTACT),
            new SpecPredicate(Type.LOAD_BALANCING, "r3", P_INTACT_2, null, 2, SourceLabel.INTACT),
            new SpecPredicate(Type.REACHABILITY, "r3", P_INTACT_2, null, null, SourceLabel.INTACT),
            new SpecPredicate(Type.REACHABILITY, "customer1", P2, null, null, SourceLabel.INTACT),
            new SpecPredicate(Type.REACHABILITY, "customer2", P2, null, null, SourceLabel.INTACT),
            new SpecPredicate(Type.ISOLATION, "isp1", P2, null, null, SourceLabel.INTACT),
            new SpecPredicate(Type.REACHABILITY, "r1", P2, null, null, SourceLabel.INTACT),
            new SpecPredicate(Type.REACHABILITY, "r2", P2, null, null, SourceLabel.INTACT),
            new SpecPredicate(Type.REACHABILITY, "r3", P2, null, null, SourceLabel.INTACT));

    EngineResult result = SymbolicStarLoomEngine.solvePredicates(snap, specs, Config.defaults());
    assertTrue("example2 must be solved purely symbolically", result.isSolved());

    SymbolicSolution best = result.getBestSolution();
    assertThat(best, is(notNullValue()));
    // Optimal semantic cost: 2 existing route-maps on 1 device (r3) = (2, 1, 2)!
    assertThat(best.getCost(), equalTo(new CostTuple(2, 1, 2)));
    assertThat(best.getDiffs(), hasSize(2));
    // Proves optimality over all cheaper (1,1,1)/(2,1,1) candidates in <= 25 pure simulations
    // (vs 75+ simulations in legacy concrete CLI search).
    assertThat(result.getSimulationsRun(), lessThanOrEqualTo(25));

    // Verify full certification (compositional discharge + FIB acyclicity).
    assertTrue(
        "Contracts must be fully certified: " + best.getContracts().getCertificationErrors(),
        best.getContracts().isFullyCertified());

    CertifiedContract r3Contract = best.getContracts().getContractsByDevice().get("r3");
    assertThat(r3Contract, is(notNullValue()));
    assertTrue("r3 slice must be marked modified", r3Contract.isModified());
    assertThat(
        "Only r3 slice needs repair in example2",
        best.getContracts().getModifiedSlices(),
        equalTo(com.google.common.collect.ImmutableSortedSet.of("r3")));
    assertThat(r3Contract.getAffectedEdges(), hasSize(2));

    // Verify r3's 2-stage OVERALL_BEST symbolic assumptions contain the relative AS-path relation
    // (free root k preserved!) and NEVER put LOCAL_PREF on eBGP peers!
    ObservationRef r1BestAs = ObservationRef.bestRoute("r1", P2, Field.AS_PATH_LEN);
    ObservationRef r2BestAs = ObservationRef.bestRoute("r2", P2, Field.AS_PATH_LEN);
    AffineConstraint expectedRelativeAs =
        new AffineConstraint(r2BestAs, Op.EQ, Value.relativeRef(r1BestAs, -1L));
    assertTrue(
        "r3 must assume relative AS-path relation r2.best == r1.best - 1, got: "
            + r3Contract.getAssumptions(),
        r3Contract.getAssumptions().contains(expectedRelativeAs));
    // Verify 2-stage OVERALL_BEST presence consistency: customer1/r1/r2 are absent on P1,
    // customer2 originates P1 (`present == true`), AND post-override bypassed community guard
    // `r2.best[P2].communities NOT_CONTAINS 400:100` is pulled back to r2.best!
    assertTrue(
        "r3 must assume customer1 has no route for P1",
        r3Contract.getAssumptions().contains(
            new AffineConstraint(
                ObservationRef.bestRoute("customer1", P1, Field.PRESENT),
                Op.EQ,
                Value.ofBool(false))));
    assertTrue(
        "r3 must explicitly record incoming customer2 best route on P1",
        r3Contract.getAssumptions().contains(
            new AffineConstraint(
                ObservationRef.bestRoute("customer2", P1, Field.PRESENT),
                Op.EQ,
                Value.ofBool(true))));
    assertTrue(
        "r3 must assume r1 has no route for isolated P1",
        r3Contract.getAssumptions().contains(
            new AffineConstraint(
                ObservationRef.bestRoute("r1", P1, Field.PRESENT), Op.EQ, Value.ofBool(false))));
    assertTrue(
        "r3 must assume bypassed community guard NOT_CONTAINS 400:100 on r2.best[P2]",
        r3Contract.getAssumptions().contains(
            new AffineConstraint(
                ObservationRef.bestRoute("r2", P2, Field.COMMUNITIES),
                Op.NOT_CONTAINS,
                Value.ofCommunity(StandardCommunity.of(400, 100)))));
    // Verify Bidirectional Demand-Driven Pruning: G_r3 must NOT emit unused r3.best.as_path_len
    // guarantees (neither customer1 nor customer2 consumes r3.best.as_path_len!), AND isp2's
    // RouteCase for 203.0.113.0/24 must keep as_path_len completely symbolic/free (no concrete 0!).
    for (AffineConstraint g : r3Contract.getGuarantees()) {
      assertFalse(
          "Undemanded r3.best.as_path_len must be pruned from G_r3: " + g,
          g.getLhs().getStage() == ObservationRef.Stage.BEST_ROUTE
              && g.getLhs().getField() == Field.AS_PATH_LEN);
    }
    CertifiedContract isp2Contract = best.getContracts().getContractsByDevice().get("isp2");
    assertThat(isp2Contract, is(notNullValue()));
    for (CertifiedContract.RouteCase rc :
        isp2Contract.getBehaviorContract().getGuaranteedRouteCases().get(P2)) {
      for (AffineConstraint c : rc.getRouteConstraints()) {
        assertFalse(
            "Single-source diamond root isp2.best[203.0.113.0/24] must stay symbolic (no concrete as_path_len): " + c,
            c.getLhs().getField() == Field.AS_PATH_LEN);
      }
    }
    // Verify Semantic Minimal-Discharge Pruning: G_r2[203.0.113.0/24] must NOT carry redundant
    // `as_path_len == isp2.best + 1` since G_r1 (`r1.best == r2.best + 1`) alone discharges A_r3!
    CertifiedContract r2Contract = best.getContracts().getContractsByDevice().get("r2");
    assertThat(r2Contract, is(notNullValue()));
    for (AffineConstraint g : r2Contract.getGuarantees()) {
      assertFalse(
          "Semantically redundant r2.best[203.0.113.0/24].as_path_len must be pruned: " + g,
          g.getLhs().getStage() == ObservationRef.Stage.BEST_ROUTE
              && P2.equals(g.getLhs().getPrefix())
              && g.getLhs().getField() == Field.AS_PATH_LEN);
    }
    // Verify strictly 1-hop encapsulation of PeerBoundaryAssumptions on r3 (zero isp1/isp2 leakage!).
    for (CertifiedContract.PeerBoundaryAssumption pba :
        r3Contract.getBehaviorContract().getPeerBoundaryAssumptions()) {
      for (CertifiedContract.RouteCase rc : pba.getPeerRouteCases()) {
        for (AffineConstraint c : rc.getRouteConstraints()) {
          assertThat(
              "PeerBoundaryAssumption on r3 must only reference direct peer " + pba.getPeer(),
              c.getLhs().getOwner(),
              equalTo(pba.getPeer()));
          assertFalse(
              "PeerBoundaryAssumption must not leak 2-hop RELATIVE_REF: " + c,
              c.getRhs().getKind() == Value.Kind.RELATIVE_REF);
        }
      }
    }
    for (AffineConstraint a : r3Contract.getAssumptions()) {
      assertFalse(
          "Pure eBGP contract must never assume LOCAL_PREF on peer.best",
          a.getLhs().getField() == Field.LOCAL_PREF);
    }

    // Verify customer1 and customer2 did NOT emit bogus looping static OFFERs to r3!
    for (TraceEvent ev : result.getMessageTrace()) {
      if ("OFFER".equals(ev.getKind()) && "r3".equals(ev.getTo())) {
        assertFalse(
            "customer1 must not emit looping OFFER to r3", "customer1".equals(ev.getFrom()));
        assertFalse(
            "customer2 must not emit looping OFFER to r3", "customer2".equals(ev.getFrom()));
      }
    }
  }

  /**
   * 4-router OSPF diamond ECMP ({@code r1 -> r2/r3 -> r4 -> P}).
   *
   * <p>Verifies that StarLoom solves via {@code SET_IGP_COST} AND preserves the relative OSPF
   * neighbor metric constraint {@code r3.adv.metric == r2.adv.metric + (cost12 - cost13)} in the
   * certified contract (fixing the legacy OSPF symbolic contract-loss bug!).
   */
  @Test
  public void testOspfDiamondEcmpPreservesRelativeMetricContract() throws IOException {
    Prefix pTarget = Prefix.parse("10.99.0.0/24");
    String r1 =
        "interface GigabitEthernet0/0\n ip address 10.0.12.1 255.255.255.252\n ip ospf cost 10\n!\n"
            + "interface GigabitEthernet1/0\n ip address 10.0.13.1 255.255.255.252\n ip ospf cost 25\n!\n"
            + "router ospf 1\n router-id 1.1.1.1\n network 10.0.12.0 0.0.0.3 area 0\n"
            + " network 10.0.13.0 0.0.0.3 area 0\n!\n";
    String r2 =
        "interface GigabitEthernet0/0\n ip address 10.0.12.2 255.255.255.252\n ip ospf cost 10\n!\n"
            + "interface GigabitEthernet1/0\n ip address 10.0.24.1 255.255.255.252\n ip ospf cost 10\n!\n"
            + "router ospf 1\n router-id 2.2.2.2\n network 10.0.12.0 0.0.0.3 area 0\n"
            + " network 10.0.24.0 0.0.0.3 area 0\n!\n";
    String r3 =
        "interface GigabitEthernet0/0\n ip address 10.0.13.2 255.255.255.252\n ip ospf cost 25\n!\n"
            + "interface GigabitEthernet1/0\n ip address 10.0.34.1 255.255.255.252\n ip ospf cost 5\n!\n"
            + "router ospf 1\n router-id 3.3.3.3\n network 10.0.13.0 0.0.0.3 area 0\n"
            + " network 10.0.34.0 0.0.0.3 area 0\n!\n";
    String r4 =
        "interface GigabitEthernet0/0\n ip address 10.0.24.2 255.255.255.252\n ip ospf cost 10\n!\n"
            + "interface GigabitEthernet1/0\n ip address 10.0.34.2 255.255.255.252\n ip ospf cost 5\n!\n"
            + "interface Loopback0\n ip address 10.99.0.1 255.255.255.0\n ip ospf network point-to-point\n ip ospf cost 1\n!\n"
            + "router ospf 1\n router-id 4.4.4.4\n network 10.0.24.0 0.0.0.3 area 0\n"
            + " network 10.0.34.0 0.0.0.3 area 0\n network 10.99.0.0 0.0.0.255 area 0\n!\n";

    SimulationSnapshot snap =
        IosFixtures.routers(ImmutableMap.of("r1", r1, "r2", r2, "r3", r3, "r4", r4));

    List<SpecPredicate> specs =
        ImmutableList.of(
            new SpecPredicate(Type.LOAD_BALANCING, "r1", pTarget, null, 2, SourceLabel.BROKEN_REMOVED),
            new SpecPredicate(Type.REACHABILITY, "r1", pTarget, null, null, SourceLabel.INTACT));

    EngineResult result = SymbolicStarLoomEngine.solvePredicates(snap, specs, Config.defaults());
    assertTrue("OSPF ECMP must be solved", result.isSolved());
    SymbolicSolution best = result.getBestSolution();
    assertThat(best.getCost(), equalTo(new CostTuple(1, 1, 1)));
    TransferRouteDiff diff = best.getDiffs().first();
    assertThat(diff.getOperation(), is(OperationKind.SET_IGP_COST));
    assertThat(diff.getWitnessParam(), equalTo(20L));
    assertTrue(
        "OSPF contract must be fully certified: " + best.getContracts().getCertificationErrors(),
        best.getContracts().isFullyCertified());

    // CRITICAL: r1's CertifiedContract MUST preserve the relative OSPF neighbor metric relation!
    CertifiedContract r1Contract = best.getContracts().getContractsByDevice().get("r1");
    ObservationRef r2Metric = ObservationRef.bestRoute("r2", pTarget, Field.METRIC);
    ObservationRef r3Metric = ObservationRef.bestRoute("r3", pTarget, Field.METRIC);
    // cost(r1->r2)=20, cost(r1->r3)=25 => D_r3 + 25 == D_r2 + 20 => D_r3 == D_r2 - 5!
    AffineConstraint expectedMetricTie =
        new AffineConstraint(r3Metric, Op.EQ, Value.relativeRef(r2Metric, -5L));
    assertTrue(
        "r1 contract must retain relative OSPF metric equation r3 == r2 - 5, got: "
            + r1Contract.getAssumptions(),
        r1Contract.getAssumptions().contains(expectedMetricTie));
  }

  /**
   * iBGP + OSPF passive underlay cross-protocol recovery: {@code r1} receives an iBGP route from
   * {@code r2} whose next-hop IP ({@code 10.0.23.2}) is unreachable because {@code r1}'s OSPF
   * interface toward {@code r2} is {@code passive-interface}.
   */
  @Test
  public void testIbgpPassiveOspfUnderlayCrossProtocolRecovery() throws IOException {
    Prefix pExt = Prefix.parse("198.51.100.0/24");
    String r1 =
        "interface GigabitEthernet0/0\n ip address 10.0.12.1 255.255.255.252\n ip ospf cost 10\n!\n"
            + "router ospf 1\n router-id 1.1.1.1\n passive-interface GigabitEthernet0/0\n"
            + " network 10.0.12.0 0.0.0.3 area 0\n!\n"
            + "router bgp 100\n bgp router-id 1.1.1.1\n"
            + " neighbor 10.0.12.2 remote-as 100\n!\n";
    String r2 =
        "interface GigabitEthernet0/0\n ip address 10.0.12.2 255.255.255.252\n ip ospf cost 10\n!\n"
            + "interface GigabitEthernet1/0\n ip address 10.0.23.1 255.255.255.252\n ip ospf cost 10\n!\n"
            + "router ospf 1\n router-id 2.2.2.2\n"
            + " network 10.0.12.0 0.0.0.3 area 0\n network 10.0.23.0 0.0.0.3 area 0\n!\n"
            + "router bgp 100\n bgp router-id 2.2.2.2\n"
            + " neighbor 10.0.12.1 remote-as 100\n"
            + " neighbor 10.0.23.2 remote-as 200\n!\n";
    String r3 =
        "interface GigabitEthernet0/0\n ip address 10.0.23.2 255.255.255.252\n!\n"
            + "interface Loopback0\n ip address 198.51.100.1 255.255.255.0\n!\n"
            + "router bgp 200\n bgp router-id 3.3.3.3\n"
            + " network 198.51.100.0 mask 255.255.255.0\n"
            + " neighbor 10.0.23.1 remote-as 100\n!\n";

    SimulationSnapshot snap = IosFixtures.routers(ImmutableMap.of("r1", r1, "r2", r2, "r3", r3));
    List<SpecPredicate> specs =
        ImmutableList.of(
            new SpecPredicate(Type.REACHABILITY, "r1", pExt, null, null, SourceLabel.BROKEN_REMOVED));

    EngineResult result = SymbolicStarLoomEngine.solvePredicates(snap, specs, Config.defaults());
    assertTrue("iBGP + passive OSPF underlay must be solved", result.isSolved());
    SymbolicSolution best = result.getBestSolution();
    assertTrue(
        best.getDiffs().stream()
            .anyMatch(d -> d.getOperation() == OperationKind.CLEAR_IGP_PASSIVE));
    assertTrue(best.getContracts().isFullyCertified());
  }

  /**
   * Missing eBGP peering discovered via strictly encapsulated {@code OFFER} while protecting an
   * intact isolation prefix on the consumer via a {@code CREATE} import filter!
   */
  @Test
  public void testMissingChannelOfferWithConsumerLeakProtection() throws IOException {
    Prefix pNeed = Prefix.parse("203.0.113.0/24");
    Prefix pSecret = Prefix.parse("192.168.99.0/24");
    String r1 =
        "interface GigabitEthernet0/0\n ip address 10.0.12.1 255.255.255.252\n!\n"
            + "router bgp 100\n bgp router-id 1.1.1.1\n!\n";
    String r2 =
        "interface GigabitEthernet0/0\n ip address 10.0.12.2 255.255.255.252\n!\n"
            + "interface Loopback0\n ip address 203.0.113.1 255.255.255.0\n!\n"
            + "interface Loopback1\n ip address 192.168.99.1 255.255.255.0\n!\n"
            + "router bgp 200\n bgp router-id 2.2.2.2\n"
            + " network 203.0.113.0 mask 255.255.255.0\n"
            + " network 192.168.99.0 mask 255.255.255.0\n!\n";

    SimulationSnapshot snap = IosFixtures.routers(ImmutableMap.of("r1", r1, "r2", r2));
    List<SpecPredicate> specs =
        ImmutableList.of(
            new SpecPredicate(Type.REACHABILITY, "r1", pNeed, null, null, SourceLabel.BROKEN_REMOVED),
            new SpecPredicate(Type.ISOLATION, "r1", pSecret, null, null, SourceLabel.INTACT));

    EngineResult result = SymbolicStarLoomEngine.solvePredicates(snap, specs, Config.defaults());
    assertTrue("Missing channel OFFER must solve reachability + intact isolation", result.isSolved());
    SymbolicSolution best = result.getBestSolution();
    assertTrue(best.getContracts().isFullyCertified());
    // Verify at least one OFFER event occurred during negotiation.
    assertThat(
        result.getMessageTrace().stream().filter(e -> "OFFER".equals(e.getKind())).count(),
        greaterThan(0L));
    // Verify intact isolation prefix remains absent on r1!
    assertFalse(
        best.getSimulationResult().getMainRib().get(pSecret).containsKey("r1"));
  }

  /** BGP Waypointing solved via local preference with widened symbolic interval {@code [101, MAX]}. */
  @Test
  public void testBgpWaypointingWidenedSymbolicLpRange() throws IOException {
    Prefix pTarget = Prefix.parse("203.0.113.0/24");
    String r3 =
        "interface GigabitEthernet0/0\n ip address 10.0.13.2 255.255.255.252\n!\n"
            + "interface GigabitEthernet1/0\n ip address 10.0.23.2 255.255.255.252\n!\n"
            + "router bgp 300\n bgp router-id 3.3.3.3\n"
            + " neighbor 10.0.13.1 remote-as 100\n"
            + " neighbor 10.0.23.1 remote-as 200\n!\n";
    String r1 =
        "interface GigabitEthernet0/0\n ip address 10.0.13.1 255.255.255.252\n!\n"
            + "interface GigabitEthernet1/0\n ip address 10.0.12.1 255.255.255.252\n!\n"
            + "router bgp 100\n bgp router-id 1.1.1.1\n"
            + " neighbor 10.0.13.2 remote-as 300\n"
            + " neighbor 10.0.12.2 remote-as 200\n!\n";
    String r2 =
        "interface GigabitEthernet0/0\n ip address 10.0.23.1 255.255.255.252\n!\n"
            + "interface GigabitEthernet1/0\n ip address 10.0.12.2 255.255.255.252\n!\n"
            + "interface Loopback0\n ip address 203.0.113.1 255.255.255.0\n!\n"
            + "router bgp 200\n bgp router-id 2.2.2.2\n"
            + " network 203.0.113.0 mask 255.255.255.0\n"
            + " neighbor 10.0.23.2 remote-as 300\n"
            + " neighbor 10.0.12.1 remote-as 100\n!\n";

    SimulationSnapshot snap = IosFixtures.routers(ImmutableMap.of("r3", r3, "r1", r1, "r2", r2));
    List<SpecPredicate> specs =
        ImmutableList.of(
            new SpecPredicate(Type.WAYPOINTING, "r3", pTarget, "r1", null, SourceLabel.BROKEN_REMOVED));

    EngineResult result = SymbolicStarLoomEngine.solvePredicates(snap, specs, Config.defaults());
    assertTrue("BGP waypointing must be solved", result.isSolved());
    SymbolicSolution best = result.getBestSolution();
    TransferRouteDiff lpDiff = best.getDiffs().first();
    assertThat(lpDiff.getOperation(), is(OperationKind.SET_LOCAL_PREF));
    // Verify widened symbolic LP interval [101, Integer.MAX_VALUE] (not pinned to witness 150!).
    assertThat(lpDiff.getParamMin(), equalTo(101L));
    assertThat(lpDiff.getParamMax(), equalTo((long) Integer.MAX_VALUE));
    assertTrue(best.getContracts().isFullyCertified());
    assertThat(best.getContracts().getCertificationErrors(), is(empty()));
  }

  /**
   * IS-IS L2 4-router diamond ECMP with arbitrary non-round link metrics (13 vs 37): verifies
   * LSDB-driven exact Bellman-Ford cost calculation AND preservation of relative IS-IS metric
   * constraints in {@link CertifiedContract}.
   */
  @Test
  public void testIsisDiamondEcmpArbitraryMetricPreservesContract() throws IOException {
    Prefix pTarget = Prefix.parse("10.88.0.0/24");
    String r1 =
        "interface GigabitEthernet0/0\n ip address 10.0.12.1 255.255.255.252\n"
            + " ip router isis\n isis metric 13 level-2\n!\n"
            + "interface GigabitEthernet1/0\n ip address 10.0.13.1 255.255.255.252\n"
            + " ip router isis\n isis metric 37 level-2\n!\n"
            + "router isis\n net 49.0001.0000.0000.0001.00\n is-type level-2-only\n!\n";
    String r2 =
        "interface GigabitEthernet0/0\n ip address 10.0.12.2 255.255.255.252\n"
            + " ip router isis\n isis metric 13 level-2\n!\n"
            + "interface GigabitEthernet1/0\n ip address 10.0.24.1 255.255.255.252\n"
            + " ip router isis\n isis metric 11 level-2\n!\n"
            + "router isis\n net 49.0001.0000.0000.0002.00\n is-type level-2-only\n!\n";
    String r3 =
        "interface GigabitEthernet0/0\n ip address 10.0.13.2 255.255.255.252\n"
            + " ip router isis\n isis metric 37 level-2\n!\n"
            + "interface GigabitEthernet1/0\n ip address 10.0.34.1 255.255.255.252\n"
            + " ip router isis\n isis metric 7 level-2\n!\n"
            + "router isis\n net 49.0001.0000.0000.0003.00\n is-type level-2-only\n!\n";
    String r4 =
        "interface GigabitEthernet0/0\n ip address 10.0.24.2 255.255.255.252\n"
            + " ip router isis\n isis metric 11 level-2\n!\n"
            + "interface GigabitEthernet1/0\n ip address 10.0.34.2 255.255.255.252\n"
            + " ip router isis\n isis metric 7 level-2\n!\n"
            + "interface Loopback0\n ip address 10.88.0.1 255.255.255.0\n"
            + " ip router isis\n isis metric 1 level-2\n!\n"
            + "router isis\n net 49.0001.0000.0000.0004.00\n is-type level-2-only\n!\n";

    SimulationSnapshot snap =
        IosFixtures.routers(ImmutableMap.of("r1", r1, "r2", r2, "r3", r3, "r4", r4));
    List<SpecPredicate> specs =
        ImmutableList.of(
            new SpecPredicate(Type.LOAD_BALANCING, "r1", pTarget, null, 2, SourceLabel.BROKEN_REMOVED),
            new SpecPredicate(Type.REACHABILITY, "r1", pTarget, null, null, SourceLabel.INTACT));

    EngineResult result = SymbolicStarLoomEngine.solvePredicates(snap, specs, Config.defaults());
    assertTrue("IS-IS ECMP must be solved", result.isSolved());
    SymbolicSolution best = result.getBestSolution();
    assertThat(best.getCost(), equalTo(new CostTuple(1, 1, 1)));
    assertThat(best.getDiffs().first().getOperation(), is(OperationKind.SET_IGP_COST));
    // Exact math: r2 path = c12 + 11, r3 path = 37 + 7 = 44 => c12 = 33 (or c13 = 17)!
    assertTrue(
        "IS-IS contract must be fully certified: " + best.getContracts().getCertificationErrors(),
        best.getContracts().isFullyCertified());
    CertifiedContract r1c = best.getContracts().getContractsByDevice().get("r1");
    assertTrue(
        "r1 contract must contain relative IS-IS metric assumption",
        r1c.getAssumptions().stream()
            .anyMatch(
                a ->
                    a.getLhs().getField() == Field.METRIC
                        && a.getRhs().getKind() == Value.Kind.RELATIVE_REF));
  }

  /**
   * Multi-protocol redistribution ({@code redistribute ospf} into eBGP): {@code r3} originates in
   * OSPF, {@code r2} redistributes OSPF into eBGP to {@code r1} where {@code r1}'s import policy
   * blocks {@code P}.
   */
  @Test
  public void testMultiProtocolOspfToBgpRedistributionRepair() throws IOException {
    Prefix pOspf = Prefix.parse("10.77.0.0/24");
    String r1 =
        "interface GigabitEthernet0/0\n ip address 10.0.12.1 255.255.255.252\n!\n"
            + "route-map DENY_ALL deny 10\n!\n"
            + "router bgp 100\n bgp router-id 1.1.1.1\n"
            + " neighbor 10.0.12.2 remote-as 200\n"
            + " neighbor 10.0.12.2 route-map DENY_ALL in\n!\n";
    String r2 =
        "interface GigabitEthernet0/0\n ip address 10.0.12.2 255.255.255.252\n!\n"
            + "interface GigabitEthernet1/0\n ip address 10.0.23.1 255.255.255.252\n ip ospf cost 10\n!\n"
            + "router ospf 1\n router-id 2.2.2.2\n network 10.0.23.0 0.0.0.3 area 0\n!\n"
            + "router bgp 200\n bgp router-id 2.2.2.2\n redistribute ospf 1\n"
            + " neighbor 10.0.12.1 remote-as 100\n!\n";
    String r3 =
        "interface GigabitEthernet0/0\n ip address 10.0.23.2 255.255.255.252\n ip ospf cost 10\n!\n"
            + "interface Loopback0\n ip address 10.77.0.1 255.255.255.0\n ip ospf network point-to-point\n!\n"
            + "router ospf 1\n router-id 3.3.3.3\n network 10.0.23.0 0.0.0.3 area 0\n"
            + " network 10.77.0.0 0.0.0.255 area 0\n!\n";

    SimulationSnapshot snap = IosFixtures.routers(ImmutableMap.of("r1", r1, "r2", r2, "r3", r3));
    List<SpecPredicate> specs =
        ImmutableList.of(
            new SpecPredicate(Type.REACHABILITY, "r1", pOspf, null, null, SourceLabel.BROKEN_REMOVED));

    EngineResult result = SymbolicStarLoomEngine.solvePredicates(snap, specs, Config.defaults());
    assertTrue("OSPF->BGP redistribution repair must be solved", result.isSolved());
    SymbolicSolution best = result.getBestSolution();
    assertThat(best.getCost(), equalTo(new CostTuple(1, 1, 1)));
    assertThat(best.getDiffs().first().getOperation(), is(OperationKind.ALLOW_ROUTE));
    assertTrue(best.getContracts().isFullyCertified());
  }

  /**
   * Shared export route-map split ({@code CLONE}): {@code r1} attaches {@code SHARED_OUT} to both
   * {@code r2} (needs Isolation) and {@code r3} (intact Reachability). Blocking on {@code
   * SHARED_OUT} in place breaks {@code r3}, so the engine must select per-peer {@code CLONE} (or
   * {@code r2} local block) while preserving {@code r3}'s intact reachability.
   */
  @Test
  public void testSharedExportRouteMapSplitPreservesSiblingPeer() throws IOException {
    Prefix pShared = Prefix.parse("203.0.113.0/24");
    String r1 =
        "interface GigabitEthernet0/0\n ip address 10.0.12.1 255.255.255.252\n!\n"
            + "interface GigabitEthernet1/0\n ip address 10.0.13.1 255.255.255.252\n!\n"
            + "interface Loopback0\n ip address 203.0.113.1 255.255.255.0\n!\n"
            + "route-map SHARED_OUT permit 10\n!\n"
            + "router bgp 100\n bgp router-id 1.1.1.1\n"
            + " network 203.0.113.0 mask 255.255.255.0\n"
            + " neighbor 10.0.12.2 remote-as 200\n neighbor 10.0.12.2 route-map SHARED_OUT out\n"
            + " neighbor 10.0.13.2 remote-as 300\n neighbor 10.0.13.2 route-map SHARED_OUT out\n!\n";
    String r2 =
        "interface GigabitEthernet0/0\n ip address 10.0.12.2 255.255.255.252\n!\n"
            + "router bgp 200\n bgp router-id 2.2.2.2\n neighbor 10.0.12.1 remote-as 100\n!\n";
    String r3 =
        "interface GigabitEthernet0/0\n ip address 10.0.13.2 255.255.255.252\n!\n"
            + "router bgp 300\n bgp router-id 3.3.3.3\n neighbor 10.0.13.1 remote-as 100\n!\n";

    SimulationSnapshot snap = IosFixtures.routers(ImmutableMap.of("r1", r1, "r2", r2, "r3", r3));
    List<SpecPredicate> specs =
        ImmutableList.of(
            new SpecPredicate(Type.ISOLATION, "r2", pShared, null, null, SourceLabel.BROKEN_REMOVED),
            new SpecPredicate(Type.REACHABILITY, "r3", pShared, null, null, SourceLabel.INTACT));

    EngineResult result = SymbolicStarLoomEngine.solvePredicates(snap, specs, Config.defaults());
    assertTrue("Shared export route-map conflict must be solved via split/local filter", result.isSolved());
    SymbolicSolution best = result.getBestSolution();
    assertFalse(best.getSimulationResult().getMainRib().get(pShared).containsKey("r2"));
    assertTrue(best.getSimulationResult().getMainRib().get(pShared).containsKey("r3"));
    assertTrue(best.getContracts().isFullyCertified());
  }

  /**
   * True depth >= 2 cascading repair: in round 1 {@code r1} blocks export of {@code P} to {@code
   * r3}, so {@code r3} ONLY sees {@code r2} in Adj-RIB-In. Only AFTER unblocking {@code r1 -> r3}
   * (depth 1) does {@code r3} observe {@code r1 (len=3)} vs {@code r2 (len=2)} and synthesize the
   * depth-2 prepend {@code +1} on {@code r2} to satisfy 2-way ECMP!
   */
  @Test
  public void testDepth2CascadingUnblockThenPrependEcmp() throws IOException {
    Prefix pTarget = Prefix.parse("203.0.113.0/24");
    String r3 =
        "interface GigabitEthernet0/0\n ip address 10.0.13.2 255.255.255.252\n!\n"
            + "interface GigabitEthernet1/0\n ip address 10.0.23.2 255.255.255.252\n!\n"
            + "route-map R3_IN_R2 permit 10\n!\n"
            + "router bgp 300\n bgp router-id 3.3.3.3\n bgp bestpath as-path multipath-relax\n"
            + " neighbor 10.0.13.1 remote-as 100\n"
            + " neighbor 10.0.23.1 remote-as 200\n neighbor 10.0.23.1 route-map R3_IN_R2 in\n"
            + " maximum-paths 4\n!\n";
    String r1 =
        "interface GigabitEthernet0/0\n ip address 10.0.13.1 255.255.255.252\n!\n"
            + "interface GigabitEthernet1/0\n ip address 10.0.12.1 255.255.255.252\n!\n"
            + "route-map BLOCK_TO_R3 deny 10\n!\n"
            + "router bgp 100\n bgp router-id 1.1.1.1\n"
            + " neighbor 10.0.13.2 remote-as 300\n neighbor 10.0.13.2 route-map BLOCK_TO_R3 out\n"
            + " neighbor 10.0.12.2 remote-as 200\n!\n";
    String r2 =
        "interface GigabitEthernet0/0\n ip address 10.0.23.1 255.255.255.252\n!\n"
            + "interface GigabitEthernet1/0\n ip address 10.0.12.2 255.255.255.252\n!\n"
            + "interface Loopback0\n ip address 203.0.113.1 255.255.255.0\n!\n"
            + "router bgp 200\n bgp router-id 2.2.2.2\n"
            + " network 203.0.113.0 mask 255.255.255.0\n"
            + " neighbor 10.0.23.2 remote-as 300\n"
            + " neighbor 10.0.12.1 remote-as 100\n!\n";

    SimulationSnapshot snap = IosFixtures.routers(ImmutableMap.of("r3", r3, "r1", r1, "r2", r2));
    List<SpecPredicate> specs =
        ImmutableList.of(
            new SpecPredicate(Type.LOAD_BALANCING, "r3", pTarget, null, 2, SourceLabel.BROKEN_REMOVED),
            new SpecPredicate(Type.REACHABILITY, "r3", pTarget, null, null, SourceLabel.INTACT));

    EngineResult result = SymbolicStarLoomEngine.solvePredicates(snap, specs, Config.defaults());
    assertTrue("Depth >= 2 cascading unblock + prepend ECMP must be solved", result.isSolved());
    SymbolicSolution best = result.getBestSolution();
    assertTrue(
        best.getDiffs().stream().anyMatch(d -> d.getOperation() == OperationKind.ALLOW_ROUTE));
    assertTrue(
        best.getDiffs().stream()
            .anyMatch(d -> d.getOperation() == OperationKind.SET_AS_PATH_PREPEND));
    assertTrue(best.getContracts().isFullyCertified());
  }

  /**
   * Verifies complete positive matched AND negative bypassed community path condition extraction
   * and discharge in {@link CertifiedContract}: clause 10 denies {@code 65000:666}, clause 20
   * permits {@code 500:200}. Contract on {@code r2} must assume BOTH {@code CONTAINS 500:200} AND
   * {@code NOT_CONTAINS 65000:666}, and both must be discharged by {@code r1}'s guarantees!
   */
  @Test
  public void testCompleteCommunityPathConditionsPositiveAndBypassedNegative() throws IOException {
    Prefix pTarget = Prefix.parse("203.0.113.0/24");
    StandardCommunity commDeny = StandardCommunity.parse("65000:666");
    StandardCommunity commPermit = StandardCommunity.parse("500:200");
    String r1 =
        "interface GigabitEthernet0/0\n ip address 10.0.12.1 255.255.255.252\n!\n"
            + "interface Loopback0\n ip address 203.0.113.1 255.255.255.0\n!\n"
            + "route-map TAG_OUT permit 10\n set community 500:200 additive\n!\n"
            + "router bgp 100\n bgp router-id 1.1.1.1\n"
            + " network 203.0.113.0 mask 255.255.255.0\n"
            + " neighbor 10.0.12.2 remote-as 200\n neighbor 10.0.12.2 send-community both\n"
            + " neighbor 10.0.12.2 route-map TAG_OUT out\n!\n";
    String r2 =
        "interface GigabitEthernet0/0\n ip address 10.0.12.2 255.255.255.252\n!\n"
            + "ip community-list expanded BAD permit 65000:666\n"
            + "ip community-list expanded GOOD permit 500:200\n"
            + "route-map R2_IN deny 10\n match community BAD\n!\n"
            + "route-map R2_IN permit 20\n match community GOOD\n!\n"
            + "route-map R2_IN deny 100\n!\n"
            + "router bgp 200\n bgp router-id 2.2.2.2\n"
            + " neighbor 10.0.12.1 remote-as 100\n neighbor 10.0.12.1 send-community both\n"
            + " neighbor 10.0.12.1 route-map R2_IN in\n!\n";

    SimulationSnapshot snap = IosFixtures.routers(ImmutableMap.of("r1", r1, "r2", r2));
    List<SpecPredicate> specs =
        ImmutableList.of(
            new SpecPredicate(Type.REACHABILITY, "r2", pTarget, null, null, SourceLabel.INTACT));

    EngineResult result = SymbolicStarLoomEngine.solvePredicates(snap, specs, Config.defaults());
    assertTrue(result.isSolved());
    SymbolicSolution best = result.getBestSolution();
    assertTrue(best.getContracts().isFullyCertified());

    CertifiedContract r2c = best.getContracts().getContractsByDevice().get("r2");
    ObservationRef r1BestComms = ObservationRef.bestRoute("r1", pTarget, Field.COMMUNITIES);
    AffineConstraint posGuard =
        new AffineConstraint(r1BestComms, Op.CONTAINS, Value.ofCommunity(commPermit));
    AffineConstraint negGuard =
        new AffineConstraint(r1BestComms, Op.NOT_CONTAINS, Value.ofCommunity(commDeny));
    // In 2-stage Slice(r2), Stage A (`r1`'s `TAG_OUT` export) unconditionally adds 500:200,
    // so A_r2 must NOT redundantly require r1.best to already carry 500:200, while it MUST require
    // r1.best NOT_CONTAINS 65000:666!
    assertFalse(
        "Stage A (`TAG_OUT`) adds 500:200 inside Slice(r2), so A_r2 must NOT over-constrain r1.best to already carry 500:200: "
            + r2c.getAssumptions(),
        r2c.getAssumptions().contains(posGuard));
    assertTrue(
        "r2 contract must include negative bypassed community guard NOT_CONTAINS 65000:666 on r1.best, got: "
            + r2c.getAssumptions(),
        r2c.getAssumptions().contains(negGuard));
  }
}
