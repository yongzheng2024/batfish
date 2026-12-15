package org.batfish.starloom.integration;

import static org.batfish.starloom.fixtures.BgpFixtures.EBGP_RECEIVER;
import static org.batfish.starloom.fixtures.BgpFixtures.ecmpDiamondWithPrepend;
import static org.batfish.starloom.fixtures.BgpFixtures.missingEbgpPeer;
import static org.batfish.starloom.fixtures.BgpFixtures.twoFaultCascadingTopology;
import static org.batfish.starloom.fixtures.ConcreteReplay.witness;
import static org.batfish.starloom.fixtures.IosFixtures.namedRouters;
import static org.hamcrest.Matchers.containsString;
import static org.hamcrest.Matchers.equalTo;
import static org.hamcrest.Matchers.hasItem;
import static org.hamcrest.Matchers.is;
import static org.hamcrest.Matchers.notNullValue;
import static org.junit.Assert.assertThat;

import com.google.common.collect.ImmutableList;
import java.io.IOException;
import org.batfish.datamodel.Configuration;
import org.batfish.datamodel.Prefix;
import org.batfish.datamodel.RoutingProtocol;
import org.batfish.datamodel.bgp.community.StandardCommunity;
import org.batfish.starloom.model.DeviceContract;
import org.batfish.starloom.model.NetworkIntent;
import org.batfish.starloom.model.PrefixTarget;
import org.batfish.starloom.model.SpecPredicate;
import org.batfish.starloom.model.StarLoomEdit;
import org.batfish.starloom.model.SymbolicConstraint;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintOp;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintValue;
import org.batfish.starloom.model.SymbolicConstraint.ObservationPoint;
import org.batfish.starloom.model.SymbolicConstraint.RouteField;
import org.batfish.starloom.reactive.StarLoomEngine;
import org.batfish.starloom.reactive.StarLoomEngine.EngineConfig;
import org.batfish.starloom.reactive.StarLoomEngine.RepairSolution;
import org.batfish.starloom.reactive.StarLoomEngine.SearchMode;
import org.batfish.starloom.reactive.StarLoomEngine.StarLoomResult;
import org.batfish.starloom.reactive.StarLoomEngine.TerminationReason;
import org.batfish.starloom.sim.BatfishSimulationAdapter.SimulationSnapshot;
import org.junit.Test;

/** End-to-end repairs across protocols, intact intents and search budgets. */
public final class StarLoomEngineTest {
  private static final Prefix P1 = Prefix.parse("192.0.2.0/24");
  private static final Prefix P2 = Prefix.parse("198.51.100.0/24");
  private static final StandardCommunity COMM_GOLD = StandardCommunity.parse("65001:100");

  @Test
  public void testAlreadySatisfiedReturnsZeroCostImmediately() throws IOException {
    String r2 =
        "interface GigabitEthernet0/0\n ip address 10.0.12.2 255.255.255.252\n!\n"
            + "interface Loopback0\n ip address 192.0.2.1 255.255.255.0\n!\n"
            + "router bgp 200\n bgp router-id 2.2.2.2\n"
            + " network 192.0.2.0 mask 255.255.255.0\n neighbor 10.0.12.1 remote-as 100\n!\n";
    SimulationSnapshot snap = namedRouters("r1", EBGP_RECEIVER, "r2", r2);
    SpecPredicate reach =
        new SpecPredicate(
            SpecPredicate.Type.REACHABILITY,
            "r1",
            P1,
            null,
            null,
            SpecPredicate.SourceLabel.INTACT);

    StarLoomResult result =
        StarLoomEngine.solvePredicates(snap, ImmutableList.of(reach), EngineConfig.defaults());
    assertThat(result.isSolved(), is(true));
    assertThat(result.getBestCost(), equalTo(0));
    assertThat(result.getSimulationsRun(), equalTo(0));
    assertThat(result.isProvenOptimalInSearchSpace(), is(true));
    assertThat(result.getTerminationReason(), equalTo(TerminationReason.ALREADY_SATISFIED));
  }

  @Test
  public void testJointTwoFaultRepairDoesNotEarlyPruneAndClosesContracts() throws IOException {
    // Joint fault in 3-router chain (r1 -- r2 -- r3): r3 lacks `network 192.0.2.0/24` (cost 4)
    // AND export route-map OUT3 denies P1 (cost 2). Fixing origination alone leaves r1 & r2
    // unreachable (0 violation drop), so StarLoom MUST NOT early-prune the intermediate state.
    SimulationSnapshot snap = twoFaultCascadingTopology();
    SpecPredicate reach =
        new SpecPredicate(
            SpecPredicate.Type.REACHABILITY,
            "r1",
            P1,
            null,
            null,
            SpecPredicate.SourceLabel.BROKEN_REMOVED);

    StarLoomResult result =
        StarLoomEngine.solvePredicates(
            snap,
            ImmutableList.of(reach),
            EngineConfig.builder().setSearchMode(SearchMode.FIRST_OPTIMAL).build());
    assertThat(result.isSolved(), is(true));
    assertThat(result.getBestCost(), equalTo(6));
    assertThat(result.isProvenOptimalInSearchSpace(), is(true));

    RepairSolution best = result.getBestSolution();
    assertThat(best, is(notNullValue()));
    assertThat(best.getContractWitnessErrors().toString(), best.isContractsWitnessed(), is(true));
    DeviceContract r1Contract =
        best.getContracts().get(DeviceContract.contractKey("r1", Configuration.DEFAULT_VRF_NAME));
    DeviceContract r3Contract =
        best.getContracts().get(DeviceContract.contractKey("r3", Configuration.DEFAULT_VRF_NAME));
    assertThat(r1Contract, is(notNullValue()));
    assertThat(r3Contract, is(notNullValue()));
    assertThat(r3Contract.isModified(), is(true));
    assertThat(r1Contract.getReferencedNeighbors(), hasItem("r2"));
    assertThat(r1Contract.formatSummary(), containsString("DeviceContract(r1"));
  }

  @Test
  public void testMultiFamilyBgpEcmpSynthesizesClosedRelativeRefContracts() throws IOException {
    // 4-router diamond: r4 originates P1 to BGP transit routers r2 and r3; r2 prepends 200 200
    // toward r1, breaking r1's 2-way ECMP. Both optimal cost-1 families must be collected with
    // closed parameterized RelativeFieldRef A_R => G_R contracts reaching originator r4.
    SimulationSnapshot snap = ecmpDiamondWithPrepend();
    SpecPredicate ecmp =
        new SpecPredicate(
            SpecPredicate.Type.LOAD_BALANCING,
            "r1",
            P1,
            null,
            2,
            SpecPredicate.SourceLabel.BROKEN_REMOVED);

    StarLoomResult result =
        StarLoomEngine.solvePredicates(
            snap,
            ImmutableList.of(ecmp),
            EngineConfig.builder().setSearchMode(SearchMode.ALL_OPTIMAL).build());
    assertThat(result.isSolved(), is(true));
    assertThat(result.getBestCost(), equalTo(1));
    assertThat(result.isProvenOptimalInSearchSpace(), is(true));
    assertThat(result.getSolutions().size(), equalTo(2));

    for (RepairSolution sol : result.getSolutions()) {
      assertThat(sol.getTotalCost(), equalTo(1));
      assertThat(sol.getContractWitnessErrors().toString(), sol.isContractsWitnessed(), is(true));
      DeviceContract c1 =
          sol.getContracts().get(DeviceContract.contractKey("r1", Configuration.DEFAULT_VRF_NAME));
      DeviceContract c4 =
          sol.getContracts().get(DeviceContract.contractKey("r4", Configuration.DEFAULT_VRF_NAME));
      assertThat(c1, is(notNullValue()));
      assertThat(c4, is(notNullValue()));
      boolean hasRelativeAsPath =
          c1.getAssumptions().stream()
              .anyMatch(
                  a ->
                      a.getLhs().getField() == RouteField.AS_PATH_LEN
                          && a.getRhs().getKind() == ConstraintValue.Kind.RELATIVE_REF);
      assertThat("r1 A_R should contain parameterized AS_PATH_LEN", hasRelativeAsPath, is(true));
      boolean r4OrigConnected =
          c4.getGuarantees().stream()
              .anyMatch(
                  g ->
                      g.getLhs().getField() == RouteField.PROTOCOL
                          && g.getRhs().getProtocolValue() == RoutingProtocol.CONNECTED);
      assertThat("originator r4 G_R should close at CONNECTED", r4OrigConnected, is(true));
    }
  }

  @Test
  public void testCrossProtocolIbgpOverOspfPassiveClosedLoop() throws IOException {
    String r1 =
        "interface GigabitEthernet0/0\n ip address 10.0.12.1 255.255.255.252\n"
            + " ip ospf 1 area 0\n!\n"
            + "router ospf 1\n!\n"
            + "router bgp 200\n bgp router-id 1.1.1.1\n neighbor 10.0.12.2 remote-as 200\n!\n";
    String r2 =
        "interface GigabitEthernet0/0\n ip address 10.0.12.2 255.255.255.252\n"
            + " ip ospf 1 area 0\n!\n"
            + "interface GigabitEthernet0/1\n ip address 10.0.23.1 255.255.255.252\n"
            + " ip ospf 1 area 0\n!\n"
            + "router ospf 1\n passive-interface GigabitEthernet0/0\n!\n"
            + "router bgp 200\n bgp router-id 2.2.2.2\n"
            + " neighbor 10.0.12.1 remote-as 200\n neighbor 10.0.23.2 remote-as 300\n!\n";
    String r3 =
        "interface GigabitEthernet0/0\n ip address 10.0.23.2 255.255.255.252\n!\n"
            + "interface Loopback0\n ip address 192.0.2.1 255.255.255.0\n!\n"
            + "router bgp 300\n bgp router-id 3.3.3.3\n"
            + " network 192.0.2.0 mask 255.255.255.0\n neighbor 10.0.23.1 remote-as 200\n!\n";

    SimulationSnapshot snap = namedRouters("r1", r1, "r2", r2, "r3", r3);
    SpecPredicate reach =
        new SpecPredicate(
            SpecPredicate.Type.REACHABILITY,
            "r1",
            P1,
            null,
            null,
            SpecPredicate.SourceLabel.BROKEN_REMOVED);

    StarLoomResult result =
        StarLoomEngine.solvePredicates(
            snap,
            ImmutableList.of(reach),
            EngineConfig.builder().setSearchMode(SearchMode.FIRST_OPTIMAL).build());
    assertThat(result.isSolved(), is(true));
    assertThat(result.getBestCost(), equalTo(2));
    assertThat(result.isProvenOptimalInSearchSpace(), is(true));
    RepairSolution best = result.getBestSolution();
    assertThat(best, is(notNullValue()));
    assertThat(
        best.getNormalizedEdits().stream()
            .anyMatch(e -> e.getKind() == StarLoomEdit.Kind.SET_OSPF_PASSIVE),
        is(true));
    assertThat(best.getContractWitnessErrors().toString(), best.isContractsWitnessed(), is(true));
  }

  @Test
  public void testMissingPeerOfferWithIntactRegressionSynthesizesFilteredChannel()
      throws IOException {
    // r1 has P1 and P2; r1--r3 eBGP peer is missing. r3 must reach P1 via r1 (not r2), while
    // keeping r3 isolated from P2 (intact guardrail). Adding an unfiltered peer leaks P2, so
    // StarLoom must synthesize a filtered channel with 0 intact regressions.
    SimulationSnapshot snap = missingEbgpPeer();
    SpecPredicate r3ReachP1 =
        new SpecPredicate(
            SpecPredicate.Type.REACHABILITY,
            "r3",
            P1,
            null,
            null,
            SpecPredicate.SourceLabel.BROKEN_REMOVED);
    SpecPredicate r3WaypointP2 =
        new SpecPredicate(
            SpecPredicate.Type.WAYPOINTING, "r3", P2, "r2", null, SpecPredicate.SourceLabel.INTACT);

    StarLoomResult result =
        StarLoomEngine.solvePredicates(
            snap,
            ImmutableList.of(r3ReachP1, r3WaypointP2),
            EngineConfig.builder().setSearchMode(SearchMode.FIRST_OPTIMAL).setMaxCost(12).build());
    assertThat(result.isSolved(), is(true));
    RepairSolution best = result.getBestSolution();
    assertThat(best, is(notNullValue()));
    SimulationSnapshot witness = witness(snap, best);
    assertThat(witness.evaluatePredicate(r3ReachP1), is(true));
    assertThat(witness.evaluatePredicate(r3WaypointP2), is(true));
    assertThat(best.getContractWitnessErrors().toString(), best.isContractsWitnessed(), is(true));
  }

  @Test
  public void testNonCornettoCommunityIntentAndCoupledProtectedPrefixesInContract()
      throws IOException {
    // r2 shares PL_SHARED across P1 (repaired) and P2 (intact). Adding gold community on r2->r1
    // must succeed via general NetworkIntent and record coupled protected prefixes cleanly.
    String r2 =
        "interface GigabitEthernet0/0\n ip address 10.0.12.2 255.255.255.252\n!\n"
            + "interface Loopback0\n ip address 192.0.2.1 255.255.255.0\n!\n"
            + "interface Loopback1\n ip address 198.51.100.1 255.255.255.0\n!\n"
            + "route-map OUT2 permit 10\n!\n"
            + "router bgp 200\n bgp router-id 2.2.2.2\n"
            + " network 192.0.2.0 mask 255.255.255.0\n"
            + " network 198.51.100.0 mask 255.255.255.0\n"
            + " neighbor 10.0.12.1 remote-as 100\n neighbor 10.0.12.1 route-map OUT2 out\n!\n";

    SimulationSnapshot snap = namedRouters("r1", EBGP_RECEIVER, "r2", r2);
    NetworkIntent wantGoldP1 =
        NetworkIntent.ofConstraints(
            "want_gold_p1",
            "bgp_policy",
            "r1",
            PrefixTarget.of(P1),
            ImmutableList.of(
                new SymbolicConstraint(
                    ObservationPoint.bestRoute("r1", PrefixTarget.of(P1), RouteField.COMMUNITIES),
                    ConstraintOp.CONTAINS,
                    ConstraintValue.ofCommunity(COMM_GOLD))));
    NetworkIntent keepP2 =
        NetworkIntent.fromSpecPredicate(
            new SpecPredicate(
                SpecPredicate.Type.REACHABILITY,
                "r1",
                P2,
                null,
                null,
                SpecPredicate.SourceLabel.INTACT));

    StarLoomResult result =
        StarLoomEngine.solveIntents(
            snap, ImmutableList.of(wantGoldP1, keepP2), EngineConfig.defaults());
    assertThat(result.isSolved(), is(true));
    assertThat(result.getBestCost(), equalTo(1));
    RepairSolution best = result.getBestSolution();
    assertThat(best, is(notNullValue()));
    assertThat(best.getContractWitnessErrors().toString(), best.isContractsWitnessed(), is(true));
    DeviceContract r2Contract =
        best.getContracts().get(DeviceContract.contractKey("r2", Configuration.DEFAULT_VRF_NAME));
    assertThat(r2Contract, is(notNullValue()));
    assertThat(r2Contract.getProtectedPrefixes(), hasItem(P2));
  }

  @Test
  public void testAclAndBgpMultiProtocolJointClosedLoop() throws IOException {
    // r2 originates P1 cleanly, but r1's incoming ACL BLOCK_P1 on Gi0/0 drops 192.0.2.0/24 while
    // permitting 198.51.100.0/24 (intact). Meanwhile r2's export denies P2 (no — let r1's ACL drop
    // P1 and r2 omit network P2 so ACL + BGP must both be repaired in closed loop).
    String r1 =
        "ip access-list extended BLOCK_P1\n"
            + " deny ip any 192.0.2.0 0.0.0.255\n"
            + " permit ip any any\n!\n"
            + "interface GigabitEthernet0/0\n ip address 10.0.12.1 255.255.255.252\n"
            + " ip access-group BLOCK_P1 out\n!\n"
            + "router bgp 100\n bgp router-id 1.1.1.1\n neighbor 10.0.12.2 remote-as 200\n!\n";
    String r2 =
        "interface GigabitEthernet0/0\n ip address 10.0.12.2 255.255.255.252\n!\n"
            + "interface Loopback0\n ip address 192.0.2.1 255.255.255.0\n!\n"
            + "interface Loopback1\n ip address 198.51.100.1 255.255.255.0\n!\n"
            + "router bgp 200\n bgp router-id 2.2.2.2\n"
            + " network 192.0.2.0 mask 255.255.255.0\n neighbor 10.0.12.1 remote-as 100\n!\n";

    SimulationSnapshot snap = namedRouters("r1", r1, "r2", r2);
    SpecPredicate reachP1 =
        new SpecPredicate(
            SpecPredicate.Type.REACHABILITY,
            "r1",
            P1,
            null,
            null,
            SpecPredicate.SourceLabel.BROKEN_REMOVED);
    SpecPredicate reachP2 =
        new SpecPredicate(
            SpecPredicate.Type.REACHABILITY,
            "r1",
            P2,
            null,
            null,
            SpecPredicate.SourceLabel.BROKEN_REMOVED);

    StarLoomResult result =
        StarLoomEngine.solvePredicates(
            snap,
            ImmutableList.of(reachP1, reachP2),
            EngineConfig.builder().setSearchMode(SearchMode.FIRST_OPTIMAL).build());
    assertThat(result.isSolved(), is(true));
    assertThat(result.getBestCost(), equalTo(6));
    RepairSolution best = result.getBestSolution();
    assertThat(best, is(notNullValue()));
    SimulationSnapshot witness = witness(snap, best);
    assertThat(witness.evaluatePredicate(reachP1), is(true));
    assertThat(witness.evaluatePredicate(reachP2), is(true));
    boolean hasAclEdit =
        best.getNormalizedEdits().stream()
            .anyMatch(e -> e.getKind().getDomain() == StarLoomEdit.Domain.ACL);
    assertThat("must include ACL domain repair", hasAclEdit, is(true));
    assertThat(best.getContractWitnessErrors().toString(), best.isContractsWitnessed(), is(true));
  }

  @Test
  public void testHonestBudgetTruncationClearsProvenOptimal() throws IOException {
    // Joint 2-fault chain needs cost 6; capping maxSimulations=1 forces premature termination.
    SimulationSnapshot snap = twoFaultCascadingTopology();
    SpecPredicate reach =
        new SpecPredicate(
            SpecPredicate.Type.REACHABILITY,
            "r1",
            P1,
            null,
            null,
            SpecPredicate.SourceLabel.BROKEN_REMOVED);

    StarLoomResult result =
        StarLoomEngine.solvePredicates(
            snap, ImmutableList.of(reach), EngineConfig.builder().setMaxSimulations(1).build());
    assertThat(result.isSolved(), is(false));
    assertThat(result.isProvenOptimalInSearchSpace(), is(false));
    assertThat(result.getTerminationReason(), equalTo(TerminationReason.MAX_SIMULATIONS_REACHED));
  }
}
