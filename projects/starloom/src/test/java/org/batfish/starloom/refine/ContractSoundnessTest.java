package org.batfish.starloom.refine;

import static org.batfish.starloom.fixtures.ConcreteReplay.witness;
import static org.batfish.starloom.fixtures.IosFixtures.routers;
import static org.hamcrest.MatcherAssert.assertThat;
import static org.hamcrest.Matchers.empty;
import static org.hamcrest.Matchers.is;
import static org.hamcrest.Matchers.notNullValue;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableMap;
import java.io.IOException;
import java.util.List;
import java.util.Map;
import org.batfish.datamodel.Configuration;
import org.batfish.datamodel.Prefix;
import org.batfish.datamodel.bgp.community.StandardCommunity;
import org.batfish.starloom.model.DeviceContract;
import org.batfish.starloom.model.NetworkIntent;
import org.batfish.starloom.model.PrefixTarget;
import org.batfish.starloom.model.ReactiveMessage.Option;
import org.batfish.starloom.model.SpecPredicate;
import org.batfish.starloom.model.StarLoomEdit;
import org.batfish.starloom.model.SymbolicConstraint;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintOp;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintValue;
import org.batfish.starloom.model.SymbolicConstraint.ObservationPoint;
import org.batfish.starloom.model.SymbolicConstraint.RouteField;
import org.batfish.starloom.reactive.ConstraintEvaluator;
import org.batfish.starloom.reactive.ContractSynthesizer;
import org.batfish.starloom.reactive.ReactiveContext;
import org.batfish.starloom.reactive.ReactiveMessenger;
import org.batfish.starloom.reactive.ReactiveRepairContributor;
import org.batfish.starloom.reactive.SimulationBackend.SimulationMode;
import org.batfish.starloom.reactive.StarLoomEngine;
import org.batfish.starloom.reactive.StarLoomEngine.EngineConfig;
import org.batfish.starloom.reactive.StarLoomEngine.RepairSolution;
import org.batfish.starloom.reactive.StarLoomEngine.SearchMode;
import org.batfish.starloom.reactive.StarLoomEngine.StarLoomResult;
import org.batfish.starloom.sim.BatfishSimulationAdapter.SimulationSnapshot;
import org.junit.Test;

/** Counterfactual checks of community guards and attribute transfers. */
public final class ContractSoundnessTest {
  private static final String VRF = Configuration.DEFAULT_VRF_NAME;
  private static final Prefix P1 = Prefix.parse("192.0.2.0/24");
  private static final StandardCommunity COMM_400_100 = StandardCommunity.of(400, 100);
  private static final StandardCommunity COMM_500_200 = StandardCommunity.of(500, 200);
  private static final StandardCommunity COMM_999_1 = StandardCommunity.of(999, 1);

  private Map<String, String> buildBypassCounterexampleConfigs(
      String isp2ExportCommunities, boolean blockR1ToR3Export, boolean gateClause10OnOtherPrefix) {
    // ISP1 (AS 65100) -- R1 (AS 65001) -- R3 (AS 65003) -- R2 (AS 65002) -- ISP2 (AS 65200).
    // ISP1 prepends 1x on ISP1->R1 so R1 learns AS_PATH_LEN=2, while ISP2->R2 gives AS_PATH_LEN=1
    // with community 500:200. R3's import policy R3_IN_FROM_R2 has:
    //   permit 10: match community 400100 (no prepend!)
    //   permit 20: match community 500200; set as-path prepend 65002 (so R2 matches R1 for ECMP!)
    String isp1 =
        "interface GigabitEthernet0/0\n ip address 10.0.10.1 255.255.255.252\n!\n"
            + "interface Loopback0\n ip address 192.0.2.1 255.255.255.0\n!\n"
            + "route-map ISP1_OUT permit 10\n set as-path prepend 65100\n!\n"
            + "router bgp 65100\n bgp router-id 10.10.10.10\n"
            + " network 192.0.2.0 mask 255.255.255.0\n"
            + " neighbor 10.0.10.2 remote-as 65001\n"
            + " neighbor 10.0.10.2 route-map ISP1_OUT out\n!\n";
    String isp2 =
        "interface GigabitEthernet0/0\n ip address 10.0.20.1 255.255.255.252\n!\n"
            + "interface Loopback0\n ip address 192.0.2.2 255.255.255.0\n!\n"
            + "route-map ISP2_OUT permit 10\n set community "
            + isp2ExportCommunities
            + "\n!\n"
            + "router bgp 65200\n bgp router-id 20.20.20.20\n"
            + " network 192.0.2.0 mask 255.255.255.0\n"
            + " neighbor 10.0.20.2 remote-as 65002\n"
            + " neighbor 10.0.20.2 send-community\n"
            + " neighbor 10.0.20.2 route-map ISP2_OUT out\n!\n";
    String r1 =
        "interface GigabitEthernet0/0\n ip address 10.0.10.2 255.255.255.252\n!\n"
            + "interface GigabitEthernet0/1\n ip address 10.0.13.1 255.255.255.252\n!\n"
            + "ip prefix-list PL_P1 permit 192.0.2.0/24\n"
            + (blockR1ToR3Export
                ? "route-map R1_OUT deny 10\n match ip address prefix-list PL_P1\n!\n"
                    + "route-map R1_OUT permit 20\n!\n"
                : "route-map R1_OUT permit 10\n match ip address prefix-list PL_P1\n!\n")
            + "router bgp 65001\n bgp router-id 1.1.1.1\n"
            + " neighbor 10.0.10.1 remote-as 65100\n"
            + " neighbor 10.0.13.2 remote-as 65003\n"
            + " neighbor 10.0.13.2 route-map R1_OUT out\n!\n";
    String r2 =
        "interface GigabitEthernet0/0\n ip address 10.0.20.2 255.255.255.252\n!\n"
            + "interface GigabitEthernet0/1\n ip address 10.0.23.1 255.255.255.252\n!\n"
            + "router bgp 65002\n bgp router-id 2.2.2.2\n"
            + " neighbor 10.0.20.1 remote-as 65200\n"
            + " neighbor 10.0.23.2 remote-as 65003\n"
            + " neighbor 10.0.23.2 send-community\n!\n";
    String r3 =
        "interface GigabitEthernet0/0\n ip address 10.0.13.2 255.255.255.252\n!\n"
            + "interface GigabitEthernet0/1\n ip address 10.0.23.2 255.255.255.252\n!\n"
            + "ip prefix-list ONLY_OTHER permit 198.51.100.0/24\n"
            + "ip community-list standard 400100 permit 400:100\n"
            + "ip community-list standard 500200 permit 500:200\n"
            + "route-map R3_IN_FROM_R2 permit 10\n"
            + (gateClause10OnOtherPrefix ? " match ip address prefix-list ONLY_OTHER\n" : "")
            + " match community 400100\n!\n"
            + "route-map R3_IN_FROM_R2 permit 20\n"
            + " match community 500200\n"
            + " set as-path prepend 65002\n!\n"
            + "router bgp 65003\n bgp router-id 3.3.3.3\n"
            + " bgp bestpath as-path multipath-relax\n"
            + " maximum-paths 4\n"
            + " neighbor 10.0.13.1 remote-as 65001\n"
            + " neighbor 10.0.23.1 remote-as 65002\n"
            + " neighbor 10.0.23.1 route-map R3_IN_FROM_R2 in\n!\n";
    return ImmutableMap.of("isp1", isp1, "isp2", isp2, "r1", r1, "r2", r2, "r3", r3);
  }

  @Test
  public void testBypassedCommunityClauseCounterexampleBlockedWhileUnrelatedCommunityAllowed()
      throws IOException {
    SpecPredicate r3Ecmp =
        new SpecPredicate(
            SpecPredicate.Type.LOAD_BALANCING,
            "r3",
            P1,
            null,
            2,
            SpecPredicate.SourceLabel.BROKEN_REMOVED);
    SymbolicConstraint r2Has500 =
        new SymbolicConstraint(
            ObservationPoint.bestRoute(VRF, "r2", PrefixTarget.of(P1), RouteField.COMMUNITIES),
            ConstraintOp.CONTAINS,
            ConstraintValue.ofCommunity(COMM_500_200));
    SymbolicConstraint r2Lacks400 =
        new SymbolicConstraint(
            ObservationPoint.bestRoute(VRF, "r2", PrefixTarget.of(P1), RouteField.COMMUNITIES),
            ConstraintOp.NOT_CONTAINS,
            ConstraintValue.ofCommunity(COMM_400_100));

    SimulationSnapshot broken = routers(buildBypassCounterexampleConfigs("500:200", true, false));
    for (SimulationMode mode :
        ImmutableList.of(SimulationMode.SELECTIVE_SYMBOLIC, SimulationMode.CONCRETE)) {
      StarLoomResult res =
          StarLoomEngine.solvePredicates(
              broken,
              ImmutableList.of(r3Ecmp),
              EngineConfig.builder()
                  .setSearchMode(SearchMode.FIRST_OPTIMAL)
                  .setSimulationMode(mode)
                  .build());
      assertThat("mode " + mode + " must solve", res.isSolved(), is(true));
      RepairSolution sol = res.getBestSolution();
      assertThat(sol, is(notNullValue()));
      SimulationSnapshot repaired = witness(broken, sol);

      // 1. Problem 1 check: full compositional discharge (AND G_u => A_R) with 0 errors.
      List<String> verifyErrors =
          ContractSynthesizer.verifyContracts(
              sol.getContracts(), new ConstraintEvaluator(repaired));
      assertThat("mode " + mode + " verifyContracts errors", verifyErrors, is(empty()));
      assertThat(
          "mode " + mode + " discharge errors",
          ContractSynthesizer.verifyCompositionalDischarge(sol.getContracts()),
          is(empty()));

      // 2. Problem 2 check: R3 A_R contains BOTH 500:200 in comm AND 400:100 not in comm.
      DeviceContract r3Contract = sol.getContracts().get(DeviceContract.contractKey("r3", VRF));
      DeviceContract r2Contract = sol.getContracts().get(DeviceContract.contractKey("r2", VRF));
      assertThat(r3Contract, is(notNullValue()));
      assertThat(r2Contract, is(notNullValue()));
      assertThat(
          mode
              + " R3 must require 500:200 on r2; edits="
              + sol.getNormalizedEdits()
              + " R3_assumes="
              + r3Contract.getAssumptions(),
          r3Contract.getAssumptions().contains(r2Has500),
          is(true));
      assertThat(
          mode + " R3 must exclude 400:100 on r2 to block clause 10 shadowing",
          r3Contract.getAssumptions().contains(r2Lacks400),
          is(true));
      assertThat(
          mode + " R2 must guarantee 400:100 exclusion",
          r2Contract.getGuarantees().contains(r2Lacks400),
          is(true));

      // 3. Perturbation A: adding unrelated community 65000:42 keeps ALL A_R3 and ALL G_R3 true!
      SimulationSnapshot unrelated =
          routers(buildBypassCounterexampleConfigs("500:200 65000:42", false, false));
      ConstraintEvaluator unrelatedEval = new ConstraintEvaluator(unrelated);
      for (SymbolicConstraint a : r3Contract.getAssumptions()) {
        assertThat(
            mode + " unrelated 65000:42 must still satisfy A_R3: " + a.canonicalKey(),
            unrelatedEval.evaluate(a),
            is(true));
      }
      for (SymbolicConstraint g : r3Contract.getGuarantees()) {
        assertThat(
            mode + " unrelated 65000:42 must preserve G_R3: " + g.canonicalKey(),
            unrelatedEval.evaluate(g),
            is(true));
      }

      // 4. Perturbation B: adding interfering 400:100 breaks ECMP on R3 AND is rejected by A_R3!
      SimulationSnapshot interfering =
          routers(buildBypassCounterexampleConfigs("500:200 400:100", false, false));
      ConstraintEvaluator interferingEval = new ConstraintEvaluator(interfering);
      assertThat(
          "Interfering 400:100 must break ECMP on R3 (reproducing counterexample)",
          interfering.evaluatePredicate(r3Ecmp),
          is(false));
      boolean allAssumptionsHold =
          r3Contract.getAssumptions().stream().allMatch(interferingEval::evaluate);
      assertThat(
          mode + " A_R3 MUST reject interfering 400:100 state", allAssumptionsHold, is(false));
    }
  }

  @Test
  public void testStaticallyDeadPrefixClauseDoesNotPolluteAssumptionsWithNegativeCommunityGuard()
      throws IOException {
    SpecPredicate r3Ecmp =
        new SpecPredicate(
            SpecPredicate.Type.LOAD_BALANCING,
            "r3",
            P1,
            null,
            2,
            SpecPredicate.SourceLabel.BROKEN_REMOVED);
    SymbolicConstraint r2Has500 =
        new SymbolicConstraint(
            ObservationPoint.bestRoute(VRF, "r2", PrefixTarget.of(P1), RouteField.COMMUNITIES),
            ConstraintOp.CONTAINS,
            ConstraintValue.ofCommunity(COMM_500_200));
    SymbolicConstraint r2Lacks400 =
        new SymbolicConstraint(
            ObservationPoint.bestRoute(VRF, "r2", PrefixTarget.of(P1), RouteField.COMMUNITIES),
            ConstraintOp.NOT_CONTAINS,
            ConstraintValue.ofCommunity(COMM_400_100));

    // Clause 10 has `match ip address prefix-list ONLY_OTHER` (198.51.100.0/24), which statically
    // excludes P1=192.0.2.0/24 regardless of communities. A_R3 must NOT over-constrain 400:100.
    SimulationSnapshot broken = routers(buildBypassCounterexampleConfigs("500:200", true, true));
    StarLoomResult res =
        StarLoomEngine.solvePredicates(
            broken,
            ImmutableList.of(r3Ecmp),
            EngineConfig.builder().setSearchMode(SearchMode.FIRST_OPTIMAL).build());
    assertThat(res.isSolved(), is(true));
    DeviceContract r3c =
        res.getBestSolution().getContracts().get(DeviceContract.contractKey("r3", VRF));
    assertThat(r3c, is(notNullValue()));
    assertThat(r3c.getAssumptions().contains(r2Has500), is(true));
    assertThat(
        "Statically dead prefix-list clause must NOT emit unnecessary NOT_CONTAINS 400:100",
        r3c.getAssumptions().contains(r2Lacks400),
        is(false));
  }

  @Test
  public void testDeniedRouteBypassingPermitCommunityClauseEmitsNegativeGuard() throws IOException {
    // R1 wants ISOLATION from P1. R2->R1 export has:
    //   permit 10: match community 9991 (999:1)
    //   permit 20 (initially leaks P1; StarLoom flips/denies it)
    // After repair, R2->R1 bypasses permit 10 (because R2 lacks 999:1) and hits deny 20.
    // A_R1 must exclude 999:1 on R2 so upstream cannot break isolation by tagging 999:1.
    String r0 =
        "interface GigabitEthernet0/0\n ip address 10.0.1.1 255.255.255.252\n!\n"
            + "interface Loopback0\n ip address 192.0.2.1 255.255.255.0\n!\n"
            + "router bgp 65000\n bgp router-id 9.9.9.9\n"
            + " network 192.0.2.0 mask 255.255.255.0\n"
            + " neighbor 10.0.1.2 remote-as 65002\n!\n";
    String r2 =
        "interface GigabitEthernet0/0\n ip address 10.0.1.2 255.255.255.252\n!\n"
            + "interface GigabitEthernet0/1\n ip address 10.0.2.1 255.255.255.252\n!\n"
            + "ip prefix-list ONLY_P1 permit 192.0.2.0/24\n"
            + "ip community-list standard 9991 permit 999:1\n"
            + "route-map OUT_TO_R1 permit 1\n match community 9991\n!\n"
            + "route-map OUT_TO_R1 permit 20\n match ip address prefix-list ONLY_P1\n!\n"
            + "router bgp 65002\n bgp router-id 2.2.2.2\n"
            + " neighbor 10.0.1.1 remote-as 65000\n"
            + " neighbor 10.0.2.2 remote-as 65001\n"
            + " neighbor 10.0.2.2 route-map OUT_TO_R1 out\n!\n";
    String r1 =
        "interface GigabitEthernet0/0\n ip address 10.0.2.2 255.255.255.252\n!\n"
            + "router bgp 65001\n bgp router-id 1.1.1.1\n"
            + " neighbor 10.0.2.1 remote-as 65002\n!\n";

    SimulationSnapshot broken = routers(ImmutableMap.of("r0", r0, "r2", r2, "r1", r1));
    SpecPredicate iso =
        new SpecPredicate(
            SpecPredicate.Type.ISOLATION,
            "r1",
            P1,
            null,
            null,
            SpecPredicate.SourceLabel.BROKEN_REMOVED);
    SpecPredicate r2Keep =
        new SpecPredicate(
            SpecPredicate.Type.REACHABILITY,
            "r2",
            P1,
            null,
            null,
            SpecPredicate.SourceLabel.INTACT);
    StarLoomEdit flipClause20 =
        new StarLoomEdit(
            StarLoomEdit.Kind.FLIP_RM_CLAUSE,
            "r2",
            "OUT_TO_R1",
            ImmutableMap.of("seq", "20"),
            "Flip permit 20 to deny 20 leaving permit 1 (match community 9991) bypassed");
    ReactiveRepairContributor flipOnly =
        new ReactiveRepairContributor() {
          @Override
          public String getName() {
            return "flip-only";
          }

          @Override
          public void contributeRequest(
              org.batfish.starloom.model.ReactiveMessage.ReactiveQuery query,
              SymbolicConstraint goal,
              Prefix prefix,
              ReactiveContext ctx,
              ReactiveMessenger messenger,
              Map<String, Option> out) {
            ctx.recordOption(
                out,
                new Option(
                    ctx.nextTrialId("flip20"),
                    ImmutableList.of(),
                    ImmutableList.of(goal),
                    ImmutableList.of(flipClause20),
                    ImmutableList.of("r2|route_map|OUT_TO_R1"),
                    ImmutableList.of(),
                    ImmutableList.of()));
          }
        };
    StarLoomResult res =
        StarLoomEngine.solveIntents(
            broken,
            ImmutableList.of(
                NetworkIntent.fromSpecPredicate(iso), NetworkIntent.fromSpecPredicate(r2Keep)),
            EngineConfig.builder()
                .setSearchMode(SearchMode.FIRST_OPTIMAL)
                .setContributors(ImmutableList.of(flipOnly))
                .build());
    assertThat(res.isSolved(), is(true));
    RepairSolution sol = res.getBestSolution();
    assertThat(sol, is(notNullValue()));
    SimulationSnapshot repaired = witness(broken, sol);
    assertThat(
        ContractSynthesizer.verifyContracts(sol.getContracts(), new ConstraintEvaluator(repaired)),
        is(empty()));

    SymbolicConstraint r2Lacks999 =
        new SymbolicConstraint(
            ObservationPoint.bestRoute(VRF, "r2", PrefixTarget.of(P1), RouteField.COMMUNITIES),
            ConstraintOp.NOT_CONTAINS,
            ConstraintValue.ofCommunity(COMM_999_1));
    DeviceContract r1c = sol.getContracts().get(DeviceContract.contractKey("r1", VRF));
    assertThat(r1c, is(notNullValue()));
    assertThat(
        "Isolation contract on r1 must exclude 999:1 on r2; edits="
            + sol.getNormalizedEdits()
            + " r1_assumes="
            + r1c.getAssumptions(),
        r1c.getAssumptions().contains(r2Lacks999),
        is(true));
  }

  @Test
  public void testPerPrefixOverwritePrecisionPreservesSymbolicIbgpMedTransfer() throws IOException {
    // Symmetric 2-RR iBGP diamond inside AS 65000:
    //   isp (AS 65100) --eBGP--> r2 --iBGP--> r1 (RR) --iBGP--> r3
    //                             \---iBGP--> r4 (RR) --iBGP-->/
    // Route-map R2_TO_R1 sets MED=50 ONLY in clause 10 for unrelated prefix Q (198.51.100.0/24),
    // while clause 20 permits P1 (192.0.2.0/24) WITHOUT overwriting MED!
    // Under per-(edge, prefix) matched-clause tracking, r1 and r4 must emit symbolic transfer
    // `r1.MED == r2.MED + 0` and `r4.MED == r2.MED + 0` on P1, and r2 must NOT be pinned to MED=0.
    String isp =
        "interface GigabitEthernet0/0\n ip address 10.0.10.1 255.255.255.252\n!\n"
            + "interface Loopback0\n ip address 192.0.2.1 255.255.255.0\n!\n"
            + "interface Loopback1\n ip address 198.51.100.1 255.255.255.0\n!\n"
            + "router bgp 65100\n bgp router-id 10.10.10.10\n"
            + " network 192.0.2.0 mask 255.255.255.0\n"
            + " network 198.51.100.0 mask 255.255.255.0\n"
            + " neighbor 10.0.10.2 remote-as 65000\n!\n";
    String r2 =
        "interface GigabitEthernet0/0\n ip address 10.0.10.2 255.255.255.252\n!\n"
            + "interface GigabitEthernet0/1\n ip address 10.0.12.2 255.255.255.252\n!\n"
            + "interface GigabitEthernet0/2\n ip address 10.0.24.2 255.255.255.252\n!\n"
            + "ip prefix-list ONLY_Q permit 198.51.100.0/24\n"
            + "route-map R2_TO_R1 permit 10\n"
            + " match ip address prefix-list ONLY_Q\n set metric 50\n!\n"
            + "route-map R2_TO_R1 permit 20\n!\n"
            + "router bgp 65000\n bgp router-id 2.2.2.2\n"
            + " neighbor 10.0.10.1 remote-as 65100\n"
            + " neighbor 10.0.12.1 remote-as 65000\n"
            + " neighbor 10.0.12.1 next-hop-self\n"
            + " neighbor 10.0.12.1 route-map R2_TO_R1 out\n"
            + " neighbor 10.0.24.1 remote-as 65000\n"
            + " neighbor 10.0.24.1 next-hop-self\n!\n"
            + "router ospf 1\n network 10.0.0.0 0.0.255.255 area 0\n!\n";
    String r1 =
        "interface GigabitEthernet0/0\n ip address 10.0.12.1 255.255.255.252\n!\n"
            + "interface GigabitEthernet0/1\n ip address 10.0.13.1 255.255.255.252\n!\n"
            + "ip prefix-list PL_P1 permit 192.0.2.0/24\n"
            + "route-map R1_TO_R3 deny 10\n match ip address prefix-list PL_P1\n!\n"
            + "route-map R1_TO_R3 permit 20\n!\n"
            + "router bgp 65000\n bgp router-id 1.1.1.1\n"
            + " neighbor 10.0.12.2 remote-as 65000\n"
            + " neighbor 10.0.13.2 remote-as 65000\n"
            + " neighbor 10.0.13.2 next-hop-self\n"
            + " neighbor 10.0.13.2 route-reflector-client\n"
            + " neighbor 10.0.13.2 route-map R1_TO_R3 out\n!\n"
            + "router ospf 1\n network 10.0.0.0 0.0.255.255 area 0\n!\n";
    String r4 =
        "interface GigabitEthernet0/0\n ip address 10.0.24.1 255.255.255.252\n!\n"
            + "interface GigabitEthernet0/1\n ip address 10.0.34.1 255.255.255.252\n!\n"
            + "router bgp 65000\n bgp router-id 4.4.4.4\n"
            + " neighbor 10.0.24.2 remote-as 65000\n"
            + " neighbor 10.0.34.2 remote-as 65000\n"
            + " neighbor 10.0.34.2 next-hop-self\n"
            + " neighbor 10.0.34.2 route-reflector-client\n!\n"
            + "router ospf 1\n network 10.0.0.0 0.0.255.255 area 0\n!\n";
    String r3 =
        "interface GigabitEthernet0/0\n ip address 10.0.13.2 255.255.255.252\n!\n"
            + "interface GigabitEthernet0/1\n ip address 10.0.34.2 255.255.255.252\n!\n"
            + "router bgp 65000\n bgp router-id 3.3.3.3\n"
            + " maximum-paths ibgp 4\n"
            + " neighbor 10.0.13.1 remote-as 65000\n"
            + " neighbor 10.0.34.1 remote-as 65000\n!\n"
            + "router ospf 1\n network 10.0.0.0 0.0.255.255 area 0\n!\n";

    SimulationSnapshot broken =
        routers(ImmutableMap.of("isp", isp, "r1", r1, "r2", r2, "r3", r3, "r4", r4));
    SpecPredicate r3Ecmp =
        new SpecPredicate(
            SpecPredicate.Type.LOAD_BALANCING,
            "r3",
            P1,
            null,
            2,
            SpecPredicate.SourceLabel.BROKEN_REMOVED);
    StarLoomResult res =
        StarLoomEngine.solvePredicates(
            broken,
            ImmutableList.of(r3Ecmp),
            EngineConfig.builder().setSearchMode(SearchMode.FIRST_OPTIMAL).build());
    assertThat("iBGP diamond must solve", res.isSolved(), is(true));
    RepairSolution sol = res.getBestSolution();
    assertThat(sol, is(notNullValue()));
    SimulationSnapshot witness = witness(broken, sol);
    assertThat(
        ContractSynthesizer.verifyContracts(sol.getContracts(), new ConstraintEvaluator(witness)),
        is(empty()));

    DeviceContract r1c = sol.getContracts().get(DeviceContract.contractKey("r1", VRF));
    DeviceContract r2c = sol.getContracts().get(DeviceContract.contractKey("r2", VRF));
    assertThat(r1c, is(notNullValue()));
    assertThat(r2c, is(notNullValue()));
    SymbolicConstraint r1MedTransfer =
        new SymbolicConstraint(
            ObservationPoint.bestRoute(VRF, "r1", PrefixTarget.of(P1), RouteField.MED),
            ConstraintOp.EQ,
            ConstraintValue.relativeRef(
                ObservationPoint.bestRoute(VRF, "r2", PrefixTarget.of(P1), RouteField.MED), 0L));
    assertThat(
        "Unrelated Q's set metric 50 must not block symbolic MED transfer on P1",
        r1c.getGuarantees().contains(r1MedTransfer),
        is(true));
    boolean r2PinnedMed =
        r2c.getGuarantees().stream()
            .anyMatch(
                g ->
                    g.getLhs().getField() == RouteField.MED
                        && g.getLhs().getTarget().contains(P1)
                        && g.getRhs().getKind() == ConstraintValue.Kind.LONG);
    assertThat("Shared root r2 must NOT be pinned to constant MED", r2PinnedMed, is(false));
  }

  @Test
  public void testExplicitDenyCommunityGuardBlocksRemovingDenyCommunity() throws IOException {
    // R1 exports P1 to R3 via `deny 10 match community 400100; permit 20`.
    // When R1 carries 400:100, R1->R3 is blocked and R3 stays isolated from P1.
    // Removing 400:100 unblocks R1->R3 and breaks isolation on R3; A_R3 must require 400:100 on R1!
    String isp1With400 =
        "interface GigabitEthernet0/0\n ip address 10.0.10.1 255.255.255.252\n!\n"
            + "interface Loopback0\n ip address 192.0.2.1 255.255.255.0\n!\n"
            + "route-map ISP1_OUT permit 10\n set community 400:100\n!\n"
            + "router bgp 65100\n bgp router-id 10.10.10.10\n"
            + " network 192.0.2.0 mask 255.255.255.0\n"
            + " neighbor 10.0.10.2 remote-as 65001\n"
            + " neighbor 10.0.10.2 send-community\n"
            + " neighbor 10.0.10.2 route-map ISP1_OUT out\n!\n";
    String isp1Without400 =
        "interface GigabitEthernet0/0\n ip address 10.0.10.1 255.255.255.252\n!\n"
            + "interface Loopback0\n ip address 192.0.2.1 255.255.255.0\n!\n"
            + "router bgp 65100\n bgp router-id 10.10.10.10\n"
            + " network 192.0.2.0 mask 255.255.255.0\n"
            + " neighbor 10.0.10.2 remote-as 65001\n!\n";
    String r1Broken =
        "interface GigabitEthernet0/0\n ip address 10.0.10.2 255.255.255.252\n!\n"
            + "interface GigabitEthernet0/1\n ip address 10.0.13.1 255.255.255.252\n!\n"
            + "ip community-list standard 400100 permit 400:100\n"
            + "route-map R1_OUT permit 10\n match community 400100\n!\n"
            + "route-map R1_OUT permit 20\n!\n"
            + "router bgp 65001\n bgp router-id 1.1.1.1\n"
            + " neighbor 10.0.10.1 remote-as 65100\n"
            + " neighbor 10.0.13.2 remote-as 65003\n"
            + " neighbor 10.0.13.2 route-map R1_OUT out\n!\n";
    String r1Fixed =
        "interface GigabitEthernet0/0\n ip address 10.0.10.2 255.255.255.252\n!\n"
            + "interface GigabitEthernet0/1\n ip address 10.0.13.1 255.255.255.252\n!\n"
            + "ip community-list standard 400100 permit 400:100\n"
            + "route-map R1_OUT deny 10\n match community 400100\n!\n"
            + "route-map R1_OUT permit 20\n!\n"
            + "router bgp 65001\n bgp router-id 1.1.1.1\n"
            + " neighbor 10.0.10.1 remote-as 65100\n"
            + " neighbor 10.0.13.2 remote-as 65003\n"
            + " neighbor 10.0.13.2 route-map R1_OUT out\n!\n";
    String r3Cfg =
        "interface GigabitEthernet0/0\n ip address 10.0.13.2 255.255.255.252\n!\n"
            + "router bgp 65003\n bgp router-id 3.3.3.3\n"
            + " neighbor 10.0.13.1 remote-as 65001\n!\n";

    SimulationSnapshot broken =
        routers(ImmutableMap.of("isp1", isp1With400, "r1", r1Broken, "r3", r3Cfg));
    SimulationSnapshot without400 =
        routers(ImmutableMap.of("isp1", isp1Without400, "r1", r1Fixed, "r3", r3Cfg));
    SpecPredicate iso =
        new SpecPredicate(
            SpecPredicate.Type.ISOLATION,
            "r3",
            P1,
            null,
            null,
            SpecPredicate.SourceLabel.BROKEN_REMOVED);
    assertThat(
        "Removing 400:100 must break isolation on r3",
        without400.evaluatePredicate(iso),
        is(false));

    StarLoomEdit flip10 =
        new StarLoomEdit(
            StarLoomEdit.Kind.FLIP_RM_CLAUSE,
            "r1",
            "R1_OUT",
            ImmutableMap.of("seq", "10"),
            "Flip permit 10 (match community 400100) to deny 10");
    ReactiveRepairContributor flipOnly =
        new ReactiveRepairContributor() {
          @Override
          public String getName() {
            return "flip-deny-comm";
          }

          @Override
          public void contributeRequest(
              org.batfish.starloom.model.ReactiveMessage.ReactiveQuery query,
              SymbolicConstraint goal,
              Prefix prefix,
              ReactiveContext ctx,
              ReactiveMessenger messenger,
              Map<String, Option> out) {
            ctx.recordOption(
                out,
                new Option(
                    ctx.nextTrialId("flip10"),
                    ImmutableList.of(),
                    ImmutableList.of(goal),
                    ImmutableList.of(flip10),
                    ImmutableList.of("r1|route_map|R1_OUT"),
                    ImmutableList.of(),
                    ImmutableList.of()));
          }
        };
    SymbolicConstraint r1Has400 =
        new SymbolicConstraint(
            ObservationPoint.bestRoute(VRF, "r1", PrefixTarget.of(P1), RouteField.COMMUNITIES),
            ConstraintOp.CONTAINS,
            ConstraintValue.ofCommunity(COMM_400_100));

    for (SimulationMode mode :
        ImmutableList.of(SimulationMode.SELECTIVE_SYMBOLIC, SimulationMode.CONCRETE)) {
      StarLoomResult res =
          StarLoomEngine.solveIntents(
              broken,
              ImmutableList.of(NetworkIntent.fromSpecPredicate(iso)),
              EngineConfig.builder()
                  .setSearchMode(SearchMode.FIRST_OPTIMAL)
                  .setSimulationMode(mode)
                  .setContributors(ImmutableList.of(flipOnly))
                  .build());
      assertThat(mode + " must solve", res.isSolved(), is(true));
      RepairSolution sol = res.getBestSolution();
      assertThat(sol, is(notNullValue()));
      SimulationSnapshot witness = witness(broken, sol);
      assertThat(
          mode + " verifyContracts",
          ContractSynthesizer.verifyContracts(sol.getContracts(), new ConstraintEvaluator(witness)),
          is(empty()));
      DeviceContract r3c = sol.getContracts().get(DeviceContract.contractKey("r3", VRF));
      assertThat(r3c, is(notNullValue()));
      assertThat(
          mode + " A_r3 must require 400:100 on r1 to keep DENY 10 active",
          r3c.getAssumptions().contains(r1Has400),
          is(true));
      ConstraintEvaluator withoutEval = new ConstraintEvaluator(without400);
      assertThat(
          mode + " A_r3 must reject state where 400:100 was removed",
          r3c.getAssumptions().stream().allMatch(withoutEval::evaluate),
          is(false));
    }
  }
}
