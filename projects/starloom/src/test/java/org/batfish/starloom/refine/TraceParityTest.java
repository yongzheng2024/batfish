package org.batfish.starloom.refine;

import static org.batfish.starloom.fixtures.BgpFixtures.NET;
import static org.batfish.starloom.fixtures.BgpFixtures.ORIGIN;
import static org.batfish.starloom.fixtures.BgpFixtures.P;
import static org.batfish.starloom.fixtures.BgpFixtures.VRF;
import static org.batfish.starloom.fixtures.BgpFixtures.bgp;
import static org.batfish.starloom.fixtures.BgpFixtures.colored;
import static org.batfish.starloom.fixtures.BgpFixtures.network;
import static org.batfish.starloom.fixtures.BgpFixtures.peer;
import static org.batfish.starloom.fixtures.ExpansionFixtures.evaluate;
import static org.batfish.starloom.fixtures.ExpansionFixtures.installed;
import static org.batfish.starloom.fixtures.IosFixtures.link;
import static org.batfish.starloom.fixtures.RouteGoals.absent;
import static org.batfish.starloom.fixtures.RouteGoals.ecmp;
import static org.batfish.starloom.fixtures.RouteGoals.edit;
import static org.batfish.starloom.fixtures.RouteGoals.intent;
import static org.batfish.starloom.fixtures.RouteGoals.key;
import static org.batfish.starloom.fixtures.RouteGoals.num;
import static org.batfish.starloom.fixtures.RouteGoals.present;
import static org.batfish.starloom.model.SymbolicConstraint.ConstraintOp.EQ;
import static org.batfish.starloom.model.SymbolicConstraint.RouteField.AS_PATH_LEN;
import static org.batfish.starloom.model.SymbolicConstraint.RouteField.LOCAL_PREF;
import static org.batfish.starloom.refine.ContractFixtures.relation;
import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertNotNull;
import static org.junit.Assert.assertTrue;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableMap;
import com.google.common.collect.ImmutableSet;
import java.io.IOException;
import java.util.ArrayList;
import java.util.List;
import java.util.Map;
import java.util.Set;
import org.batfish.datamodel.CommunityList;
import org.batfish.datamodel.Ip;
import org.batfish.datamodel.bgp.community.StandardCommunity;
import org.batfish.starloom.model.DeviceContract;
import org.batfish.starloom.model.NetworkIntent;
import org.batfish.starloom.model.StarLoomEdit;
import org.batfish.starloom.model.StarLoomEdit.Kind;
import org.batfish.starloom.model.SymbolicConstraint;
import org.batfish.starloom.model.SymbolicConstraint.RouteField;
import org.batfish.starloom.reactive.ConstraintEvaluator;
import org.batfish.starloom.reactive.SelectiveSymbolicBackend;
import org.batfish.starloom.reactive.SimulationBackend.EvaluationOutcome;
import org.batfish.starloom.refine.BidirectionalContractRefiner.RefinementResult;
import org.batfish.starloom.sim.BatfishSimulationAdapter.SimulationSnapshot;
import org.batfish.starloom.sim.PolicySliceInspector;
import org.batfish.starloom.sym.SelectiveSymbolicSimulator;
import org.batfish.starloom.sym.SelectiveSymbolicSimulator.SymbolicSimulationResult;
import org.batfish.starloom.sym.SymbolicRepairPlan;
import org.junit.Test;

/** Concrete and symbolic trace agreement on absent routes, communities and transfers. */
public final class TraceParityTest {
  // Path A and Path B. Change only providers, then check the consumer assumptions.

  // Both paths receive the same converged network and the same previously violated goals.
  private static Map<String, DeviceContract> proof(
      SimulationSnapshot snap, List<NetworkIntent> goals, boolean symbolic) {
    PolicySliceInspector inspector = new PolicySliceInspector(snap);
    if (symbolic) {
      SymbolicSimulationResult result =
          SelectiveSymbolicSimulator.simulate(
              snap,
              inspector,
              SymbolicRepairPlan.builder().addTargetPrefix(P).build(),
              goals,
              goals);
      assertTrue("Path B: " + result.getConflicts(), result.isFeasible());
      return result.getContracts();
    }
    RefinementResult result =
        BidirectionalContractRefiner.refine(
            ConcreteTraceAdapter.fromConcreteSnapshot(
                snap, inspector, goals, goals, ImmutableList.of(), ImmutableList.of()));
    assertTrue("Path A: " + result.conflicts, result.conflicts.isEmpty());
    return result.contracts;
  }

  // Only the provider changes. A contract that still accepts it cannot ensure the goal.
  private static void checkGuard(
      SimulationSnapshot original, SimulationSnapshot altered, SymbolicConstraint goal) {
    ConstraintEvaluator before = new ConstraintEvaluator(original);
    ConstraintEvaluator after = new ConstraintEvaluator(altered);
    assertTrue("Concrete baseline must meet " + goal, before.evaluate(goal));
    assertFalse("Concrete counterfactual must break " + goal, after.evaluate(goal));
    List<String> missing = new ArrayList<>();
    for (boolean symbolic : new boolean[] {false, true}) {
      Map<String, DeviceContract> contracts =
          proof(original, ImmutableList.of(intent(goal)), symbolic);
      DeviceContract consumer = contracts.get(key("r1"));
      assertNotNull(consumer);
      Set<SymbolicConstraint> guards = consumer.getAssumptions();
      assertTrue(
          "Assumptions must hold on the original witness: " + guards, before.evaluateAll(guards));
      if (after.evaluateAll(guards)) {
        missing.add((symbolic ? "B " : "A ") + guards);
      }
    }
    assertTrue(
        "Changed provider invalidates " + goal + " but satisfies " + missing, missing.isEmpty());
  }

  @Test
  public void testAbsentProviderGuardBothPaths() throws IOException {
    SimulationSnapshot original =
        network(
            link(0, "10.0.12.1", "") + bgp(1, 101) + peer("10.0.12.2", 102, ""),
            link(0, "10.0.12.2", "") + bgp(2, 102) + peer("10.0.12.1", 101, ""));
    SimulationSnapshot advertised =
        network(
            link(0, "10.0.12.1", "") + bgp(1, 101) + peer("10.0.12.2", 102, ""),
            link(0, "10.0.12.2", "") + ORIGIN + bgp(2, 102) + NET + peer("10.0.12.1", 101, ""));
    checkGuard(original, advertised, absent());
  }

  @Test
  public void testBypassedLiteralGuardBothPaths() throws IOException {
    String list = "standard COLOR permit 101:7";
    checkGuard(colored(list, "102:1"), colored(list, "102:1 101:7"), present("r1", P));
  }

  @Test
  public void testDeniedLiteralGuardBothPaths() throws IOException {
    String list = "standard COLOR permit 101:7";
    checkGuard(colored(list, "101:7"), colored(list, "102:1"), absent());
  }

  @Test
  public void testDenyConjunctionNeedsBothCommunities() throws IOException {
    // Use the parsed list as the oracle. Evaluating either community alone cannot match it.
    SimulationSnapshot base = colored("standard COLOR permit 101:1 101:2", "101:1 101:2");
    CommunityList list = base.getConfigurations().get("r1").getCommunityLists().get("COLOR");
    PolicySliceInspector.ClauseTrace tr =
        new PolicySliceInspector(base).getImportTrace("r1", "r2", P);
    assertNotNull(tr);
    StandardCommunity red = StandardCommunity.of(101, 1);
    StandardCommunity blue = StandardCommunity.of(101, 2);
    assertEquals(ImmutableSet.of(red, blue), tr.inputRoute.getStandardCommunities());
    assertTrue(list.matchCommunities(null, ImmutableSet.of(red, blue)));
    assertFalse(list.matchCommunities(null, ImmutableSet.of(red)));
    assertFalse(list.matchCommunities(null, ImmutableSet.of(blue)));
    // A change to the unreachable permit 20 must not override the explicit deny 10.
    List<StarLoomEdit> edits =
        ImmutableList.of(
            edit(
                Kind.SET_RM_ATTRIBUTE,
                "r1",
                "INBOUND",
                ImmutableMap.of("seq", "20", "attribute", "localPref", "value", "150")));
    EvaluationOutcome result =
        evaluate(
            new SelectiveSymbolicBackend(false),
            base,
            edits,
            ImmutableList.of(intent(num("r1", LOCAL_PREF, EQ, 150))));
    assertEquals(
        "Both the inspector and the edited policy must evaluate COLOR on the full set",
        ImmutableList.of(false, false),
        ImmutableList.of(tr.accepted, result.isSatisfied()));
  }

  @Test
  public void testShadowedCommunityLineDoesNotConstrainProvider() throws IOException {
    String list = "standard COLOR deny 101:1\nip community-list standard COLOR permit 101:1";
    SimulationSnapshot original = colored(list, "102:1");
    SimulationSnapshot changed = colored(list, "102:1 101:1");
    SymbolicConstraint goal = present("r1", P);
    ConstraintEvaluator after = new ConstraintEvaluator(changed);
    assertTrue(new ConstraintEvaluator(original).evaluate(goal));
    assertTrue(after.evaluate(goal));
    for (boolean symbolic : new boolean[] {false, true}) {
      DeviceContract receiver =
          proof(original, ImmutableList.of(intent(goal)), symbolic).get(key("r1"));
      assertTrue(
          "First-match deny in COLOR makes 101:1 harmless",
          after.evaluateAll(receiver.getAssumptions()));
    }
  }

  @Test
  public void testBypassedRegexGuardBothPaths() throws IOException {
    String list = "expanded COLOR permit ^101:.*$";
    checkGuard(colored(list, "102:1"), colored(list, "101:7"), present("r1", P));
  }

  @Test
  public void testOneMatchingPrefixListKeepsCommunityGuard() throws IOException {
    String list = "standard COLOR permit 101:7";
    String either = " match ip address prefix-list ONE TWO\n";
    checkGuard(
        colored(list, "102:1", either), colored(list, "102:1 101:7", either), present("r1", P));
  }

  @Test
  public void testConjunctiveListExcludesMissingMember() throws IOException {
    SimulationSnapshot base = colored("standard COLOR permit 101:1 101:2", "101:1");
    CommunityList list = base.getConfigurations().get("r1").getCommunityLists().get("COLOR");
    StandardCommunity red = StandardCommunity.of(101, 1);
    StandardCommunity blue = StandardCommunity.of(101, 2);
    assertTrue(list.matchCommunities(null, ImmutableSet.of(red, blue)));
    assertFalse(list.matchCommunities(null, ImmutableSet.of(red)));
    assertEquals(
        ImmutableSet.of(blue),
        CommunityPathConditionExtractor.extractTriggeringCommunitiesToExclude(
            list, ImmutableSet.of(red), ImmutableSet.of()));
  }

  private static SimulationSnapshot thirdPartySender(String colors) throws IOException {
    String ospf = " ip ospf 1 area 0\n";
    return network(
        link(0, "10.0.12.1", ospf)
            + "router ospf 1\n router-id 1.1.1.1\n!\n"
            + "ip community-list standard STOP permit 101:7\n"
            + "route-map INBOUND deny 10\n match community STOP\n!\n"
            + "route-map INBOUND permit 20\n!\n"
            + bgp(1, 101)
            + peer("10.0.12.2", 101, "INBOUND in"),
        link(0, "10.0.12.2", ospf)
            + link(1, "10.0.23.1", ospf)
            + "router ospf 1\n router-id 2.2.2.2\n!\n"
            + "route-map DYE permit 10\n set community "
            + colors
            + "\n!\n"
            + bgp(2, 101)
            + peer("10.0.12.1", 101, "")
            + " neighbor 10.0.12.1 send-community\n"
            + peer("10.0.23.2", 103, "DYE in"),
        link(0, "10.0.23.2", "") + ORIGIN + bgp(3, 103) + NET + peer("10.0.23.1", 101, ""));
  }

  @Test
  public void testGuardTracksAdvertiserWithThirdPartyNextHop() throws IOException {
    SimulationSnapshot original = thirdPartySender("102:1");
    assertEquals(Ip.parse("10.0.23.2"), installed(original, P).getNextHopIp());
    assertTrue(
        new PolicySliceInspector(original).getImportedRoutes(VRF, "r1", P).containsKey("r2"));
    checkGuard(original, thirdPartySender("102:1 101:7"), present("r1", P));
  }

  private static SimulationSnapshot ibgpImport(boolean overwrite, int upstreamLp, int upstreamMed)
      throws IOException {
    String policy = overwrite ? " set local-preference 150\n set metric 37\n" : "";
    return network(
        link(0, "10.0.12.1", "")
            + "route-map INBOUND permit 10\n"
            + policy
            + "!\n"
            + bgp(1, 101)
            + peer("10.0.12.2", 101, "INBOUND in"),
        link(0, "10.0.12.2", "")
            + link(1, "10.0.23.1", "")
            + "route-map UP permit 10\n set local-preference "
            + upstreamLp
            + "\n set metric "
            + upstreamMed
            + "\n!\n"
            + bgp(2, 101)
            + peer("10.0.12.1", 101, "")
            + " neighbor 10.0.12.1 next-hop-self\n"
            + peer("10.0.23.2", 103, "UP in"),
        link(0, "10.0.23.2", "") + ORIGIN + bgp(3, 103) + NET + peer("10.0.23.1", 101, ""));
  }

  @Test
  public void testIbgpOverwriteCutsUnaryTransferBothPaths() throws IOException {
    SimulationSnapshot base = ibgpImport(true, 150, 37);
    SimulationSnapshot changed = ibgpImport(true, 180, 42);
    List<NetworkIntent> goals =
        ImmutableList.of(
            intent(num("r1", LOCAL_PREF, EQ, 150)), intent(num("r1", RouteField.MED, EQ, 37)));
    ConstraintEvaluator after = new ConstraintEvaluator(changed);
    assertTrue(after.evaluate(num("r2", LOCAL_PREF, EQ, 180)));
    assertTrue(after.evaluate(num("r2", RouteField.MED, EQ, 42)));
    assertTrue(goals.stream().allMatch(after::evaluateIntent));
    for (boolean symbolic : new boolean[] {false, true}) {
      DeviceContract receiver = proof(base, goals, symbolic).get(key("r1"));
      assertTrue(
          "Overwritten attributes should not constrain r2: " + receiver.getAssumptions(),
          after.evaluateAll(receiver.getAssumptions()));
    }
  }

  @Test
  public void testIbgpWithoutOverwritePreservesUpstreamGuards() throws IOException {
    SimulationSnapshot base = ibgpImport(false, 150, 37);
    checkGuard(base, ibgpImport(false, 180, 37), num("r1", LOCAL_PREF, EQ, 150));
    checkGuard(base, ibgpImport(false, 150, 42), num("r1", RouteField.MED, EQ, 37));
  }

  private static String border(int id, int asn, String upstream, String changes) {
    return link(0, "10.0.1" + id + ".2", "")
        + link(1, "10.0." + upstream + ".1", "")
        + "route-map FROM_ORIGIN permit 10\n"
        + changes
        + "!\n"
        + bgp(id, asn)
        + peer("10.0.1" + id + ".1", 101, "")
        + " neighbor 10.0.1"
        + id
        + ".1 next-hop-self\n"
        + peer("10.0." + upstream + ".2", 103, "FROM_ORIGIN in");
  }

  private static SimulationSnapshot ibgpFork(String fixed, String changes) throws IOException {
    // r1 overwrites the attribute from r2 only. Both providers move by the same amount.
    return network(
        link(0, "10.0.12.1", "")
            + link(1, "10.0.14.1", "")
            + "route-map PIN permit 10\n"
            + fixed
            + "!\n"
            + bgp(1, 101)
            + " maximum-paths ibgp 2\n"
            + peer("10.0.12.2", 101, "PIN in")
            + peer("10.0.14.2", 101, ""),
        border(2, 101, "23", changes),
        link(0, "10.0.23.2", "") + ORIGIN + bgp(3, 103) + NET + peer("10.0.23.1", 101, ""),
        border(4, 101, "45", changes),
        link(0, "10.0.45.2", "")
            + ORIGIN.replace("192.0.2.1 ", "192.0.2.2 ")
            + bgp(5, 103)
            + NET
            + peer("10.0.45.1", 101, ""));
  }

  @Test
  public void testIbgpEcmpLocalPrefOverwriteGuard() throws IOException {
    String fixed = " set local-preference 150\n";
    checkGuard(ibgpFork(fixed, fixed), ibgpFork(fixed, " set local-preference 180\n"), ecmp());
  }

  @Test
  public void testIbgpEcmpMedOverwriteGuard() throws IOException {
    String fixed = " set metric 37\n";
    checkGuard(ibgpFork(fixed, fixed), ibgpFork(fixed, " set metric 42\n"), ecmp());
  }

  @Test
  public void testMultiHopRelationalParity() throws IOException {
    // r1 ECMP via r2->r3->r6 and r4->r5->r6. Each side adds one AS at each hop.
    SimulationSnapshot base =
        network(
            link(0, "10.0.12.1", "")
                + link(1, "10.0.14.1", "")
                + bgp(1, 101)
                + " maximum-paths 2\n"
                + peer("10.0.12.2", 102, "")
                + peer("10.0.14.2", 102, ""),
            border(2, 102, "23", ""),
            link(0, "10.0.23.2", "")
                + link(1, "10.0.36.1", "")
                + bgp(3, 103)
                + peer("10.0.23.1", 102, "")
                + peer("10.0.36.2", 106, ""),
            border(4, 102, "45", ""),
            link(0, "10.0.45.2", "")
                + link(1, "10.0.56.1", "")
                + bgp(5, 103)
                + peer("10.0.45.1", 102, "")
                + peer("10.0.56.2", 106, ""),
            link(0, "10.0.36.2", "")
                + link(1, "10.0.56.2", "")
                + ORIGIN
                + bgp(6, 106)
                + NET
                + peer("10.0.36.1", 103, "")
                + peer("10.0.56.1", 103, ""));
    ConstraintEvaluator check = new ConstraintEvaluator(base);
    assertTrue(check.evaluate(ecmp()));
    for (boolean symbolic : new boolean[] {false, true}) {
      Map<String, DeviceContract> parts = proof(base, ImmutableList.of(intent(ecmp())), symbolic);
      Set<SymbolicConstraint> need = parts.get(key("r1")).getAssumptions();
      assertTrue(need.toString(), need.contains(relation("r4", AS_PATH_LEN, EQ, "r2", 0)));
      for (String[] pair : new String[][] {{"r2", "r3"}, {"r4", "r5"}}) {
        Set<SymbolicConstraint> facts = parts.get(key(pair[0])).getGuarantees();
        assertTrue(
            facts.toString(), facts.contains(relation(pair[0], AS_PATH_LEN, EQ, pair[1], 1)));
      }
      for (DeviceContract part : parts.values()) {
        assertTrue(part.getContractKey(), check.evaluateAll(part.getAssumptions()));
        assertTrue(part.getContractKey(), check.evaluateAll(part.getGuarantees()));
      }
    }
  }
}
