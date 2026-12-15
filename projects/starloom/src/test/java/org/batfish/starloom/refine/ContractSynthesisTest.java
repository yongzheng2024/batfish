package org.batfish.starloom.refine;

import static org.batfish.starloom.fixtures.ConcreteReplay.replay;
import static org.batfish.starloom.fixtures.ConcreteReplay.witness;
import static org.batfish.starloom.fixtures.IosFixtures.communityPeer;
import static org.batfish.starloom.fixtures.IosFixtures.link;
import static org.batfish.starloom.fixtures.IosFixtures.routers;
import static org.batfish.starloom.fixtures.SearchFixtures.BLUE;
import static org.batfish.starloom.fixtures.SearchFixtures.Contributor;
import static org.batfish.starloom.fixtures.SearchFixtures.DEFAULT;
import static org.batfish.starloom.fixtures.SearchFixtures.NETWORKS;
import static org.batfish.starloom.fixtures.SearchFixtures.ORIGIN;
import static org.batfish.starloom.fixtures.SearchFixtures.P;
import static org.batfish.starloom.fixtures.SearchFixtures.Q;
import static org.batfish.starloom.fixtures.SearchFixtures.T;
import static org.batfish.starloom.fixtures.SearchFixtures.bgp;
import static org.batfish.starloom.fixtures.SearchFixtures.community;
import static org.batfish.starloom.fixtures.SearchFixtures.communityChain;
import static org.batfish.starloom.fixtures.SearchFixtures.config;
import static org.batfish.starloom.fixtures.SearchFixtures.denied;
import static org.batfish.starloom.fixtures.SearchFixtures.intent;
import static org.batfish.starloom.fixtures.SearchFixtures.option;
import static org.batfish.starloom.fixtures.SearchFixtures.policyPair;
import static org.batfish.starloom.fixtures.SearchFixtures.present;
import static org.batfish.starloom.fixtures.SearchFixtures.route;
import static org.batfish.starloom.fixtures.SearchFixtures.solve;
import static org.batfish.starloom.fixtures.SearchFixtures.spec;
import static org.batfish.starloom.fixtures.SearchFixtures.synth;
import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertNotNull;
import static org.junit.Assert.assertTrue;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableMap;
import com.google.common.collect.ImmutableSet;
import java.io.IOException;
import java.util.ArrayList;
import java.util.HashSet;
import java.util.List;
import java.util.Set;
import org.batfish.datamodel.RoutingProtocol;
import org.batfish.datamodel.bgp.community.StandardCommunity;
import org.batfish.starloom.model.DeviceContract;
import org.batfish.starloom.model.NetworkIntent;
import org.batfish.starloom.model.PrefixTarget;
import org.batfish.starloom.model.ReactiveMessage.Option;
import org.batfish.starloom.model.SpecPredicate;
import org.batfish.starloom.model.StarLoomEdit;
import org.batfish.starloom.model.StarLoomEdit.Kind;
import org.batfish.starloom.model.SymbolicConstraint;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintOp;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintValue;
import org.batfish.starloom.model.SymbolicConstraint.ObservationPoint;
import org.batfish.starloom.model.SymbolicConstraint.RouteField;
import org.batfish.starloom.reactive.ConstraintEvaluator;
import org.batfish.starloom.reactive.ContractSynthesizer.SynthesisResult;
import org.batfish.starloom.reactive.ReactiveContext;
import org.batfish.starloom.reactive.StarLoomEngine.EngineConfig;
import org.batfish.starloom.reactive.StarLoomEngine.RepairSolution;
import org.batfish.starloom.reactive.StarLoomEngine.StarLoomResult;
import org.batfish.starloom.sim.BatfishSimulationAdapter.SimulationSnapshot;
import org.batfish.starloom.sim.PolicySliceInspector;
import org.batfish.starloom.sim.PolicySliceInspector.ClauseTrace;
import org.junit.Test;

/** Contract footprints, community traces and conditional transfer guarantees. */
public final class ContractSynthesisTest {
  private SimulationSnapshot chain(boolean originate) throws IOException {
    return routers(
        link(0, "10.0.12.1") + bgp(1) + communityPeer("10.0.12.2", 2),
        link(0, "10.0.12.2")
            + link(1, "10.0.23.1")
            + bgp(2)
            + communityPeer("10.0.12.1", 1)
            + communityPeer("10.0.23.2", 3),
        link(0, "10.0.23.2")
            + ORIGIN
            + bgp(3)
            + communityPeer("10.0.23.1", 2)
            + (originate ? NETWORKS : ""));
  }

  @Test
  public void testRecursiveRequestUsesActualConsumingNeighbor() throws IOException {
    NetworkIntent reach = spec(SpecPredicate.Type.REACHABILITY, "r1", P);
    StarLoomResult result = solve(chain(false), EngineConfig.builder(), reach);
    assertEquals(4, result.getBestCost());
    RepairSolution sol = result.getBestSolution();
    assertTrue(sol.isContractsWitnessed());
    assertEquals(
        ImmutableSet.of("r3"), sol.getContracts().get("r2|default").getReferencedNeighbors());
    assertEquals(
        "r1 has only one neighbor",
        ImmutableSet.of("r2"),
        sol.getContracts().get("r1|default").getReferencedNeighbors());
  }

  @Test
  public void testOriginationRecordsBothMetadataAndConcreteWrite() throws IOException {
    RepairSolution sol =
        solve(chain(false), EngineConfig.builder(), spec(SpecPredicate.Type.REACHABILITY, "r1", P))
            .getBestSolution();
    assertNotNull(sol);
    DeviceContract origin = sol.getContracts().get("r3|default");
    String bgp = ReactiveContext.objectId("r3", "bgp", DEFAULT);
    assertTrue(
        sol.getDerivationSteps().stream()
            .anyMatch(s -> s.getOption().getWrittenObjects().contains(bgp)));
    assertTrue(
        "The winning contributor explicitly recorded " + bgp,
        origin.getRepairedObjects().contains(bgp));
  }

  @Test
  public void testConvergedDownstreamAssumptionIsDiscarded() throws IOException {
    SimulationSnapshot snap = chain(true);
    SymbolicConstraint goal = present("r2", P);
    SynthesisResult syn =
        synth(
            snap,
            intent(goal),
            ImmutableList.of(),
            option(
                ImmutableList.of(present("r1", P)), goal, ImmutableList.of(), ImmutableSet.of()));
    assertEquals(
        ImmutableSet.of("r3"), syn.getContracts().get("r2|default").getReferencedNeighbors());
    assertTrue(syn.isAllWitnessed());
  }

  private void assertCommunityDependency(String vrf, boolean onImport) throws IOException {
    String list = "ip community-list standard REQUIRED permit 3:10\n";
    SimulationSnapshot snap = communityChain(vrf, onImport, list, "");
    SymbolicConstraint goal = present("r1", vrf, P, true);
    ConstraintEvaluator eval = new ConstraintEvaluator(snap);
    assertTrue("The route passed the configured filter", eval.evaluate(goal));
    NetworkIntent reach = intent(goal);
    Option trace =
        option(
            ImmutableList.of(present("r2", vrf, P, true)),
            goal,
            ImmutableList.of(),
            ImmutableSet.of());
    SynthesisResult syn = synth(snap, reach, ImmutableList.of(), trace);
    DeviceContract consumer = syn.getContracts().get(DeviceContract.contractKey("r1", vrf));
    SymbolicConstraint needed = community("r2", vrf, P, "3:10");
    assertTrue(eval.evaluate(needed));
    assertTrue(
        "Admission needs the provider's tag: " + consumer.getAssumptions(),
        consumer.getAssumptions().contains(needed));
  }

  @Test
  public void testMatchedImportAndExportCommunities() throws IOException {
    assertCommunityDependency(DEFAULT, true);
    assertCommunityDependency(DEFAULT, false);
  }

  @Test
  public void testMultiCommunityTraceAgreesWithOnlyClauseGuard() throws IOException {
    SimulationSnapshot snap =
        communityChain(DEFAULT, true, "ip community-list standard REQUIRED permit 3:10 3:20\n", "");
    ClauseTrace trace = new PolicySliceInspector(snap).getImportTrace("r1", "r2", P);
    assertNotNull(trace);
    assertEquals(
        ImmutableSet.of(StandardCommunity.parse("3:10"), StandardCommunity.parse("3:20")),
        trace.inputRoute.getStandardCommunities());
    assertEquals(1, trace.checkedCommunityLists.size());
    assertEquals(
        "A single permit clause with just one condition must agree with its trace",
        new ConstraintEvaluator(snap).evaluate(present("r1", P)),
        trace.checkedCommunityLists.get(0).matched);
  }

  @Test
  public void testNonDefaultVrfCommunityDependency() throws IOException {
    assertCommunityDependency(BLUE, true);
  }

  @Test
  public void testExportRetagDoesNotRequireWireTagInProvidersRib() throws IOException {
    SimulationSnapshot snap =
        communityChain(
            DEFAULT,
            true,
            "ip community-list standard REQUIRED permit 2:99\n",
            "route-map RETAG permit 10\n set community 2:99\n!\n");
    ConstraintEvaluator eval = new ConstraintEvaluator(snap);
    assertTrue(eval.evaluate(community("r1", DEFAULT, P, "2:99")));
    assertFalse(eval.evaluate(community("r1", DEFAULT, P, "3:10")));
    SymbolicConstraint goal = present("r1", P);
    SynthesisResult syn =
        synth(
            snap,
            intent(goal),
            ImmutableList.of(),
            option(
                ImmutableList.of(present("r2", P)), goal, ImmutableList.of(), ImmutableSet.of()));
    assertTrue(syn.isAllWitnessed());
    assertFalse(
        syn.getContracts()
            .get("r1|default")
            .getAssumptions()
            .contains(community("r2", DEFAULT, P, "2:99")));
  }

  private SimulationSnapshot attributeChain(int localPref) throws IOException {
    return routers(
        link(0, "10.0.12.1") + bgp(1) + communityPeer("10.0.12.2", 2),
        link(0, "10.0.12.2")
            + link(1, "10.0.23.1")
            + "route-map CONSTANT permit 10\n set local-preference 200\n set metric 11\n!\n"
            + bgp(2)
            + communityPeer("10.0.12.1", 1)
            + communityPeer("10.0.23.2", 3)
            + " neighbor 10.0.23.2 route-map CONSTANT in\n",
        link(0, "10.0.23.2")
            + link(1, "10.0.34.1")
            + "route-map UP permit 10\n set local-preference "
            + localPref
            + "\n set metric "
            + (localPref - 100)
            + "\n!\n"
            + bgp(3)
            + communityPeer("10.0.23.1", 2)
            + communityPeer("10.0.34.2", 4)
            + " neighbor 10.0.34.2 route-map UP in\n",
        link(0, "10.0.34.2") + ORIGIN + bgp(4) + NETWORKS + communityPeer("10.0.34.1", 3));
  }

  @Test
  public void testNumericTransferGuaranteesHoldUnderTheirDeclaredAssumptions() throws IOException {
    SimulationSnapshot initial = attributeChain(100);
    ConstraintEvaluator base = new ConstraintEvaluator(initial);
    List<SymbolicConstraint> prerequisites = new ArrayList<>();
    for (RouteField f :
        ImmutableList.of(
            RouteField.AS_PATH_LEN, RouteField.LOCAL_PREF, RouteField.MED, RouteField.METRIC)) {
      ObservationPoint pt = ObservationPoint.bestRoute("r2", PrefixTarget.of(P), f);
      prerequisites.add(
          new SymbolicConstraint(
              pt, ConstraintOp.EQ, ConstraintValue.ofLong(base.readNumericField(pt, P))));
    }
    SymbolicConstraint goal = present("r1", P);
    DeviceContract c =
        synth(
                initial,
                intent(goal),
                ImmutableList.of(),
                option(prerequisites, goal, ImmutableList.of(), ImmutableSet.of()))
            .getContracts()
            .get("r2|default");
    assertTrue(base.evaluateAll(c.getGuarantees()));
    ConstraintEvaluator changed = new ConstraintEvaluator(attributeChain(140));
    assertTrue("r2's environment still satisfies A_r2", changed.evaluateAll(c.getAssumptions()));
    List<SymbolicConstraint> broken = new ArrayList<>();
    for (SymbolicConstraint g : c.getGuarantees()) {
      if (!changed.evaluate(g)) {
        broken.add(g);
      }
    }
    assertTrue("Unchanged r2 violates these transfers: " + broken, broken.isEmpty());
  }

  @Test
  public void testNoopBaselineContractHasNoRepairFootprint() throws IOException {
    NetworkIntent reach = spec(SpecPredicate.Type.REACHABILITY, "r1", P);
    StarLoomResult result = solve(chain(true), EngineConfig.builder(), reach);
    assertEquals(ImmutableList.of(reach), result.getInitiallyIntactIntents());
    assertTrue(result.getInitiallyViolatedIntents().isEmpty());
    assertEquals(0, result.getBestCost());
    assertTrue(result.getBestSolution().isContractsWitnessed());
    assertTrue(
        result.getBestSolution().getContracts().values().stream()
            .allMatch(c -> !c.isModified() && c.getRepairPrefixes().isEmpty()));
  }

  @Test
  public void testOspfMetricClosureAtConnectedOrigin() throws IOException {
    String ospf = " ip ospf 1 area 0\n";
    String a = link(0, "10.0.12.1").replace("!\n", ospf + "!\n");
    String b = (link(0, "10.0.12.2") + link(1, "10.0.23.1")).replace("!\n", ospf + "!\n");
    String c =
        link(0, "10.0.23.2").replace("!\n", ospf + "!\n")
            + "interface GigabitEthernet0/1\n ip address 192.0.2.1 255.255.255.0\n"
            + ospf;
    SimulationSnapshot snap =
        routers(
            a + "router ospf 1\n router-id 1.1.1.1\n",
            b + "router ospf 1\n router-id 2.2.2.2\n",
            c + "!\nrouter ospf 1\n router-id 3.3.3.3\n");
    ConstraintEvaluator ev = new ConstraintEvaluator(snap);
    ObservationPoint r2Metric =
        ObservationPoint.bestRoute("r2", PrefixTarget.of(P), RouteField.METRIC);
    SymbolicConstraint metric =
        new SymbolicConstraint(
            r2Metric, ConstraintOp.EQ, ConstraintValue.ofLong(ev.readNumericField(r2Metric, P)));
    SymbolicConstraint goal = present("r1", P);
    SynthesisResult syn =
        synth(
            snap,
            intent(goal),
            ImmutableList.of(),
            option(ImmutableSet.of(metric), goal, ImmutableList.of(), ImmutableSet.of()));
    assertTrue(syn.getWitnessErrors().toString(), syn.isAllWitnessed());
    assertTrue(
        syn.getContracts().get("r2|default").getGuarantees().stream()
            .anyMatch(
                g ->
                    g.getLhs().equals(r2Metric)
                        && g.getRhs().getKind() == ConstraintValue.Kind.RELATIVE_REF
                        && "r3".equals(g.getRhs().getRefPoint().getDevice())));
    assertTrue(
        syn.getContracts().get("r3|default").getGuarantees().stream()
            .anyMatch(g -> RoutingProtocol.CONNECTED == g.getRhs().getProtocolValue()));
  }

  @Test
  public void testLegacyWriteMetadataUsesTheWrittenVrfsContract() throws IOException {
    String tenant =
        "ip vrf BLUE\n"
            + " rd 10:1\n"
            + "!\n"
            + "interface Loopback9\n"
            + " ip vrf forwarding BLUE\n"
            + " ip address 10.99.0.1 255.255.255.0\n"
            + "!\n";
    SimulationSnapshot snap = routers(tenant, ORIGIN);
    NetworkIntent local = intent(present("r1", BLUE, T, true));
    SymbolicConstraint remote = present("r2", T);
    Contributor contributor =
        (query, goal, p, ctx, messenger, out) ->
            ctx.recordOption(
                out,
                option(
                    ImmutableSet.of(remote),
                    goal,
                    ImmutableList.of(route("r1", BLUE, T, 1, 1), route("r2", DEFAULT, T, 1, 1)),
                    ImmutableSet.of("r2:static:default")));
    RepairSolution solution =
        solve(
                snap,
                config(contributor)
                    .setIntentEvaluator(
                        (i, snapshot, eval) -> eval.evaluateIntent(i) && eval.evaluate(remote)),
                local)
            .getBestSolution();
    assertNotNull(solution);
    assertTrue(solution.getContracts().get("r2|default").isModified());
    DeviceContract phantom = solution.getContracts().get("r2|BLUE");
    assertFalse(
        "r2 has no BLUE VRF and its only write targets default",
        phantom != null && phantom.isModified());
  }

  @Test
  public void testAbsentTransitRouteRequiresUpstreamGuard() throws IOException {
    // Under the 2-stage BEST_ROUTE + FORWARDING boundary, r3 is a genuine transit/silent peer
    // whose main-RIB BEST_ROUTE for P is absent when quiet and becomes present when originated.
    SimulationSnapshot quiet =
        routers(
            link(0, "10.0.12.1") + bgp(1) + communityPeer("10.0.12.2", 2),
            link(0, "10.0.12.2")
                + link(1, "10.0.23.1")
                + bgp(2)
                + communityPeer("10.0.12.1", 1)
                + communityPeer("10.0.23.2", 3),
            link(0, "10.0.23.2") + bgp(3) + communityPeer("10.0.23.1", 2));
    NetworkIntent isolation = spec(SpecPredicate.Type.ISOLATION, "r1", P);
    SymbolicConstraint absent = present("r2", P, false);
    DeviceContract provider =
        synth(
                quiet,
                isolation,
                ImmutableList.of(),
                option(
                    ImmutableSet.of(absent),
                    isolation.getGoalConstraints().first(),
                    ImmutableList.of(),
                    ImmutableSet.of()))
            .getContracts()
            .get("r2|default");
    assertTrue(provider.getGuarantees().contains(absent));
    // Now r3 acquires and advertises P while r2 keeps identical interfaces, sessions, and policies.
    ConstraintEvaluator advertised = new ConstraintEvaluator(chain(true));
    assertFalse(advertised.evaluate(absent));
    assertFalse(
        "r2 now violates G_r2, so the changed upstream BEST_ROUTE must violate A_r2",
        advertised.evaluateAll(provider.getAssumptions()));
  }

  @Test
  public void testSharedPrefixListRecordsIntactSibling() throws IOException {
    SimulationSnapshot snap =
        denied(
            "ip prefix-list ALLOWED permit 198.51.100.0/24\n"
                + "route-map FILTER permit 10\n match ip address prefix-list ALLOWED\n!\n");
    NetworkIntent reach = spec(SpecPredicate.Type.REACHABILITY, "r1", P);
    NetworkIntent keep = spec(SpecPredicate.Type.REACHABILITY, "r1", Q);
    StarLoomEdit extend =
        new StarLoomEdit(
            Kind.ADD_PREFIX_LIST_ENTRY,
            "r2",
            "ALLOWED",
            ImmutableMap.of("action", "PERMIT", "prefix", P.toString()),
            "extend shared list");
    SimulationSnapshot repaired = replay(snap, ImmutableList.of(extend));
    assertTrue(new ConstraintEvaluator(repaired).evaluateIntent(reach));
    DeviceContract owner =
        synth(
                repaired,
                reach,
                ImmutableList.of(extend),
                option(
                    ImmutableSet.of(present("r2", P)),
                    reach.getGoalConstraints().first(),
                    ImmutableList.of(extend),
                    ImmutableSet.of()),
                keep)
            .getContracts()
            .get("r2|default");
    assertTrue(
        owner
            .getRepairedObjects()
            .contains(ReactiveContext.objectId("r2", "prefix_list", "ALLOWED")));
    assertTrue(owner.getProtectedPrefixes().contains(Q));
    assertFalse(owner.getRepairPrefixes().contains(Q));
  }

  @Test
  public void testExportRetagSliceBoundaryPreservesBestRouteAssumptions() throws IOException {
    // Under the 2-stage BEST_ROUTE + FORWARDING (SpecLens) boundary, r2->r1 export policy RETAG
    // belongs to Slice(r1), while A_{r1} constrains r2's BEST_ROUTE. Removing P from r2's RIB
    // (without touching Slice(r1)) must therefore invalidate A_{r1}.
    String require = "ip community-list standard REQUIRED permit 2:99\n";
    SimulationSnapshot tagged =
        communityChain(
            DEFAULT, true, require, "route-map RETAG permit 10\n set community 2:99\n!\n");
    SymbolicConstraint goal = present("r1", P);
    SynthesisResult syn =
        synth(
            tagged,
            intent(goal),
            ImmutableList.of(),
            option(ImmutableSet.of(present("r2", P)), goal, ImmutableList.of(), ImmutableSet.of()));
    assertTrue(syn.isAllWitnessed());
    assertTrue(new ConstraintEvaluator(tagged).evaluate(goal));
    // Upstream r3 stops advertising P so r2 loses BEST_ROUTE while Slice(r1) stays unchanged.
    ConstraintEvaluator missingUpstream =
        new ConstraintEvaluator(
            routers(
                link(0, "10.0.12.1")
                    + require
                    + "route-map REQUIRE permit 10\n match community REQUIRED\n!\n"
                    + bgp(1)
                    + communityPeer("10.0.12.2", 2)
                    + " neighbor 10.0.12.2 route-map REQUIRE in\n",
                link(0, "10.0.12.2")
                    + "route-map RETAG permit 10\n set community 2:99\n!\n"
                    + bgp(2)
                    + communityPeer("10.0.12.1", 1)
                    + " neighbor 10.0.12.1 route-map RETAG out\n"));
    DeviceContract receiver = syn.getContracts().get("r1|default");
    assertFalse(missingUpstream.evaluate(goal));
    assertFalse(
        "Losing r2's BEST_ROUTE must invalidate A_r1",
        missingUpstream.evaluateAll(receiver.getAssumptions()));
  }

  @Test
  public void testImportAndExportAlternativesKeepSeparateContractFootprints() throws IOException {
    SimulationSnapshot snap =
        policyPair(
            "route-map IN permit 10\n!\n",
            "route-map OUT permit 10\n!\n",
            " neighbor 10.0.12.2 route-map IN in\n",
            " neighbor 10.0.12.1 route-map OUT out\n",
            false);
    StarLoomResult result =
        solve(
            snap,
            EngineConfig.builder().setMaxCost(1),
            intent(community("r1", DEFAULT, P, "2:99")));
    assertEquals(1, result.getBestCost());
    Set<String> owners = new HashSet<>();
    for (RepairSolution solution : result.getSolutions()) {
      assertEquals(1, solution.getNormalizedEdits().size());
      String owner = solution.getNormalizedEdits().get(0).getDevice();
      owners.add(owner);
      Set<String> modified = new HashSet<>();
      for (DeviceContract c : solution.getContracts().values()) {
        if (c.isModified()) {
          modified.add(c.getDevice());
        }
      }
      assertEquals(ImmutableSet.of(owner), modified);
      assertTrue(
          new ConstraintEvaluator(witness(snap, solution))
              .evaluate(community("r1", DEFAULT, P, "2:99")));
    }
    assertEquals(ImmutableSet.of("r1", "r2"), owners);
  }
}
