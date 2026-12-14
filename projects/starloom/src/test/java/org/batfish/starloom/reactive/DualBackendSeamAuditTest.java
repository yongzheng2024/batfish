package org.batfish.starloom.reactive;

import static org.batfish.starloom.reactive.SimulationBackend.SimulationMode.CONCRETE;
import static org.batfish.starloom.reactive.SimulationBackend.SimulationMode.SELECTIVE_SYMBOLIC;
import static org.batfish.starloom.reactive.SimulationBackend.SimulationMode.SYMBOLIC_THEN_CONCRETE;
import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertNotNull;
import static org.junit.Assert.assertNull;
import static org.junit.Assert.assertSame;
import static org.junit.Assert.assertTrue;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableMap;
import java.io.IOException;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.List;
import java.util.Map;
import org.batfish.datamodel.Configuration;
import org.batfish.datamodel.ExprAclLine;
import org.batfish.datamodel.LineAction;
import org.batfish.datamodel.Prefix;
import org.batfish.datamodel.RoutingProtocol;
import org.batfish.starloom.edit.BatfishConfigEditor;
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
import org.batfish.starloom.reactive.SimulationBackend.EvaluationOutcome;
import org.batfish.starloom.reactive.SimulationBackend.ExpansionState;
import org.batfish.starloom.reactive.SimulationBackend.SimulationMode;
import org.batfish.starloom.reactive.StarLoomEngine.EngineConfig;
import org.batfish.starloom.reactive.StarLoomEngine.RepairSolution;
import org.batfish.starloom.reactive.StarLoomEngine.SearchMode;
import org.batfish.starloom.reactive.StarLoomEngine.StarLoomResult;
import org.batfish.starloom.reactive.StarLoomEngine.TerminationReason;
import org.batfish.starloom.reactive.TriggerLocalizer.IntentEvaluator;
import org.batfish.starloom.sim.BatfishSimulationAdapter;
import org.batfish.starloom.sim.BatfishSimulationAdapter.SimulationSnapshot;
import org.batfish.starloom.sim.PolicySliceInspector;
import org.batfish.starloom.sym.SymbolicRepairPlan;
import org.batfish.starloom.sym.SymbolicRouteState;
import org.junit.Rule;
import org.junit.Test;
import org.junit.rules.TemporaryFolder;

/** Cross-checks normalized reactive repairs and search accounting against Batfish witnesses. */
public final class DualBackendSeamAuditTest {
  private static final String VRF = Configuration.DEFAULT_VRF_NAME;
  private static final Prefix P = Prefix.parse("192.0.2.0/24");
  private static final String PORT = "GigabitEthernet0/0";
  private static final String LAN =
      "interface " + PORT + "\n ip address 10.0.0.1 255.255.255.0\n!\n";
  private static final String IMPORT_DENY = " neighbor 10.0.0.2 route-map INBOUND in\n";
  private static final String EXPORT_DENY = " neighbor 10.0.0.1 route-map OUTBOUND out\n";
  private static final NetworkIntent PRESENT = presence(VRF, true);
  private static final NetworkIntent ABSENT = presence(VRF, false);

  @Rule public TemporaryFolder _folder = new TemporaryFolder();

  private SimulationSnapshot simulate(String... routers) throws IOException {
    Path dir = _folder.newFolder().toPath();
    for (int i = 0; i < routers.length; i++) {
      String host = "r" + (i + 1);
      String text = "hostname " + host + "\n!\n" + routers[i] + "\n!\n";
      Files.write(dir.resolve(host + ".cfg"), text.getBytes(StandardCharsets.UTF_8));
    }
    return BatfishSimulationAdapter.simulateFromConfigsDir(dir);
  }

  private SimulationSnapshot peers(String inbound, String outbound, String receiverAcl)
      throws IOException {
    return simulate(
        LAN
            + receiverAcl
            + "route-map INBOUND deny 10\n!\n"
            + "router bgp 65001\n bgp router-id 1.1.1.1\n neighbor 10.0.0.2 remote-as 65002\n"
            + inbound,
        "interface GigabitEthernet0/0\n ip address 10.0.0.2 255.255.255.0\n!\n"
            + "interface Loopback0\n ip address 192.0.2.1 255.255.255.0\n!\n"
            + "ip prefix-list DEST permit 192.0.2.0/24\n"
            + "route-map OUTBOUND deny 10\n match ip address prefix-list DEST\n!\n"
            + "router bgp 65002\n bgp router-id 2.2.2.2\n neighbor 10.0.0.1 remote-as 65001\n"
            + " network 192.0.2.0 mask 255.255.255.0\n"
            + outbound);
  }

  private static NetworkIntent route(String vrf, RouteField field, ConstraintValue value) {
    PrefixTarget target = PrefixTarget.of(P);
    SymbolicConstraint goal =
        new SymbolicConstraint(
            ObservationPoint.bestRoute(vrf, "r1", target, field), ConstraintOp.EQ, value);
    return NetworkIntent.ofConstraints(
        goal.canonicalKey(), "route", "r1", vrf, target, ImmutableList.of(goal));
  }

  private static NetworkIntent presence(String vrf, boolean present) {
    return route(vrf, RouteField.PRESENT, ConstraintValue.ofBool(present));
  }

  private static NetworkIntent distance(int admin) {
    return route(VRF, RouteField.ADMIN_DISTANCE, ConstraintValue.ofLong(admin));
  }

  private static StarLoomEdit edit(Kind kind, String device, String target, String... pairs) {
    ImmutableMap.Builder<String, String> params = ImmutableMap.builder();
    for (int i = 0; i < pairs.length; i += 2) {
      params.put(pairs[i], pairs[i + 1]);
    }
    return new StarLoomEdit(kind, device, target, params.build(), kind + " on " + device);
  }

  private static StarLoomEdit viaPeer(int cost, int admin) {
    return new StarLoomEdit(
        Kind.ADD_STATIC_ROUTE,
        "r1",
        P.toString(),
        cost,
        ImmutableMap.of(
            "prefix", P.toString(), "nextHopIp", "10.0.0.2", "admin", Integer.toString(admin)),
        "Route via r2");
  }

  private static StarLoomEdit detachImport() {
    return edit(Kind.DETACH_PEER_POLICY, "r1", "r2", "peerDevice", "r2", "direction", "import");
  }

  private static StarLoomEdit detachExport() {
    return edit(Kind.DETACH_PEER_POLICY, "r2", "r1", "peerDevice", "r1", "direction", "export");
  }

  /** Only option generation is controlled. Both backends run their real simulations. */
  private interface Contributor extends ReactiveRepairContributor {
    @Override
    default String getName() {
      return "audit";
    }
  }

  private static void offer(
      ReactiveContext ctx,
      Map<String, Option> out,
      SymbolicConstraint goal,
      StarLoomEdit... edits) {
    ctx.recordOption(
        out,
        new Option(
            ctx.nextTrialId("repair"),
            ImmutableList.of(),
            ImmutableList.of(goal),
            ImmutableList.copyOf(edits),
            ImmutableList.of(),
            ImmutableList.of(),
            ImmutableList.of()));
  }

  private static EngineConfig.Builder search(Contributor contributor) {
    return EngineConfig.builder().setContributors(ImmutableList.of(contributor));
  }

  private static EngineConfig.Builder alternatives(StarLoomEdit... choices) {
    return search(
        (query, goal, prefix, ctx, messenger, out) -> {
          for (StarLoomEdit choice : choices) {
            offer(ctx, out, goal, choice);
          }
        });
  }

  private static StarLoomResult solve(
      SimulationSnapshot base, NetworkIntent intent, EngineConfig.Builder config)
      throws IOException {
    return StarLoomEngine.solveIntents(base, ImmutableList.of(intent), config.build());
  }

  private static EvaluationOutcome evaluate(
      SimulationBackend backend, SimulationSnapshot base, NetworkIntent intent, StarLoomEdit edit)
      throws IOException {
    List<NetworkIntent> intents = ImmutableList.of(intent);
    return backend.evaluate(
        base,
        new PolicySliceInspector(base),
        intents,
        intents,
        ImmutableList.of(edit),
        ImmutableList.of(),
        IntentEvaluator.DEFAULT);
  }

  private static void assertRuns(StarLoomResult result, int bundles, int symbolic, int concrete) {
    String mode = result.getSimulationMode().name();
    assertEquals(mode + " evaluated bundles", bundles, result.getSimulationsRun());
    assertEquals(mode + " symbolic passes", symbolic, result.getSymbolicSimulationsRun());
    assertEquals(mode + " Batfish passes", concrete, result.getConcreteSimulationsRun());
  }

  private static String verdict(StarLoomResult result) {
    return result.getSimulationMode()
        + " "
        + result.getTerminationReason()
        + ", cost="
        + result.getBestCost()
        + ", proven optimal="
        + result.isProvenOptimalInSearchSpace()
        + ", symbolic="
        + result.getSymbolicSimulationsRun()
        + ", concrete="
        + result.getConcreteSimulationsRun();
  }

  private SimulationSnapshot floatingStatic() throws IOException {
    SimulationSnapshot base =
        simulate(
            LAN
                + "ip route 192.0.2.0 255.255.255.0 10.0.0.2 10\n"
                + "ip route 192.0.2.0 255.255.255.0 10.0.0.3 200\n");
    assertEquals(2, base.getConfigurations().get("r1").getDefaultVrf().getStaticRoutes().size());
    assertTrue(new ConstraintEvaluator(base).evaluateIntent(distance(10)));
    return base;
  }

  @Test
  public void testHybridExpansionReusesRejectedWitness() throws IOException {
    SimulationSnapshot base = floatingStatic();
    StarLoomEdit removePrimary =
        edit(Kind.DELETE_STATIC_ROUTE, "r1", P.toString(), "prefix", P.toString(), "admin", "10");
    SimulationBackend backend = SimulationBackend.forMode(SYMBOLIC_THEN_CONCRETE);
    EvaluationOutcome result = evaluate(backend, base, ABSENT, removePrimary);
    assertFalse(result.isInfeasibleEdit());
    assertTrue(result.ranSymbolicSimulation());
    assertFalse("The floating route becomes active", result.isSatisfied());
    assertFalse(result.isContractsWitnessed());
    assertTrue(result.getContracts().isEmpty());
    assertFalse(result.getContractWitnessErrors().isEmpty());

    // A more precise symbolic screen could detect the backup before the witness phase.
    assertEquals(result.getSymbolicResult().isFeasible(), result.ranConcreteSimulation());
    ExpansionState state =
        backend.prepareExpansion(
            base,
            ImmutableList.of(ABSENT),
            ImmutableList.of(removePrimary),
            result,
            IntentEvaluator.DEFAULT);
    assertNotNull(state);
    assertFalse(state.ranConcreteSimulation());
    if (result.ranConcreteSimulation()) {
      assertSame(result.getConcreteSnapshot(), state.getSnapshot());
      assertSame(result.getConcreteInspector(), state.getInspector());
      assertSame(result.getConcreteLocalization(), state.getLocalization());
    } else {
      assertTrue(state.getSnapshot().isSymbolicOverlay());
    }
    assertEquals(ImmutableList.of(ABSENT), state.getLocalization().getViolatedIntents());
    assertTrue(new ConstraintEvaluator(state.getSnapshot()).evaluateIntent(distance(200)));
  }

  private static EngineConfig.Builder withdrawals() {
    return EngineConfig.builder()
        .setContributors(ImmutableList.of(new StaticRouteRepairContributor()))
        .setSearchMode(SearchMode.ALL_OPTIMAL)
        .setMaxDepth(2);
  }

  @Test
  public void testHybridExpandsBothOrdersAndEvaluatesTheirUnionOnce() throws IOException {
    SimulationSnapshot base = floatingStatic();
    EngineConfig.Builder hybrid = withdrawals().setSimulationMode(SYMBOLIC_THEN_CONCRETE);
    StarLoomResult cut = solve(base, ABSENT, hybrid.setMaxSimulations(2));
    assertFalse(cut.isSolved());
    assertFalse(cut.isProvenOptimalInSearchSpace());
    assertEquals(TerminationReason.MAX_SIMULATIONS_REACHED, cut.getTerminationReason());
    assertRuns(cut, 2, 2, 0);

    // Removing either route alone leaves one violation. Both orders lead to the same diff; only the
    // final symbolically satisfied union triggers 1 concrete Batfish witness pass.
    StarLoomResult full = solve(base, ABSENT, hybrid.setMaxSimulations(3));
    assertRuns(full, 3, 3, 1);
    assertEquals(1, full.getSolutions().size());
    assertEquals(4, full.getBestCost());
    assertTrue(full.isProvenOptimalInSearchSpace());
    RepairSolution solution = full.getBestSolution();
    assertEquals(2, solution.getDerivationSteps().get(1).getRound());
    assertEquals(2, solution.getNormalizedEdits().size());
    assertTrue(new ConstraintEvaluator(solution.getRepairedSnapshot()).evaluateIntent(ABSENT));
    assertTrue(new ConstraintEvaluator(base).evaluateIntent(distance(10)));
  }

  @Test
  public void testSelectiveWithdrawalMustNotEraseUnmatchedBackup() throws IOException {
    SimulationSnapshot base = floatingStatic();
    StarLoomResult concrete = solve(base, ABSENT, withdrawals().setSimulationMode(CONCRETE));
    assertRuns(concrete, 3, 0, 3);
    assertEquals(4, concrete.getBestCost());
    StarLoomResult symbolic = solve(base, ABSENT, withdrawals());
    assertEquals(
        "Both next hops must be withdrawn. " + verdict(symbolic),
        concrete.getBestCost(),
        symbolic.getBestCost());
    assertEquals(
        concrete.getBestSolution().getBundleKey(), symbolic.getBestSolution().getBundleKey());
  }

  private static void assertRejected(SimulationSnapshot base, StarLoomEdit... invalid)
      throws IOException {
    List<String> errors = new ArrayList<>();
    for (StarLoomEdit candidate : invalid) {
      for (SimulationMode mode : SimulationMode.values()) {
        EvaluationOutcome outcome =
            evaluate(SimulationBackend.forMode(mode), base, PRESENT, candidate);
        String label = mode + " " + candidate.canonicalKey();
        if (outcome.isSatisfied()) {
          errors.add(label + " accepted as a repair");
        } else if (outcome.ranAnySimulation()) {
          errors.add(label + " simulated");
        } else if (!outcome.isInfeasibleEdit()) {
          errors.add(label + " missing infeasible flag");
        }
      }
    }
    assertEquals("Invalid edits must be rejected before simulation", ImmutableList.of(), errors);
  }

  @Test
  public void testOspfCostBoundsAndStrictPassiveParsing() throws IOException {
    SimulationSnapshot base =
        simulate(LAN + "router ospf 1\n router-id 1.1.1.1\n network 10.0.0.0 0.0.0.255 area 0\n");
    // Confirm that the interface is editable at both legal endpoints.
    for (String cost : ImmutableList.of("1", "65535")) {
      StarLoomEdit legal = edit(Kind.SET_OSPF_COST, "r1", PORT, "cost", cost);
      assertEquals(
          Integer.valueOf(cost),
          BatfishConfigEditor.applyEdits(
                  base.getConfigurations(), base.getLayer3Topology(), ImmutableList.of(legal))
              .get("r1")
              .getAllInterfaces()
              .get(PORT)
              .getOspfSettings()
              .getCost());
    }
    assertRejected(
        base,
        edit(Kind.SET_OSPF_COST, "r1", PORT, "cost", "0"),
        edit(Kind.SET_OSPF_COST, "r1", PORT, "cost", "70000"),
        edit(Kind.SET_OSPF_COST, "r1", PORT, "cost", "bad"),
        edit(Kind.SET_OSPF_COST, "r1", PORT),
        edit(Kind.SET_OSPF_PASSIVE, "r1", PORT, "passive", "tru"));
  }

  @Test
  public void testMissingTargetsAndInvalidPolicyAndStaticParameters() throws IOException {
    SimulationSnapshot base =
        peers(IMPORT_DENY, "", "ip access-list extended EDGE\n permit ip any any\n!\n");
    // ADD_PREFIX_LIST_ENTRY can create a list. Its length range must still be legal.
    StarLoomEdit create =
        edit(Kind.ADD_PREFIX_LIST_ENTRY, "r1", "NEW", "prefix", P.toString(), "le", "32");
    assertTrue(
        BatfishConfigEditor.applyEdits(
                base.getConfigurations(), base.getLayer3Topology(), ImmutableList.of(create))
            .get("r1")
            .getRouteFilterLists()
            .get("NEW")
            .permits(P));
    assertRejected(
        base,
        edit(Kind.FLIP_RM_CLAUSE, "r1", "MISSING", "seq", "10"),
        edit(Kind.FLIP_RM_CLAUSE, "r1", "INBOUND", "seq", "20"),
        edit(Kind.FLIP_ACL_LINE, "r1", "MISSING", "index", "0"),
        edit(Kind.DELETE_ACL_LINE, "r1", "EDGE", "index", "1"),
        edit(Kind.ADD_PREFIX_LIST_ENTRY, "r1", "NEW", "prefix", P.toString(), "le", "33"),
        edit(Kind.DETACH_PEER_POLICY, "r1", "r2", "peerDevice", "r2", "direction", "sideways"),
        edit(Kind.ADD_STATIC_ROUTE, "r1", P.toString(), "prefix", P.toString()),
        edit(Kind.ADD_STATIC_ROUTE, "r1", P.toString(), "discard", "true"));
  }

  @Test
  public void testInapplicableSiblingCannotSpendTheOnlySimulation() throws IOException {
    SimulationSnapshot base = simulate(LAN);
    StarLoomEdit invalid = edit(Kind.FLIP_ACL_LINE, "r1", "MISSING", "index", "0");
    StarLoomEdit valid = viaPeer(4, 120);
    List<String> lost = new ArrayList<>();
    for (SimulationMode mode : SimulationMode.values()) {
      StarLoomResult result =
          solve(
              base,
              PRESENT,
              alternatives(invalid, valid)
                  .setSimulationMode(mode)
                  .setMaxDepth(1)
                  .setMaxSimulations(1));
      if (!result.isSolved()) {
        lost.add(verdict(result));
        continue;
      }
      assertEquals(ImmutableList.of(valid), result.getBestSolution().getNormalizedEdits());
      assertRuns(result, 1, mode == CONCRETE ? 0 : 1, mode == SELECTIVE_SYMBOLIC ? 0 : 1);
      assertTrue(result.isProvenOptimalInSearchSpace());
    }
    assertEquals("The valid route must still be evaluated", ImmutableList.of(), lost);
  }

  @Test
  public void testMalformedLengthCannotAbortDispatchBeforeSiblingEvaluation() throws IOException {
    SimulationSnapshot base = simulate(LAN);
    StarLoomEdit malformed =
        edit(Kind.ADD_PREFIX_LIST_ENTRY, "r1", "DEST", "prefix", P.toString(), "ge", "oops");
    StarLoomEdit valid = viaPeer(4, 20);
    StarLoomResult result =
        solve(base, PRESENT, alternatives(malformed, valid).setMaxDepth(1).setMaxSimulations(1));
    assertEquals(4, result.getBestCost());
    assertRuns(result, 1, 1, 0);
    assertEquals(ImmutableList.of(valid), result.getBestSolution().getNormalizedEdits());
  }

  private static SymbolicRouteState checkSingleRepair(
      SimulationSnapshot base, NetworkIntent intent, StarLoomEdit edit) throws IOException {
    assertFalse(new ConstraintEvaluator(base).evaluateIntent(intent));
    StarLoomResult concrete =
        solve(base, intent, alternatives(edit).setSimulationMode(CONCRETE).setMaxDepth(1));
    assertRuns(concrete, 1, 0, 1);
    assertEquals(edit.getCost(), concrete.getBestCost());
    RepairSolution witness = concrete.getBestSolution();
    assertTrue(new ConstraintEvaluator(witness.getRepairedSnapshot()).evaluateIntent(intent));

    StarLoomResult symbolic = solve(base, intent, alternatives(edit).setMaxDepth(1));
    assertEquals(SELECTIVE_SYMBOLIC, symbolic.getSimulationMode());
    assertRuns(symbolic, 1, 1, 0);
    assertEquals(concrete.getBestCost(), symbolic.getBestCost());
    RepairSolution solution = symbolic.getBestSolution();
    assertEquals(witness.getBundleKey(), solution.getBundleKey());
    assertNull(solution.getRepairedSnapshot());
    assertTrue(solution.getSymbolicResult().isFeasible());
    assertTrue(solution.isContractsWitnessed());
    assertTrue(solution.getContractWitnessErrors().isEmpty());
    assertTrue(solution.isDependencyGraphAcyclic());
    assertTrue(ContractSynthesizer.verifyDependencyGraphAcyclic(solution.getContracts()).isEmpty());
    assertFalse(new ConstraintEvaluator(base).evaluateIntent(intent));
    return solution
        .getSymbolicResult()
        .getConvergedRoutes()
        .get(SymbolicRepairPlan.nodeKey("r1", VRF, P));
  }

  private static void checkDetach(SimulationSnapshot base, StarLoomEdit detach) throws IOException {
    NetworkIntent bgp =
        route(VRF, RouteField.PROTOCOL, ConstraintValue.ofProtocol(RoutingProtocol.BGP));
    SymbolicRouteState learned = checkSingleRepair(base, bgp, detach);
    assertNotNull(learned);
    assertEquals(RoutingProtocol.BGP, learned.getProtocol());
    assertEquals("r2", learned.getNextHopPeer());
    assertEquals(1L, learned.getAsPathLen().getConstant());
  }

  @Test
  public void testDetachExportRestoresAdvertisement() throws IOException {
    checkDetach(peers("", EXPORT_DENY, ""), detachExport());
  }

  @Test
  public void testDetachImportRestoresAcceptance() throws IOException {
    checkDetach(peers(IMPORT_DENY, "", ""), detachImport());
  }

  @Test
  public void testAdminSelectsNewStaticOverFloatingRoute() throws IOException {
    SimulationSnapshot base = simulate(LAN + "ip route 192.0.2.0 255.255.255.0 10.0.0.3 200\n");
    assertTrue(new ConstraintEvaluator(base).evaluateIntent(distance(200)));
    SymbolicRouteState winner = checkSingleRepair(base, distance(137), viaPeer(4, 137));
    assertEquals(RoutingProtocol.STATIC, winner.getProtocol());
    assertEquals(137L, winner.getAdminDistance().getConstant());
    assertTrue(new ConstraintEvaluator(base).evaluateIntent(distance(200)));
  }

  @Test
  public void testRepeatedAclFlipAndClauseInsertionApplyOnceAcrossRounds() throws IOException {
    String acl =
        "ip access-list extended EDGE\n deny ip any 192.0.2.0 0.0.0.255\n permit ip any any\n!\n"
            + "interface "
            + PORT
            + "\n ip access-group EDGE out\n!\n";
    SimulationSnapshot base = peers(IMPORT_DENY, EXPORT_DENY, acl);
    NetworkIntent reach =
        NetworkIntent.fromSpecPredicate(
            new SpecPredicate(
                SpecPredicate.Type.REACHABILITY,
                "r1",
                P,
                null,
                null,
                SpecPredicate.SourceLabel.BROKEN_REMOVED));
    StarLoomEdit flip = edit(Kind.FLIP_ACL_LINE, "r1", "EDGE", "index", "0");
    StarLoomEdit permit =
        edit(
            Kind.ADD_RM_CLAUSE,
            "r2",
            "OUTBOUND",
            "seq",
            "5",
            "action",
            "PERMIT",
            "matchPrefixLists",
            "DEST");
    Contributor rounds =
        (query, goal, prefix, ctx, messenger, out) -> {
          Configuration r1 = ctx.getSnapshot().getConfigurations().get("r1");
          ExprAclLine first = (ExprAclLine) r1.getIpAccessLists().get("EDGE").getLines().get(0);
          if (first.getAction() == LineAction.DENY) {
            offer(ctx, out, goal, flip, permit);
          } else {
            // The second proposal repeats both edits and also removes the remaining import deny.
            offer(ctx, out, goal, flip, permit, detachImport());
          }
        };
    StarLoomResult concrete = solve(base, reach, search(rounds).setSimulationMode(CONCRETE));
    assertRuns(concrete, 2, 0, 2);
    assertEquals(6, concrete.getBestCost());
    assertTrue(
        concrete
            .getBestSolution()
            .getRepairedSnapshot()
            .evaluatePredicate(reach.getSourcePredicate()));
    StarLoomResult symbolic =
        solve(base, reach, search(rounds).setMaxSimulations(2).setMaxDepth(2));
    assertRuns(symbolic, 2, 2, 0);
    assertEquals(6, symbolic.getBestCost());
    RepairSolution solution = symbolic.getBestSolution();
    assertEquals(concrete.getBestSolution().getBundleKey(), solution.getBundleKey());
    assertEquals(2, solution.getDerivationSteps().size());
    assertEquals(3, solution.getNormalizedEdits().size());

    SymbolicRepairPlan plan =
        SymbolicRepairPlan.fromReactivePlan(
            base,
            new PolicySliceInspector(base),
            symbolic.getInitiallyViolatedIntents(),
            ImmutableList.of(),
            solution.getDerivationSteps(),
            solution.getNormalizedEdits());
    assertEquals(1, plan.getAclLineEdits("r1", "EDGE").size());
    assertEquals(1, plan.getInsertedClauses("r2", "OUTBOUND").size());
    assertEquals(5, plan.getInsertedClauses("r2", "OUTBOUND").get(0).seq);
  }

  /** Two filters block the same route. Static bypasses are more expensive than fixing both. */
  private static EngineConfig.Builder cascade() {
    return search(
            (query, goal, prefix, ctx, messenger, out) -> {
              if (ctx.getInspector()
                      .getPeerConfig("r1", "r2")
                      .getIpv4UnicastAddressFamily()
                      .getImportPolicy()
                  != null) {
                offer(ctx, out, goal, detachImport());
                offer(ctx, out, goal, viaPeer(6, 100));
                offer(ctx, out, goal, viaPeer(7, 150));
              } else {
                offer(ctx, out, goal, detachExport());
                offer(ctx, out, goal, edit(Kind.FLIP_RM_CLAUSE, "r2", "OUTBOUND", "seq", "10"));
              }
            })
        .setMaxDepth(2)
        .setSearchMode(SearchMode.ALL_OPTIMAL);
  }

  @Test
  public void testTruncatedCascadeCannotProveExpensiveFallbackOptimal() throws IOException {
    SimulationSnapshot base = peers(IMPORT_DENY, EXPORT_DENY, "");
    StarLoomResult shallow = solve(base, PRESENT, cascade().setMaxDepth(1).setMaxSimulations(2));
    assertRuns(shallow, 2, 2, 0);
    assertEquals(6, shallow.getBestCost());
    assertFalse(shallow.isProvenOptimalInSearchSpace());

    StarLoomResult cut = solve(base, PRESENT, cascade().setMaxSimulations(1));
    assertRuns(cut, 1, 1, 0);
    assertFalse(cut.isSolved());
    assertFalse(cut.isProvenOptimalInSearchSpace());
    assertEquals(TerminationReason.MAX_SIMULATIONS_REACHED, cut.getTerminationReason());

    StarLoomResult cheaper = solve(base, PRESENT, cascade().setSimulationMode(CONCRETE));
    assertEquals(4, cheaper.getBestCost());
    assertRuns(cheaper, 3, 0, 3);
  }

  @Test
  public void testAllOptimalAndSlackAfterLazyConcreteExpansion() throws IOException {
    SimulationSnapshot base = peers(IMPORT_DENY, EXPORT_DENY, "");
    StarLoomResult optimal = solve(base, PRESENT, cascade().setMaxSimulations(3));
    assertRuns(optimal, 3, 3, 0);
    assertEquals(TerminationReason.OPTIMAL_EXHAUSTED, optimal.getTerminationReason());
    assertTrue(optimal.isProvenOptimalInSearchSpace());
    assertEquals(2, optimal.getSolutions().size());
    for (RepairSolution repair : optimal.getSolutions()) {
      assertEquals(4, repair.getTotalCost());
      assertEquals(2, repair.getDerivationSteps().get(1).getRound());
      assertNull(repair.getRepairedSnapshot());
    }

    StarLoomResult slack =
        solve(
            base,
            PRESENT,
            cascade()
                .setSearchMode(SearchMode.WITH_COST_SLACK)
                .setCostSlack(2)
                .setMaxSimulations(4));
    assertRuns(slack, 4, 4, 0);
    assertEquals(TerminationReason.SLACK_EXHAUSTED, slack.getTerminationReason());
    assertEquals(3, slack.getSolutions().size());
    assertEquals(6, slack.getSolutions().get(2).getTotalCost());
    assertTrue(slack.isProvenOptimalInSearchSpace());
    for (int i = 0; i < 2; i++) {
      assertEquals(
          optimal.getSolutions().get(i).getBundleKey(), slack.getSolutions().get(i).getBundleKey());
    }
  }

  @Test
  public void testCustomEvaluatorVetoAndAlreadySatisfiedReplayAcrossModes() throws IOException {
    SimulationSnapshot base = simulate(LAN);
    NetworkIntent preferred = distance(137);
    IntentEvaluator requireDistance =
        (intent, snapshot, evaluator) ->
            evaluator.evaluateIntent(intent) && evaluator.evaluateIntent(preferred);
    for (SimulationMode mode : SimulationMode.values()) {
      EngineConfig.Builder config =
          alternatives(viaPeer(4, 1), viaPeer(5, 137))
              .setSimulationMode(mode)
              .setIntentEvaluator(requireDistance)
              .setMaxSimulations(2);
      StarLoomResult result = solve(base, PRESENT, config);
      assertRuns(result, 2, 0, 2);
      assertEquals(5, result.getBestCost());
      assertNull(result.getBestSolution().getSymbolicResult());
      SimulationSnapshot fixed = result.getBestSolution().getRepairedSnapshot();
      assertTrue(new ConstraintEvaluator(fixed).evaluateIntent(preferred));

      StarLoomResult noop = solve(fixed, PRESENT, config);
      assertEquals(TerminationReason.ALREADY_SATISFIED, noop.getTerminationReason());
      assertRuns(noop, 0, 0, 0);
      assertEquals(0, noop.getBestCost());
      assertTrue(noop.isProvenOptimalInSearchSpace());
      assertTrue(noop.getBestSolution().getNormalizedEdits().isEmpty());
      assertSame(fixed, noop.getBestSolution().getRepairedSnapshot());
      assertTrue(new ConstraintEvaluator(base).evaluateIntent(ABSENT));
    }
  }

  @Test
  public void testImplicitStaticVrfCannotFollowBlueIntent() throws IOException {
    SimulationSnapshot base =
        simulate(
            "ip vrf BLUE\n rd 65001:1\n!\n"
                + LAN
                + "interface Loopback9\n"
                + " ip vrf forwarding BLUE\n"
                + " ip address 10.9.0.1 255.255.255.0\n");
    NetworkIntent blue = presence("BLUE", true);
    StarLoomEdit implicit =
        edit(Kind.ADD_STATIC_ROUTE, "r1", P.toString(), "prefix", P.toString(), "discard", "true");
    EvaluationOutcome concrete =
        evaluate(SimulationBackend.forMode(CONCRETE), base, blue, implicit);
    assertFalse(concrete.isSatisfied());
    assertTrue(new ConstraintEvaluator(concrete.getConcreteSnapshot()).evaluateIntent(PRESENT));
    StarLoomEdit explicit =
        edit(
            Kind.ADD_STATIC_ROUTE,
            "r1",
            P.toString(),
            "prefix",
            P.toString(),
            "discard",
            "true",
            "vrf",
            "BLUE");
    assertTrue(solve(base, blue, alternatives(explicit).setMaxDepth(1)).isSolved());
    StarLoomResult result = solve(base, blue, alternatives(implicit).setMaxDepth(1));
    assertFalse("The unqualified static belongs to default. " + verdict(result), result.isSolved());
    assertFalse(result.isProvenOptimalInSearchSpace());
  }

  @Test
  public void testUnresolvableStaticNextHopCannotPopulateTheRib() throws IOException {
    SimulationSnapshot base = simulate(LAN);
    StarLoomEdit unresolved =
        edit(
            Kind.ADD_STATIC_ROUTE,
            "r1",
            P.toString(),
            "prefix",
            P.toString(),
            "nextHopIp",
            "203.0.113.254");
    EvaluationOutcome concrete =
        evaluate(SimulationBackend.forMode(CONCRETE), base, PRESENT, unresolved);
    assertTrue(concrete.ranConcreteSimulation());
    assertFalse(concrete.isSatisfied());
    assertEquals(
        1,
        concrete
            .getConcreteSnapshot()
            .getConfigurations()
            .get("r1")
            .getDefaultVrf()
            .getStaticRoutes()
            .size());
    StarLoomResult result = solve(base, PRESENT, alternatives(unresolved).setMaxDepth(1));
    assertRuns(result, 1, 1, 0);
    assertFalse("No route resolves 203.0.113.254. " + verdict(result), result.isSolved());
    assertFalse(result.isProvenOptimalInSearchSpace());
  }
}
