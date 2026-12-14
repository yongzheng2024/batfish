package org.batfish.starloom.reactive;

import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertNotNull;
import static org.junit.Assert.assertTrue;
import static org.junit.Assert.fail;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableMap;
import com.google.common.collect.ImmutableSet;
import java.io.IOException;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Collection;
import java.util.HashSet;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;
import org.batfish.datamodel.Configuration;
import org.batfish.datamodel.Prefix;
import org.batfish.datamodel.RoutingProtocol;
import org.batfish.datamodel.bgp.community.StandardCommunity;
import org.batfish.starloom.edit.BatfishConfigEditor;
import org.batfish.starloom.model.DeviceContract;
import org.batfish.starloom.model.NetworkIntent;
import org.batfish.starloom.model.PrefixTarget;
import org.batfish.starloom.model.ReactiveMessage.Option;
import org.batfish.starloom.model.ReactiveMessage.ReactiveQuery;
import org.batfish.starloom.model.ReactiveMessage.ReactiveReply;
import org.batfish.starloom.model.ReactiveMessage.ReplyStatus;
import org.batfish.starloom.model.SpecPredicate;
import org.batfish.starloom.model.StarLoomEdit;
import org.batfish.starloom.model.StarLoomEdit.Kind;
import org.batfish.starloom.model.SymbolicConstraint;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintOp;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintValue;
import org.batfish.starloom.model.SymbolicConstraint.ObservationPoint;
import org.batfish.starloom.model.SymbolicConstraint.RouteField;
import org.batfish.starloom.reactive.ContractSynthesizer.DerivationStep;
import org.batfish.starloom.reactive.ContractSynthesizer.SynthesisResult;
import org.batfish.starloom.reactive.StarLoomEngine.EngineConfig;
import org.batfish.starloom.reactive.StarLoomEngine.RepairSolution;
import org.batfish.starloom.reactive.StarLoomEngine.SearchMode;
import org.batfish.starloom.reactive.StarLoomEngine.StarLoomResult;
import org.batfish.starloom.reactive.StarLoomEngine.TerminationReason;
import org.batfish.starloom.sim.BatfishSimulationAdapter;
import org.batfish.starloom.sim.BatfishSimulationAdapter.SimulationSnapshot;
import org.batfish.starloom.sim.PolicySliceInspector;
import org.batfish.starloom.sim.PolicySliceInspector.ClauseTrace;
import org.junit.Rule;
import org.junit.Test;
import org.junit.rules.TemporaryFolder;

/** Independent regression and invariant tests for the closed-loop search and its contracts. */
public final class Step3cEdgeCaseAuditTest {
  private static final String DEFAULT = Configuration.DEFAULT_VRF_NAME;
  private static final String BLUE = "BLUE";
  private static final Prefix P = Prefix.parse("192.0.2.0/24");
  private static final Prefix Q = Prefix.parse("198.51.100.0/24");
  private static final Prefix T = Prefix.parse("203.0.113.0/24");
  private static final Prefix U = Prefix.parse("10.99.0.0/24");
  private static final String ORIGIN =
      "interface Loopback0\n ip address 192.0.2.1 255.255.255.0\n!\n"
          + "interface Loopback1\n ip address 198.51.100.1 255.255.255.0\n!\n";
  private static final String NETWORKS =
      " network 192.0.2.0 mask 255.255.255.0\n network 198.51.100.0 mask 255.255.255.0\n";
  @Rule public TemporaryFolder _folder = new TemporaryFolder();

  private SimulationSnapshot simulate(String... bodies) throws IOException {
    Path dir = _folder.newFolder().toPath();
    for (int i = 0; i < bodies.length; i++) {
      String host = "r" + (i + 1);
      String cfg = "hostname " + host + "\n!\n" + bodies[i] + "\n!\n";
      Files.write(dir.resolve(host + ".cfg"), cfg.getBytes(StandardCharsets.UTF_8));
    }
    return BatfishSimulationAdapter.simulateFromConfigsDir(dir);
  }

  private static String link(int port, String address) {
    return "interface GigabitEthernet0/"
        + port
        + "\n ip address "
        + address
        + " 255.255.255.252\n!\n";
  }

  private static String bgp(int asn) {
    return "router bgp " + asn + "\n bgp router-id " + asn + ".0.0.1\n";
  }

  private static String peer(String ip, int asn) {
    return " neighbor " + ip + " remote-as " + asn + "\n neighbor " + ip + " send-community\n";
  }

  private static SymbolicConstraint present(
      String device, String vrf, Prefix prefix, boolean value) {
    return new SymbolicConstraint(
        ObservationPoint.bestRoute(vrf, device, PrefixTarget.of(prefix), RouteField.PRESENT),
        ConstraintOp.EQ,
        ConstraintValue.ofBool(value));
  }

  private static SymbolicConstraint present(String device, Prefix prefix) {
    return present(device, DEFAULT, prefix, true);
  }

  private static NetworkIntent intent(SymbolicConstraint goal) {
    ObservationPoint lhs = goal.getLhs();
    return NetworkIntent.ofConstraints(
        goal.canonicalKey(),
        "route",
        lhs.getDevice(),
        lhs.getVrf(),
        lhs.getTarget(),
        ImmutableList.of(goal));
  }

  private static NetworkIntent spec(SpecPredicate.Type type, String device, Prefix prefix) {
    return NetworkIntent.fromSpecPredicate(
        new SpecPredicate(type, device, prefix, null, null, SpecPredicate.SourceLabel.INTACT));
  }

  private static Option option(
      Collection<SymbolicConstraint> assume,
      SymbolicConstraint goal,
      List<StarLoomEdit> edits,
      Collection<String> written) {
    return new Option(
        "trial",
        assume,
        ImmutableList.of(goal),
        edits,
        ImmutableList.of(),
        written,
        ImmutableList.of());
  }

  private static StarLoomEdit route(String device, String vrf, Prefix p, int cost, int admin) {
    return new StarLoomEdit(
        Kind.ADD_STATIC_ROUTE,
        device,
        vrf,
        cost,
        ImmutableMap.of(
            "vrf",
            vrf,
            "prefix",
            p.toString(),
            "discard",
            "true",
            "admin",
            Integer.toString(admin)),
        "install static route");
  }

  private static StarLoomEdit route(Prefix p, int cost) {
    return route("r1", DEFAULT, p, cost, 1);
  }

  private static void propose(
      ReactiveContext ctx,
      Map<String, Option> out,
      SymbolicConstraint goal,
      StarLoomEdit... edits) {
    ctx.recordOption(
        out, option(ImmutableList.of(), goal, ImmutableList.copyOf(edits), ImmutableSet.of()));
  }

  /**
   * The fixture supplies options. Production code dispatches, merges, applies and verifies them.
   */
  private interface Contributor extends ReactiveRepairContributor {
    @Override
    default String getName() {
      return "fixture";
    }
  }

  private static EngineConfig.Builder config(Contributor contributor) {
    return EngineConfig.builder().setContributors(ImmutableList.of(contributor));
  }

  private static StarLoomResult solve(
      SimulationSnapshot snap, EngineConfig.Builder builder, NetworkIntent... intents)
      throws IOException {
    return StarLoomEngine.solveIntents(snap, ImmutableList.copyOf(intents), builder.build());
  }

  private static SimulationSnapshot replay(SimulationSnapshot snap, List<StarLoomEdit> edits)
      throws IOException {
    return BatfishSimulationAdapter.simulateFromConfigurations(
        BatfishConfigEditor.applyEdits(snap.getConfigurations(), snap.getLayer3Topology(), edits));
  }

  private static SimulationSnapshot witness(SimulationSnapshot base, RepairSolution sol)
      throws IOException {
    return sol.getRepairedSnapshot() != null
        ? sol.getRepairedSnapshot()
        : replay(base, sol.getNormalizedEdits());
  }

  private static Contributor alternatives() {
    return (query, goal, p, ctx, messenger, out) -> {
      for (int admin = 1; admin <= 3; admin++) {
        propose(ctx, out, goal, route("r1", DEFAULT, p, admin == 3 ? 3 : 2, admin));
      }
    };
  }

  @Test
  public void testModesBudgetsAndIndependentSolutionWitnesses() throws IOException {
    SimulationSnapshot snap = simulate(ORIGIN);
    NetworkIntent want = intent(present("r1", T));
    for (SearchMode mode : SearchMode.values()) {
      StarLoomResult result =
          solve(snap, config(alternatives()).setSearchMode(mode).setCostSlack(1), want);
      assertEquals(2, result.getBestCost());
      assertTrue(result.isProvenOptimalInSearchSpace());
      int expected = mode == SearchMode.FIRST_OPTIMAL ? 1 : mode == SearchMode.ALL_OPTIMAL ? 2 : 3;
      assertEquals(expected, result.getSolutions().size());
      Set<String> keys = new HashSet<>();
      for (RepairSolution sol : result.getSolutions()) {
        assertTrue(keys.add(sol.getBundleKey()));
        assertTrue(sol.getContractWitnessErrors().toString(), sol.isContractsWitnessed());
        int admin = Integer.parseInt(sol.getNormalizedEdits().get(0).getParams().get("admin"));
        assertEquals(
            admin,
            new ConstraintEvaluator(witness(snap, sol))
                .findOverallBestRoute("r1", DEFAULT, T)
                .getAdministrativeCost());
        assertTrue(
            sol.getContracts()
                .get("r1|default")
                .getGuarantees()
                .containsAll(want.getGoalConstraints()));
      }
    }
    assertFalse(solve(snap, config(alternatives()).setMaxCost(1), want).isSolved());
    assertFalse(
        solve(snap, config(alternatives()).setMaxDepth(0), want).isProvenOptimalInSearchSpace());
    for (EngineConfig.Builder limit :
        ImmutableList.of(
            config(alternatives()).setMaxSolutions(1),
            config(alternatives()).setMaxSimulations(1))) {
      StarLoomResult limited = solve(snap, limit, want);
      assertEquals(1, limited.getSolutions().size());
      assertTrue(
          "Only equal- or higher-cost alternatives remain", limited.isProvenOptimalInSearchSpace());
    }
  }

  @Test
  public void testSlackCeilingCannotWrapBelowBestCost() throws IOException {
    StarLoomResult result =
        solve(
            simulate(ORIGIN),
            config(alternatives())
                .setSearchMode(SearchMode.WITH_COST_SLACK)
                .setCostSlack(Integer.MAX_VALUE),
            intent(present("r1", T)));
    assertEquals(
        "All three verified families lie within the configured slack",
        3,
        result.getSolutions().size());
  }

  private void assertRemoteBudget(boolean cutHops) throws IOException {
    SimulationSnapshot snap = simulate(link(0, "10.0.0.1"), link(0, "10.0.0.2") + ORIGIN);
    Contributor contributor =
        (query, goal, p, ctx, messenger, out) -> {
          propose(ctx, out, goal, route(p, 5));
          ReactiveReply remote =
              messenger.dispatch(
                  ReactiveQuery.request(
                      messenger.nextQueryId(),
                      query.getBranchId(),
                      "r1",
                      "r2",
                      query.getScope(),
                      ImmutableList.of(present("r2", p)),
                      query.getHopDepth() + 1));
          if (remote.getStatus() == ReplyStatus.OBSERVED) {
            StarLoomEdit viaPeer =
                new StarLoomEdit(
                    Kind.ADD_STATIC_ROUTE,
                    "r1",
                    DEFAULT,
                    1,
                    ImmutableMap.of("prefix", p.toString(), "nextHopIp", "10.0.0.2"),
                    "use r2");
            ctx.recordOption(
                out,
                option(
                    ImmutableSet.of(present("r2", p)),
                    goal,
                    ImmutableList.of(viaPeer),
                    ImmutableSet.of()));
          }
        };
    NetworkIntent want = intent(present("r1", P));
    assertEquals(1, solve(snap, config(contributor), want).getBestCost());
    List<SearchMode> falseProofs = new ArrayList<>();
    for (SearchMode mode : SearchMode.values()) {
      EngineConfig.Builder bounded = config(contributor).setSearchMode(mode);
      if (cutHops) {
        bounded.setMaxHopDepth(0);
      } else {
        bounded.setMaxMessagesPerExpansion(1);
      }
      StarLoomResult limited = solve(snap, bounded, want);
      assertEquals(5, limited.getBestCost());
      if (limited.isProvenOptimalInSearchSpace()) {
        falseProofs.add(mode);
      }
    }
    assertTrue(
        "Modes certifying 5 despite the cost-1 witness: " + falseProofs, falseProofs.isEmpty());
  }

  @Test
  public void testHopCutoffCannotCertifyMoreExpensiveRepair() throws IOException {
    assertRemoteBudget(true);
  }

  @Test
  public void testMessageCutoffCannotCertifyMoreExpensiveRepair() throws IOException {
    assertRemoteBudget(false);
  }

  @Test
  public void testShallowerArrivalAtIdenticalDiffRetainsRemainingDepth() throws IOException {
    // A cheap two-round path (P then Q) enqueues P+Q+T before costlier T is expanded.
    // T can add P+Q together. That path still has a third round for the requested route U.
    SimulationSnapshot snap = simulate(link(0, "10.0.0.1"));
    NetworkIntent want = intent(present("r1", U));
    Contributor contributor =
        (query, goal, prefix, ctx, messenger, out) -> {
          ConstraintEvaluator ev = ctx.getEvaluator();
          boolean hasP = ev.evaluate(present("r1", P));
          boolean hasQ = ev.evaluate(present("r1", Q));
          boolean hasT = ev.evaluate(present("r1", T));
          if (!hasP && !hasT) {
            propose(ctx, out, goal, route(P, 1));
            propose(ctx, out, goal, route(T, 4));
          } else if (!hasP) {
            propose(ctx, out, goal, route(P, 1), route(Q, 1));
          } else if (!hasQ) {
            propose(ctx, out, goal, route(Q, 1));
          } else if (!hasT) {
            propose(ctx, out, goal, route(T, 4));
          } else {
            propose(ctx, out, goal, route(U, 1));
          }
        };
    assertEquals(7, solve(snap, config(contributor).setMaxDepth(4), want).getBestCost());
    assertEquals(
        "T, then P+Q, then U fits three rounds",
        7,
        solve(snap, config(contributor).setMaxDepth(3), want).getBestCost());
  }

  @Test
  public void testBatchAndSequentialMixedVrfRounds() throws IOException {
    SimulationSnapshot snap =
        simulate(
            "ip vrf BLUE\n rd 10:1\n!\n"
                + ORIGIN
                + "interface Loopback9\n"
                + " ip vrf forwarding BLUE\n"
                + " ip address 10.99.0.1 255.255.255.0\n"
                + "!\n");
    Contributor contributor =
        (query, goal, p, ctx, messenger, out) ->
            propose(ctx, out, goal, route("r1", goal.getLhs().getVrf(), p, 2, 1));
    NetworkIntent blue = intent(present("r1", BLUE, T, true));
    NetworkIntent base = intent(present("r1", T));
    ConstraintEvaluator replayed =
        new ConstraintEvaluator(
            replay(
                snap, ImmutableList.of(route("r1", BLUE, T, 2, 1), route("r1", DEFAULT, T, 2, 1))));
    assertTrue(replayed.evaluateIntent(blue));
    assertTrue(replayed.evaluateIntent(base));
    for (boolean batch : ImmutableList.of(true, false)) {
      StarLoomResult result =
          solve(
              snap,
              config(contributor).setEnableDisjointBatching(batch).setMaxDepth(batch ? 1 : 2),
              blue,
              base);
      assertEquals(4, result.getBestCost());
      RepairSolution sol = result.getBestSolution();
      assertEquals(2, sol.getDerivationSteps().size());
      Set<String> vrfs = new HashSet<>();
      int lastRound = 0;
      for (DerivationStep s : sol.getDerivationSteps()) {
        vrfs.add(s.getTriggerVrf());
        lastRound = Math.max(lastRound, s.getRound());
        assertEquals(s.getTriggerVrf(), s.getOption().getEdits().get(0).getParams().get("vrf"));
      }
      assertEquals(ImmutableSet.of(DEFAULT, BLUE), vrfs);
      assertEquals(batch ? 1 : 2, lastRound);
      assertTrue(sol.isContractsWitnessed());
    }
    assertFalse(
        solve(snap, config(contributor).setEnableDisjointBatching(false).setMaxDepth(1), blue, base)
            .isSolved());
  }

  @Test
  public void testIntermediateGuardrailRegressionRecovers() throws IOException {
    SimulationSnapshot snap = simulate(ORIGIN);
    StarLoomEdit add = route(T, 1);
    // Installing T also introduces a distance-7 route for the previously absent U.
    NetworkIntent primary = intent(present("r1", T));
    NetworkIntent guard = intent(present("r1", DEFAULT, U, false));
    StarLoomEdit extra = route(U, 1);
    // A better administrative distance recovers the guard without undoing the first edit.
    SymbolicConstraint preferredDistance =
        new SymbolicConstraint(
            ObservationPoint.bestRoute("r1", PrefixTarget.of(U), RouteField.ADMIN_DISTANCE),
            ConstraintOp.EQ,
            ConstraintValue.ofLong(1));
    StarLoomEdit backup = route("r1", DEFAULT, U, 1, 7);
    Contributor contributor =
        (query, goal, p, ctx, messenger, out) -> {
          if (p.equals(T)) {
            propose(ctx, out, goal, add, backup);
          } else {
            propose(ctx, out, goal, extra);
          }
        };
    NetworkIntent backupIntent = intent(preferredDistance);
    // Custom guard accepts an absent backup or an installed route of distance 1.
    StarLoomResult result =
        solve(
            snap,
            config(contributor)
                .setIntentEvaluator(
                    (i, s, e) ->
                        e.evaluateIntent(i) || (i.equals(backupIntent) && e.evaluateIntent(guard))),
            primary,
            backupIntent);
    assertEquals(ImmutableList.of(backupIntent), result.getInitiallyIntactIntents());
    assertEquals(3, result.getBestCost());
    assertEquals(2, result.getBestSolution().getDerivationSteps().size());
    assertTrue(
        new ConstraintEvaluator(result.getBestSolution().getRepairedSnapshot())
            .evaluate(preferredDistance));
  }

  @Test
  public void testInfeasibleEditDoesNotConsumeSimulationOrHideFeasibleSibling() throws IOException {
    Contributor contributor =
        (query, goal, p, ctx, messenger, out) -> {
          propose(ctx, out, goal, route("r1", "missing", p, 1, 1));
          propose(ctx, out, goal, route(p, 2));
        };
    StarLoomResult result =
        solve(simulate(ORIGIN), config(contributor).setMaxSimulations(1), intent(present("r1", T)));
    assertEquals(2, result.getBestCost());
    assertEquals(1, result.getSimulationsRun());
    assertTrue(result.isProvenOptimalInSearchSpace());
  }

  @Test
  public void testEmptyUnknownAndUnsolvableIntents() throws IOException {
    SimulationSnapshot snap = simulate(ORIGIN);
    Contributor none = (query, goal, p, ctx, messenger, out) -> {};
    StarLoomResult empty = solve(snap, config(none));
    assertEquals(TerminationReason.ALREADY_SATISFIED, empty.getTerminationReason());
    assertEquals(0, empty.getSimulationsRun());
    assertTrue(empty.getBestSolution().getContracts().isEmpty());
    for (String dev : ImmutableList.of("r1", "unknown")) {
      StarLoomResult result = solve(snap, config(none), intent(present(dev, T)));
      assertFalse(result.isSolved());
      assertFalse(result.isProvenOptimalInSearchSpace());
      assertEquals(TerminationReason.SEARCH_SPACE_EXHAUSTED, result.getTerminationReason());
    }
  }

  private static DeviceContract contract(
      String device,
      String vrf,
      Set<SymbolicConstraint> assumes,
      Set<SymbolicConstraint> guarantees) {
    return new DeviceContract(
        device,
        vrf,
        ImmutableSet.of(P),
        ImmutableSet.of(Q),
        ImmutableSet.of(),
        assumes,
        guarantees);
  }

  private static List<String> cycles(DeviceContract... contracts) {
    Map<String, DeviceContract> byKey = new LinkedHashMap<>();
    for (DeviceContract c : contracts) {
      byKey.put(c.getContractKey(), c);
    }
    return ContractSynthesizer.verifyDependencyGraphAcyclic(byKey);
  }

  private static SymbolicConstraint relation(
      String left, Prefix p, String right, Prefix q, RouteField field, long offset) {
    return new SymbolicConstraint(
        ObservationPoint.bestRoute(left, PrefixTarget.of(p), field),
        ConstraintOp.EQ,
        ConstraintValue.relativeRef(
            ObservationPoint.bestRoute(right, PrefixTarget.of(q), field), offset));
  }

  @Test
  public void testSelfJustifyingContractIsACycle() {
    SymbolicConstraint a = present("r1", P);
    assertFalse(
        "Assuming one's own guarantee has no independent provider",
        cycles(contract("r1", DEFAULT, ImmutableSet.of(a), ImmutableSet.of(a))).isEmpty());
  }

  @Test
  public void testReciprocalDependenciesAcrossVrfsOnOneDevice() {
    SymbolicConstraint blue = present("r1", BLUE, P, true);
    SymbolicConstraint base = present("r1", P);
    DeviceContract consumer = contract("r1", DEFAULT, ImmutableSet.of(blue), ImmutableSet.of(base));
    assertTrue(
        cycles(consumer, contract("r1", BLUE, ImmutableSet.of(), ImmutableSet.of(blue))).isEmpty());
    assertFalse(
        cycles(consumer, contract("r1", BLUE, ImmutableSet.of(base), ImmutableSet.of(blue)))
            .isEmpty());
  }

  @Test
  public void testCrossPrefixReferenceCycleAndAcyclicControl() {
    SymbolicConstraint a = relation("left", P, "r2", Q, RouteField.METRIC, 0);
    SymbolicConstraint b = relation("right", Q, "r1", P, RouteField.METRIC, 0);
    DeviceContract c1 = contract("r1", DEFAULT, ImmutableSet.of(a), ImmutableSet.of());
    assertTrue(cycles(c1).isEmpty());
    assertFalse(
        cycles(c1, contract("r2", DEFAULT, ImmutableSet.of(b), ImmutableSet.of())).isEmpty());
  }

  @Test
  public void testRelativeReferenceNeedsNumericProviderGuarantees() throws IOException {
    SimulationSnapshot snap = simulate(ORIGIN, ORIGIN, ORIGIN);
    SymbolicConstraint eq = relation("r2", P, "r3", Q, RouteField.METRIC, 0);
    ConstraintEvaluator eval = new ConstraintEvaluator(snap);
    assertTrue(eval.evaluate(eq));
    DeviceContract consumer = contract("r1", DEFAULT, ImmutableSet.of(eq), ImmutableSet.of());
    DeviceContract r2 =
        contract("r2", DEFAULT, ImmutableSet.of(), ImmutableSet.of(present("r2", T, false)));
    DeviceContract r3 =
        contract("r3", DEFAULT, ImmutableSet.of(), ImmutableSet.of(present("r3", T, false)));
    assertFalse(
        "Facts about unrelated absent routes cannot establish the metric equality",
        ContractSynthesizer.verifyContracts(
                ImmutableMap.of("r1|default", consumer, "r2|default", r2, "r3|default", r3), eval)
            .isEmpty());
  }

  private static SymbolicConstraint present(String device, Prefix p, boolean value) {
    return present(device, DEFAULT, p, value);
  }

  @Test
  public void testNegativeAssumptionClosureAndWitnessErrors() throws IOException {
    SimulationSnapshot snap = simulate(ORIGIN, ORIGIN);
    SymbolicConstraint absent = present("r2", T, false);
    NetworkIntent isolated = spec(SpecPredicate.Type.ISOLATION, "r1", T);
    SymbolicConstraint goal = isolated.getGoalConstraints().first();
    Option trace =
        option(
            ImmutableList.of(absent, present("r2", U)),
            goal,
            ImmutableList.of(),
            ImmutableSet.of());
    SynthesisResult syn = synth(snap, isolated, ImmutableList.of(), trace);
    assertTrue(syn.getWitnessErrors().toString(), syn.isAllWitnessed());
    assertEquals(ImmutableSet.of(absent), syn.getContracts().get("r1|default").getAssumptions());
    assertTrue(syn.getContracts().get("r2|default").getGuarantees().contains(absent));
    DeviceContract bad =
        contract("r1", DEFAULT, ImmutableSet.of(absent), ImmutableSet.of(present("r1", U)));
    String errors =
        ContractSynthesizer.verifyContracts(
                ImmutableMap.of("r1|default", bad), new ConstraintEvaluator(snap))
            .toString();
    assertTrue(errors, errors.contains(absent.canonicalKey()));
    assertTrue(errors, errors.contains(present("r1", U).canonicalKey()));
  }

  private static SynthesisResult synth(
      SimulationSnapshot snap,
      NetworkIntent goal,
      List<StarLoomEdit> edits,
      Option trace,
      NetworkIntent... intact) {
    List<NetworkIntent> all = new ArrayList<>();
    all.add(goal);
    all.addAll(ImmutableList.copyOf(intact));
    return ContractSynthesizer.synthesize(
        snap,
        new PolicySliceInspector(snap),
        all,
        ImmutableList.of(goal),
        edits,
        ImmutableList.of(new DerivationStep(1, goal.getDevice(), goal.getVrf(), trace)));
  }

  private SimulationSnapshot chain(boolean originate) throws IOException {
    return simulate(
        link(0, "10.0.12.1") + bgp(1) + peer("10.0.12.2", 2),
        link(0, "10.0.12.2")
            + link(1, "10.0.23.1")
            + bgp(2)
            + peer("10.0.12.1", 1)
            + peer("10.0.23.2", 3),
        link(0, "10.0.23.2")
            + ORIGIN
            + bgp(3)
            + peer("10.0.23.1", 2)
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

  private static String addressFamily(String body, String vrf, int asn) {
    if (DEFAULT.equals(vrf)) {
      return body;
    }
    String process = bgp(asn);
    return "ip vrf "
        + vrf
        + "\n rd 10:1\n!\n"
        + body.replace(" ip address ", " ip vrf forwarding " + vrf + "\n ip address ")
            .replace(
                process,
                process
                    + " address-family ipv4 vrf "
                    + vrf
                    + "\n"
                    + " bgp router-id "
                    + asn
                    + ".0.0.1\n")
        + " exit-address-family\n";
  }

  private static final String TAGS = "route-map TAG permit 10\n set community 3:10 3:20\n!\n";
  private static final String MATCH = "route-map MATCH permit 10\n match community REQUIRED\n!\n";

  private SimulationSnapshot communityChain(
      String vrf, boolean onImport, String list, String transitPolicy) throws IOException {
    String receiver =
        link(0, "10.0.12.1")
            + (onImport ? list + MATCH : "")
            + bgp(1)
            + peer("10.0.12.2", 2)
            + (onImport ? " neighbor 10.0.12.2 route-map MATCH in\n" : "");
    String transit =
        link(0, "10.0.12.2")
            + link(1, "10.0.23.1")
            + transitPolicy
            + (onImport ? "" : list + MATCH)
            + bgp(2)
            + peer("10.0.12.1", 1)
            + peer("10.0.23.2", 3)
            + (onImport ? "" : " neighbor 10.0.12.1 route-map MATCH out\n")
            + (transitPolicy.isEmpty() ? "" : " neighbor 10.0.12.1 route-map RETAG out\n");
    String origin =
        ORIGIN
            + link(0, "10.0.23.2")
            + TAGS
            + bgp(3)
            + NETWORKS
            + peer("10.0.23.1", 2)
            + " neighbor 10.0.23.1 route-map TAG out\n";
    return simulate(
        addressFamily(receiver, vrf, 1),
        addressFamily(transit, vrf, 2),
        addressFamily(origin, vrf, 3));
  }

  private static SymbolicConstraint community(String dev, String vrf, Prefix p, String tag) {
    return new SymbolicConstraint(
        ObservationPoint.bestRoute(vrf, dev, PrefixTarget.of(p), RouteField.COMMUNITIES),
        ConstraintOp.CONTAINS,
        ConstraintValue.ofCommunity(StandardCommunity.parse(tag)));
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
    return simulate(
        link(0, "10.0.12.1") + bgp(1) + peer("10.0.12.2", 2),
        link(0, "10.0.12.2")
            + link(1, "10.0.23.1")
            + "route-map CONSTANT permit 10\n set local-preference 200\n set metric 11\n!\n"
            + bgp(2)
            + peer("10.0.12.1", 1)
            + peer("10.0.23.2", 3)
            + " neighbor 10.0.23.2 route-map CONSTANT in\n",
        link(0, "10.0.23.2")
            + link(1, "10.0.34.1")
            + "route-map UP permit 10\n set local-preference "
            + localPref
            + "\n set metric "
            + (localPref - 100)
            + "\n!\n"
            + bgp(3)
            + peer("10.0.23.1", 2)
            + peer("10.0.34.2", 4)
            + " neighbor 10.0.34.2 route-map UP in\n",
        link(0, "10.0.34.2") + ORIGIN + bgp(4) + NETWORKS + peer("10.0.34.1", 3));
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

  private SimulationSnapshot policyPair(
      String receiverPolicy,
      String senderPolicy,
      String receiverBinding,
      String senderBinding,
      boolean ibgp)
      throws IOException {
    int senderAs = ibgp ? 1 : 2;
    return simulate(
        link(0, "10.0.12.1")
            + receiverPolicy
            + bgp(1)
            + peer("10.0.12.2", senderAs)
            + receiverBinding,
        link(0, "10.0.12.2")
            + ORIGIN
            + senderPolicy
            + bgp(senderAs)
            + NETWORKS
            + peer("10.0.12.1", 1)
            + senderBinding,
        link(0, "10.99.0.1"));
  }

  private static NetworkIntent length(int len) {
    return intent(
        new SymbolicConstraint(
            ObservationPoint.bestRoute("r1", PrefixTarget.of(P), RouteField.AS_PATH_LEN),
            ConstraintOp.EQ,
            ConstraintValue.ofLong(len)));
  }

  private SimulationSnapshot prepends(boolean ibgp) throws IOException {
    return policyPair(
        "route-map IN permit 10\n set as-path prepend 90 90 90\n!\n",
        "route-map OUT permit 10\n set as-path prepend 90\n!\n",
        " neighbor 10.0.12.2 route-map IN in\n",
        " neighbor 10.0.12.1 route-map OUT out\n",
        ibgp);
  }

  private static StarLoomEdit setPrepend(String dev, String map, String value) {
    return new StarLoomEdit(
        Kind.SET_RM_ATTRIBUTE,
        dev,
        map,
        ImmutableMap.of("seq", "10", "attribute", "asPathPrepend", "value", value),
        "adjust the matched prepend");
  }

  @Test
  public void testDualPrependCanReduceImportAlone() throws IOException {
    SimulationSnapshot snap = prepends(false);
    NetworkIntent goal = length(3);
    assertTrue(new ConstraintEvaluator(snap).evaluateIntent(length(5)));
    SimulationSnapshot witness = replay(snap, ImmutableList.of(setPrepend("r1", "IN", "90")));
    assertTrue(new ConstraintEvaluator(witness).evaluateIntent(goal));
    assertEquals(
        "Keeping the export prepend and reducing import is a verified one-edit repair",
        1,
        solve(snap, EngineConfig.builder().setMaxCost(1), goal).getBestCost());
  }

  @Test
  public void testBothPrependsCanBeCleared() throws IOException {
    for (boolean ibgp : ImmutableList.of(false, true)) {
      SimulationSnapshot snap = prepends(ibgp);
      NetworkIntent want = length(ibgp ? 0 : 1);
      StarLoomResult result = solve(snap, EngineConfig.builder().setMaxCost(2), want);
      assertEquals(2, result.getBestCost());
      assertTrue(
          new ConstraintEvaluator(witness(snap, result.getBestSolution()))
              .evaluateIntent(want));
    }
  }

  @Test
  public void testSafeIbgpImportPrependCanBeShortened() throws IOException {
    SimulationSnapshot snap = prepends(true);
    NetworkIntent goal = length(2);
    assertTrue(new ConstraintEvaluator(snap).evaluateIntent(length(4)));
    SimulationSnapshot witness = replay(snap, ImmutableList.of(setPrepend("r1", "IN", "90")));
    assertTrue(new ConstraintEvaluator(witness).evaluateIntent(goal));
    assertEquals(
        "Retain one copy of the existing foreign ASN on import",
        1,
        solve(snap, EngineConfig.builder().setMaxCost(1), goal).getBestCost());
  }

  private static final String OUT = " neighbor 10.0.12.1 route-map FILTER out\n";

  private SimulationSnapshot denied(String clauses) throws IOException {
    return policyPair("", clauses, "", OUT, false);
  }

  @Test
  public void testIndependentIsolationCannotSuppressSafeDenyFlip() throws IOException {
    SimulationSnapshot snap = denied("route-map FILTER deny 1\n!\n");
    NetworkIntent reach = spec(SpecPredicate.Type.REACHABILITY, "r1", P);
    NetworkIntent isolated = spec(SpecPredicate.Type.ISOLATION, "r3", Q);
    StarLoomResult alone = solve(snap, EngineConfig.builder().setMaxCost(2), reach);
    assertEquals(2, alone.getBestCost());
    assertTrue(
        new ConstraintEvaluator(witness(snap, alone.getBestSolution()))
            .evaluateIntent(isolated));
    assertEquals(
        "r3 has no adjacency to the repaired pair",
        2,
        solve(snap, EngineConfig.builder().setMaxCost(2), reach, isolated).getBestCost());
  }

  @Test
  public void testEarlierFreeSequenceBeforeContiguousClauses() throws IOException {
    SimulationSnapshot snap =
        denied(
            "ip prefix-list OTHER permit 203.0.113.0/24\n"
                + "route-map FILTER permit 9\n match ip address prefix-list OTHER\n!\n"
                + "route-map FILTER deny 10\n!\n");
    NetworkIntent reach = spec(SpecPredicate.Type.REACHABILITY, "r1", P);
    NetworkIntent isolated = spec(SpecPredicate.Type.ISOLATION, "r1", Q);
    List<StarLoomEdit> feasible =
        ImmutableList.of(
            new StarLoomEdit(
                Kind.CREATE_PREFIX_LIST,
                "r2",
                "ONLY_P",
                ImmutableMap.of("action", "PERMIT", "prefixes", P.toString()),
                "match P"),
            new StarLoomEdit(
                Kind.ADD_RM_CLAUSE,
                "r2",
                "FILTER",
                ImmutableMap.of("seq", "8", "action", "PERMIT", "matchPrefixLists", "ONLY_P"),
                "permit only P"));
    ConstraintEvaluator after = new ConstraintEvaluator(replay(snap, feasible));
    assertTrue(after.evaluateIntent(reach));
    assertTrue(after.evaluateIntent(isolated));
    assertTrue(
        solve(
                snap,
                EngineConfig.builder().setMaxCost(StarLoomEdit.totalCost(feasible)),
                reach,
                isolated)
            .isSolved());
    PolicySliceInspector inspector = new PolicySliceInspector(snap);
    ReactiveContext ctx = new ReactiveContext(snap, inspector, ImmutableList.of(isolated));
    Map<String, Option> options = new LinkedHashMap<>();
    PolicyObjectRepairHelper.proposeUnblockPolicyEdits(
        "r2",
        "r1",
        "out",
        inspector.getExportTrace("r2", "r1", P),
        P,
        present("r2", P),
        reach.getGoalConstraints().first(),
        ctx,
        options);
    for (Option o : options.values()) {
      ConstraintEvaluator candidate = new ConstraintEvaluator(replay(snap, o.getEdits()));
      if (candidate.evaluateIntent(reach) && candidate.evaluateIntent(isolated)) {
        return;
      }
    }
    fail("No local guarded permit proposed despite the verified slot at 8");
  }

  @Test
  public void testProtectedPrefixAndCommunityFollowSharedPolicy() throws IOException {
    SimulationSnapshot snap =
        communityChain(DEFAULT, true, "ip community-list standard REQUIRED permit 3:10\n", "");
    NetworkIntent reach = spec(SpecPredicate.Type.REACHABILITY, "r1", P);
    NetworkIntent keep = spec(SpecPredicate.Type.REACHABILITY, "r1", Q);
    StarLoomEdit edit =
        new StarLoomEdit(
            Kind.SET_RM_ATTRIBUTE,
            "r1",
            "MATCH",
            ImmutableMap.of("seq", "10", "attribute", "localPref", "value", "125"),
            "raise preference");
    SimulationSnapshot after = replay(snap, ImmutableList.of(edit));
    Option trace =
        option(
            ImmutableList.of(present("r2", P)),
            reach.getGoalConstraints().first(),
            ImmutableList.of(edit),
            ImmutableSet.of());
    DeviceContract c =
        synth(after, reach, ImmutableList.of(edit), trace, keep).getContracts().get("r1|default");
    assertTrue(c.getProtectedPrefixes().contains(Q));
    assertFalse(c.getRepairPrefixes().contains(Q));
    assertTrue(c.getGuarantees().containsAll(keep.getGoalConstraints()));
    assertTrue(c.getAssumptions().contains(community("r2", DEFAULT, Q, "3:10")));
  }

  @Test
  public void testModifiedAclProtectsOtherPrefixesUsingIt() throws IOException {
    SimulationSnapshot snap =
        simulate(
            "ip access-list extended OUT\n"
                + " deny ip any 192.0.2.0 0.0.0.255\n permit ip any any\n!\n"
                + link(0, "10.0.12.1").replace("!\n", " ip access-group OUT out\n!\n")
                + bgp(1)
                + peer("10.0.12.2", 2),
            link(0, "10.0.12.2") + ORIGIN + bgp(2) + NETWORKS + peer("10.0.12.1", 1));
    NetworkIntent reach = spec(SpecPredicate.Type.REACHABILITY, "r1", P);
    NetworkIntent keep = spec(SpecPredicate.Type.REACHABILITY, "r1", Q);
    StarLoomResult result =
        solve(snap, EngineConfig.builder().setSearchMode(SearchMode.ALL_OPTIMAL), reach, keep);
    assertTrue(result.isSolved());
    RepairSolution modified =
        result.getSolutions().stream()
            .filter(
                sol ->
                    sol.getNormalizedEdits().stream()
                        .anyMatch(e -> e.getKind() == Kind.FLIP_ACL_LINE))
            .findFirst()
            .get();
    assertTrue(new ConstraintEvaluator(witness(snap, modified)).evaluateIntent(keep));
    assertTrue(
        "Q uses the same outbound ACL as P",
        modified.getContracts().get("r1|default").getProtectedPrefixes().contains(Q));
  }

  @Test
  public void testSpecializedRedirectPreservesEarlierSharedListAndIntactPrefix()
      throws IOException {
    // Clause 5 shares PL and also requires an absent community. Q already uses clause 10.
    String policy =
        "ip prefix-list PL permit 198.51.100.0/24\n"
            + "ip prefix-list ONLY_P permit 192.0.2.0/24\n"
            + "ip community-list standard EXTRA permit 9:9\n"
            + "route-map FILTER deny 5\n"
            + " match ip address prefix-list PL\n"
            + " match community EXTRA\n"
            + "!\n"
            + "route-map FILTER permit 10\n"
            + " match ip address prefix-list PL\n"
            + " set as-path prepend 2\n"
            + "!\n"
            + "route-map FILTER permit 20\n"
            + "!\n";
    SimulationSnapshot snap = denied(policy);
    SymbolicConstraint want = length(2).getGoalConstraints().first();
    SymbolicConstraint keep =
        new SymbolicConstraint(
            ObservationPoint.bestRoute("r1", PrefixTarget.of(Q), RouteField.AS_PATH_LEN),
            ConstraintOp.EQ,
            ConstraintValue.ofLong(2));
    ConstraintEvaluator before = new ConstraintEvaluator(snap);
    assertTrue(before.evaluate(keep));
    assertFalse(before.evaluate(want));
    PolicySliceInspector inspector = new PolicySliceInspector(snap);
    ReactiveContext ctx = new ReactiveContext(snap, inspector, ImmutableList.of(intent(keep)));
    Map<String, Option> options = new LinkedHashMap<>();
    PolicyObjectRepairHelper.proposeUnmatchedSpecializedClauseRedirect(
        "r2",
        "r1",
        "out",
        inspector.getExportTrace("r2", "r1", P),
        P,
        1,
        null,
        ImmutableList.of(),
        want,
        ctx,
        options);
    assertFalse(options.isEmpty());
    for (Option o : options.values()) {
      assertFalse(
          "Extending PL would also change the earlier deny clause",
          o.getEdits().stream().anyMatch(e -> e.getKind() == Kind.ADD_PREFIX_LIST_ENTRY));
      ConstraintEvaluator after = new ConstraintEvaluator(replay(snap, o.getEdits()));
      assertTrue(o.getEdits().toString(), after.evaluateAll(ImmutableList.of(want, keep)));
    }
  }

  @Test
  public void testConflictingAndIndexShiftingBatchesAreNeverApplied() throws IOException {
    String acl = "ip access-list extended FILTER\n deny ip any any\n permit ip any any\n!\n";
    SimulationSnapshot snap = simulate(acl + ORIGIN, ORIGIN);
    NetworkIntent left = intent(present("r1", T));
    NetworkIntent right = intent(present("r2", T));
    for (boolean shift : ImmutableList.of(false, true)) {
      Contributor contributor =
          (query, goal, p, ctx, messenger, out) -> {
            boolean first = query.getTo().equals("r1");
            StarLoomEdit write =
                shift
                    ? new StarLoomEdit(
                        first ? Kind.DELETE_ACL_LINE : Kind.FLIP_ACL_LINE,
                        "r1",
                        "FILTER",
                        ImmutableMap.of("index", first ? "0" : "1"),
                        "positional ACL edit")
                    : new StarLoomEdit(
                        Kind.CREATE_PREFIX_LIST,
                        "r1",
                        "SHARED",
                        ImmutableMap.of("action", "PERMIT", "prefixes", (first ? P : Q).toString()),
                        "create shared list");
            propose(ctx, out, goal, write, route(query.getTo(), DEFAULT, p, 1, 1));
          };
      StarLoomResult result = solve(snap, config(contributor), left, right);
      assertFalse(result.isSolved());
      assertEquals(
          "Only the two compatible singleton bundles can reach simulation",
          2,
          result.getSimulationsRun());
    }
  }

  @Test
  public void testZeroCostFinalEditIsIncludedInDepthLowerBound() throws IOException {
    SimulationSnapshot snap = simulate(ORIGIN);
    Contributor contributor =
        (query, goal, p, ctx, messenger, out) -> {
          if (ctx.getEvaluator().evaluate(present("r1", T))) {
            propose(ctx, out, goal, route(U, 0));
          } else {
            propose(ctx, out, goal, route("r1", DEFAULT, U, 2, 2));
            propose(ctx, out, goal, route(T, 1));
          }
        };
    NetworkIntent want = intent(present("r1", U));
    assertEquals(1, solve(snap, config(contributor).setMaxDepth(2), want).getBestCost());
    StarLoomResult cut = solve(snap, config(contributor).setMaxDepth(1), want);
    assertEquals(2, cut.getBestCost());
    assertFalse(
        "The supported zero-cost extension yields a cost-1 solution",
        cut.isProvenOptimalInSearchSpace());
  }

  @Test
  public void testCoupledIntactPrefixStaysProtectedUpstream() throws IOException {
    // Changing r1's import policy touches both prefixes. r3 merely originates the intact Q.
    String policy = "route-map SHARED permit 10\n!\n";
    SimulationSnapshot snap =
        simulate(
            link(0, "10.0.12.1")
                + policy
                + bgp(1)
                + peer("10.0.12.2", 2)
                + " neighbor 10.0.12.2 route-map SHARED in\n",
            link(0, "10.0.12.2")
                + link(1, "10.0.23.1")
                + bgp(2)
                + peer("10.0.12.1", 1)
                + peer("10.0.23.2", 3),
            link(0, "10.0.23.2") + ORIGIN + bgp(3) + NETWORKS + peer("10.0.23.1", 2));
    SymbolicConstraint raised =
        new SymbolicConstraint(
            ObservationPoint.bestRoute("r1", PrefixTarget.of(P), RouteField.LOCAL_PREF),
            ConstraintOp.EQ,
            ConstraintValue.ofLong(125));
    NetworkIntent keep = spec(SpecPredicate.Type.REACHABILITY, "r1", Q);
    StarLoomEdit edit =
        new StarLoomEdit(
            Kind.SET_RM_ATTRIBUTE,
            "r1",
            "SHARED",
            ImmutableMap.of("seq", "10", "attribute", "localPref", "value", "125"),
            "raise preference");
    assertFalse(new ConstraintEvaluator(snap).evaluate(raised));
    SimulationSnapshot repaired = replay(snap, ImmutableList.of(edit));
    assertTrue(new ConstraintEvaluator(repaired).evaluate(raised));
    SynthesisResult syn =
        synth(
            repaired,
            intent(raised),
            ImmutableList.of(edit),
            option(
                ImmutableSet.of(present("r2", P)),
                raised,
                ImmutableList.of(edit),
                ImmutableSet.of()),
            keep);
    assertTrue(syn.getContracts().get("r1|default").getProtectedPrefixes().contains(Q));
    assertTrue(syn.getContracts().get("r2|default").getProtectedPrefixes().contains(Q));
    DeviceContract origin = syn.getContracts().get("r3|default");
    assertTrue(
        "Intact Q should remain protected at its origin: " + origin.getRepairPrefixes(),
        origin.getProtectedPrefixes().contains(Q));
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
  public void testThreeFaultSearchAcrossOriginationAndTwoFilters() throws IOException {
    String deny =
        "ip prefix-list PREFIX permit 192.0.2.0/24\n"
            + "route-map OUT deny 10\n match ip address prefix-list PREFIX\n!\n"
            + "route-map OUT permit 20\n!\n";
    SimulationSnapshot snap =
        simulate(
            link(0, "10.0.12.1") + bgp(1) + peer("10.0.12.2", 2),
            link(0, "10.0.12.2")
                + link(1, "10.0.23.1")
                + deny
                + bgp(2)
                + peer("10.0.12.1", 1)
                + peer("10.0.23.2", 3)
                + " neighbor 10.0.12.1 route-map OUT out\n",
            link(0, "10.0.23.2")
                + ORIGIN
                + deny
                + bgp(3)
                + peer("10.0.23.1", 2)
                + " neighbor 10.0.23.1 route-map OUT out\n");
    NetworkIntent reach = spec(SpecPredicate.Type.REACHABILITY, "r1", P);
    StarLoomResult result =
        solve(
            snap,
            EngineConfig.builder()
                .setContributors(ImmutableList.of(new BgpPolicyRepairContributor()))
                .setSearchMode(SearchMode.FIRST_OPTIMAL)
                .setMaxDepth(3)
                .setMaxCost(8),
            reach);
    assertEquals(8, result.getBestCost());
    assertTrue(result.getBestSolution().getDerivationSteps().size() <= 3);
    assertTrue(
        new ConstraintEvaluator(witness(snap, result.getBestSolution()))
            .evaluateIntent(reach));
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
        simulate(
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
    SimulationSnapshot snap = simulate(tenant, ORIGIN);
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
  public void testUnderlayReferenceCannotJustifyItselfThroughOverlay() {
    SymbolicConstraint overlay = relation("r1", P, "r2", Q, RouteField.METRIC, 0);
    SymbolicConstraint underlay = relation("r2", Q, "r1", P, RouteField.METRIC, 0);
    DeviceContract a =
        contract(
            "r1",
            DEFAULT,
            ImmutableSet.of(present("r2", Q)),
            ImmutableSet.of(overlay, present("r1", P)));
    DeviceContract b =
        contract(
            "r2",
            DEFAULT,
            ImmutableSet.of(present("r1", P)),
            ImmutableSet.of(underlay, present("r2", Q)));
    assertFalse(
        "Both advertised metric values refer back to each other without an anchor",
        cycles(a, b).isEmpty());
  }

  @Test
  public void testAbsentTransitRouteRequiresUpstreamGuard() throws IOException {
    // Under the 2-stage BEST_ROUTE + FORWARDING boundary, r3 is a genuine transit/silent peer
    // whose main-RIB BEST_ROUTE for P is absent when quiet and becomes present when originated.
    SimulationSnapshot quiet =
        simulate(
            link(0, "10.0.12.1") + bgp(1) + peer("10.0.12.2", 2),
            link(0, "10.0.12.2")
                + link(1, "10.0.23.1")
                + bgp(2)
                + peer("10.0.12.1", 1)
                + peer("10.0.23.2", 3),
            link(0, "10.0.23.2") + bgp(3) + peer("10.0.23.1", 2));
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
  public void testDenyFlipThatBreaksWaypointCannotWin() throws IOException {
    String onlyQ =
        "ip prefix-list ONLY_Q permit 198.51.100.0/24\n"
            + "route-map INDIRECT permit 10\n match ip address prefix-list ONLY_Q\n!\n";
    SimulationSnapshot snap =
        simulate(
            link(0, "10.0.12.1")
                + link(1, "10.0.13.1")
                + bgp(1)
                + peer("10.0.12.2", 2)
                + peer("10.0.13.2", 3),
            link(0, "10.0.12.2")
                + link(1, "10.0.23.1")
                + bgp(2)
                + peer("10.0.12.1", 1)
                + peer("10.0.23.2", 3),
            link(0, "10.0.13.2")
                + link(1, "10.0.23.2")
                + ORIGIN
                + onlyQ
                + "route-map DIRECT deny 10\n!\n"
                + bgp(3)
                + NETWORKS
                + peer("10.0.13.1", 1)
                + peer("10.0.23.1", 2)
                + " neighbor 10.0.13.1 route-map DIRECT out\n"
                + " neighbor 10.0.23.1 route-map INDIRECT out\n");
    NetworkIntent reach = spec(SpecPredicate.Type.REACHABILITY, "r1", P);
    NetworkIntent waypoint =
        NetworkIntent.fromSpecPredicate(
            new SpecPredicate(
                SpecPredicate.Type.WAYPOINTING,
                "r1",
                Q,
                "r2",
                null,
                SpecPredicate.SourceLabel.INTACT));
    assertTrue(new ConstraintEvaluator(snap).evaluateIntent(waypoint));
    StarLoomEdit unsafe =
        new StarLoomEdit(
            Kind.FLIP_RM_CLAUSE,
            "r3",
            "DIRECT",
            ImmutableMap.of("seq", "10"),
            "allow both prefixes directly");
    ConstraintEvaluator flipped = new ConstraintEvaluator(replay(snap, ImmutableList.of(unsafe)));
    assertTrue(flipped.evaluateIntent(reach));
    assertFalse(flipped.evaluateIntent(waypoint));
    StarLoomResult result = solve(snap, EngineConfig.builder(), reach, waypoint);
    assertTrue(result.isSolved());
    for (RepairSolution solution : result.getSolutions()) {
      ConstraintEvaluator verified = new ConstraintEvaluator(witness(snap, solution));
      assertTrue(verified.evaluateIntent(reach));
      assertTrue(verified.evaluateIntent(waypoint));
    }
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
  public void testThreeIndependentRepairsInThreeSequentialRounds() throws IOException {
    SimulationSnapshot snap = simulate(ORIGIN, ORIGIN, ORIGIN);
    Contributor onePerDevice =
        (query, goal, prefix, ctx, messenger, out) ->
            propose(ctx, out, goal, route(query.getTo(), DEFAULT, prefix, 1, 1));
    StarLoomResult result =
        solve(
            snap,
            config(onePerDevice)
                .setEnableDisjointBatching(false)
                .setSearchMode(SearchMode.FIRST_OPTIMAL)
                .setMaxDepth(3),
            intent(present("r1", T)),
            intent(present("r2", T)),
            intent(present("r3", T)));
    assertEquals(3, result.getBestCost());
    List<DerivationStep> steps = result.getBestSolution().getDerivationSteps();
    assertEquals(3, steps.size());
    for (int round = 1; round <= steps.size(); round++) {
      assertEquals(round, steps.get(round - 1).getRound());
    }
    assertTrue(result.isProvenOptimalInSearchSpace());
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
            simulate(
                link(0, "10.0.12.1")
                    + require
                    + "route-map REQUIRE permit 10\n match community REQUIRED\n!\n"
                    + bgp(1)
                    + peer("10.0.12.2", 2)
                    + " neighbor 10.0.12.2 route-map REQUIRE in\n",
                link(0, "10.0.12.2")
                    + "route-map RETAG permit 10\n set community 2:99\n!\n"
                    + bgp(2)
                    + peer("10.0.12.1", 1)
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
