package org.batfish.starloom.reactive;

import static org.batfish.starloom.model.SymbolicConstraint.ConstraintOp.EQ;
import static org.batfish.starloom.model.SymbolicConstraint.ConstraintOp.GE;
import static org.batfish.starloom.model.SymbolicConstraint.ConstraintOp.GT;
import static org.batfish.starloom.model.SymbolicConstraint.ConstraintOp.LE;
import static org.batfish.starloom.model.SymbolicConstraint.ConstraintOp.LT;
import static org.batfish.starloom.model.SymbolicConstraint.ConstraintOp.NE;
import static org.batfish.starloom.model.SymbolicConstraint.ConstraintValue.ofBool;
import static org.batfish.starloom.model.SymbolicConstraint.ConstraintValue.ofLong;
import static org.batfish.starloom.model.SymbolicConstraint.ConstraintValue.relativeRef;
import static org.batfish.starloom.model.SymbolicConstraint.ObservationPoint.bestRoute;
import static org.batfish.starloom.model.SymbolicConstraint.ObservationPoint.forwarding;
import static org.batfish.starloom.model.SymbolicConstraint.RouteField.AS_PATH_LEN;
import static org.batfish.starloom.model.SymbolicConstraint.RouteField.LOCAL_PREF;
import static org.batfish.starloom.model.SymbolicConstraint.RouteField.METRIC;
import static org.batfish.starloom.model.SymbolicConstraint.RouteField.PRESENT;
import static org.batfish.starloom.reactive.ReactiveContext.ReactiveMode.ABSTRACT_BEHAVIORAL;
import static org.batfish.starloom.reactive.ReactiveContext.ReactiveMode.CONCRETE_CLI;
import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertNotNull;
import static org.junit.Assert.assertSame;
import static org.junit.Assert.assertTrue;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableMap;
import com.google.common.collect.ImmutableSet;
import com.google.common.collect.ImmutableSortedSet;
import java.io.IOException;
import java.math.BigInteger;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.SortedSet;
import java.util.stream.Collectors;
import org.batfish.datamodel.AbstractRoute;
import org.batfish.datamodel.Bgpv4Route;
import org.batfish.datamodel.CommunityList;
import org.batfish.datamodel.Configuration;
import org.batfish.datamodel.Flow;
import org.batfish.datamodel.Ip;
import org.batfish.datamodel.LineAction;
import org.batfish.datamodel.Prefix;
import org.batfish.datamodel.RoutingProtocol;
import org.batfish.datamodel.bgp.community.StandardCommunity;
import org.batfish.starloom.edit.BatfishConfigEditor;
import org.batfish.starloom.model.DeviceContract;
import org.batfish.starloom.model.NetworkIntent;
import org.batfish.starloom.model.PrefixTarget;
import org.batfish.starloom.model.ReactiveMessage.FailureReason;
import org.batfish.starloom.model.ReactiveMessage.MessageScope;
import org.batfish.starloom.model.ReactiveMessage.Option;
import org.batfish.starloom.model.ReactiveMessage.ReactiveQuery;
import org.batfish.starloom.model.ReactiveMessage.ReactiveReply;
import org.batfish.starloom.model.ReactiveMessage.ReplyStatus;
import org.batfish.starloom.model.StarLoomEdit;
import org.batfish.starloom.model.StarLoomEdit.Kind;
import org.batfish.starloom.model.SymbolicConstraint;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintOp;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintValue;
import org.batfish.starloom.model.SymbolicConstraint.ObservationPoint;
import org.batfish.starloom.model.SymbolicConstraint.RouteField;
import org.batfish.starloom.reactive.ReactiveContext.ReactiveMode;
import org.batfish.starloom.reactive.ReactiveMessenger.QueryHandler;
import org.batfish.starloom.reactive.ReactiveMessenger.SharedReplyCache;
import org.batfish.starloom.reactive.SimulationBackend.EvaluationOutcome;
import org.batfish.starloom.reactive.SimulationBackend.ExpansionState;
import org.batfish.starloom.reactive.SimulationBackend.SimulationMode;
import org.batfish.starloom.reactive.StarLoomEngine.EngineConfig;
import org.batfish.starloom.reactive.StarLoomEngine.StarLoomResult;
import org.batfish.starloom.reactive.TriggerLocalizer.IntentEvaluator;
import org.batfish.starloom.reactive.TriggerLocalizer.LocalizationResult;
import org.batfish.starloom.refine.BidirectionalContractRefiner;
import org.batfish.starloom.refine.BidirectionalContractRefiner.ContractSeeds;
import org.batfish.starloom.refine.BidirectionalContractRefiner.RefinementResult;
import org.batfish.starloom.refine.BidirectionalContractRefiner.SymbolicSimulationTrace;
import org.batfish.starloom.refine.CommunityPathConditionExtractor;
import org.batfish.starloom.refine.ConcreteTraceAdapter;
import org.batfish.starloom.refine.DifferenceLogicProver;
import org.batfish.starloom.sim.BatfishSimulationAdapter;
import org.batfish.starloom.sim.BatfishSimulationAdapter.SimulationSnapshot;
import org.batfish.starloom.sim.PolicySliceInspector;
import org.batfish.starloom.sym.SelectiveSymbolicSimulator;
import org.batfish.starloom.sym.SelectiveSymbolicSimulator.SymbolicSimulationResult;
import org.batfish.starloom.sym.SymInt;
import org.batfish.starloom.sym.SymbolicRepairPlan;
import org.batfish.starloom.sym.SymbolicRepairPlan.NodeSelectionDirective;
import org.batfish.starloom.sym.SymbolicRepairPlan.SelectionMode;
import org.batfish.starloom.sym.SymbolicRepairPlan.SymbolicEdgeDirective;
import org.batfish.starloom.sym.SymbolicRouteState;
import org.batfish.starloom.sym.SymbolicSnapshotOverlay;
import org.junit.BeforeClass;
import org.junit.ClassRule;
import org.junit.Test;
import org.junit.rules.TemporaryFolder;

/**
 * Differential tests for policy search, recursive queries, symbolic expansion and discharge.
 * Concrete replays always start from deep copies. Each counterexample expects the correct result.
 */
public final class M2M3Pillar3AdversarialAuditTest {
  private static final String VRF = Configuration.DEFAULT_VRF_NAME;
  private static final Prefix P = Prefix.parse("192.0.2.0/24");
  private static final Prefix Q = Prefix.parse("198.51.100.0/24");
  private static final Prefix LINK = Prefix.parse("10.0.23.0/30");
  private static final PrefixTarget ONE = PrefixTarget.of(P);
  private static final String G0 = "GigabitEthernet0/0";
  private static final String ORIGIN =
      "interface Loopback0\n ip address 192.0.2.1 255.255.255.0\n!\n";
  private static final String NET = " network 192.0.2.0 mask 255.255.255.0\n";
  private static final String BLOCK =
      "ip prefix-list ONLYP permit 192.0.2.0/24\n"
          + "route-map INBOUND deny 10\n match ip address prefix-list ONLYP\n!\n"
          + "route-map INBOUND permit 20\n";

  @ClassRule public static final TemporaryFolder FOLDER = new TemporaryFolder();

  // Share only read-only inputs. Inspectors, repair contexts, caches and edited inputs stay local.
  private static SimulationSnapshot _blockedImport;
  private static SimulationSnapshot _refinementBase;

  @BeforeClass
  public static void prepareReadOnlyInputs() throws IOException {
    _blockedImport = inbound(BLOCK);
    _refinementBase =
        network(
            link(0, "10.0.12.1", ""),
            link(0, "10.0.12.2", "") + link(1, "10.0.23.1", ""),
            link(0, "10.0.23.2", "") + link(1, "10.0.34.1", ""),
            link(0, "10.0.34.2", ""));
  }

  private static String link(int index, String address, String extras) {
    return "interface GigabitEthernet0/"
        + index
        + "\n ip address "
        + address
        + " 255.255.255.252\n"
        + extras
        + "!\n";
  }

  private static String bgp(int id, int asn) {
    return "router bgp " + asn + "\n bgp router-id " + id + ".0.0." + id + "\n";
  }

  private static String peer(String address, int asn, String policy) {
    String neighbor = " neighbor " + address;
    return neighbor
        + " remote-as "
        + asn
        + "\n"
        + (policy.isEmpty() ? "" : neighbor + " route-map " + policy + "\n");
  }

  private static SimulationSnapshot network(String... routers) throws IOException {
    Path dir = FOLDER.newFolder().toPath();
    for (int i = 0; i < routers.length; i++) {
      String name = "r" + (i + 1);
      String body = "hostname " + name + "\n" + routers[i] + "!\n";
      Files.write(dir.resolve(name + ".cfg"), body.getBytes(StandardCharsets.UTF_8));
    }
    return BatfishSimulationAdapter.simulateFromConfigsDir(dir);
  }

  private static SimulationSnapshot inbound(String policy) throws IOException {
    return network(
        link(0, "10.0.12.1", "")
            + policy
            + "!\n"
            + bgp(1, 101)
            + peer("10.0.12.2", 102, "INBOUND in"),
        link(0, "10.0.12.2", "") + ORIGIN + bgp(2, 102) + NET + peer("10.0.12.1", 101, ""));
  }

  private static SimulationSnapshot replay(SimulationSnapshot base, List<StarLoomEdit> edits)
      throws IOException {
    return BatfishSimulationAdapter.simulateFromConfigurations(
        BatfishConfigEditor.applyEdits(base.getConfigurations(), base.getLayer3Topology(), edits));
  }

  private static StarLoomEdit edit(
      Kind kind, String owner, String object, Map<String, String> params) {
    return new StarLoomEdit(kind, owner, object, params, kind + " " + object + " " + params);
  }

  private static SymbolicConstraint present(String device, Prefix p) {
    return new SymbolicConstraint(bestRoute(device, PrefixTarget.of(p), PRESENT), EQ, ofBool(true));
  }

  private static SymbolicConstraint num(String device, RouteField field, ConstraintOp op, long n) {
    return new SymbolicConstraint(bestRoute(device, ONE, field), op, ofLong(n));
  }

  private static NetworkIntent intent(SymbolicConstraint goal) {
    ObservationPoint pt = goal.getLhs();
    return NetworkIntent.ofConstraints(
        goal.canonicalKey(),
        "audit",
        pt.getDevice(),
        pt.getVrf(),
        pt.getTarget(),
        ImmutableList.of(goal));
  }

  private static ReactiveQuery request(
      ReactiveMessenger bus, String from, String to, int depth, List<SymbolicConstraint> goals) {
    List<PrefixTarget> targets = new ArrayList<>();
    for (SymbolicConstraint goal : goals) {
      if (!targets.contains(goal.getLhs().getTarget())) {
        targets.add(goal.getLhs().getTarget());
      }
    }
    return ReactiveQuery.request(
        bus.nextQueryId(),
        bus.getBranchId(),
        from,
        to,
        MessageScope.ipv4Default(targets),
        goals,
        depth);
  }

  private static ReactiveDeviceHandler handler(
      SimulationSnapshot base,
      ReactiveMode mode,
      List<NetworkIntent> intact,
      ReactiveRepairContributor... contributors) {
    ReactiveContext ctx = new ReactiveContext(base, new PolicySliceInspector(base), intact, mode);
    return new ReactiveDeviceHandler(ctx, ImmutableList.copyOf(contributors), 64, 128);
  }

  private static ReactiveReply root(ReactiveMessenger bus, List<SymbolicConstraint> goals) {
    return bus.dispatch(request(bus, "engine_trigger", "r1", 0, goals));
  }

  private static SimulationSnapshot twoOrigins(String policy, String options) throws IOException {
    return network(
        link(0, "10.0.12.1", "")
            + link(1, "10.0.13.1", "")
            + policy
            + bgp(1, 101)
            + options
            + peer("10.0.12.2", 102, "INBOUND in")
            + peer("10.0.13.2", 102, "INBOUND in"),
        link(0, "10.0.12.2", "") + ORIGIN + bgp(2, 102) + NET + peer("10.0.12.1", 101, ""),
        link(0, "10.0.13.2", "")
            + ORIGIN.replace("192.0.2.1 ", "192.0.2.2 ")
            + bgp(3, 102)
            + NET
            + peer("10.0.13.1", 101, ""));
  }

  private static StarLoomEdit flipInbound() {
    return edit(Kind.FLIP_RM_CLAUSE, "r1", "INBOUND", ImmutableMap.of("seq", "10"));
  }

  private static SymbolicConstraint reach() {
    return new SymbolicConstraint(forwarding("r1", ONE, PRESENT), EQ, ofBool(true));
  }

  private static String node(String name) {
    return SymbolicRepairPlan.nodeKey(name, VRF, P);
  }

  private static String key(String name) {
    return DeviceContract.contractKey(name, VRF);
  }

  private static SymbolicConstraint ecmp() {
    return new SymbolicConstraint(forwarding("r1", ONE, RouteField.NEXT_HOP_COUNT), EQ, ofLong(2));
  }

  // M3. Compare both abstractions under the same edit budget and intact goals.

  // Compare semantic witnesses within the same budget. An equivalent edit of any kind is fine.
  private static List<StarLoomEdit> findWitness(
      SimulationSnapshot base,
      ReactiveMode mode,
      List<SymbolicConstraint> goals,
      List<NetworkIntent> intact,
      int budget)
      throws IOException {
    ReactiveDeviceHandler h = handler(base, mode, intact, new BgpPolicyRepairContributor());
    ReactiveReply reply = root(new ReactiveMessenger("trial", 5, 100, h), goals);
    for (Option candidate : reply.getOptions()) {
      if (candidate.getEditCost() > budget) {
        continue;
      }
      ConstraintEvaluator after = new ConstraintEvaluator(replay(base, candidate.getEdits()));
      if (after.evaluateAll(goals) && intact.stream().allMatch(after::evaluateIntent)) {
        return candidate.getEdits();
      }
    }
    return ImmutableList.of();
  }

  private static void checkCoverage(
      SimulationSnapshot base,
      List<SymbolicConstraint> goals,
      List<NetworkIntent> intact,
      int budget)
      throws IOException {
    ConstraintEvaluator before = new ConstraintEvaluator(base);
    assertFalse(before.evaluateAll(goals));
    assertTrue(intact.stream().allMatch(before::evaluateIntent));
    List<StarLoomEdit> control = findWitness(base, CONCRETE_CLI, goals, intact, budget);
    assertFalse("Concrete control must supply a replayable witness", control.isEmpty());
    assertFalse(
        "No abstract candidate meets "
            + goals
            + " and "
            + intact
            + " at cost <= "
            + budget
            + ". Concrete witness "
            + control,
        findWitness(base, ABSTRACT_BEHAVIORAL, goals, intact, budget).isEmpty());
  }

  private static void checkFallThrough(
      String mutation, SymbolicConstraint want, SymbolicConstraint destructive) throws IOException {
    SimulationSnapshot base = inbound(BLOCK + " set " + mutation + "\n");
    StarLoomEdit delete =
        edit(Kind.DELETE_RM_CLAUSE, "r1", "INBOUND", ImmutableMap.of("seq", "10"));
    ConstraintEvaluator deleted = new ConstraintEvaluator(replay(base, ImmutableList.of(delete)));
    assertTrue(deleted.evaluate(destructive));
    assertFalse(deleted.evaluate(want));
    assertTrue(
        new ConstraintEvaluator(replay(base, ImmutableList.of(flipInbound()))).evaluate(want));
    checkCoverage(base, ImmutableList.of(want), ImmutableList.of(), 2);
  }

  @Test
  public void testFallThroughWritesLocalPreference() throws IOException {
    checkFallThrough(
        "local-preference 50", num("r1", LOCAL_PREF, EQ, 100), num("r1", LOCAL_PREF, EQ, 50));
  }

  @Test
  public void testFallThroughPrependsAs() throws IOException {
    checkFallThrough(
        "as-path prepend 102", num("r1", AS_PATH_LEN, EQ, 1), num("r1", AS_PATH_LEN, EQ, 2));
  }

  @Test
  public void testFallThroughSetsCommunity() throws IOException {
    ObservationPoint colors = bestRoute("r1", ONE, RouteField.COMMUNITIES);
    ConstraintValue red = ConstraintValue.ofCommunity(StandardCommunity.of(101, 7));
    checkFallThrough(
        "community 101:7",
        new SymbolicConstraint(colors, ConstraintOp.NOT_CONTAINS, red),
        new SymbolicConstraint(colors, ConstraintOp.CONTAINS, red));
  }

  private static SimulationSnapshot shadowedPermit() throws IOException {
    return inbound(
        "ip prefix-list OLD seq 5 deny 192.0.2.0/24\n"
            + "ip prefix-list GOOD permit 192.0.2.0/24\n"
            + "route-map INBOUND permit 10\n match ip address prefix-list OLD\n");
  }

  @Test
  public void testFirstMatchBeatsAppendedPermit() throws IOException {
    checkCoverage(shadowedPermit(), ImmutableList.of(present("r1", P)), ImmutableList.of(), 2);
  }

  @Test
  public void testSharedListProtectsSiblingLength() throws IOException {
    SimulationSnapshot base =
        network(
            link(0, "10.0.12.1", "") + bgp(1, 101) + peer("10.0.12.2", 102, ""),
            link(0, "10.0.12.2", "")
                + link(1, "10.0.23.1", "")
                + ORIGIN
                + "ip prefix-list BOTH permit 198.51.100.0/24\n"
                + "ip prefix-list GOOD permit 192.0.2.0/24\n"
                + "route-map LEFT permit 10\n match ip address prefix-list BOTH\n!\n"
                + "route-map RIGHT permit 10\n match ip address prefix-list BOTH\n"
                + " set as-path prepend 102\n!\nroute-map RIGHT permit 20\n!\n"
                + bgp(2, 102)
                + NET
                + peer("10.0.12.1", 101, "LEFT out")
                + peer("10.0.23.2", 103, "RIGHT out"),
            link(0, "10.0.23.2", "") + bgp(3, 103) + peer("10.0.23.1", 102, ""));
    NetworkIntent keep = intent(num("r3", AS_PATH_LEN, EQ, 1));
    StarLoomEdit extend =
        edit(
            Kind.ADD_PREFIX_LIST_ENTRY,
            "r2",
            "BOTH",
            ImmutableMap.of("action", "PERMIT", "prefix", P.toString()));
    ConstraintEvaluator global = new ConstraintEvaluator(replay(base, ImmutableList.of(extend)));
    assertTrue(global.evaluate(present("r1", P)));
    assertTrue(global.evaluate(num("r3", AS_PATH_LEN, EQ, 2)));
    checkCoverage(base, ImmutableList.of(present("r1", P)), ImmutableList.of(keep), 2);
  }

  @Test
  public void testSharedPreferenceKeepsWinningSplit() throws IOException {
    // Lowering the winner and raising the loser target the same shared (map, seq, field).
    // Only a peer-specific raise meets BOTH goals in the cost of one four-edit clone.
    SimulationSnapshot base = twoOrigins("route-map INBOUND permit 10\n!\n", "");
    Set<String> selected = base.getForwardingGraphs().get(P).getForwardedTargets("r1");
    assertEquals(1, selected.size());
    String loser = selected.contains("r2") ? "r3" : "r2";
    SymbolicConstraint via =
        new SymbolicConstraint(
            forwarding("r1", ONE, RouteField.NEXT_HOPS),
            EQ,
            ConstraintValue.ofStringSet(ImmutableSet.of(loser)));
    checkCoverage(
        base, ImmutableList.of(via, num("r1", LOCAL_PREF, EQ, 150)), ImmutableList.of(), 8);
  }

  private static Option option(String id, SymbolicConstraint assume, SymbolicConstraint goal) {
    StarLoomEdit flip = edit(Kind.FLIP_RM_CLAUSE, "r1", "INBOUND", ImmutableMap.of("seq", "10"));
    return new Option(
        id,
        ImmutableList.of(assume),
        ImmutableList.of(goal),
        ImmutableList.of(flip),
        ImmutableList.of(),
        ImmutableList.of(),
        ImmutableList.of());
  }

  private static final class AlternativeProofs implements ReactiveRepairContributor {
    @Override
    public String getName() {
      return "alternative proofs";
    }

    @Override
    public void contributeRequest(
        ReactiveQuery query,
        SymbolicConstraint goal,
        Prefix prefix,
        ReactiveContext ctx,
        ReactiveMessenger bus,
        Map<String, Option> out) {
      if (goal.getLhs().getField() == PRESENT) {
        ctx.recordOption(out, option("strict", num("r2", METRIC, EQ, 1), goal));
        ctx.recordOption(out, option("weak", present("r2", prefix), goal));
      } else {
        ctx.recordOption(out, option("connected", num("r2", METRIC, EQ, 0), goal));
      }
    }
  }

  @Test
  public void testAlternativeAssumptionsSurviveConjunction() throws IOException {
    SimulationSnapshot base = _blockedImport;
    List<SymbolicConstraint> goals =
        ImmutableList.of(present("r1", P), num("r1", LOCAL_PREF, EQ, 100));
    for (ReactiveMode mode : ImmutableList.of(CONCRETE_CLI, ABSTRACT_BEHAVIORAL)) {
      ReactiveDeviceHandler h = handler(base, mode, ImmutableList.of(), new AlternativeProofs());
      ReactiveReply reply = root(new ReactiveMessenger("both", 3, 20, h), goals);
      assertEquals(
          mode + " must retain the compatible proof", ReplyStatus.CONDITIONAL, reply.getStatus());
      Option witness = reply.getOptions().get(0);
      ConstraintEvaluator after = new ConstraintEvaluator(replay(base, witness.getEdits()));
      assertTrue(after.evaluateAll(witness.getAssume()));
      assertTrue(after.evaluateAll(goals));
    }
  }

  // Memoization. Exercise actual underlay requests, then isolate each cache with a provider chain.

  // A real iBGP third-party next hop. Only r2 and r3 know the transit subnet at baseline.
  private static SimulationSnapshot passiveChain() throws IOException {
    String ospf = " ip ospf 1 area 0\n";
    return network(
        link(0, "10.0.12.1", ospf)
            + "router ospf 1\n router-id 1.1.1.1\n passive-interface GigabitEthernet0/0\n!\n"
            + bgp(1, 101)
            + peer("10.0.12.2", 101, ""),
        link(0, "10.0.12.2", ospf)
            + link(1, "10.0.23.1", ospf)
            + "router ospf 1\n router-id 2.2.2.2\n!\n"
            + bgp(2, 101)
            + peer("10.0.12.1", 101, "")
            + peer("10.0.23.2", 103, ""),
        link(0, "10.0.23.2", "") + ORIGIN + bgp(3, 103) + NET + peer("10.0.23.1", 101, ""));
  }

  private static ReactiveDeviceHandler underlayHandler(SimulationSnapshot base) {
    return handler(
        base,
        ABSTRACT_BEHAVIORAL,
        ImmutableList.of(),
        new BgpPolicyRepairContributor(),
        new IgpRepairContributor());
  }

  private static SymbolicConstraint waypoint() {
    return new SymbolicConstraint(
        ObservationPoint.forwardingScoped("r1", ONE, RouteField.WAYPOINT_ALL_PATHS, "r2"),
        EQ,
        ofBool(true));
  }

  private static boolean hasPassiveRepair(ReactiveReply reply) {
    return reply.getOptions().stream()
        .flatMap(o -> o.getEdits().stream())
        .anyMatch(e -> e.getKind() == Kind.SET_OSPF_PASSIVE);
  }

  private static StarLoomEdit unpassive() {
    return edit(Kind.SET_OSPF_PASSIVE, "r1", G0, ImmutableMap.of("passive", "false"));
  }

  @Test
  public void testCombinedCycleCannotPoisonSinglePrefix() throws IOException {
    SimulationSnapshot base = passiveChain();
    List<SymbolicConstraint> single = ImmutableList.of(waypoint());
    List<SymbolicConstraint> both = ImmutableList.of(waypoint(), present("r1", LINK));
    ReactiveReply cold = root(new ReactiveMessenger("cold", 5, 64, underlayHandler(base)), single);
    assertTrue("A clean underlay request should find the OSPF repair", hasPassiveRepair(cold));
    ReactiveDeviceHandler h = underlayHandler(base);
    SharedReplyCache shared = new SharedReplyCache();
    ReactiveMessenger combined = new ReactiveMessenger("comb", 5, 64, h, shared);
    root(combined, both);
    ReactiveReply warm = root(new ReactiveMessenger("ind0", 5, 64, h, shared), single);
    assertTrue(
        "Lost the OSPF witness after combined query, cycles="
            + combined.getCycleCount()
            + ", single status="
            + warm.getStatus(),
        hasPassiveRepair(warm));
  }

  // r2 advertises P with its OSPF loopback as the recursive BGP next hop.
  private static SimulationSnapshot passiveLoopbackChain() throws IOException {
    String ospf = " ip ospf 1 area 0\n";
    return network(
        link(0, "10.0.12.1", ospf)
            + "router ospf 1\n router-id 1.1.1.1\n passive-interface GigabitEthernet0/0\n!\n"
            + bgp(1, 101)
            + peer("10.0.12.2", 101, ""),
        link(0, "10.0.12.2", ospf)
            + link(1, "10.0.23.1", "")
            + "interface Loopback0\n ip address 198.51.100.2 255.255.255.255\n"
            + ospf
            + "!\n"
            + "router ospf 1\n router-id 2.2.2.2\n!\n"
            + "route-map HANDOFF permit 10\n set ip next-hop 198.51.100.2\n!\n"
            + bgp(2, 101)
            + peer("10.0.12.1", 101, "HANDOFF out")
            + peer("10.0.23.2", 103, ""),
        link(0, "10.0.23.2", "") + ORIGIN + bgp(3, 103) + NET + peer("10.0.23.1", 101, ""));
  }

  @Test
  public void testCombinedCycleCannotCertifyMoreExpensiveSolution() throws IOException {
    // A single OSPF edit can supply both the loopback and P. Adding a static costs twice as much.
    SimulationSnapshot base = passiveLoopbackChain();
    PrefixTarget loopback = PrefixTarget.of(Prefix.parse("198.51.100.2/32"));
    SymbolicConstraint other =
        new SymbolicConstraint(
            ObservationPoint.forwardingScoped("r1", loopback, RouteField.WAYPOINT_ALL_PATHS, "r2"),
            EQ,
            ofBool(true));
    List<NetworkIntent> goals = ImmutableList.of(intent(waypoint()), intent(other));
    assertTrue(goals.stream().noneMatch(new ConstraintEvaluator(base)::evaluateIntent));
    ConstraintEvaluator fixed =
        new ConstraintEvaluator(replay(base, ImmutableList.of(unpassive())));
    assertTrue(
        "Both waypoints must hold after an unpassive",
        goals.stream().allMatch(fixed::evaluateIntent));
    EngineConfig config =
        EngineConfig.builder()
            .setSimulationMode(SimulationMode.CONCRETE)
            .setMaxDepth(2)
            .setMaxCost(8)
            .setMaxMessagesPerExpansion(64)
            .setContributors(
                ImmutableList.of(
                    new BgpPolicyRepairContributor(),
                    new IgpRepairContributor(),
                    new MissingChannelRepairContributor()))
            .build();
    StarLoomResult single = StarLoomEngine.solveIntents(base, goals.subList(0, 1), config);
    assertTrue("The same contributors find a cost-2 option for P alone", single.isSolved());
    assertEquals(2, single.getBestCost());
    ConstraintEvaluator witness =
        new ConstraintEvaluator(replay(base, single.getBestSolution().getNormalizedEdits()));
    assertTrue(
        "The single-goal solution also solves both",
        goals.stream().allMatch(witness::evaluateIntent));
    StarLoomResult combined = StarLoomEngine.solveIntents(base, goals, config);
    assertTrue("The conjunction is solvable", combined.isSolved());
    assertTrue(
        "Certified "
            + combined.getBestSolution().getNormalizedEdits()
            + " despite the same engine's cost-2 witness",
        !combined.isProvenOptimalInSearchSpace() || combined.getBestCost() <= 2);
    assertEquals("The available cost-2 repair must survive", 2, combined.getBestCost());
  }

  @Test
  public void testRootCacheRespectsHopLimit() throws IOException {
    SimulationSnapshot base = passiveChain();
    ReactiveDeviceHandler h = underlayHandler(base);
    List<SymbolicConstraint> goals = ImmutableList.of(waypoint());
    ReactiveReply warm = root(new ReactiveMessenger("warm", 5, 64, h), goals);
    assertTrue(hasPassiveRepair(warm));
    ReactiveMessenger cold = new ReactiveMessenger("cold", 0, 64, underlayHandler(base));
    ReactiveReply expected = root(cold, goals);
    assertTrue(cold.getDepthCutoffs() > 0);
    ReactiveMessenger limited = new ReactiveMessenger("limited", 0, 64, h);
    assertEquals(
        "Root memo must respect an identical fresh request's hop bound",
        expected.getStatus(),
        root(limited, goals).getStatus());
    assertEquals(cold.getDepthCutoffs(), limited.getDepthCutoffs());
  }

  // A deterministic provider chain. A proof for b needs c, which needs a.
  private static final QueryHandler CHAIN =
      (q, bus) -> {
        String node = q.getTo();
        if ("a".equals(node)) {
          return ReactiveReply.observed(q, q.getProve());
        }
        String next = "b".equals(node) ? "c" : "a";
        ReactiveReply child = ask(bus, node, next, q.getHopDepth() + 1);
        return child.getStatus() == ReplyStatus.OBSERVED
            ? ReactiveReply.observed(q, q.getProve())
            : ReactiveReply.unknown(q, child.getReason());
      };

  private static ReactiveReply ask(ReactiveMessenger bus, String from, String to, int depth) {
    return bus.dispatch(request(bus, from, to, depth, ImmutableList.of(present(to, P))));
  }

  @Test
  public void testSharedReplayChecksNewCaller() {
    SharedReplyCache shared = new SharedReplyCache();
    ReactiveMessenger first = new ReactiveMessenger("first", 4, 10, CHAIN, shared);
    assertEquals(ReplyStatus.OBSERVED, ask(first, "b", "c", 0).getStatus());
    ReactiveMessenger cold = new ReactiveMessenger("cold", 4, 10, CHAIN);
    assertEquals(FailureReason.CYCLE, ask(cold, "a", "c", 0).getReason());
    ReactiveMessenger second = new ReactiveMessenger("second", 4, 10, CHAIN, shared);
    ReactiveReply result = ask(second, "a", "c", 0);
    assertEquals(
        "a -> c -> a must still be cyclic after caching b -> c -> a",
        FailureReason.CYCLE,
        result.getReason());
    assertEquals(1, second.getCycleCount());
  }

  @Test
  public void testLocalReplayChecksAncestor() {
    ReactiveMessenger bus = new ReactiveMessenger("local", 4, 10, CHAIN);
    assertEquals(ReplyStatus.OBSERVED, ask(bus, "b", "c", 1).getStatus());
    assertEquals(
        "A cached b -> c -> a cannot justify a -> b -> c -> a",
        FailureReason.CYCLE,
        ask(bus, "a", "b", 0).getReason());
    assertTrue(bus.hasUnresolvedCutoffs());
  }

  @Test
  public void testLocalReplayChecksDepth() {
    ReactiveMessenger bus = new ReactiveMessenger("local", 1, 10, CHAIN);
    assertEquals(ReplyStatus.OBSERVED, ask(bus, "b", "c", 0).getStatus());
    assertEquals(
        "c needs one more hop to reach a",
        FailureReason.DEPTH_LIMIT,
        ask(bus, "b", "c", 1).getReason());
    assertEquals(1, bus.getDepthCutoffs());
  }

  @Test
  public void testLocalHitPreservesSharedSubtreeDepth() {
    SharedReplyCache shared = new SharedReplyCache();
    ReactiveMessenger bus = new ReactiveMessenger("prime", 3, 10, CHAIN, shared);
    assertEquals(ReplyStatus.OBSERVED, ask(bus, "b", "c", 1).getStatus());
    assertEquals(ReplyStatus.OBSERVED, ask(bus, "d", "b", 0).getStatus());
    ReactiveMessenger limited = new ReactiveMessenger("limited", 1, 10, CHAIN, shared);
    assertEquals(
        "d -> b needs two additional hops even if b -> c hit a local cache",
        FailureReason.DEPTH_LIMIT,
        ask(limited, "d", "b", 0).getReason());
  }

  @Test
  public void testSharedReplayHonorsDepthAndAncestors() {
    SharedReplyCache shared = new SharedReplyCache();
    ReactiveMessenger first = new ReactiveMessenger("prime", 3, 10, CHAIN, shared);
    assertEquals(ReplyStatus.OBSERVED, ask(first, "b", "c", 0).getStatus());
    ReactiveMessenger limited = new ReactiveMessenger("limited", 1, 10, CHAIN, shared);
    assertEquals(FailureReason.DEPTH_LIMIT, ask(limited, "d", "b", 0).getReason());
    ReactiveMessenger cycle = new ReactiveMessenger("cycle", 3, 10, CHAIN, shared);
    assertEquals(FailureReason.CYCLE, ask(cycle, "a", "b", 0).getReason());
    ReactiveMessenger clean = new ReactiveMessenger("clean", 3, 10, CHAIN, shared);
    ReactiveReply result = ask(clean, "d", "b", 0);
    assertEquals(ReplyStatus.OBSERVED, result.getStatus());
    assertEquals("d", result.getTo());
    assertEquals("clean", result.getBranchId());
    assertFalse(clean.hasUnresolvedCutoffs());
  }

  @Test
  public void testBudgetCountsWorkAndRejectsUncachedMiss() {
    SharedReplyCache shared = new SharedReplyCache();
    ReactiveMessenger first = new ReactiveMessenger("first", 4, 3, CHAIN, shared);
    assertEquals(ReplyStatus.OBSERVED, ask(first, "c", "a", 0).getStatus());
    ReactiveMessenger limited = new ReactiveMessenger("limited", 4, 1, CHAIN, shared);
    // Exactly one handler call is sufficient for c because a's proof is complete.
    assertEquals(ReplyStatus.OBSERVED, ask(limited, "b", "c", 0).getStatus());
    assertEquals(1, limited.getTotalDispatched());
    assertEquals(1, limited.getCacheHits());
    assertEquals(FailureReason.BUDGET_EXCEEDED, ask(limited, "d", "b", 0).getReason());
    assertEquals(1, limited.getBudgetCutoffs());
    assertTrue(limited.hasUnresolvedCutoffs());
    ReactiveMessenger retry = new ReactiveMessenger("retry", 4, 4, CHAIN, shared);
    assertEquals(ReplyStatus.OBSERVED, ask(retry, "d", "b", 0).getStatus());
    assertFalse(retry.hasUnresolvedCutoffs());
  }

  private static StarLoomResult limitedSearch(SimulationSnapshot base, int messages)
      throws IOException {
    return StarLoomEngine.solveIntents(
        base,
        ImmutableList.of(intent(present("r1", P))),
        EngineConfig.builder()
            .setSimulationMode(SimulationMode.CONCRETE)
            .setMaxDepth(2)
            .setMaxMessagesPerExpansion(messages)
            .setContributors(
                ImmutableList.of(new BgpPolicyRepairContributor(), new IgpRepairContributor()))
            .build());
  }

  @Test
  public void testMessageCutoffPreventsOptimalityClaim() throws IOException {
    SimulationSnapshot base = passiveChain();
    StarLoomResult full = limitedSearch(base, 64);
    assertTrue("A concrete unpassive repair exists", full.isSolved());
    assertTrue(full.isProvenOptimalInSearchSpace());
    StarLoomResult limited = limitedSearch(base, 1);
    assertTrue("A direct IGP proposal is still available", limited.isSolved());
    assertEquals(full.getBestCost(), limited.getBestCost());
    assertFalse(
        "One handler dispatch truncates the recursive underlay query",
        limited.isProvenOptimalInSearchSpace());
  }

  // M2. Check selective cloning, the expansion API, and physical forwarding versus route selection.

  @Test
  public void testPassiveEditCannotRewriteRemoteBase() throws IOException {
    String ospf = " ip ospf 1 area 0\n";
    SimulationSnapshot base =
        network(
            link(0, "10.0.12.1", ospf)
                + "router ospf 1\n router-id 1.1.1.1\n passive-interface GigabitEthernet0/0\n",
            link(0, "10.0.12.2", ospf) + "router ospf 1\n router-id 2.2.2.2\n",
            link(0, "10.0.34.1", ospf) + "router ospf 1\n router-id 3.3.3.3\n");
    Configuration remote = base.getConfigurations().get("r3");
    Map<?, ?> before = remote.getDefaultVrf().getOspfProcesses().get("1").getOspfNeighborConfigs();
    assertFalse(before.isEmpty());
    assertSame(before, remote.getDefaultVrf().getOspfProcesses().get("1").getOspfNeighborConfigs());
    Map<String, Configuration> after =
        BatfishConfigEditor.applyEditsSelective(
            base.getConfigurations(), base.getLayer3Topology(), ImmutableList.of(unpassive()));
    assertFalse(after.get("r1").getAllInterfaces().get(G0).getOspfPassive());
    assertTrue(base.getConfigurations().get("r1").getAllInterfaces().get(G0).getOspfPassive());
    // A freshly rebuilt but equal map is still a write to the shared, read-only process.
    assertSame(
        "Unrelated OSPF neighbor map replaced on base r3",
        before,
        remote.getDefaultVrf().getOspfProcesses().get("1").getOspfNeighborConfigs());
  }

  private static EvaluationOutcome evaluate(
      SimulationBackend backend,
      SimulationSnapshot base,
      List<StarLoomEdit> edits,
      List<NetworkIntent> goals)
      throws IOException {
    PolicySliceInspector inspector = new PolicySliceInspector(base);
    LocalizationResult initial = TriggerLocalizer.localizeIntents(base, inspector, goals);
    return backend.evaluate(
        base,
        inspector,
        goals,
        initial.getViolatedIntents(),
        StarLoomEdit.normalize(edits),
        ImmutableList.of(),
        IntentEvaluator.DEFAULT);
  }

  // Leave a second fault unsolved so the exact search expansion path is exercised.
  private static ExpansionState expand(
      SimulationSnapshot base, StarLoomEdit first, SymbolicConstraint... requirements)
      throws IOException {
    List<NetworkIntent> goals = new ArrayList<>();
    for (SymbolicConstraint requirement : requirements) {
      goals.add(intent(requirement));
    }
    List<StarLoomEdit> edits = ImmutableList.of(first);
    SimulationBackend backend = new SelectiveSymbolicBackend(false);
    EvaluationOutcome result = evaluate(backend, base, edits, goals);
    assertTrue(result.ranSymbolicSimulation());
    assertFalse(result.ranConcreteSimulation());
    assertFalse("The first edit must leave a residual goal", result.isSatisfied());
    ExpansionState state =
        backend.prepareExpansion(base, goals, edits, result, IntentEvaluator.DEFAULT);
    assertNotNull("A valid, unsolved candidate must be expandable", state);
    assertFalse(state.ranConcreteSimulation());
    assertTrue(state.getSnapshot().isSymbolicOverlay());
    return state;
  }

  private static AbstractRoute installed(SimulationSnapshot snap, Prefix prefix) {
    AbstractRoute route = new ConstraintEvaluator(snap).findOverallBestRoute("r1", VRF, prefix);
    assertNotNull("No installed route to " + prefix, route);
    return route;
  }

  private static List<Set<Ip>> pathSets(SimulationSnapshot snap) {
    return ImmutableList.of(
        snap.getBgpRoutes("r1", VRF).stream()
            .filter(r -> P.equals(r.getNetwork()))
            .map(Bgpv4Route::getNextHopIp)
            .collect(Collectors.toSet()),
        snap.getMainRibRoutes("r1", VRF).stream()
            .filter(r -> P.equals(r.getNetwork()))
            .map(AbstractRoute::getNextHopIp)
            .collect(Collectors.toSet()));
  }

  @Test
  public void testOverlayRetainsBothEcmpRibs() throws IOException {
    SimulationSnapshot base = twoOrigins(BLOCK + "!\n", " maximum-paths 2\n");
    StarLoomEdit flip = flipInbound();
    SimulationSnapshot reference = replay(base, ImmutableList.of(flip));
    Set<Ip> both = ImmutableSet.of(Ip.parse("10.0.12.2"), Ip.parse("10.0.13.2"));
    assertEquals(ImmutableList.of(both, both), pathSets(reference));
    SimulationSnapshot overlay =
        expand(base, flip, reach(), num("r1", LOCAL_PREF, EQ, 150)).getSnapshot();
    assertEquals(
        ImmutableSet.of("r2", "r3"),
        overlay.getForwardingGraphs().get(P).getForwardedTargets("r1"));
    assertEquals(
        "BGP and main RIB next hops must agree with two-way forwarding",
        pathSets(reference),
        pathSets(overlay));
  }

  @Test
  public void testOverlayBgpDistance() throws IOException {
    SimulationSnapshot base = _blockedImport;
    StarLoomEdit first = flipInbound();
    SimulationSnapshot reference = replay(base, ImmutableList.of(first));
    int distance = installed(reference, P).getAdministrativeCost();
    assertEquals(20, distance);
    SymbolicConstraint ad = num("r1", RouteField.ADMIN_DISTANCE, EQ, distance);
    ExpansionState state = expand(base, first, ad, num("r1", LOCAL_PREF, EQ, 150));
    assertTrue(state.getLocalization().getIntactIntents().contains(intent(ad)));
    assertEquals(
        "Localized eBGP distance must survive materialization",
        distance,
        installed(state.getSnapshot(), P).getAdministrativeCost());
  }

  @Test
  public void testOverlayOspfRecursiveIbgp() throws IOException {
    SimulationSnapshot base = passiveChain();
    SimulationSnapshot reference = replay(base, ImmutableList.of(unpassive()));
    ExpansionState state = expand(base, unpassive(), waypoint(), num("r1", LOCAL_PREF, EQ, 150));
    SimulationSnapshot overlay = state.getSnapshot();
    assertEquals(RoutingProtocol.IBGP, installed(reference, P).getProtocol());
    assertEquals(installed(reference, P).getNextHopIp(), installed(overlay, P).getNextHopIp());
    assertTrue(new ConstraintEvaluator(overlay).evaluate(waypoint()));
    assertTrue(state.getInspector().getImportedRoutes(VRF, "r1", P).containsKey("r2"));
    assertEquals(installed(reference, LINK).getProtocol(), installed(overlay, LINK).getProtocol());
    assertEquals(
        "The resolved iBGP underlay is a forwarding OSPF route",
        installed(reference, LINK).getNextHop(),
        installed(overlay, LINK).getNextHop());
  }

  private static String isis(int id) {
    return "router isis CORE\n net 49.0001.0000.0000.000" + id + ".00\n is-type level-2-only\n!\n";
  }

  @Test
  public void testOverlayIsisMetricAndDistance() throws IOException {
    String settings = " ip router isis CORE\n";
    SimulationSnapshot base =
        network(
            link(0, "10.0.12.1", settings) + isis(1),
            link(0, "10.0.12.2", settings)
                + "interface Loopback0\n ip address 192.0.2.1 255.255.255.0\n"
                + settings
                + "!\n"
                + isis(2));
    StarLoomEdit first = edit(Kind.SET_ISIS_METRIC, "r1", G0, ImmutableMap.of("metric", "31"));
    SimulationSnapshot reference = replay(base, ImmutableList.of(first));
    AbstractRoute actual = installed(reference, P);
    assertEquals(RoutingProtocol.ISIS_L2, actual.getProtocol());
    assertTrue(actual.getMetric() > installed(base, P).getMetric());
    ExpansionState state = expand(base, first, num("r1", METRIC, EQ, actual.getMetric() + 1));
    AbstractRoute route = installed(state.getSnapshot(), P);
    assertEquals(
        "IS-IS metric, distance and next hop after the edit",
        ImmutableList.of(actual.getMetric(), actual.getAdministrativeCost(), actual.getNextHop()),
        ImmutableList.of(route.getMetric(), route.getAdministrativeCost(), route.getNextHop()));
  }

  @Test
  public void testRecursiveIbgpUsesPhysicalTransitRouter() throws IOException {
    SimulationSnapshot base = passiveChain();
    SimulationSnapshot reference = replay(base, ImmutableList.of(unpassive()));
    assertEquals(Ip.parse("10.0.23.2"), installed(reference, P).getNextHopIp());
    assertEquals(Ip.parse("10.0.12.2"), installed(reference, LINK).getNextHopIp());
    // r1 has a single physical link to r2, and no direct link to r3.
    Set<String> transit = reference.getForwardingGraphs().get(P).getForwardedTargets("r1");
    assertEquals("The recursively resolved hop must traverse r2", ImmutableSet.of("r2"), transit);
    assertTrue(new ConstraintEvaluator(reference).evaluate(waypoint()));
  }

  @Test
  public void testStaticWinnerKeepsBgpCandidate() throws IOException {
    SimulationSnapshot base = _blockedImport;
    StarLoomEdit first =
        edit(
            Kind.ADD_STATIC_ROUTE,
            "r1",
            "route",
            ImmutableMap.of("prefix", P.toString(), "nextHopIp", "10.0.12.2"));
    SimulationSnapshot routed = replay(base, ImmutableList.of(first));
    SimulationSnapshot reference = replay(routed, ImmutableList.of(flipInbound()));
    assertEquals(RoutingProtocol.STATIC, installed(reference, P).getProtocol());
    assertFalse(pathSets(reference).get(0).isEmpty());
    SimulationSnapshot overlay =
        expand(routed, flipInbound(), num("r1", LOCAL_PREF, EQ, 150)).getSnapshot();
    assertEquals(RoutingProtocol.STATIC, installed(overlay, P).getProtocol());
    assertEquals(pathSets(reference), pathSets(overlay));
    assertEquals(
        new PolicySliceInspector(reference).getImportedRoutes(VRF, "r1", P).keySet(),
        new PolicySliceInspector(overlay).getImportedRoutes(VRF, "r1", P).keySet());
  }

  @Test
  public void testShorterIbgpPathWinsBeforeDistance() throws IOException {
    SimulationSnapshot base =
        network(
            link(0, "10.0.12.1", "")
                + link(1, "10.0.13.1", "")
                + BLOCK
                + "!\n"
                + bgp(1, 101)
                + peer("10.0.12.2", 101, "INBOUND in")
                + peer("10.0.13.2", 103, ""),
            link(0, "10.0.12.2", "") + ORIGIN + bgp(2, 101) + NET + peer("10.0.12.1", 101, ""),
            link(0, "10.0.13.2", "")
                + ORIGIN.replace("192.0.2.1 ", "192.0.2.2 ")
                + bgp(3, 103)
                + NET
                + peer("10.0.13.1", 101, ""));
    assertEquals(RoutingProtocol.BGP, installed(base, P).getProtocol());
    SimulationSnapshot after = replay(base, ImmutableList.of(flipInbound()));
    assertEquals(RoutingProtocol.IBGP, installed(after, P).getProtocol());
    assertEquals(0, ((Bgpv4Route) installed(after, P)).getAsPath().length());
    SimulationSnapshot overlay =
        expand(base, flipInbound(), num("r1", LOCAL_PREF, EQ, 150)).getSnapshot();
    assertEquals(RoutingProtocol.IBGP, installed(overlay, P).getProtocol());
    assertEquals(pathSets(after), pathSets(overlay));
    assertEquals(
        ImmutableSet.of("r2"), overlay.getForwardingGraphs().get(P).getForwardedTargets("r1"));
  }

  @Test
  public void testOspfWinnerKeepsIbgpCandidate() throws IOException {
    String ospf = " ip ospf 1 area 0\n";
    SimulationSnapshot base =
        network(
            link(0, "10.0.12.1", "")
                + link(1, "10.0.13.1", ospf)
                + "router ospf 1\n router-id 1.1.1.1\n!\n"
                + BLOCK
                + "!\n"
                + bgp(1, 101)
                + peer("10.0.12.2", 101, "INBOUND in"),
            link(0, "10.0.12.2", "") + ORIGIN + bgp(2, 101) + NET + peer("10.0.12.1", 101, ""),
            link(0, "10.0.13.2", ospf)
                + "interface GigabitEthernet0/1\n ip address 192.0.2.2 255.255.255.0\n"
                + ospf
                + "!\nrouter ospf 1\n router-id 3.3.3.3\n");
    SimulationSnapshot after = replay(base, ImmutableList.of(flipInbound()));
    assertEquals(RoutingProtocol.OSPF, installed(after, P).getProtocol());
    assertEquals(ImmutableSet.of(Ip.parse("10.0.12.2")), pathSets(after).get(0));
    SimulationSnapshot overlay =
        expand(base, flipInbound(), num("r1", METRIC, EQ, 999)).getSnapshot();
    assertEquals(RoutingProtocol.OSPF, installed(overlay, P).getProtocol());
    assertEquals(pathSets(after).get(0), pathSets(overlay).get(0));
    assertEquals(
        ImmutableSet.of("r3"), overlay.getForwardingGraphs().get(P).getForwardedTargets("r1"));
  }

  // Session establishment, loss of transport, and the impact of a new peer on other prefixes.

  private static StarLoomEdit addPeer(boolean ibgp) {
    return edit(
        ibgp ? Kind.ADD_IBGP_PEER : Kind.ADD_EBGP_PEER,
        "r1",
        "bgp",
        ImmutableMap.of("peerDevice", "r2", "nextHopSelf", "true"));
  }

  private static SimulationSnapshot missingPeer(boolean ibgp) throws IOException {
    // Keep the iBGP session's source reachable independently of the advertised prefix.
    String route = ibgp ? "ip route 172.16.0.2 255.255.255.255 10.0.12.2\n" : "";
    String endpoint =
        ibgp ? "interface Loopback0\n ip address 172.16.0.2 255.255.255.255\n!\n" : "";
    return network(
        link(0, "10.0.12.1", "") + route + bgp(1, 101),
        link(0, "10.0.12.2", "")
            + endpoint
            + ORIGIN.replace("Loopback0", "Loopback1")
            + bgp(2, ibgp ? 101 : 102)
            + NET);
  }

  private static void checkNewSession(boolean ibgp) throws IOException {
    SimulationSnapshot base = missingPeer(ibgp);
    StarLoomEdit first = addPeer(ibgp);
    assertTrue(new PolicySliceInspector(base).getActivePeerDevices(VRF, "r1").isEmpty());
    SimulationSnapshot reference = replay(base, ImmutableList.of(first));
    ExpansionState state = expand(base, first, reach(), num("r1", LOCAL_PREF, EQ, 150));
    SimulationSnapshot overlay = state.getSnapshot();
    assertEquals(
        ImmutableList.of("r2"),
        new PolicySliceInspector(reference).getActivePeerDevices(VRF, "r1"));
    assertEquals(ImmutableList.of("r2"), state.getInspector().getActivePeerDevices(VRF, "r1"));
    assertEquals(installed(reference, P).getProtocol(), installed(overlay, P).getProtocol());
    assertTrue(new ConstraintEvaluator(reference).evaluate(reach()));
    assertTrue(new ConstraintEvaluator(overlay).evaluate(reach()));
    assertTrue(state.getInspector().getImportedRoutes(VRF, "r1", P).containsKey("r2"));
    // Apply the next recommendation to the original baseline WITH the new session.
    SymbolicConstraint lp = num("r1", LOCAL_PREF, EQ, 150);
    ReactiveDeviceHandler h =
        handler(overlay, ABSTRACT_BEHAVIORAL, ImmutableList.of(), new BgpPolicyRepairContributor());
    ReactiveReply next = root(new ReactiveMessenger("second", 4, 64, h), ImmutableList.of(lp));
    assertEquals(ReplyStatus.CONDITIONAL, next.getStatus());
    List<StarLoomEdit> combined = new ArrayList<>(next.getOptions().get(0).getEdits());
    combined.add(first);
    assertTrue(
        new ConstraintEvaluator(replay(base, combined)).evaluateAll(ImmutableList.of(lp, reach())));
    for (Configuration cfg : base.getConfigurations().values()) {
      assertTrue(cfg.getDefaultVrf().getBgpProcess().getActiveNeighbors().isEmpty());
    }
  }

  @Test
  public void testNewEbgpThenImportPolicy() throws IOException {
    checkNewSession(false);
  }

  @Test
  public void testNewIbgpThenImportPolicy() throws IOException {
    checkNewSession(true);
  }

  @Test
  public void testUnreachableIbgpIsNotEstablished() throws IOException {
    // r2 peers from Loopback0. The physical link does not route that loopback at r1.
    SimulationSnapshot base =
        network(
            link(0, "10.0.12.1", "") + bgp(1, 101),
            link(0, "10.0.12.2", "") + ORIGIN + bgp(2, 101) + NET);
    StarLoomEdit first = addPeer(true);
    SimulationSnapshot concrete = replay(base, ImmutableList.of(first));
    PolicySliceInspector reference = new PolicySliceInspector(concrete);
    assertTrue(reference.getActivePeerDevices(VRF, "r1").isEmpty());
    ExpansionState state = expand(base, first, num("r1", LOCAL_PREF, EQ, 150));
    assertEquals(
        "Configured and established iBGP sessions differ without loopback reachability",
        reference.getActivePeerDevices(VRF, "r1"),
        state.getInspector().getActivePeerDevices(VRF, "r1"));
  }

  private static SimulationSnapshot twoPrefixPeer() throws IOException {
    return network(
        link(0, "10.0.12.1", "") + bgp(1, 101),
        link(0, "10.0.12.2", "")
            + ORIGIN
            + "interface Loopback1\n ip address 198.51.100.1 255.255.255.0\n!\n"
            + bgp(2, 102)
            + NET
            + " network 198.51.100.0 mask 255.255.255.0\n");
  }

  private static NetworkIntent protectQ() {
    return NetworkIntent.ofConstraints(
        "keep Q isolated",
        "isolation",
        "r1",
        PrefixTarget.of(Q),
        ImmutableList.of(
            new SymbolicConstraint(
                forwarding("r1", PrefixTarget.of(Q), PRESENT), EQ, ofBool(false))));
  }

  @Test
  public void testNewSessionRechecksIsolatedPrefix() throws IOException {
    SimulationSnapshot base = twoPrefixPeer();
    NetworkIntent isolated = protectQ();
    List<NetworkIntent> goals = ImmutableList.of(intent(reach()), isolated);
    List<StarLoomEdit> edits = ImmutableList.of(addPeer(false));
    assertTrue(new ConstraintEvaluator(base).evaluateIntent(isolated));
    ConstraintEvaluator after = new ConstraintEvaluator(replay(base, edits));
    assertTrue(after.evaluate(reach()));
    assertFalse(after.evaluateIntent(isolated));
    EvaluationOutcome candidate = evaluate(new SelectiveSymbolicBackend(false), base, edits, goals);
    assertTrue(candidate.ranSymbolicSimulation());
    SymbolicSimulationResult trace = candidate.getSymbolicResult();
    assertFalse(
        "New session leaks Q. Simulated targets=" + trace.getSimulatedTargetPrefixes(),
        candidate.isSatisfied());
    assertTrue(trace.getRegressedIntactIntents().contains(isolated));
  }

  @Test
  public void testBarePeerSolutionCannotLeakProtectedPrefix() throws IOException {
    SimulationSnapshot base = twoPrefixPeer();
    SymbolicConstraint bgpRoute =
        new SymbolicConstraint(
            bestRoute("r1", ONE, RouteField.PROTOCOL),
            EQ,
            ConstraintValue.ofProtocol(RoutingProtocol.BGP));
    List<NetworkIntent> goals = ImmutableList.of(intent(reach()), intent(bgpRoute), protectQ());
    // A bare peer consumes all 6 cost units. No existing policy blocks Q.
    EngineConfig config =
        EngineConfig.builder()
            .setSimulationMode(SimulationMode.SELECTIVE_SYMBOLIC)
            .setMaxDepth(1)
            .setMaxCost(6)
            .setContributors(ImmutableList.of(new MissingChannelRepairContributor()))
            .build();
    StarLoomResult result = StarLoomEngine.solveIntents(base, goals, config);
    if (result.isSolved()) {
      List<StarLoomEdit> chosen = result.getBestSolution().getNormalizedEdits();
      ConstraintEvaluator after = new ConstraintEvaluator(replay(base, chosen));
      assertTrue("Unsafe solution " + chosen + " spills Q", after.evaluateIntent(protectQ()));
      assertTrue(goals.stream().allMatch(after::evaluateIntent));
    }
    assertFalse("No cost-6 bare peer can filter just Q", result.isSolved());
  }

  @Test
  public void testTransportAclRemovesEstablishedSession() throws IOException {
    String filter =
        "ip access-list extended TRANSIT\n deny ip any 10.0.12.0 0.0.0.3\n"
            + " permit ip any any\n!\n";
    SimulationSnapshot base =
        network(
            filter + link(0, "10.0.12.1", "") + bgp(1, 101) + peer("10.0.12.2", 102, ""),
            link(0, "10.0.12.2", "") + ORIGIN + bgp(2, 102) + NET + peer("10.0.12.1", 101, ""));
    assertTrue(new ConstraintEvaluator(base).evaluate(reach()));
    StarLoomEdit first =
        edit(
            Kind.ATTACH_INTERFACE_ACL,
            "r1",
            G0,
            ImmutableMap.of("aclName", "TRANSIT", "direction", "out"));
    SimulationSnapshot reference = replay(base, ImmutableList.of(first));
    assertTrue(new PolicySliceInspector(reference).getActivePeerDevices(VRF, "r1").isEmpty());
    assertFalse(new ConstraintEvaluator(reference).evaluate(present("r1", P)));
    ExpansionState state = expand(base, first, num("r1", LOCAL_PREF, EQ, 150));
    assertEquals(
        "The overlay must withdraw a session when transport no longer works",
        ImmutableList.of(ImmutableList.of(), false),
        ImmutableList.of(
            state.getInspector().getActivePeerDevices(VRF, "r1"),
            new ConstraintEvaluator(state.getSnapshot()).evaluate(present("r1", P))));
  }

  // Data-plane permissions, isolation, and concrete validation of the second edit.

  private static final String FILTER =
      "ip access-list extended FILTER\n deny ip any 192.0.2.0 0.0.0.255\n permit ip any any\n!\n";

  private static void checkAclCascade(boolean inbound) throws IOException {
    String out = inbound ? "" : " ip access-group FILTER out\n";
    String in = inbound ? " ip access-group FILTER in\n" : "";
    SimulationSnapshot base =
        network(
            FILTER
                + link(0, "10.0.12.1", out)
                + BLOCK
                + "!\n"
                + bgp(1, 101)
                + peer("10.0.12.2", 102, "INBOUND in"),
            FILTER
                + link(0, "10.0.12.2", in)
                + ORIGIN
                + bgp(2, 102)
                + NET
                + peer("10.0.12.1", 101, ""));
    StarLoomEdit first = flipInbound();
    SimulationSnapshot reference = replay(base, ImmutableList.of(first));
    ExpansionState state = expand(base, first, reach());
    assertTrue(new ConstraintEvaluator(reference).evaluate(present("r1", P)));
    assertFalse(new ConstraintEvaluator(reference).evaluate(reach()));
    assertFalse(new ConstraintEvaluator(state.getSnapshot()).evaluate(reach()));
    assertEquals(1, state.getLocalization().getTriggers().size());
    assertEquals(1, state.getLocalization().getTriggers().get(0).getAclBlockedRows().size());
    String action = state.getInspector().getAclBlockedRows("r1", P).get(0).getAction();
    assertTrue(action, action.contains(inbound ? "blocked_in" : "blocked_out"));
    for (SimulationSnapshot snap : ImmutableList.of(reference, state.getSnapshot())) {
      ReactiveDeviceHandler h =
          handler(snap, ABSTRACT_BEHAVIORAL, ImmutableList.of(), new AclRepairContributor());
      ReactiveReply next = root(new ReactiveMessenger("acl", 3, 10, h), ImmutableList.of(reach()));
      assertEquals(ReplyStatus.CONDITIONAL, next.getStatus());
      List<StarLoomEdit> edits = new ArrayList<>(next.getOptions().get(0).getEdits());
      assertEquals(inbound ? "r2" : "r1", edits.get(0).getDevice());
      edits.add(first);
      assertTrue(new ConstraintEvaluator(replay(base, edits)).evaluate(reach()));
    }
  }

  @Test
  public void testPolicyThenOutboundAcl() throws IOException {
    checkAclCascade(false);
  }

  @Test
  public void testPolicyThenInboundAcl() throws IOException {
    checkAclCascade(true);
  }

  @Test
  public void testParallelLinkCannotBypassSelectedAcl() throws IOException {
    SimulationSnapshot base =
        network(
            FILTER
                + link(0, "10.0.12.1", " ip access-group FILTER out\n")
                + link(1, "10.0.14.1", "")
                + BLOCK
                + "!\n"
                + bgp(1, 101)
                + peer("10.0.12.2", 102, "INBOUND in"),
            link(0, "10.0.12.2", "")
                + link(1, "10.0.14.2", "")
                + ORIGIN
                + bgp(2, 102)
                + NET
                + peer("10.0.12.1", 101, ""));
    List<StarLoomEdit> edits = ImmutableList.of(flipInbound());
    SimulationSnapshot after = replay(base, edits);
    assertEquals(Ip.parse("10.0.12.2"), installed(after, P).getNextHopIp());
    assertFalse(new ConstraintEvaluator(after).evaluate(reach()));
    EvaluationOutcome result =
        evaluate(
            new SelectiveSymbolicBackend(false), base, edits, ImmutableList.of(intent(reach())));
    assertTrue(result.ranSymbolicSimulation());
    assertFalse(
        "The unselected link to the same peer cannot carry this blocked route",
        result.isSatisfied());
  }

  private static SimulationSnapshot filteredEcmp() throws IOException {
    return network(
        FILTER
            + link(0, "10.0.12.1", " ip access-group FILTER out\n")
            + link(1, "10.0.13.1", "")
            + BLOCK
            + "!\n"
            + bgp(1, 101)
            + " maximum-paths 2\n"
            + peer("10.0.12.2", 102, "INBOUND in")
            + peer("10.0.13.2", 102, "INBOUND in"),
        link(0, "10.0.12.2", "") + ORIGIN + bgp(2, 102) + NET + peer("10.0.12.1", 101, ""),
        link(0, "10.0.13.2", "")
            + ORIGIN.replace("192.0.2.1 ", "192.0.2.2 ")
            + bgp(3, 102)
            + NET
            + peer("10.0.13.1", 101, ""));
  }

  @Test
  public void testScopedPermissionOnBlockedEcmpLeg() throws IOException {
    SimulationSnapshot base = filteredEcmp();
    List<StarLoomEdit> edits = ImmutableList.of(flipInbound());
    SymbolicConstraint permit =
        new SymbolicConstraint(
            ObservationPoint.forwardingScoped("r1", ONE, RouteField.DATA_PLANE_PERMITTED, G0),
            EQ,
            ofBool(true));
    ConstraintEvaluator after = new ConstraintEvaluator(replay(base, edits));
    assertTrue(after.evaluate(reach()));
    assertFalse(after.evaluate(permit));
    EvaluationOutcome result =
        evaluate(
            new SelectiveSymbolicBackend(false), base, edits, ImmutableList.of(intent(permit)));
    assertTrue(result.ranSymbolicSimulation());
    assertFalse("The other ECMP leg cannot witness permission on " + G0, result.isSatisfied());
  }

  @Test
  public void testOneOpenEcmpLegSufficesForReachability() throws IOException {
    SimulationSnapshot base = filteredEcmp();
    List<StarLoomEdit> edits = ImmutableList.of(flipInbound());
    SimulationSnapshot after = replay(base, edits);
    assertTrue(new ConstraintEvaluator(after).evaluate(reach()));
    assertEquals(
        ImmutableSet.of("r3"), after.getForwardingGraphs().get(P).getForwardedTargets("r1"));
    EvaluationOutcome result =
        evaluate(
            new SelectiveSymbolicBackend(false), base, edits, ImmutableList.of(intent(reach())));
    assertTrue(
        "r3 supplies a path: " + result.getSymbolicResult().getConflicts(), result.isSatisfied());
  }

  @Test
  public void testForwardingIsolationAllowsRibPresence() throws IOException {
    SimulationSnapshot base =
        network(
            FILTER + link(0, "10.0.12.1", "") + bgp(1, 101) + peer("10.0.12.2", 102, ""),
            link(0, "10.0.12.2", "") + ORIGIN + bgp(2, 102) + NET + peer("10.0.12.1", 101, ""));
    List<StarLoomEdit> edits =
        ImmutableList.of(
            edit(
                Kind.ATTACH_INTERFACE_ACL,
                "r1",
                G0,
                ImmutableMap.of("aclName", "FILTER", "direction", "out")));
    SymbolicConstraint isolate =
        new SymbolicConstraint(forwarding("r1", ONE, PRESENT), EQ, ofBool(false));
    List<NetworkIntent> goals = ImmutableList.of(intent(isolate), intent(present("r1", P)));
    ConstraintEvaluator after = new ConstraintEvaluator(replay(base, edits));
    assertTrue(goals.stream().allMatch(after::evaluateIntent));
    EvaluationOutcome result = evaluate(new SelectiveSymbolicBackend(false), base, edits, goals);
    SymbolicSimulationResult trace = result.getSymbolicResult();
    assertTrue(trace.getSatisfiedViolatedIntents().contains(intent(isolate)));
    assertTrue(
        "ACL isolation requires no route withdrawal: " + trace.getConflicts(),
        result.isSatisfied());
  }

  @Test
  public void testNonDefaultVrfAclCascade() throws IOException {
    String blue = "ip vrf BLUE\n rd 100:1\n!\n";
    String vrf = " ip vrf forwarding BLUE\n ip address";
    SimulationSnapshot base =
        network(
            blue
                + FILTER
                + link(0, "10.0.12.1", " ip access-group FILTER out\n").replace(" ip address", vrf),
            blue + (link(0, "10.0.12.2", "") + ORIGIN).replace(" ip address", vrf));
    StarLoomEdit first =
        edit(
            Kind.ADD_STATIC_ROUTE,
            "r1",
            "route",
            ImmutableMap.of("vrf", "BLUE", "prefix", P.toString(), "nextHopIp", "10.0.12.2"));
    SimulationSnapshot reference = replay(base, ImmutableList.of(first));
    SymbolicConstraint blueReach =
        new SymbolicConstraint(forwarding("BLUE", "r1", ONE, PRESENT), EQ, ofBool(true));
    assertFalse(new ConstraintEvaluator(reference).evaluate(blueReach));
    assertEquals(1, new PolicySliceInspector(reference).getAclBlockedRows("BLUE", "r1", P).size());
    ExpansionState state = expand(base, first, blueReach);
    assertEquals(1, state.getInspector().getAclBlockedRows("BLUE", "r1", P).size());
    assertTrue(state.getInspector().getAclBlockedRows(VRF, "r1", P).isEmpty());
    ReactiveDeviceHandler h =
        handler(
            state.getSnapshot(),
            ABSTRACT_BEHAVIORAL,
            ImmutableList.of(),
            new AclRepairContributor());
    ReactiveMessenger bus = new ReactiveMessenger("vrf", 4, 10, h);
    ReactiveReply reply =
        bus.dispatch(
            ReactiveQuery.request(
                bus.nextQueryId(),
                bus.getBranchId(),
                "engine_trigger",
                "r1",
                new MessageScope("BLUE", "ipv4-unicast", ImmutableList.of(ONE)),
                ImmutableList.of(blueReach),
                0));
    int localized = state.getLocalization().getTriggers().get(0).getAclBlockedRows().size();
    assertEquals(
        "BLUE blocked rows localized=" + localized + ", repair=" + reply.getStatus(),
        ImmutableList.of(1, ReplyStatus.CONDITIONAL),
        ImmutableList.of(localized, reply.getStatus()));
  }

  @Test
  public void testOutboundAclEditExposesInboundAcl() throws IOException {
    SimulationSnapshot base =
        network(
            FILTER
                + link(0, "10.0.12.1", " ip access-group FILTER out\n")
                + bgp(1, 101)
                + peer("10.0.12.2", 102, ""),
            FILTER
                + link(0, "10.0.12.2", " ip access-group FILTER in\n")
                + ORIGIN
                + bgp(2, 102)
                + NET
                + peer("10.0.12.1", 101, ""));
    StarLoomEdit first = edit(Kind.FLIP_ACL_LINE, "r1", "FILTER", ImmutableMap.of("index", "0"));
    assertTrue(
        new PolicySliceInspector(base)
            .getAclBlockedRows("r1", P)
            .get(0)
            .getAction()
            .contains("outgoing"));
    SimulationSnapshot after = replay(base, ImmutableList.of(first));
    assertTrue(
        new PolicySliceInspector(after)
            .getAclBlockedRows("r1", P)
            .get(0)
            .getAction()
            .contains("incoming"));
    ExpansionState state = expand(base, first, reach());
    assertFalse(new ConstraintEvaluator(state.getSnapshot()).evaluate(reach()));
    assertEquals(1, state.getLocalization().getTriggers().get(0).getAclBlockedRows().size());
    ReactiveDeviceHandler h =
        handler(
            state.getSnapshot(),
            ABSTRACT_BEHAVIORAL,
            ImmutableList.of(),
            new AclRepairContributor());
    ReactiveReply reply = root(new ReactiveMessenger("acl", 4, 20, h), ImmutableList.of(reach()));
    assertEquals(ReplyStatus.CONDITIONAL, reply.getStatus());
    List<StarLoomEdit> edits = new ArrayList<>(reply.getOptions().get(0).getEdits());
    assertEquals("r2", edits.get(0).getDevice());
    edits.add(first);
    assertTrue(new ConstraintEvaluator(replay(base, edits)).evaluate(reach()));
  }

  private static void checkAclFirst(boolean block) throws IOException {
    String binding = block ? "" : " ip access-group FILTER out\n";
    SimulationSnapshot base =
        network(
            FILTER
                + link(0, "10.0.12.1", binding)
                + "route-map INBOUND permit 10\n!\n"
                + bgp(1, 101)
                + peer("10.0.12.2", 102, "INBOUND in"),
            link(0, "10.0.12.2", "") + ORIGIN + bgp(2, 102) + NET + peer("10.0.12.1", 101, ""));
    StarLoomEdit first =
        block
            ? edit(
                Kind.ATTACH_INTERFACE_ACL,
                "r1",
                G0,
                ImmutableMap.of("aclName", "FILTER", "direction", "out"))
            : edit(Kind.FLIP_ACL_LINE, "r1", "FILTER", ImmutableMap.of("index", "0"));
    SymbolicConstraint access =
        new SymbolicConstraint(forwarding("r1", ONE, PRESENT), EQ, ofBool(!block));
    SymbolicConstraint attr = num("r1", LOCAL_PREF, EQ, 150);
    assertFalse(new ConstraintEvaluator(base).evaluate(access));
    SimulationSnapshot reference = replay(base, ImmutableList.of(first));
    assertTrue(new ConstraintEvaluator(reference).evaluate(access));
    ExpansionState state = expand(base, first, access, attr);
    assertEquals(
        new PolicySliceInspector(reference).getAclBlockedRows("r1", P).size(),
        state.getInspector().getAclBlockedRows("r1", P).size());
    assertTrue(state.getLocalization().getIntactIntents().contains(intent(access)));
    assertTrue(new ConstraintEvaluator(state.getSnapshot()).evaluate(access));
    ReactiveDeviceHandler h =
        handler(
            state.getSnapshot(),
            ABSTRACT_BEHAVIORAL,
            ImmutableList.of(intent(access)),
            new BgpPolicyRepairContributor());
    ReactiveReply reply = root(new ReactiveMessenger("policy", 4, 20, h), ImmutableList.of(attr));
    assertEquals(ReplyStatus.CONDITIONAL, reply.getStatus());
    List<StarLoomEdit> edits = new ArrayList<>(reply.getOptions().get(0).getEdits());
    edits.add(first);
    assertTrue(
        new ConstraintEvaluator(replay(base, edits)).evaluateAll(ImmutableList.of(access, attr)));
    assertFalse(new ConstraintEvaluator(base).evaluate(access));
  }

  @Test
  public void testBlockAclThenPreference() throws IOException {
    checkAclFirst(true);
  }

  @Test
  public void testUnblockAclThenPreference() throws IOException {
    checkAclFirst(false);
  }

  @Test
  public void testPermittedOwnerDefeatsPrefixIsolation() throws IOException {
    // r2 owns .77 and the ACL explicitly permits it. A handful of probes cannot prove isolation.
    String allowOne =
        "ip access-list extended SINGLE\n permit ip any host 192.0.2.77\n"
            + " deny ip any 192.0.2.0 0.0.0.255\n permit ip any any\n!\n";
    SimulationSnapshot base =
        network(
            allowOne + link(0, "10.0.12.1", "") + bgp(1, 101) + peer("10.0.12.2", 102, ""),
            link(0, "10.0.12.2", "")
                + ORIGIN.replace("192.0.2.1 ", "192.0.2.77 ")
                + bgp(2, 102)
                + NET
                + peer("10.0.12.1", 101, ""));
    StarLoomEdit attach =
        edit(
            Kind.ATTACH_INTERFACE_ACL,
            "r1",
            G0,
            ImmutableMap.of("aclName", "SINGLE", "direction", "out"));
    Ip destination = Ip.parse("192.0.2.77");
    List<StarLoomEdit> edits = ImmutableList.of(attach);
    SimulationSnapshot after = replay(base, edits);
    assertTrue(after.getIpOwners().get(destination).contains("r2"));
    assertEquals(Ip.parse("10.0.12.2"), installed(after, P).getNextHopIp());
    Configuration r1 = after.getConfigurations().get("r1");
    Flow flow =
        Flow.builder()
            .setIngressNode("r1")
            .setIngressInterface(G0)
            .setSrcIp(Ip.parse("10.0.12.1"))
            .setDstIp(destination)
            .build();
    assertEquals(
        LineAction.PERMIT,
        r1.getAllInterfaces()
            .get(G0)
            .getOutgoingFilter()
            .filter(flow, G0, r1.getIpAccessLists(), r1.getIpSpaces())
            .getAction());
    SymbolicConstraint isolate =
        new SymbolicConstraint(forwarding("r1", ONE, PRESENT), EQ, ofBool(false));
    List<NetworkIntent> goals = ImmutableList.of(intent(isolate));
    assertFalse(new ConstraintEvaluator(base).evaluate(isolate));
    boolean concrete = new ConstraintEvaluator(after).evaluate(isolate);
    EvaluationOutcome outcome = evaluate(new SelectiveSymbolicBackend(false), base, edits, goals);
    boolean symbolic =
        outcome.getSymbolicResult().getSatisfiedViolatedIntents().contains(goals.get(0));
    StarLoomResult checked = solvePolicy(after, goals, SimulationMode.CONCRETE);
    boolean zeroCost = checked.isSolved() && checked.getBestCost() == 0;
    assertEquals(
        "A evaluator, B intent classifier, zero-cost solution on .77. Full B outcome="
            + outcome.isSatisfied(),
        ImmutableList.of(false, false, false),
        ImmutableList.of(concrete, symbolic, zeroCost));
  }

  // Symbolic goal evaluation and replay of solutions produced by the engine.

  private static StarLoomResult solvePolicy(
      SimulationSnapshot base, List<NetworkIntent> goals, SimulationMode mode) throws IOException {
    return StarLoomEngine.solveIntents(
        base,
        goals,
        EngineConfig.builder()
            .setSimulationMode(mode)
            .setMaxDepth(1)
            .setMaxCost(2)
            .setContributors(ImmutableList.of(new BgpPolicyRepairContributor()))
            .build());
  }

  @Test
  public void testSolvedPrefixListMustReplay() throws IOException {
    SimulationSnapshot base = shadowedPermit();
    List<NetworkIntent> goals = ImmutableList.of(intent(reach()));
    StarLoomResult concrete = solvePolicy(base, goals, SimulationMode.CONCRETE);
    assertTrue(concrete.isSolved());
    assertEquals(2, concrete.getBestCost());
    StarLoomResult symbolic = solvePolicy(base, goals, SimulationMode.SELECTIVE_SYMBOLIC);
    assertTrue("A cost-2 rebind exists", symbolic.isSolved());
    List<StarLoomEdit> selected = symbolic.getBestSolution().getNormalizedEdits();
    assertTrue(
        "A verified solution must work under first-match evaluation: " + selected,
        new ConstraintEvaluator(replay(base, selected)).evaluate(reach()));
  }

  private static void checkPrefixEntry(Map<String, String> params, boolean permit)
      throws IOException {
    SimulationSnapshot base =
        inbound(
            "ip prefix-list OLD permit 198.51.100.0/24\n"
                + "route-map INBOUND permit 10\n match ip address prefix-list OLD\n");
    List<StarLoomEdit> edits =
        ImmutableList.of(edit(Kind.ADD_PREFIX_LIST_ENTRY, "r1", "OLD", params));
    assertFalse(new ConstraintEvaluator(base).evaluate(reach()));
    assertEquals(permit, new ConstraintEvaluator(replay(base, edits)).evaluate(reach()));
    EvaluationOutcome result =
        evaluate(
            new SelectiveSymbolicBackend(false), base, edits, ImmutableList.of(intent(reach())));
    assertTrue(result.ranSymbolicSimulation());
    assertEquals(
        "Prefix-list entry " + params + " evaluated on " + P, permit, result.isSatisfied());
    assertEquals(
        permit, result.getSymbolicResult().getSatisfiedViolatedIntents().contains(intent(reach())));
  }

  @Test
  public void testAppendedExactPermit() throws IOException {
    checkPrefixEntry(ImmutableMap.of("prefix", P.toString(), "action", "PERMIT"), true);
  }

  @Test
  public void testAppendedDenyCannotGrantAccess() throws IOException {
    checkPrefixEntry(ImmutableMap.of("prefix", P.toString(), "action", "DENY"), false);
  }

  @Test
  public void testPrefixLengthRangeMatchesMoreSpecific() throws IOException {
    checkPrefixEntry(
        ImmutableMap.of("prefix", "192.0.0.0/16", "ge", "24", "le", "24", "action", "PERMIT"),
        true);
  }

  @Test
  public void testPrefixLengthRangeRejectsShorterMask() throws IOException {
    checkPrefixEntry(
        ImmutableMap.of("prefix", "192.0.0.0/16", "ge", "25", "le", "26", "action", "PERMIT"),
        false);
  }

  private static void checkCommunityEntry(boolean match) throws IOException {
    SimulationSnapshot base = colored("standard COLOR permit 101:7", "102:1");
    String action = match ? "PERMIT" : "DENY";
    List<StarLoomEdit> edits =
        ImmutableList.of(
            edit(
                Kind.ADD_COMMUNITY_LIST_ENTRY,
                "r1",
                "COLOR",
                ImmutableMap.of("action", action, "communities", "102:1")));
    assertTrue(new ConstraintEvaluator(base).evaluate(reach()));
    assertEquals(match, new ConstraintEvaluator(replay(base, edits)).evaluate(absent()));
    EvaluationOutcome result =
        evaluate(
            new SelectiveSymbolicBackend(false), base, edits, ImmutableList.of(intent(absent())));
    assertTrue(result.ranSymbolicSimulation());
    assertEquals(
        action + " 102:1 in COLOR controls the outer deny clause",
        match,
        result.getSymbolicResult().getSatisfiedViolatedIntents().contains(intent(absent())));
    assertEquals(match, result.isSatisfied());
  }

  @Test
  public void testCommunityListDenyIsNotAMatch() throws IOException {
    checkCommunityEntry(false);
  }

  @Test
  public void testCommunityListPermitActivatesDeny() throws IOException {
    checkCommunityEntry(true);
  }

  private static SymbolicConstraint nextHop(String address) {
    return new SymbolicConstraint(
        bestRoute("r1", ONE, RouteField.NEXT_HOP_IP), EQ, ConstraintValue.ofIp(Ip.parse(address)));
  }

  @Test
  public void testHybridChecksTheActualNextHop() throws IOException {
    SimulationMode mode = SimulationMode.SYMBOLIC_THEN_CONCRETE;
    StarLoomResult valid =
        solvePolicy(
            _blockedImport, ImmutableList.of(intent(reach()), intent(nextHop("10.0.12.2"))), mode);
    assertTrue(valid.isSolved());
    assertTrue(valid.getConcreteSimulationsRun() > 0);
    assertTrue(valid.getSymbolicSimulationsRun() > 0);
    StarLoomResult wrong =
        solvePolicy(
            _blockedImport, ImmutableList.of(intent(reach()), intent(nextHop("10.0.13.2"))), mode);
    assertFalse(wrong.isSolved());
  }

  @Test
  public void testWrongNextHopCannotBeCertified() throws IOException {
    SimulationSnapshot base = _blockedImport;
    SymbolicConstraint other = nextHop("10.0.13.2");
    List<NetworkIntent> goals = ImmutableList.of(intent(reach()), intent(other));
    StarLoomResult symbolic = solvePolicy(base, goals, SimulationMode.SELECTIVE_SYMBOLIC);
    assertFalse(solvePolicy(base, goals, SimulationMode.CONCRETE).isSolved());
    if (symbolic.isSolved()) {
      List<StarLoomEdit> selected = symbolic.getBestSolution().getNormalizedEdits();
      SimulationSnapshot replayed = replay(base, selected);
      assertTrue(
          "Certified " + other + " with next hop " + installed(replayed, P).getNextHopIp(),
          new ConstraintEvaluator(replayed).evaluate(other));
    }
    assertFalse("No candidate can supply the requested next hop", symbolic.isSolved());
  }

  @Test
  public void testAbsentForwardingDoesNotWitnessZeroPaths() {
    SimulationSnapshot base = _blockedImport;
    SymbolicConstraint zero =
        new SymbolicConstraint(forwarding("r1", ONE, RouteField.NEXT_HOP_COUNT), EQ, ofLong(0));
    List<NetworkIntent> goals = ImmutableList.of(intent(zero));
    assertFalse(new ConstraintEvaluator(base).evaluate(zero));
    SymbolicSimulationResult result =
        SelectiveSymbolicSimulator.simulate(
            base,
            new PolicySliceInspector(base),
            SymbolicRepairPlan.builder().addTargetPrefix(P).build(),
            goals,
            goals);
    assertTrue(
        "Counting forwarding paths requires reachability, as in ConstraintEvaluator",
        result.getUnsatisfiedViolatedIntents().contains(intent(zero)));
  }

  @Test
  public void testCommunitySetMustActuallyBePresent() throws IOException {
    SimulationSnapshot base = _blockedImport;
    SymbolicConstraint need =
        new SymbolicConstraint(
            bestRoute("r1", ONE, RouteField.COMMUNITIES),
            ConstraintOp.CONTAINS_ALL,
            ConstraintValue.ofCommunitySet(
                ImmutableSet.of(StandardCommunity.of(101, 1), StandardCommunity.of(101, 2))));
    List<StarLoomEdit> edits = ImmutableList.of(flipInbound());
    ConstraintEvaluator after = new ConstraintEvaluator(replay(base, edits));
    assertTrue(after.evaluate(reach()));
    assertFalse(after.evaluate(need));
    EvaluationOutcome symbolic =
        evaluate(new SelectiveSymbolicBackend(false), base, edits, ImmutableList.of(intent(need)));
    assertFalse("An empty set does not contain both named communities", symbolic.isSatisfied());
  }

  private static SimulationSnapshot twoImportedPrefixes() throws IOException {
    return network(
        link(0, "10.0.12.1", "")
            + BLOCK
            + " set local-preference 200\n!\n"
            + bgp(1, 101)
            + peer("10.0.12.2", 102, "INBOUND in"),
        link(0, "10.0.12.2", "")
            + ORIGIN
            + "interface Loopback1\n ip address 198.51.100.1 255.255.255.0\n!\n"
            + bgp(2, 102)
            + NET
            + " network 198.51.100.0 mask 255.255.255.0\n"
            + peer("10.0.12.1", 101, ""));
  }

  @Test
  public void testOverlayKeepsUntouchedBgpSibling() throws IOException {
    // Q is connected on r2, but r1 learns it only via BGP. Clause 10 matches P alone.
    SimulationSnapshot base = twoImportedPrefixes();
    SimulationSnapshot reference = replay(base, ImmutableList.of(flipInbound()));
    SimulationSnapshot overlay =
        expand(base, flipInbound(), reach(), num("r1", LOCAL_PREF, EQ, 150)).getSnapshot();
    SymbolicConstraint sibling =
        new SymbolicConstraint(bestRoute("r1", PrefixTarget.of(Q), LOCAL_PREF), EQ, ofLong(200));
    assertTrue(new ConstraintEvaluator(base).evaluate(sibling));
    assertTrue(new ConstraintEvaluator(reference).evaluate(sibling));
    assertEquals(
        ImmutableSet.of("r2"), overlay.getForwardingGraphs().get(Q).getForwardedTargets("r1"));
    assertTrue(overlay.getBgpRoutes("r1", VRF).stream().anyMatch(r -> Q.equals(r.getNetwork())));
    assertTrue(
        "Q must remain installed when only P changes",
        new ConstraintEvaluator(overlay).evaluate(present("r1", Q)));
    assertTrue(new ConstraintEvaluator(overlay).evaluate(sibling));
  }

  @Test
  public void testOverlayRefreshesRecursiveUnderlayForwarding() throws IOException {
    SimulationSnapshot base = passiveLoopbackChain();
    Prefix loopback = Prefix.parse("198.51.100.2/32");
    SimulationSnapshot reference = replay(base, ImmutableList.of(unpassive()));
    assertEquals(loopback.getStartIp(), installed(reference, P).getNextHopIp());
    SymbolicConstraint underlay =
        new SymbolicConstraint(
            forwarding("r1", PrefixTarget.of(loopback), PRESENT), EQ, ofBool(true));
    assertFalse(new ConstraintEvaluator(base).evaluate(underlay));
    assertTrue(new ConstraintEvaluator(reference).evaluate(underlay));
    SimulationSnapshot overlay =
        expand(base, unpassive(), waypoint(), num("r1", LOCAL_PREF, EQ, 150)).getSnapshot();
    assertEquals(RoutingProtocol.OSPF, installed(overlay, loopback).getProtocol());
    assertTrue(
        "A repaired recursive next hop needs a fresh forwarding graph for " + loopback,
        new ConstraintEvaluator(overlay).evaluate(underlay));
  }

  @Test
  public void testCrossPrefixReferenceReadsTheRightRoute() throws IOException {
    SimulationSnapshot base = twoImportedPrefixes();
    SymbolicConstraint compare =
        new SymbolicConstraint(
            bestRoute("r1", ONE, LOCAL_PREF),
            EQ,
            relativeRef(bestRoute("r1", PrefixTarget.of(Q), LOCAL_PREF), 0));
    List<StarLoomEdit> edits = ImmutableList.of(flipInbound());
    SimulationSnapshot after = replay(base, edits);
    assertEquals(100, ((Bgpv4Route) installed(after, P)).getLocalPreference());
    assertEquals(200, ((Bgpv4Route) installed(after, Q)).getLocalPreference());
    assertFalse(new ConstraintEvaluator(after).evaluate(compare));
    List<NetworkIntent> goals = ImmutableList.of(intent(compare), intent(present("r1", Q)));
    SymbolicRepairPlan plan =
        SymbolicRepairPlan.builder().addTargetPrefix(P).addTargetPrefix(Q).build();
    SymbolicSimulationResult trace =
        SelectiveSymbolicSimulator.simulate(
            after, new PolicySliceInspector(after), plan, goals, ImmutableList.of(intent(compare)));
    assertTrue(
        "LP(P) = LP(Q) is not a self-comparison",
        trace.getUnsatisfiedViolatedIntents().contains(intent(compare)));
  }

  @Test
  public void testDesiredProtocolCannotDefeatStaticWinner() throws IOException {
    SimulationSnapshot base = _blockedImport;
    StarLoomEdit add =
        edit(
            Kind.ADD_STATIC_ROUTE,
            "r1",
            "route",
            ImmutableMap.of("prefix", P.toString(), "nextHopIp", "10.0.12.2"));
    SimulationSnapshot routed = replay(base, ImmutableList.of(add));
    List<StarLoomEdit> edits = ImmutableList.of(flipInbound());
    SimulationSnapshot after = replay(routed, edits);
    assertFalse(pathSets(after).get(0).isEmpty());
    assertEquals(RoutingProtocol.STATIC, installed(after, P).getProtocol());
    SymbolicConstraint bgp =
        new SymbolicConstraint(
            bestRoute("r1", ONE, RouteField.PROTOCOL),
            EQ,
            ConstraintValue.ofProtocol(RoutingProtocol.BGP));
    assertFalse(new ConstraintEvaluator(after).evaluate(bgp));
    EvaluationOutcome result =
        evaluate(new SelectiveSymbolicBackend(false), routed, edits, ImmutableList.of(intent(bgp)));
    assertFalse("The goal cannot promote BGP over a fixed distance-1 static", result.isSatisfied());
  }

  @Test
  public void testStaticRouteHasNoLocalPreference() throws IOException {
    SimulationSnapshot base = _blockedImport;
    StarLoomEdit add =
        edit(
            Kind.ADD_STATIC_ROUTE,
            "r1",
            "route",
            ImmutableMap.of("prefix", P.toString(), "nextHopIp", "10.0.12.2"));
    List<StarLoomEdit> edits = ImmutableList.of(add);
    SimulationSnapshot after = replay(base, edits);
    assertEquals(RoutingProtocol.STATIC, installed(after, P).getProtocol());
    SymbolicConstraint lp = num("r1", LOCAL_PREF, EQ, 100);
    assertFalse(new ConstraintEvaluator(after).evaluate(lp));
    EvaluationOutcome result =
        evaluate(new SelectiveSymbolicBackend(false), base, edits, ImmutableList.of(intent(lp)));
    assertFalse("A static route has no BGP LOCAL_PREF", result.isSatisfied());
  }

  @Test
  public void testBgpMetricIsIndependentOfRecursiveCost() throws IOException {
    SimulationSnapshot base = inbound("route-map INBOUND permit 10\n");
    List<StarLoomEdit> edits =
        ImmutableList.of(
            edit(
                Kind.SET_RM_ATTRIBUTE,
                "r1",
                "INBOUND",
                ImmutableMap.of("seq", "10", "attribute", "med", "value", "37")));
    SimulationSnapshot after = replay(base, edits);
    SymbolicConstraint metric = num("r1", METRIC, EQ, 37);
    SymbolicConstraint med = num("r1", RouteField.MED, EQ, 37);
    assertEquals(RoutingProtocol.BGP, installed(after, P).getProtocol());
    assertEquals(Long.valueOf(37), installed(after, P).getMetric());
    assertTrue(new ConstraintEvaluator(after).evaluateAll(ImmutableList.of(metric, med)));
    EvaluationOutcome result =
        evaluate(
            new SelectiveSymbolicBackend(false),
            base,
            edits,
            ImmutableList.of(intent(metric), intent(med)));
    SymbolicSimulationResult trace = result.getSymbolicResult();
    assertTrue(trace.getSatisfiedViolatedIntents().contains(intent(med)));
    assertTrue(
        "The installed BGP metric must equal MED 37",
        trace.getSatisfiedViolatedIntents().contains(intent(metric)));
  }

  // A single assignment must witness path selection, the goal, and the projected snapshot.

  private static SymbolicSimulationResult traceWithKnobs(
      SimulationSnapshot base, SymbolicEdgeDirective tune, List<NetworkIntent> goals) {
    SymbolicRepairPlan plan =
        SymbolicRepairPlan.builder()
            .addTargetPrefix(P)
            .putEdgeDirective(VRF, "r2", "r1", P, tune)
            .build();
    return SelectiveSymbolicSimulator.simulate(
        base, new PolicySliceInspector(base), plan, goals, goals, true);
  }

  @Test
  public void testOverlayKeepsFeasibleLocalPreference() throws IOException {
    SimulationSnapshot base = inbound("route-map INBOUND permit 10\n");
    SymbolicEdgeDirective tune =
        SymbolicEdgeDirective.symbolicTune(
            80L, 200L, null, null, null, null, ImmutableSet.of(), ImmutableSet.of(), false, false);
    NetworkIntent exact = intent(num("r1", LOCAL_PREF, EQ, 150));
    NetworkIntent pending = intent(num("r1", RouteField.MED, EQ, 44));
    List<NetworkIntent> goals = ImmutableList.of(exact, pending);
    SymbolicSimulationResult trace = traceWithKnobs(base, tune, goals);
    SymInt lp = trace.getConvergedRoutes().get(node("r1")).getLocalPref();
    assertTrue(lp.canEqual(SymInt.concrete(150)));
    SimulationSnapshot overlay = SymbolicSnapshotOverlay.build(base, ImmutableList.of(), trace);
    LocalizationResult partition =
        TriggerLocalizer.localizeFromSymbolicResult(
            new PolicySliceInspector(overlay), goals, trace);
    assertTrue(partition.getViolatedIntents().contains(pending));
    assertTrue(partition.getIntactIntents().contains(exact));
    assertEquals(
        "Only LP=150 witnesses the goal classified intact in " + lp,
        150L,
        ((Bgpv4Route) installed(overlay, P)).getLocalPreference());
  }

  @Test
  public void testOverlayAsPathLengthInsideDomain() throws IOException {
    SimulationSnapshot base = inbound("route-map INBOUND permit 10\n");
    SymbolicEdgeDirective tune =
        SymbolicEdgeDirective.symbolicTune(
            null, null, 70L, 75L, null, null, ImmutableSet.of(), ImmutableSet.of(), false, false);
    SymbolicSimulationResult trace =
        traceWithKnobs(
            base,
            tune,
            ImmutableList.of(
                intent(num("r1", AS_PATH_LEN, GE, 70)), intent(num("r1", LOCAL_PREF, EQ, 150))));
    SymInt length = trace.getConvergedRoutes().get(node("r1")).getAsPathLen();
    assertFalse(length.isConcrete());
    assertTrue(length.getMinValue() >= 70);
    SimulationSnapshot overlay = SymbolicSnapshotOverlay.build(base, ImmutableList.of(), trace);
    int witness = ((Bgpv4Route) installed(overlay, P)).getAsPath().length();
    assertTrue(
        "Length "
            + witness
            + " is outside ["
            + length.getMinValue()
            + ", "
            + length.getMaxValue()
            + "]",
        length.canEqual(SymInt.concrete(witness)));
  }

  private static SymbolicSimulationResult preferWithRange(
      SimulationSnapshot base, Set<String> peers, List<NetworkIntent> goals) {
    SymbolicEdgeDirective tune =
        SymbolicEdgeDirective.symbolicTune(
            80L, 200L, null, null, null, null, ImmutableSet.of(), ImmutableSet.of(), false, false);
    NodeSelectionDirective select =
        new NodeSelectionDirective(
            SelectionMode.PREFER_PEERS, peers, ImmutableSet.of(), null, ImmutableList.of());
    SymbolicRepairPlan plan =
        SymbolicRepairPlan.builder()
            .addTargetPrefix(P)
            .putEdgeDirective(VRF, "r2", "r1", P, tune)
            .putNodeSelection("r1", VRF, P, select)
            .build();
    return SelectiveSymbolicSimulator.simulate(
        base, new PolicySliceInspector(base), plan, goals, goals);
  }

  @Test
  public void testWinningPreferenceAndExactGoalNeedOneAssignment() throws IOException {
    SimulationSnapshot base = twoOrigins("route-map INBOUND permit 10\n!\n", "");
    SymbolicConstraint viaR2 =
        new SymbolicConstraint(
            forwarding("r1", ONE, RouteField.NEXT_HOPS),
            EQ,
            ConstraintValue.ofStringSet(ImmutableSet.of("r2")));
    SymbolicSimulationResult possible =
        preferWithRange(
            base,
            ImmutableSet.of("r2"),
            ImmutableList.of(intent(viaR2), intent(num("r1", LOCAL_PREF, EQ, 150))));
    assertTrue(possible.getConflicts().toString(), possible.isFeasible());
    SymbolicSimulationResult impossible =
        preferWithRange(
            base,
            ImmutableSet.of("r2"),
            ImmutableList.of(intent(viaR2), intent(num("r1", LOCAL_PREF, EQ, 80))));
    SymInt other =
        impossible
            .getEdgeRoutes()
            .get(SymbolicRepairPlan.edgeKey(VRF, "r3", "r1", P))
            .getLocalPref();
    assertEquals(SymInt.concrete(100), other);
    assertFalse("LP=80 cannot win against the fixed LP=100 on r3", impossible.isFeasible());
  }

  @Test
  public void testOverlayEcmpPreferenceReallyTies() throws IOException {
    SimulationSnapshot base = twoOrigins("route-map INBOUND permit 10\n!\n", " maximum-paths 2\n");
    List<NetworkIntent> goals =
        ImmutableList.of(intent(ecmp()), intent(num("r1", RouteField.MED, EQ, 44)));
    SymbolicSimulationResult trace = preferWithRange(base, ImmutableSet.of("r2", "r3"), goals);
    assertTrue(trace.getSatisfiedViolatedIntents().contains(intent(ecmp())));
    assertTrue(trace.getUnsatisfiedViolatedIntents().contains(goals.get(1)));
    SymInt fixed =
        trace.getEdgeRoutes().get(SymbolicRepairPlan.edgeKey(VRF, "r3", "r1", P)).getLocalPref();
    assertEquals(SymInt.concrete(100), fixed);
    SimulationSnapshot overlay = SymbolicSnapshotOverlay.build(base, ImmutableList.of(), trace);
    assertTrue(new ConstraintEvaluator(overlay).evaluate(ecmp()));
    assertEquals(
        "An ECMP witness must tie the unedited peer at 100",
        100L,
        ((Bgpv4Route) installed(overlay, P)).getLocalPreference());
  }

  @Test
  public void testBoundedAffineEqualityRequiresActualWitness() {
    SymInt x = SymInt.symbolicVar("x", 0, 1);
    SymInt y = SymInt.symbolicVar("y", 0, 1);
    SymInt total = x.add(x).add(y).add(y).add(y);
    Set<Long> reachable = ImmutableSet.of(0L, 2L, 3L, 5L);
    for (long n = 0; n <= 5; n++) {
      assertEquals(
          "2x + 3y = " + n + " with binary x,y",
          reachable.contains(n),
          total.canEqual(SymInt.concrete(n)));
    }
  }

  // Pillar 3. Arithmetic, dependency slicing, and set entailment at the prover boundary.

  private static DeviceContract contract(
      String name, Set<SymbolicConstraint> assumes, SymbolicConstraint... guarantees) {
    return new DeviceContract(
        name,
        VRF,
        ImmutableSet.of(P, Q),
        ImmutableSet.of(),
        ImmutableSet.of(),
        assumes,
        ImmutableSet.copyOf(guarantees));
  }

  private static Map<String, DeviceContract> contracts(DeviceContract... parts) {
    ImmutableMap.Builder<String, DeviceContract> result = ImmutableMap.builder();
    for (DeviceContract part : parts) {
      result.put(part.getContractKey(), part);
    }
    return result.build();
  }

  private static SymbolicConstraint relation(
      String left, RouteField field, ConstraintOp op, String right, long offset) {
    return new SymbolicConstraint(
        bestRoute(left, ONE, field), op, relativeRef(bestRoute(right, ONE, field), offset));
  }

  private static boolean discharged(DeviceContract... parts) {
    return DifferenceLogicProver.verifyCompositionalDischarge(contracts(parts)).isEmpty();
  }

  @Test
  public void testStrictBoundsAndLongExtremes() {
    DeviceContract x = contract("x", ImmutableSet.of(), num("x", METRIC, EQ, 9));
    DeviceContract y = contract("y", ImmutableSet.of(), num("y", METRIC, EQ, 6));
    for (long delta : new long[] {Long.MIN_VALUE, -1, 2, 3, 4, Long.MAX_VALUE}) {
      int cmp =
          BigInteger.valueOf(9).compareTo(BigInteger.valueOf(6).add(BigInteger.valueOf(delta)));
      Map<ConstraintOp, Boolean> oracle =
          ImmutableMap.<ConstraintOp, Boolean>builder()
              .put(LE, cmp <= 0)
              .put(LT, cmp < 0)
              .put(EQ, cmp == 0)
              .put(GE, cmp >= 0)
              .put(GT, cmp > 0)
              .put(NE, cmp != 0)
              .build();
      for (Map.Entry<ConstraintOp, Boolean> e : oracle.entrySet()) {
        SymbolicConstraint need = relation("x", METRIC, e.getKey(), "y", delta);
        assertEquals(
            need.toString(),
            e.getValue().booleanValue(),
            discharged(x, y, contract("c", ImmutableSet.of(need))));
      }
    }
  }

  @Test
  public void testStrictTransitiveBoundary() {
    DeviceContract x = contract("x", ImmutableSet.of(), relation("x", METRIC, LT, "y", 3));
    DeviceContract y = contract("y", ImmutableSet.of(), relation("y", METRIC, LE, "z", 2));
    DeviceContract z = contract("z", ImmutableSet.of(), num("z", METRIC, GE, 0));
    // x=4, y=2, z=0 attains the maximum x-z. Test both sides of the boundary.
    assertTrue(
        discharged(x, y, z, contract("c", ImmutableSet.of(relation("x", METRIC, LE, "z", 4)))));
    assertFalse(
        discharged(x, y, z, contract("c", ImmutableSet.of(relation("x", METRIC, LT, "z", 4)))));
  }

  @Test
  public void testDifferenceClosureBeyondSignedLong() {
    DeviceContract a =
        contract("a", ImmutableSet.of(), relation("a", METRIC, EQ, "b", Long.MAX_VALUE));
    DeviceContract b = contract("b", ImmutableSet.of(), relation("b", METRIC, EQ, "c", 1));
    DeviceContract c = contract("c", ImmutableSet.of(), present("c", P));
    // a-c = 2^63. Only the negated difference is representable as a signed long.
    assertTrue(
        discharged(
            a,
            b,
            c,
            contract(
                "d",
                ImmutableSet.of(
                    relation("a", METRIC, GT, "c", Long.MAX_VALUE),
                    relation("c", METRIC, EQ, "a", Long.MIN_VALUE)))));
    assertFalse(
        discharged(
            a,
            b,
            c,
            contract("d", ImmutableSet.of(relation("a", METRIC, LE, "c", Long.MAX_VALUE)))));
  }

  @Test
  public void testDisequalityRejectsForcedEquality() {
    // x - y is forced to 2 by two separate inequalities. No integer solution survives != 2.
    DeviceContract x =
        contract(
            "x",
            ImmutableSet.of(),
            relation("x", METRIC, LE, "y", 2),
            relation("x", METRIC, GE, "y", 2),
            relation("x", METRIC, NE, "y", 2));
    DeviceContract y = contract("y", ImmutableSet.of(), num("y", METRIC, EQ, 10));
    assertFalse("Inconsistent difference guarantees cannot be certified", discharged(x, y));
  }

  @Test
  public void testJointDisequalitiesCoverIntegerDomain() {
    // Each disequality alone is satisfiable. Together they cover [0,1] over the integers.
    List<SymbolicConstraint> domain =
        ImmutableList.of(
            relation("r1", METRIC, GE, "r2", 0), relation("r1", METRIC, LE, "r2", 1),
            relation("r1", METRIC, NE, "r2", 0), relation("r1", METRIC, NE, "r2", 1));
    assertTrue(ReactiveAnalysisSupport.areNumericConstraintsSatisfiable(domain.subList(0, 3)));
    assertFalse(
        "No integer difference in [0,1] survives both exclusions",
        ReactiveAnalysisSupport.areNumericConstraintsSatisfiable(domain));
  }

  @Test
  public void testSiblingCannotProveConsumerAssumption() {
    DeviceContract provider =
        contract("a", ImmutableSet.of(), num("a", LOCAL_PREF, GE, 0), present("a", P));
    DeviceContract consumer = contract("c", ImmutableSet.of(num("a", LOCAL_PREF, GE, 100)));
    assertFalse(discharged(provider, consumer));
    // a=50 is still legal for c's only predecessor. Its other client b is not upstream of c.
    DeviceContract sibling =
        contract(
            "b",
            ImmutableSet.of(present("a", P)),
            relation("b", LOCAL_PREF, EQ, "a", 0),
            num("b", LOCAL_PREF, GE, 100));
    Map<String, DeviceContract> graph = contracts(provider, consumer, sibling);
    assertTrue(DifferenceLogicProver.verifyDependencyGraphAcyclic(graph).isEmpty());
    assertFalse(
        "Pred*(c) is {a}, so adding b cannot rescue the failed proof",
        DifferenceLogicProver.verifyCompositionalDischarge(graph).isEmpty());
  }

  @Test
  public void testOppositeDirectionsOnIndependentPrefixes() {
    DeviceContract a = contract("a", ImmutableSet.of(present("b", Q)), num("a", METRIC, LE, 5));
    DeviceContract b = contract("b", ImmutableSet.of(num("a", METRIC, LT, 6)), present("b", Q));
    Map<String, DeviceContract> graph = contracts(a, b);
    assertTrue(DifferenceLogicProver.verifyDependencyGraphAcyclic(graph).isEmpty());
    List<String> errors = DifferenceLogicProver.verifyCompositionalDischarge(graph);
    assertTrue("a.P <= 5 entails a.P < 6 independently of b.Q: " + errors, errors.isEmpty());
  }

  @Test
  public void testBundleDependencyIsPointwise() {
    PrefixTarget pq = PrefixTarget.bundle(ImmutableList.of(P, Q));
    SymbolicConstraint pairs =
        new SymbolicConstraint(
            bestRoute("b", pq, METRIC), EQ, relativeRef(bestRoute("a", pq, METRIC), 1));
    SymbolicConstraint cross =
        new SymbolicConstraint(
            bestRoute("a", ONE, METRIC),
            EQ,
            relativeRef(bestRoute("b", PrefixTarget.of(Q), METRIC), 1));
    // a.Q -> b.Q -> a.P -> b.P. A Cartesian product would invent a.P -> b.Q.
    Map<String, DeviceContract> graph =
        contracts(contract("a", ImmutableSet.of(), cross), contract("b", ImmutableSet.of(), pairs));
    List<String> errors = DifferenceLogicProver.verifyDependencyGraphAcyclic(graph);
    assertTrue(errors.toString(), errors.isEmpty());
  }

  @Test
  public void testRealCrossPrefixCycleRejected() {
    SymbolicConstraint ab =
        new SymbolicConstraint(
            bestRoute("b", PrefixTarget.of(Q), METRIC),
            EQ,
            relativeRef(bestRoute("a", ONE, METRIC), 0));
    SymbolicConstraint ba =
        new SymbolicConstraint(
            bestRoute("a", ONE, METRIC),
            EQ,
            relativeRef(bestRoute("b", PrefixTarget.of(Q), METRIC), 0));
    Map<String, DeviceContract> graph =
        contracts(contract("a", ImmutableSet.of(), ba), contract("b", ImmutableSet.of(), ab));
    assertFalse(DifferenceLogicProver.verifyDependencyGraphAcyclic(graph).isEmpty());
  }

  @Test
  public void testConjoinedCommunityMembershipEntailsSet() {
    StandardCommunity red = StandardCommunity.of(101, 1);
    StandardCommunity blue = StandardCommunity.of(101, 2);
    ObservationPoint pt = bestRoute("a", ONE, RouteField.COMMUNITIES);
    DeviceContract provider =
        contract(
            "a",
            ImmutableSet.of(),
            new SymbolicConstraint(pt, ConstraintOp.CONTAINS, ConstraintValue.ofCommunity(red)),
            new SymbolicConstraint(pt, ConstraintOp.CONTAINS, ConstraintValue.ofCommunity(blue)));
    SymbolicConstraint need =
        new SymbolicConstraint(
            pt,
            ConstraintOp.CONTAINS_ALL,
            ConstraintValue.ofCommunitySet(ImmutableSet.of(red, blue)));
    assertTrue(
        "The two membership facts jointly entail CONTAINS_ALL",
        discharged(provider, contract("c", ImmutableSet.of(need))));
  }

  // Interval transfer, independent roots, and exhaustive small-domain checks.

  private static SymbolicRouteState path(SymInt len) {
    return SymbolicRouteState.builder(P, RoutingProtocol.BGP)
        .setAsPathLen(len)
        .setSymbolic(!len.isConcrete())
        .build();
  }

  // Supply the public Pillar 2/3 boundary directly. No local interface originates P.
  private static RefinementResult refine(
      Map<String, SymbolicRouteState> routes,
      Map<String, SortedSet<String>> parents,
      Map<String, Set<SymbolicConstraint>> guarantees,
      SymbolicConstraint... needs) {
    SimulationSnapshot base = _refinementBase;
    ContractSeeds seeds =
        new ContractSeeds(
            ImmutableMap.of(), guarantees, ImmutableMap.of(key("r1"), ImmutableSet.copyOf(needs)));
    SymbolicSimulationTrace trace =
        new SymbolicSimulationTrace(
            base,
            new PolicySliceInspector(base),
            SymbolicRepairPlan.builder().addTargetPrefix(P).build(),
            ImmutableList.of(),
            ImmutableList.of(),
            ImmutableSet.of(),
            ImmutableSet.of(P),
            routes,
            parents,
            ImmutableMap.of(),
            ImmutableMap.of(),
            ImmutableMap.of(),
            ImmutableMap.of(),
            ImmutableMap.of(),
            ImmutableSet.of(),
            ImmutableSet.of(),
            ImmutableSet.of(),
            ImmutableMap.of(),
            ImmutableMap.of(),
            ImmutableSet.of(),
            new ConstraintEvaluator(base),
            seeds);
    return BidirectionalContractRefiner.refine(trace);
  }

  @Test
  public void testMixedAsPathChainRetainsBothBounds() {
    SymInt rootLength = SymInt.concrete(10);
    SymInt variableHop = rootLength.add(SymInt.symbolicVar("prepend", 2, 4));
    Map<String, SymbolicRouteState> routes =
        ImmutableMap.of(
            node("r4"),
            path(rootLength),
            node("r3"),
            path(variableHop),
            node("r2"),
            path(variableHop.addConstant(1)));
    Map<String, SortedSet<String>> parents =
        ImmutableMap.of(
            node("r2"), ImmutableSortedSet.of("r3"), node("r3"), ImmutableSortedSet.of("r4"));
    RefinementResult result =
        refine(
            routes,
            parents,
            ImmutableMap.of(),
            relation("r2", AS_PATH_LEN, LT, "r4", 6),
            relation("r2", AS_PATH_LEN, GE, "r4", 3));
    assertTrue(result.conflicts.toString(), result.conflicts.isEmpty());
    assertTrue(result.acyclic);
    DeviceContract two = result.contracts.get(key("r2"));
    DeviceContract three = result.contracts.get(key("r3"));
    DeviceContract four = result.contracts.get(key("r4"));
    // Both endpoints are feasible. A proof of either stronger statement is spurious.
    assertFalse(
        discharged(
            two,
            three,
            four,
            contract("r1", ImmutableSet.of(relation("r2", AS_PATH_LEN, LT, "r4", 5)))));
    assertFalse(
        discharged(
            two,
            three,
            four,
            contract("r1", ImmutableSet.of(relation("r2", AS_PATH_LEN, GT, "r4", 3)))));
  }

  @Test
  public void testVariableOspfCostHasNoZeroDelta() {
    SymInt parent = SymInt.concrete(10);
    SymInt child = parent.add(SymInt.symbolicVar("cost", 2, 4));
    Map<String, SymbolicRouteState> routes =
        ImmutableMap.of(
            node("r3"),
                SymbolicRouteState.builder(P, RoutingProtocol.OSPF).setIgpMetric(parent).build(),
            node("r2"),
                SymbolicRouteState.builder(P, RoutingProtocol.OSPF)
                    .setIgpMetric(child)
                    .setSymbolic(true)
                    .build());
    RefinementResult result =
        refine(
            routes,
            ImmutableMap.of(node("r2"), ImmutableSortedSet.of("r3")),
            ImmutableMap.of(key("r2"), ImmutableSet.of(num("r2", METRIC, LE, 14))),
            relation("r2", METRIC, LE, "r3", 4));
    Set<SymbolicConstraint> facts = result.contracts.get(key("r2")).getGuarantees();
    assertTrue(
        "All three costs meet both bounds. Got " + facts + " " + result.conflicts,
        result.conflicts.isEmpty());
    assertFalse(facts.contains(relation("r2", METRIC, EQ, "r3", 0)));
  }

  private static List<SymbolicConstraint> allFacts(RefinementResult result) {
    List<SymbolicConstraint> facts = new ArrayList<>();
    for (DeviceContract part : result.contracts.values()) {
      facts.addAll(part.getGuarantees());
      facts.addAll(part.getAssumptions());
    }
    return facts;
  }

  // Evaluate finite assignments directly, independently of both production numeric provers.
  private static boolean acceptsLengths(
      List<SymbolicConstraint> facts, Map<String, Long> assignment) {
    for (SymbolicConstraint fact : facts) {
      if (fact.getLhs().getField() == PRESENT) {
        assertEquals(EQ, fact.getOp());
        assertNotNull(fact.getRhs().getBoolValue());
        assertTrue(fact.getRhs().getBoolValue());
        continue;
      }
      assertEquals(AS_PATH_LEN, fact.getLhs().getField());
      BigInteger lhs = BigInteger.valueOf(assignment.get(fact.getLhs().getDevice()));
      ConstraintValue rhs = fact.getRhs();
      BigInteger bound;
      if (rhs.getRefPoint() == null) {
        bound = BigInteger.valueOf(rhs.getLongValue());
      } else {
        assertEquals(AS_PATH_LEN, rhs.getRefPoint().getField());
        bound =
            BigInteger.valueOf(assignment.get(rhs.getRefPoint().getDevice()))
                .add(BigInteger.valueOf(rhs.getOffset()));
      }
      int cmp = lhs.compareTo(bound);
      ConstraintOp op = fact.getOp();
      if (!(op == EQ && cmp == 0
          || op == NE && cmp != 0
          || op == LE && cmp <= 0
          || op == GE && cmp >= 0
          || op == LT && cmp < 0
          || op == GT && cmp > 0)) {
        return false;
      }
    }
    return true;
  }

  private static boolean hasRootWitness(RefinementResult result, long min, long max) {
    List<SymbolicConstraint> facts = allFacts(result);
    for (long n = min; n <= max; n++) {
      if (acceptsLengths(facts, ImmutableMap.of("r2", n, "r3", n))) {
        return true;
      }
    }
    return false;
  }

  @Test
  public void testPhaseCEqualityKeepsRealizableRoot() {
    Map<String, SymbolicRouteState> routes =
        ImmutableMap.of(
            node("r2"), path(SymInt.symbolicVar("x", 5, 10)),
            node("r3"), path(SymInt.symbolicVar("y", 5, 10)));
    RefinementResult result =
        refine(
            routes, ImmutableMap.of(), ImmutableMap.of(), relation("r2", AS_PATH_LEN, EQ, "r3", 0));
    assertTrue("Six feasible equal pairs exist: " + result.conflicts, result.conflicts.isEmpty());
    assertTrue(
        "Certified roots admit no legal pair in [5,10]. r2 guarantees "
            + result.contracts.get(key("r2")).getGuarantees(),
        hasRootWitness(result, 5, 10));
  }

  @Test
  public void testPhaseCRejectsDisjointEqualRoots() {
    Map<String, SymbolicRouteState> routes =
        ImmutableMap.of(
            node("r2"), path(SymInt.symbolicVar("x", 5, 10)),
            node("r3"), path(SymInt.symbolicVar("y", 11, 15)));
    RefinementResult result =
        refine(
            routes, ImmutableMap.of(), ImmutableMap.of(), relation("r2", AS_PATH_LEN, EQ, "r3", 0));
    assertFalse(
        "Certified equality of disjoint intervals [5,10] and [11,15]: "
            + result.contracts.get(key("r2")).getGuarantees()
            + ", "
            + result.contracts.get(key("r3")).getGuarantees(),
        result.conflicts.isEmpty());
  }

  private static RefinementResult strictShiftedRoots(long competingMin) {
    SymInt first = SymInt.symbolicVar("x", 5, 10);
    SymInt second = SymInt.symbolicVar("y", competingMin, competingMin + 1);
    return refine(
        ImmutableMap.of(
            node("r2"),
            path(first.add(SymInt.symbolicVar("prepend", 2, 4))),
            node("r3"),
            path(first),
            node("r4"),
            path(second)),
        ImmutableMap.of(node("r2"), ImmutableSortedSet.of("r3")),
        ImmutableMap.of(),
        relation("r2", AS_PATH_LEN, LT, "r4", 0));
  }

  // Enumerate the exact finite model. Check the guarantees independently of the comparison.
  private static int countStrictWitnesses(RefinementResult result, int lower) {
    assertTrue(result.conflicts.toString(), result.conflicts.isEmpty());
    List<SymbolicConstraint> guarantees = new ArrayList<>();
    for (DeviceContract provider : result.contracts.values()) {
      guarantees.addAll(provider.getGuarantees());
    }
    int allowed = 0;
    for (int x = 5; x <= 10; x++) {
      for (int y = lower; y <= lower + 1; y++) {
        for (int shift = 2; shift <= 4; shift++) {
          Map<String, Long> values =
              ImmutableMap.of("r2", (long) x + shift, "r3", (long) x, "r4", (long) y);
          if (acceptsLengths(guarantees, values)) {
            assertTrue("Allowed " + x + " + " + shift + " >= " + y, x + shift < y);
            allowed++;
          }
        }
      }
    }
    return allowed;
  }

  @Test
  public void testPhaseCSeparatedBoundsPreserveAllWitnesses() {
    // Worst case 10+4 < 15. Each of the 6*2*3 assignments is valid.
    assertEquals(36, countStrictWitnesses(strictShiftedRoots(15), 15));
  }

  @Test
  public void testPhaseCOverlappingBoundsPreserveSomeWitness() {
    // For example, x<=8 always works since 8+4 < 13.
    RefinementResult result = strictShiftedRoots(13);
    assertTrue(
        "Phase C cut out every feasible value: " + result.contracts.get(key("r3")).getGuarantees(),
        countStrictWitnesses(result, 13) > 0);
  }

  @Test
  public void testPhaseCDoesNotRetightenDischargedPair() {
    Map<String, SymbolicRouteState> routes =
        ImmutableMap.of(
            node("r2"),
            path(SymInt.symbolicVar("x", 5, 10)),
            node("r3"),
            path(SymInt.symbolicVar("y", 5, 10)),
            node("r4"),
            path(SymInt.concrete(17)));
    Map<String, Set<SymbolicConstraint>> pins =
        ImmutableMap.of(
            key("r2"), ImmutableSet.of(num("r2", AS_PATH_LEN, EQ, 6)),
            key("r3"), ImmutableSet.of(num("r3", AS_PATH_LEN, EQ, 6)));
    SymbolicConstraint proved = relation("r2", AS_PATH_LEN, EQ, "r3", 0);
    SymbolicConstraint pending = relation("r2", AS_PATH_LEN, LT, "r4", 0);
    assertTrue(refine(routes, ImmutableMap.of(), pins, proved).conflicts.isEmpty());
    assertTrue(refine(routes, ImmutableMap.of(), pins, pending).conflicts.isEmpty());
    RefinementResult result = refine(routes, ImmutableMap.of(), pins, proved, pending);
    assertTrue("6 = 6 < 17 must remain feasible: " + allFacts(result), result.conflicts.isEmpty());
  }

  @Test
  public void testPhaseCLargeOffsetCannotEraseDomain() {
    Map<String, SymbolicRouteState> routes =
        ImmutableMap.of(
            node("r2"), path(SymInt.symbolicVar("x", 5, 10)),
            node("r3"), path(SymInt.symbolicVar("y", 5, 10)));
    // Every pair satisfies the strict inequality, including when y + offset exceeds Long.MAX.
    for (long offset : new long[] {Long.MAX_VALUE - 10, Long.MAX_VALUE}) {
      RefinementResult result =
          refine(
              routes,
              ImmutableMap.of(),
              ImmutableMap.of(),
              relation("r2", AS_PATH_LEN, LT, "r3", offset));
      assertTrue(result.conflicts.toString(), result.conflicts.isEmpty());
      List<SymbolicConstraint> facts = allFacts(result);
      for (long x = 5; x <= 10; x++) {
        for (long y = 5; y <= 10; y++) {
          assertTrue(
              x + " < " + y + " + " + offset + " must survive " + facts,
              acceptsLengths(facts, ImmutableMap.of("r2", x, "r3", y)));
        }
      }
    }
  }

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

  private static SymbolicConstraint absent() {
    return new SymbolicConstraint(bestRoute("r1", ONE, PRESENT), EQ, ofBool(false));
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

  private static SimulationSnapshot colored(String list, String colors) throws IOException {
    return colored(list, colors, "");
  }

  private static SimulationSnapshot colored(String list, String colors, String prefixGuard)
      throws IOException {
    return network(
        link(0, "10.0.12.1", "")
            + "ip community-list "
            + list
            + "\n"
            + "ip prefix-list ONE permit 192.0.2.0/24\n"
            + "ip prefix-list TWO permit 198.51.100.0/24\n"
            + "route-map INBOUND deny 10\n"
            + prefixGuard
            + " match community COLOR\n!\n"
            + "route-map INBOUND permit 20\n!\n"
            + bgp(1, 101)
            + peer("10.0.12.2", 102, "INBOUND in"),
        link(0, "10.0.12.2", "")
            + link(1, "10.0.23.1", "")
            + "route-map DYE permit 10\n set community "
            + colors
            + "\n!\n"
            + bgp(2, 102)
            + peer("10.0.12.1", 101, "")
            + " neighbor 10.0.12.1 send-community\n"
            + peer("10.0.23.2", 103, "DYE in"),
        link(0, "10.0.23.2", "") + ORIGIN + bgp(3, 103) + NET + peer("10.0.23.1", 102, ""));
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
