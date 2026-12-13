package org.batfish.starloom.reactive;

import static org.batfish.starloom.model.SymbolicConstraint.ConstraintOp.EQ;
import static org.batfish.starloom.model.SymbolicConstraint.ConstraintOp.LE;
import static org.batfish.starloom.model.SymbolicConstraint.ConstraintOp.LT;
import static org.batfish.starloom.model.SymbolicConstraint.ConstraintOp.NE;
import static org.batfish.starloom.model.SymbolicConstraint.ConstraintValue.ofBool;
import static org.batfish.starloom.model.SymbolicConstraint.ConstraintValue.ofLong;
import static org.batfish.starloom.model.SymbolicConstraint.ConstraintValue.relativeRef;
import static org.batfish.starloom.model.SymbolicConstraint.ObservationPoint.bestRoute;
import static org.batfish.starloom.model.SymbolicConstraint.ObservationPoint.forwarding;
import static org.batfish.starloom.model.SymbolicConstraint.ObservationPoint.forwardingScoped;
import static org.batfish.starloom.reactive.ReactiveAnalysisSupport.checkSharedObjectEditability;
import static org.batfish.starloom.reactive.ReactiveAnalysisSupport.solveNumericPreferences;
import static org.hamcrest.Matchers.contains;
import static org.hamcrest.Matchers.containsInAnyOrder;
import static org.hamcrest.Matchers.empty;
import static org.hamcrest.Matchers.equalTo;
import static org.hamcrest.Matchers.hasSize;
import static org.hamcrest.Matchers.not;
import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertThat;
import static org.junit.Assert.assertTrue;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableMap;
import com.google.common.collect.ImmutableSet;
import java.io.IOException;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.function.Predicate;
import java.util.stream.Collectors;
import org.batfish.datamodel.Ip;
import org.batfish.datamodel.Prefix;
import org.batfish.datamodel.RoutingProtocol;
import org.batfish.datamodel.bgp.community.StandardCommunity;
import org.batfish.starloom.edit.BatfishConfigEditor;
import org.batfish.starloom.model.NetworkIntent;
import org.batfish.starloom.model.PrefixTarget;
import org.batfish.starloom.model.ReactiveMessage.ChannelKind;
import org.batfish.starloom.model.ReactiveMessage.FailureReason;
import org.batfish.starloom.model.ReactiveMessage.MessageScope;
import org.batfish.starloom.model.ReactiveMessage.OfferPayload;
import org.batfish.starloom.model.ReactiveMessage.Option;
import org.batfish.starloom.model.ReactiveMessage.ReactiveQuery;
import org.batfish.starloom.model.ReactiveMessage.ReactiveReply;
import org.batfish.starloom.model.ReactiveMessage.ReplyStatus;
import org.batfish.starloom.model.ReactiveMessage.RouteProfile;
import org.batfish.starloom.model.SpecPredicate;
import org.batfish.starloom.model.StarLoomEdit;
import org.batfish.starloom.model.StarLoomEdit.Kind;
import org.batfish.starloom.model.SymbolicConstraint;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintOp;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintValue;
import org.batfish.starloom.model.SymbolicConstraint.ObservationPoint;
import org.batfish.starloom.model.SymbolicConstraint.RouteField;
import org.batfish.starloom.reactive.ReactiveAnalysisSupport.BindingRequirement;
import org.batfish.starloom.reactive.ReactiveAnalysisSupport.NumericGoalKind;
import org.batfish.starloom.reactive.ReactiveAnalysisSupport.NumericSolution;
import org.batfish.starloom.reactive.ReactiveAnalysisSupport.PathCandidate;
import org.batfish.starloom.sim.BatfishSimulationAdapter;
import org.batfish.starloom.sim.BatfishSimulationAdapter.SimulationSnapshot;
import org.batfish.starloom.sim.PolicySliceInspector;
import org.junit.Rule;
import org.junit.Test;
import org.junit.rules.TemporaryFolder;

/**
 * Independent checks of reactive witnesses against numeric invariants and converged data planes.
 */
public final class Step3bEdgeCaseAuditTest {
  private static final Prefix P = Prefix.parse("192.0.2.0/24");
  private static final Prefix Q = Prefix.parse("198.51.100.0/24");
  private static final PrefixTarget ONE = PrefixTarget.of(P);
  private static final PrefixTarget TWO = PrefixTarget.of(Q);
  private static final PrefixTarget BOTH = PrefixTarget.bundle(ImmutableList.of(P, Q));
  private static final String VRF = "default";
  private static final String BLUE = "BLUE";
  private static final String MASK = "255.255.255.0";
  private static final String G0 = "GigabitEthernet0/0";
  private static final String G1 = "GigabitEthernet0/1";
  private static final String LEFT = "10.0.12.1";
  private static final String RIGHT = "10.0.12.2";
  private static final String NET_P = " network 192.0.2.0 mask 255.255.255.0\n";
  private static final String NET_Q = " network 198.51.100.0 mask 255.255.255.0\n";
  private static final String EXPORT = " neighbor 10.0.12.1 route-map EXPORT out\n";
  private static final String PERMIT = "route-map EXPORT permit 10\n";
  private static final String ADVERTISE_COMM = " neighbor 10.0.12.1 send-community\n";
  private static final String OSPF = " ip ospf 1 area 0\n";
  private static final String ISIS = " ip router isis CORE\n";

  @Rule public TemporaryFolder _folder = new TemporaryFolder();

  private SimulationSnapshot network(String... routers) throws IOException {
    Path dir = _folder.newFolder().toPath();
    for (int i = 0; i < routers.length; i++) {
      String host = "r" + (i + 1);
      String config = "hostname " + host + "\n!\n" + routers[i] + "end\n";
      Files.write(dir.resolve(host + ".cfg"), config.getBytes(StandardCharsets.UTF_8));
    }
    return BatfishSimulationAdapter.simulateFromConfigsDir(dir);
  }

  private static String iface(String name, String ip, String vrf, String settings) {
    String binding = VRF.equals(vrf) ? "" : " ip vrf forwarding " + vrf + "\n";
    return "interface "
        + name
        + "\n"
        + binding
        + " ip address "
        + ip
        + " "
        + MASK
        + "\n"
        + settings
        + "!\n";
  }

  private static String link(String name, String ip, String settings) {
    return iface(name, ip, VRF, settings);
  }

  private static String origins(String vrf) {
    return iface("Loopback0", "192.0.2.1", vrf, "") + iface("Loopback1", "198.51.100.1", vrf, "");
  }

  private static String bgp(int asn, int id, String settings) {
    return "router bgp " + asn + "\n bgp router-id 1.1.1." + id + "\n" + settings + "!\n";
  }

  private static String peer(String ip, int asn) {
    return " neighbor " + ip + " remote-as " + asn + "\n";
  }

  private SimulationSnapshot pair(String receiver, String policy, String advertised)
      throws IOException {
    return network(
        link(G0, LEFT, "") + bgp(100, 1, peer(RIGHT, 200) + receiver),
        link(G0, RIGHT, "") + origins(VRF) + policy + bgp(200, 2, peer(LEFT, 100) + advertised));
  }

  private static SymbolicConstraint present(
      String vrf, String node, PrefixTarget target, boolean want) {
    return new SymbolicConstraint(
        forwarding(vrf, node, target, RouteField.PRESENT), EQ, ofBool(want));
  }

  private static SymbolicConstraint distance(String node, PrefixTarget target, long value) {
    return new SymbolicConstraint(bestRoute(node, target, RouteField.METRIC), EQ, ofLong(value));
  }

  private static SymbolicConstraint compare(
      ObservationPoint a, ConstraintOp op, ObservationPoint b, long offset) {
    return new SymbolicConstraint(a, op, relativeRef(b, offset));
  }

  private static NetworkIntent intact(
      SpecPredicate.Type type, String device, Prefix prefix, String waypoint) {
    return NetworkIntent.fromSpecPredicate(
        new SpecPredicate(type, device, prefix, waypoint, null, SpecPredicate.SourceLabel.INTACT));
  }

  private static ReactiveDeviceHandler handler(
      SimulationSnapshot snapshot,
      List<NetworkIntent> intact,
      ReactiveRepairContributor... contributors) {
    return new ReactiveDeviceHandler(
        new ReactiveContext(snapshot, new PolicySliceInspector(snapshot), intact),
        ImmutableList.copyOf(contributors),
        24,
        48);
  }

  private static ReactiveReply request(ReactiveDeviceHandler handler, SymbolicConstraint... goals) {
    ReactiveMessenger messenger = new ReactiveMessenger("branch", 5, 100, handler);
    ObservationPoint lhs = goals[0].getLhs();
    return messenger.dispatch(
        ReactiveQuery.request(
            messenger.nextQueryId(),
            "branch",
            "trigger",
            lhs.getDevice(),
            new MessageScope(
                lhs.getVrf(),
                "ipv4-unicast",
                ImmutableList.copyOf(goals).stream()
                    .map(c -> c.getLhs().getTarget())
                    .collect(Collectors.toList())),
            ImmutableList.copyOf(goals),
            0));
  }

  private static ReactiveReply demand(
      SimulationSnapshot snapshot,
      SymbolicConstraint goal,
      ReactiveRepairContributor... contributors) {
    assertFalse("initial goal " + goal, new ConstraintEvaluator(snapshot).evaluate(goal));
    return request(handler(snapshot, ImmutableList.of(), contributors), goal);
  }

  private static SimulationSnapshot replay(SimulationSnapshot before, Option option)
      throws IOException {
    return BatfishSimulationAdapter.simulateFromConfigurations(
        BatfishConfigEditor.applyEdits(
            before.getConfigurations(), before.getLayer3Topology(), option.getEdits()));
  }

  private static ConstraintEvaluator verify(
      SimulationSnapshot before, Option option, SymbolicConstraint goal) throws IOException {
    ConstraintEvaluator after = new ConstraintEvaluator(replay(before, option));
    assertTrue(
        "replayed edits " + option.getEdits() + " must establish " + goal, after.evaluate(goal));
    for (SymbolicConstraint assume : option.getAssume()) {
      assertTrue(
          "unwitnessed prerequisite " + assume + " for " + option.getEdits(),
          after.evaluate(assume));
    }
    return after;
  }

  private static boolean has(Option option, Kind kind) {
    return option.getEdits().stream().anyMatch(e -> e.getKind() == kind);
  }

  private static List<Option> matching(ReactiveReply reply, Predicate<Option> predicate) {
    assertThat(reply.getStatus(), equalTo(ReplyStatus.CONDITIONAL));
    List<Option> selected =
        reply.getOptions().stream().filter(predicate).collect(Collectors.toList());
    assertThat(
        "no matching witness among "
            + reply.getOptions().stream().map(Option::getEdits).collect(Collectors.toList()),
        selected,
        not(empty()));
    return selected;
  }

  private static PathCandidate path(
      String id, long length, long lp, long cost, long downstream, boolean tunable) {
    return new PathCandidate(id, length, 0, lp, 0, cost, downstream, tunable, tunable, tunable);
  }

  @Test
  public void testBindingConflictsArePerPrefix() {
    assertTrue(checkSharedObjectEditability(ImmutableList.of()).isEditableInPlace());
    List<BindingRequirement> compatible =
        ImmutableList.of(
            new BindingRequirement("in", P, true),
            new BindingRequirement("out", Q, false),
            new BindingRequirement("transit", P, true));
    assertTrue(checkSharedObjectEditability(compatible).isEditableInPlace());
    assertThat(
        checkSharedObjectEditability(
                ImmutableList.<BindingRequirement>builder()
                    .addAll(compatible)
                    .add(new BindingRequirement("deny", P, false))
                    .build())
            .getConflictingPrefixes(),
        contains(P));
  }

  @Test
  public void testEcmpMustDeprioritizeThirdPeer() {
    PathCandidate a = path("a", 3, 100, 1, 0, false);
    PathCandidate b = path("b", 2, 100, 1, 0, true);
    Set<String> selected = ImmutableSet.of("a", "b");
    List<NumericSolution> solutions =
        solveNumericPreferences(
            ImmutableList.of(a, b, path("c", 2, 100, 1, 0, true)),
            NumericGoalKind.EQUALIZE_BGP_AS_PATH,
            selected,
            null);
    assertThat(solutions, hasSize(1));
    assertThat(solutions.get(0).getPrependCounts(), equalTo(ImmutableMap.of("b", 1, "c", 2)));
    assertThat(
        solveNumericPreferences(
            ImmutableList.of(a, b, path("c", 2, 100, 1, 0, false)),
            NumericGoalKind.EQUALIZE_BGP_AS_PATH,
            selected,
            null),
        empty());
  }

  @Test
  public void testLocalPreferenceFamilies() {
    List<NumericSolution> options =
        solveNumericPreferences(
            ImmutableList.of(path("a", 1, 100, 1, 0, true), path("b", 1, 120, 1, 0, true)),
            NumericGoalKind.PREFER_BGP_LOCAL_PREF,
            ImmutableSet.of("a"),
            null);
    assertThat(
        options.stream().map(s -> s.getLocalPrefs().keySet()).collect(Collectors.toList()),
        containsInAnyOrder(ImmutableSet.of("a"), ImmutableSet.of("b")));
    for (NumericSolution option : options) {
      Map<String, Long> lp = option.getLocalPrefs();
      assertTrue(lp.getOrDefault("a", 100L) > lp.getOrDefault("b", 120L));
    }
  }

  @Test
  public void testExactPathLengthRespectsPrependBudget() {
    for (long impossible : new long[] {1, 9, 2L + (1L << 32)}) {
      assertThat(
          "required AS-path length " + impossible,
          solveNumericPreferences(
              ImmutableList.of(path("p", 2, 100, 1, 0, true)),
              NumericGoalKind.EXACT_BGP_AS_PATH,
              ImmutableSet.of("p"),
              impossible),
          empty());
    }
  }

  @Test
  public void testIgpUsesDownstreamDistance() {
    List<PathCandidate> paths =
        ImmutableList.of(path("a", 0, 100, 20, 7, true), path("b", 0, 100, 8, 4, false));
    for (NumericGoalKind kind :
        ImmutableList.of(NumericGoalKind.EQUALIZE_IGP_COST, NumericGoalKind.PREFER_IGP_COST)) {
      boolean tie = kind == NumericGoalKind.EQUALIZE_IGP_COST;
      List<NumericSolution> options =
          solveNumericPreferences(
              paths, kind, tie ? ImmutableSet.of("a", "b") : ImmutableSet.of("a"), null);
      assertThat(options, hasSize(1));
      assertThat(options.get(0).getIgpLocalCosts(), equalTo(ImmutableMap.of("a", tie ? 5L : 4L)));
    }
  }

  @Test
  public void testWeightedCyclesAndPointwiseRelativeBundle() {
    ObservationPoint a = distance("a", BOTH, 0).getLhs();
    ObservationPoint b = distance("b", BOTH, 0).getLhs();
    ObservationPoint c = distance("c", BOTH, 0).getLhs();
    for (long last : new long[] {3, 5}) {
      assertThat(
          ReactiveAnalysisSupport.areNumericConstraintsSatisfiable(
              ImmutableList.of(
                  compare(a, LE, b, -6), compare(b, LE, c, 2), compare(c, LE, a, last))),
          equalTo(last == 5));
    }
    SymbolicConstraint relation = compare(a, EQ, b, 2);
    assertFalse(
        ReactiveAnalysisSupport.areNumericConstraintsSatisfiable(
            ImmutableList.of(relation, distance("a", TWO, 17), distance("b", TWO, 14))));
    assertTrue(
        ReactiveAnalysisSupport.areNumericConstraintsSatisfiable(
            ImmutableList.of(relation, distance("a", ONE, 17), distance("b", TWO, 14))));
  }

  @Test
  public void testExcludedPinnedInteger() {
    SymbolicConstraint five = distance("r1", ONE, 5);
    SymbolicConstraint exceptFive = new SymbolicConstraint(five.getLhs(), NE, ofLong(5));
    assertTrue(
        ReactiveAnalysisSupport.areNumericConstraintsSatisfiable(
            ImmutableList.of(distance("r1", ONE, 4), exceptFive)));
    assertFalse(
        ReactiveAnalysisSupport.areNumericConstraintsSatisfiable(
            ImmutableList.of(five, exceptFive)));
  }

  @Test
  public void testNegativeCycleSurvivesDistanceOverflow() {
    ObservationPoint a = distance("a", ONE, 0).getLhs();
    ObservationPoint b = distance("b", ONE, 0).getLhs();
    // The two inequalities sum to 0 <= -1, independent of the variable domain.
    assertFalse(
        ReactiveAnalysisSupport.areNumericConstraintsSatisfiable(
            ImmutableList.of(
                compare(a, LE, b, Long.MIN_VALUE), compare(b, LE, a, Long.MAX_VALUE))));
  }

  @Test
  public void testRelativeStrictBoundAtLongMax() {
    ObservationPoint a = distance("a", ONE, 0).getLhs();
    // Even a small metric satisfies a < a + MAX_VALUE under Step 3a integer semantics.
    assertTrue(
        ReactiveAnalysisSupport.areNumericConstraintsSatisfiable(
            ImmutableList.of(
                new SymbolicConstraint(a, EQ, ofLong(3)), compare(a, LT, a, Long.MAX_VALUE))));
  }

  @Test
  public void testLocalPrefAndMedWitnesses() throws IOException {
    SimulationSnapshot base = pair("", PERMIT + "!\n", NET_P + NET_Q + EXPORT);
    for (RouteField field : ImmutableList.of(RouteField.LOCAL_PREF, RouteField.MED)) {
      SymbolicConstraint goal =
          new SymbolicConstraint(bestRoute("r1", ONE, field), EQ, ofLong(180));
      for (Option opt : matching(demand(base, goal, new BgpPolicyRepairContributor()), o -> true)) {
        verify(base, opt, goal);
      }
    }
  }

  @Test
  public void testCommunityAdditionAndRemoval() throws IOException {
    StandardCommunity gold = StandardCommunity.parse("200:10");
    for (boolean add : new boolean[] {true, false}) {
      String policy = PERMIT + (add ? "" : " set community 200:10 200:20\n") + "!\n";
      SimulationSnapshot base = pair("", policy, NET_P + EXPORT + ADVERTISE_COMM);
      SymbolicConstraint goal =
          new SymbolicConstraint(
              bestRoute("r1", ONE, RouteField.COMMUNITIES),
              add ? ConstraintOp.CONTAINS : ConstraintOp.NOT_CONTAINS,
              ConstraintValue.ofCommunity(gold));
      // Apply an import edit so the sender's original announcement remains independently
      // observable.
      for (Option opt :
          matching(
              demand(base, goal, new BgpPolicyRepairContributor()),
              o -> o.getEdits().stream().allMatch(e -> "r1".equals(e.getDevice())))) {
        ConstraintEvaluator after = verify(base, opt, goal);
        if (!add) {
          assertTrue(
              after.evaluate(
                  new SymbolicConstraint(
                      goal.getLhs(),
                      ConstraintOp.CONTAINS,
                      ConstraintValue.ofCommunity(StandardCommunity.parse("200:20")))));
        }
      }
    }
  }

  @Test
  public void testOriginatedPathHasAWitnessableAssumption() throws IOException {
    SimulationSnapshot base = pair("", PERMIT + "!\n", NET_P + EXPORT);
    SymbolicConstraint goal =
        new SymbolicConstraint(bestRoute("r1", ONE, RouteField.AS_PATH_LEN), EQ, ofLong(3));
    for (Option option :
        matching(
            demand(base, goal, new BgpPolicyRepairContributor()),
            o -> has(o, Kind.SET_RM_ATTRIBUTE))) {
      verify(base, option, goal);
    }
  }

  @Test
  public void testProtectedDenyAllowsOnlyPrefixSpecificException() throws IOException {
    String policy =
        "ip prefix-list BLOCK permit 192.0.2.0/24\n"
            + "ip prefix-list BLOCK permit 198.51.100.0/24\n"
            + "route-map EXPORT deny 10\n match ip address prefix-list BLOCK\n!\n"
            + "route-map EXPORT permit 20\n!\n";
    SimulationSnapshot base = pair("", policy, NET_P + NET_Q + EXPORT);
    NetworkIntent isolated = intact(SpecPredicate.Type.ISOLATION, "r1", Q, null);
    SymbolicConstraint goal = present(VRF, "r1", ONE, true);
    assertTrue(new ConstraintEvaluator(base).evaluateIntent(isolated));
    assertFalse(new ConstraintEvaluator(base).evaluate(goal));
    ReactiveReply reply =
        request(handler(base, ImmutableList.of(isolated), new BgpPolicyRepairContributor()), goal);
    for (Option opt : matching(reply, o -> true)) {
      assertFalse(has(opt, Kind.DELETE_RM_CLAUSE) || has(opt, Kind.FLIP_RM_CLAUSE));
      assertTrue(verify(base, opt, goal).evaluateIntent(isolated));
    }
  }

  @Test
  public void testIsolationFiltersOnlyDemandedPrefix() throws IOException {
    SimulationSnapshot base = pair("", PERMIT + "!\n", NET_P + NET_Q + EXPORT);
    SymbolicConstraint goal = present(VRF, "r1", ONE, false);
    NetworkIntent keep = intact(SpecPredicate.Type.REACHABILITY, "r1", Q, null);
    assertFalse(new ConstraintEvaluator(base).evaluate(goal));
    assertTrue(new ConstraintEvaluator(base).evaluateIntent(keep));
    ReactiveReply reply =
        request(handler(base, ImmutableList.of(keep), new BgpPolicyRepairContributor()), goal);
    for (boolean newPolicy : new boolean[] {true, false}) {
      for (Option option :
          matching(
              reply,
              o -> has(o, Kind.ADD_RM_CLAUSE) && has(o, Kind.CREATE_ROUTE_MAP) == newPolicy)) {
        assertTrue(verify(base, option, goal).evaluateIntent(keep));
      }
    }
  }

  private SimulationSnapshot dualOrigin(String r1Options) throws IOException {
    return network(
        link(G0, LEFT, "")
            + link(G1, "10.0.13.1", "")
            + bgp(100, 1, peer(RIGHT, 200) + peer("10.0.13.2", 200) + r1Options),
        link(G0, RIGHT, "") + origins(VRF) + bgp(200, 2, peer(LEFT, 100) + NET_P + NET_Q),
        link(G0, "10.0.13.2", "")
            + origins(VRF)
            + bgp(200, 3, peer("10.0.13.1", 100) + NET_P + NET_Q));
  }

  @Test
  public void testDisjointNextHopsRetainsAlternatePath() throws IOException {
    SimulationSnapshot base = dualOrigin(" maximum-paths 2\n");
    SymbolicConstraint goal =
        new SymbolicConstraint(
            forwarding("r1", ONE, RouteField.NEXT_HOPS),
            ConstraintOp.DISJOINT_FROM,
            ConstraintValue.ofStringSet(ImmutableSet.of("r2")));
    for (Option option :
        matching(
            demand(base, goal, new BgpPolicyRepairContributor()),
            o -> has(o, Kind.ADD_RM_CLAUSE))) {
      ConstraintEvaluator after = verify(base, option, goal);
      assertTrue(
          after.evaluate(
              new SymbolicConstraint(
                  goal.getLhs(), EQ, ConstraintValue.ofStringSet(ImmutableSet.of("r3")))));
      assertTrue(
          after.evaluate(
              new SymbolicConstraint(
                  forwarding("r1", TWO, RouteField.NEXT_HOPS),
                  EQ,
                  ConstraintValue.ofStringSet(ImmutableSet.of("r2", "r3")))));
    }
  }

  // r3 originates P. r2 learns it externally and sends it on to r1.
  private SimulationSnapshot chain(
      int receiverAs,
      String upstreamNetworks,
      String exportPolicy,
      String linkSettings,
      String remoteOspf,
      String downstreamOptions)
      throws IOException {
    return network(
        link(G0, LEFT, linkSettings)
            + (linkSettings.contains(OSPF) ? process(false, 1) : "")
            + bgp(receiverAs, 1, peer(RIGHT, 200)),
        link(G0, RIGHT, linkSettings)
            + link(G1, "10.0.23.1", linkSettings)
            + remoteOspf
            + exportPolicy
            + bgp(200, 2, peer(LEFT, receiverAs) + peer("10.0.23.2", 300) + downstreamOptions),
        link(G0, "10.0.23.2", "")
            + origins(VRF)
            + bgp(300, 3, peer("10.0.23.1", 200) + upstreamNetworks));
  }

  @Test
  public void testRecursiveRequestRecoversUpstreamOrigination() throws IOException {
    SimulationSnapshot base = chain(100, "", "", "", "", "");
    SymbolicConstraint goal = present(VRF, "r1", ONE, true);
    for (Option option :
        matching(
            demand(base, goal, new BgpPolicyRepairContributor()),
            o -> has(o, Kind.ADD_BGP_NETWORK))) {
      assertThat(option.getEdits(), hasSize(1));
      assertThat(option.getEdits().get(0).getDevice(), equalTo("r3"));
      verify(base, option, goal);
    }
  }

  private void checkWireHop(int receiverAs) throws IOException {
    SimulationSnapshot base =
        chain(
            receiverAs,
            NET_P,
            PERMIT + " set as-path prepend 65050 65050\n!\n",
            "",
            "",
            EXPORT + " neighbor 10.0.12.1 next-hop-self\n");
    SymbolicConstraint goal =
        new SymbolicConstraint(
            bestRoute("r1", ONE, RouteField.AS_PATH_LEN), EQ, ofLong(receiverAs == 200 ? 1 : 2));
    // r2's installed BGP path has length one for either downstream session type.
    SymbolicConstraint upstream =
        new SymbolicConstraint(bestRoute("r2", ONE, RouteField.AS_PATH_LEN), EQ, ofLong(1));
    assertTrue(new ConstraintEvaluator(base).evaluate(upstream));
    for (Option option :
        matching(
            demand(base, goal, new BgpPolicyRepairContributor()),
            o -> has(o, Kind.SET_RM_ATTRIBUTE))) {
      verify(base, option, goal);
    }
  }

  @Test
  public void testEbgpWireHopInExactPathContract() throws IOException {
    checkWireHop(100);
  }

  @Test
  public void testIbgpWireHopInExactPathContract() throws IOException {
    checkWireHop(200);
  }

  @Test
  public void testRemotePassiveIbgpUnderlayWitness() throws IOException {
    SimulationSnapshot base =
        chain(
            200, NET_P, "", OSPF, "router ospf 1\n passive-interface GigabitEthernet0/0\n!\n", "");
    SymbolicConstraint goal = present(VRF, "r1", ONE, true);
    ReactiveReply reply =
        demand(base, goal, new BgpPolicyRepairContributor(), new IgpRepairContributor());
    for (Option option : matching(reply, o -> has(o, Kind.SET_OSPF_PASSIVE))) {
      assertThat(option.getEdits(), hasSize(1));
      assertThat(option.getEdits().get(0).getDevice(), equalTo("r2"));
      verify(base, option, goal);
    }
  }

  private static SymbolicConstraint ecmp() {
    return new SymbolicConstraint(
        forwardingScoped("r1", ONE, RouteField.LOAD_BALANCING_MATCH, "2"), EQ, ofBool(true));
  }

  private SimulationSnapshot ibgpDiamond(int med, boolean longerPaths) throws IOException {
    // Both border routers learn the same external AS path. The r2 -> r1 export adds one hop.
    String r1 =
        link(G0, LEFT, "")
            + link(G1, "10.0.13.1", "")
            + bgp(
                100,
                1,
                peer(RIGHT, 100)
                    + peer("10.0.13.2", 100)
                    + " maximum-paths ibgp 2\n"
                    + " bgp bestpath as-path multipath-relax\n");
    String r2 =
        link(G0, RIGHT, "")
            + link(G1, "10.0.24.1", "")
            + PERMIT
            + " set as-path prepend 65050\n!\n"
            + bgp(
                100,
                2,
                peer(LEFT, 100)
                    + peer("10.0.24.2", 400)
                    + EXPORT
                    + " neighbor 10.0.12.1 next-hop-self\n");
    String r3 =
        link(G0, "10.0.13.2", "")
            + link(G1, "10.0.34.1", "")
            + bgp(
                100,
                3,
                peer("10.0.13.1", 100)
                    + peer("10.0.34.2", 400)
                    + " neighbor 10.0.13.1 next-hop-self\n");
    String r4 =
        link(G0, "10.0.24.2", "")
            + link(G1, "10.0.34.2", "")
            + origins(VRF)
            + "route-map METRIC permit 10\n set metric "
            + med
            + "\n"
            + (longerPaths ? " set as-path prepend 400\n" : "")
            + "!\nroute-map TO_R3 permit 10\n"
            + (longerPaths ? " set as-path prepend 400\n" : "")
            + "!\n"
            + bgp(
                400,
                4,
                NET_P
                    + peer("10.0.24.1", 100)
                    + peer("10.0.34.1", 100)
                    + " neighbor 10.0.24.1 route-map METRIC out\n"
                    + " neighbor 10.0.34.1 route-map TO_R3 out\n");
    return network(r1, r2, r3, r4);
  }

  @Test
  public void testIbgpEcmpContractTracksPeerLocalPreference() throws IOException {
    SimulationSnapshot base = ibgpDiamond(0, false);
    for (Option option :
        matching(
            demand(base, ecmp(), new BgpPolicyRepairContributor()),
            o -> has(o, Kind.SET_RM_ATTRIBUTE))) {
      verify(base, option, ecmp());
      assertTrue(
          "iBGP peers can advertise unequal local preferences",
          option.getAssume().stream()
              .anyMatch(
                  c ->
                      c.getLhs().getField() == RouteField.LOCAL_PREF
                          && c.getOp() == EQ
                          && c.getRhs().getKind() == ConstraintValue.Kind.RELATIVE_REF
                          && c.getRhs().getRefPoint().getField() == RouteField.LOCAL_PREF
                          && c.getRhs().getOffset() == 0
                          && !c.getLhs().getDevice().equals(c.getRhs().getRefPoint().getDevice())));
    }
  }

  @Test
  public void testEcmpContractRemainsSufficientWhenUpstreamMedChanges() throws IOException {
    SimulationSnapshot base = ibgpDiamond(0, false);
    SimulationSnapshot varied = ibgpDiamond(90, false);
    assertTrue(
        new ConstraintEvaluator(varied)
            .evaluate(
                compare(
                    bestRoute("r2", ONE, RouteField.MED),
                    EQ,
                    bestRoute("r3", ONE, RouteField.MED),
                    90)));
    for (Option option :
        matching(
            demand(base, ecmp(), new BgpPolicyRepairContributor()),
            o -> has(o, Kind.SET_RM_ATTRIBUTE))) {
      verify(base, option, ecmp());
      ConstraintEvaluator after = new ConstraintEvaluator(replay(varied, option));
      assertTrue(
          "different upstream MED must invalidate the assumptions or still yield ECMP",
          !after.evaluateAll(option.getAssume()) || after.evaluate(ecmp()));
    }
  }

  @Test
  public void testFilteredOfferPreservesWaypointAndIsolation() throws IOException {
    // r1 currently learns Q from r3 via r2. r3 exports neither P nor the isolated prefix to r2.
    Prefix secret = Prefix.parse("203.0.113.0/24");
    String r1 = link(G0, LEFT, "") + link(G1, "10.0.13.1", "") + bgp(100, 1, peer(RIGHT, 200));
    String r2 =
        link(G0, RIGHT, "")
            + link(G1, "10.0.23.1", "")
            + bgp(200, 2, peer(LEFT, 100) + peer("10.0.23.2", 300));
    String r3 =
        link(G0, "10.0.13.2", "")
            + link(G1, "10.0.23.2", "")
            + origins(VRF)
            + link("Loopback2", "203.0.113.1", "")
            + "ip prefix-list Q permit 198.51.100.0/24\n"
            + "route-map Q_ONLY permit 10\n match ip address prefix-list Q\n!\n"
            + bgp(
                300,
                3,
                peer("10.0.23.1", 200)
                    + NET_P
                    + NET_Q
                    + " network 203.0.113.0 mask 255.255.255.0\n"
                    + " neighbor 10.0.23.1 route-map Q_ONLY out\n");
    SimulationSnapshot base = network(r1, r2, r3);
    NetworkIntent via = intact(SpecPredicate.Type.WAYPOINTING, "r1", Q, "r2");
    NetworkIntent isolate = intact(SpecPredicate.Type.ISOLATION, "r1", secret, null);
    SymbolicConstraint goal = present(VRF, "r1", ONE, true);
    ConstraintEvaluator initial = new ConstraintEvaluator(base);
    assertFalse(initial.evaluate(goal));
    assertTrue(initial.evaluateIntent(via));
    assertTrue(initial.evaluateIntent(isolate));
    ReactiveReply reply =
        request(
            handler(base, ImmutableList.of(via, isolate), new MissingChannelRepairContributor()),
            goal);
    for (Option option :
        matching(reply, o -> o.getEdits().size() == 1 && has(o, Kind.ADD_EBGP_PEER))) {
      assertThat(option.getResidualViolations(), containsInAnyOrder(via, isolate));
      ConstraintEvaluator after = verify(base, option, goal);
      assertFalse(after.evaluateIntent(via));
      assertFalse(after.evaluateIntent(isolate));
    }
    for (Option option :
        matching(reply, o -> has(o, Kind.ADD_EBGP_PEER) && has(o, Kind.CREATE_ROUTE_MAP))) {
      assertThat(option.getResidualViolations(), empty());
      ConstraintEvaluator after = verify(base, option, goal);
      assertTrue(after.evaluateIntent(via));
      assertTrue(after.evaluateIntent(isolate));
    }
  }

  @Test
  public void testCandidateIbgpOfferWithReachableEndpoints() throws IOException {
    String ospf = "router ospf 1\n!\n";
    SimulationSnapshot base =
        network(
            link(G0, LEFT, OSPF) + link("Loopback0", "10.1.1.1", OSPF) + ospf + bgp(200, 1, ""),
            link(G0, RIGHT, OSPF)
                + link("Loopback0", "10.2.2.2", OSPF)
                + link("Loopback1", "192.0.2.1", "")
                + ospf
                + bgp(200, 2, NET_P));
    SymbolicConstraint goal = present(VRF, "r1", ONE, true);
    for (Option option :
        matching(
            demand(base, goal, new MissingChannelRepairContributor()),
            o -> has(o, Kind.ADD_IBGP_PEER))) {
      ConstraintEvaluator after = verify(base, option, goal);
      assertTrue(
          after.evaluate(
              new SymbolicConstraint(
                  bestRoute("r1", ONE, RouteField.LEARNED_FROM_IBGP), EQ, ofBool(true))));
    }
  }

  private static String via(String vrf, Prefix prefix, String nextHop) {
    return "ip route "
        + (VRF.equals(vrf) ? "" : "vrf " + vrf + " ")
        + prefix.getStartIp()
        + " "
        + MASK
        + " "
        + nextHop
        + "\n";
  }

  private SimulationSnapshot bluePair(String routes) throws IOException {
    String declare = "ip vrf BLUE\n rd 100:1\n!\n";
    return network(
        declare + iface(G0, LEFT, BLUE, "") + routes,
        declare + iface(G0, RIGHT, BLUE, "") + origins(BLUE));
  }

  @Test
  public void testStaticOfferInNonDefaultVrf() throws IOException {
    SimulationSnapshot base = bluePair("");
    SymbolicConstraint goal = present(BLUE, "r1", ONE, true);
    for (Option option :
        matching(
            demand(base, goal, new MissingChannelRepairContributor()),
            o -> has(o, Kind.ADD_STATIC_ROUTE))) {
      ConstraintEvaluator after = verify(base, option, goal);
      assertFalse(after.evaluate(present(VRF, "r1", ONE, true)));
    }
  }

  @Test
  public void testDeleteStaticRouteInNonDefaultVrf() throws IOException {
    SimulationSnapshot base =
        bluePair(
            via(BLUE, P, RIGHT)
                + via(BLUE, Q, RIGHT)
                + link(G1, "10.0.13.1", "")
                + via(VRF, P, "10.0.13.2"));
    SymbolicConstraint goal = present(BLUE, "r1", ONE, false);
    SymbolicConstraint keep = present(BLUE, "r1", TWO, true);
    assertTrue(new ConstraintEvaluator(base).evaluate(keep));
    for (Option option :
        matching(
            demand(base, goal, new StaticRouteRepairContributor()),
            o -> has(o, Kind.DELETE_STATIC_ROUTE))) {
      SimulationSnapshot after = replay(base, option);
      ConstraintEvaluator evaluator = new ConstraintEvaluator(after);
      assertTrue(evaluator.evaluate(goal));
      assertTrue(evaluator.evaluate(keep));
      assertThat(
          after.getConfigurations().get("r1").getDefaultVrf().getStaticRoutes(),
          equalTo(base.getConfigurations().get("r1").getDefaultVrf().getStaticRoutes()));
      assertThat(
          after.getConfigurations().get("r1").getVrfs().get(BLUE).getStaticRoutes(), hasSize(1));
    }
  }

  private static String igpLink(String name, String ip, boolean isis, int cost) {
    return link(
        name,
        ip,
        isis ? ISIS + " isis metric " + cost + "\n" : OSPF + " ip ospf cost " + cost + "\n");
  }

  private static String process(boolean isis, int id) {
    return isis
        ? "router isis CORE\n net 49.0001.0000.0000.000" + id + ".00\n is-type level-2-only\n!\n"
        : "router ospf 1\n router-id 1.1.1." + id + "\n!\n";
  }

  private SimulationSnapshot igpDiamond(boolean isis) throws IOException {
    return network(
        igpLink(G0, LEFT, isis, 8) + igpLink(G1, "10.0.13.1", isis, 25) + process(isis, 1),
        igpLink(G0, RIGHT, isis, 10) + igpLink(G1, "10.0.24.1", isis, 9) + process(isis, 2),
        igpLink(G0, "10.0.13.2", isis, 10) + igpLink(G1, "10.0.34.1", isis, 4) + process(isis, 3),
        igpLink(G0, "10.0.24.2", isis, 10)
            + igpLink(G1, "10.0.34.2", isis, 10)
            + link(
                "Loopback0", "192.0.2.1", isis ? ISIS : OSPF + " ip ospf network point-to-point\n")
            + process(isis, 4));
  }

  private void checkIgp(boolean isis, SymbolicConstraint goal) throws IOException {
    SimulationSnapshot base = igpDiamond(isis);
    for (Option option :
        matching(
            demand(base, goal, new IgpRepairContributor()),
            o -> has(o, isis ? Kind.SET_ISIS_METRIC : Kind.SET_OSPF_COST))) {
      verify(base, option, goal);
      assertTrue(
          option.getAssume().stream()
              .anyMatch(
                  c ->
                      c.getLhs().getField() == RouteField.METRIC
                          && c.getRhs().getKind() == ConstraintValue.Kind.RELATIVE_REF));
    }
  }

  @Test
  public void testOspfEcmpWithUnequalBorderDistances() throws IOException {
    checkIgp(false, ecmp());
  }

  @Test
  public void testIsisEcmpWithUnequalBorderDistances() throws IOException {
    checkIgp(true, ecmp());
  }

  @Test
  public void testIsisWaypointWithUnequalBorderDistances() throws IOException {
    checkIgp(
        true,
        new SymbolicConstraint(
            forwardingScoped("r1", ONE, RouteField.WAYPOINT_ALL_PATHS, "r3"), EQ, ofBool(true)));
  }

  private static SymbolicConstraint permitted(PrefixTarget target, String peer, boolean value) {
    return new SymbolicConstraint(
        forwardingScoped("r1", target, RouteField.DATA_PLANE_PERMITTED, peer), EQ, ofBool(value));
  }

  @Test
  public void testSharedLanUnblocksOnlySelectedPeer() throws IOException {
    String acl =
        "ip access-list extended BLOCK\n deny ip any 192.0.2.0 0.0.0.255\n"
            + " permit ip any any\n!\n";
    SimulationSnapshot base =
        network(
            link(G0, LEFT, "") + via(VRF, P, RIGHT) + via(VRF, P, "10.0.12.3"),
            acl + link(G0, RIGHT, " ip access-group BLOCK in\n") + origins(VRF),
            acl + link(G0, "10.0.12.3", " ip access-group BLOCK in\n") + origins(VRF));
    SymbolicConstraint goal = permitted(ONE, "r3", true);
    assertTrue(new ConstraintEvaluator(base).evaluate(permitted(ONE, "r2", false)));
    for (Option option : matching(demand(base, goal, new AclRepairContributor()), o -> true)) {
      assertTrue(option.getEdits().stream().allMatch(e -> "r3".equals(e.getDevice())));
      assertTrue(verify(base, option, goal).evaluate(permitted(ONE, "r2", false)));
    }
  }

  @Test
  public void testNewOutgoingAclPreservesOtherTraffic() throws IOException {
    SimulationSnapshot base =
        network(
            link(G0, LEFT, "") + via(VRF, P, RIGHT) + via(VRF, Q, RIGHT),
            link(G0, RIGHT, "") + origins(VRF));
    SymbolicConstraint goal = permitted(ONE, "r2", false);
    assertTrue(new ConstraintEvaluator(base).evaluate(permitted(TWO, "r2", true)));
    for (Option option :
        matching(demand(base, goal, new AclRepairContributor()), o -> has(o, Kind.CREATE_ACL))) {
      assertTrue(verify(base, option, goal).evaluate(permitted(TWO, "r2", true)));
    }
  }

  private SimulationSnapshot staticBundle(boolean firstPresent) throws IOException {
    return network(
        link(G0, LEFT, "") + (firstPresent ? via(VRF, P, RIGHT) : ""),
        link(G0, RIGHT, "") + origins(VRF));
  }

  private void checkStaticBundle(boolean firstPresent) throws IOException {
    SimulationSnapshot base = staticBundle(firstPresent);
    SymbolicConstraint goal = present(VRF, "r1", BOTH, true);
    for (Option option :
        matching(
            demand(base, goal, new MissingChannelRepairContributor()),
            o -> has(o, Kind.ADD_STATIC_ROUTE))) {
      assertThat(
          option.getEdits().stream()
              .map(e -> e.getParams().get("prefix"))
              .collect(Collectors.toSet()),
          equalTo(
              firstPresent
                  ? ImmutableSet.of(Q.toString())
                  : ImmutableSet.of(P.toString(), Q.toString())));
      verify(base, option, goal);
    }
  }

  @Test
  public void testPartiallySatisfiedBundle() throws IOException {
    checkStaticBundle(true);
  }

  @Test
  public void testBundleNeedsDistinctStaticRoutes() throws IOException {
    checkStaticBundle(false);
  }

  @Test
  public void testConflictingBundleGoalsHaveNoWitness() throws IOException {
    SimulationSnapshot base = staticBundle(false);
    ReactiveReply reply =
        request(
            handler(base, ImmutableList.of(), new MissingChannelRepairContributor()),
            present(VRF, "r1", BOTH, true),
            present(VRF, "r1", TWO, false));
    assertThat(reply.getStatus(), equalTo(ReplyStatus.UNKNOWN));
    assertThat(reply.getReason(), equalTo(FailureReason.NO_WITNESS));
    assertThat(reply.getOptions(), empty());
  }

  @Test
  public void testConflictingWritesToSharedImportClauseHaveNoWitness() throws IOException {
    String policy = "route-map IMPORT permit 10\n!\n";
    SimulationSnapshot base =
        network(
            link(G0, LEFT, "")
                + policy
                + bgp(100, 1, peer(RIGHT, 200) + " neighbor 10.0.12.2 route-map IMPORT in\n"),
            link(G0, RIGHT, "") + origins(VRF) + bgp(200, 2, peer(LEFT, 100) + NET_P + NET_Q));
    ReactiveReply reply =
        request(
            handler(base, ImmutableList.of(), new BgpPolicyRepairContributor()),
            new SymbolicConstraint(bestRoute("r1", ONE, RouteField.LOCAL_PREF), EQ, ofLong(120)),
            new SymbolicConstraint(bestRoute("r1", TWO, RouteField.LOCAL_PREF), EQ, ofLong(140)));
    assertThat(reply.getStatus(), equalTo(ReplyStatus.UNKNOWN));
    assertThat(reply.getReason(), equalTo(FailureReason.NO_WITNESS));
  }

  /** Alternative static routes through one gateway, all valid on the two-provider LAN. */
  private static final class GatewayContributor implements ReactiveRepairContributor {
    private final String _gateway;
    private final int _variants;

    GatewayContributor(String gateway, int variants) {
      _gateway = gateway;
      _variants = variants;
    }

    @Override
    public String getName() {
      return _gateway;
    }

    @Override
    public void contributeRequest(
        ReactiveQuery query,
        SymbolicConstraint goal,
        Prefix memberPrefix,
        ReactiveContext ctx,
        ReactiveMessenger messenger,
        Map<String, Option> options) {
      for (int admin = 1; admin <= _variants; admin++) {
        StarLoomEdit edit =
            new StarLoomEdit(
                Kind.ADD_STATIC_ROUTE,
                query.getTo(),
                memberPrefix.toString(),
                ImmutableMap.of(
                    "vrf",
                    goal.getLhs().getVrf(),
                    "prefix",
                    memberPrefix.toString(),
                    "nextHopIp",
                    _gateway,
                    "admin",
                    Integer.toString(admin)),
                "static via " + _gateway);
        ctx.recordOption(
            options,
            new Option(
                ctx.nextTrialId("gateway"),
                ImmutableList.of(),
                ImmutableList.of(goal),
                ImmutableList.of(edit),
                ImmutableList.of(),
                ImmutableList.of(),
                ImmutableList.of()));
      }
    }
  }

  @Test
  public void testBeamKeepsBothContributors() throws IOException {
    SimulationSnapshot base =
        network(
            link(G0, LEFT, ""),
            link(G0, RIGHT, "") + origins(VRF),
            link(G0, "10.0.12.3", "") + origins(VRF));
    ReactiveDeviceHandler handler =
        new ReactiveDeviceHandler(
            new ReactiveContext(base, new PolicySliceInspector(base), ImmutableList.of()),
            ImmutableList.of(
                new GatewayContributor(RIGHT, 4), new GatewayContributor("10.0.12.3", 1)),
            2,
            10);
    SymbolicConstraint goal = present(VRF, "r1", ONE, true);
    List<Option> options = matching(request(handler, goal), o -> true);
    assertThat(
        options.stream()
            .map(o -> o.getEdits().get(0).getParams().get("nextHopIp"))
            .collect(Collectors.toList()),
        containsInAnyOrder(RIGHT, "10.0.12.3"));
    for (Option option : options) {
      verify(base, option, goal);
    }
  }

  @Test
  public void testObservedBundleAndUnknownRecipient() throws IOException {
    SimulationSnapshot base = staticBundle(false);
    ReactiveDeviceHandler h = handler(base, ImmutableList.of(), new GatewayContributor(RIGHT, 1));
    SymbolicConstraint already = present(VRF, "r2", BOTH, true);
    ReactiveReply observed = request(h, already);
    assertThat(observed.getStatus(), equalTo(ReplyStatus.OBSERVED));
    assertThat(observed.getOptions(), hasSize(1));
    assertThat(observed.getOptions().get(0).getEdits(), empty());
    assertThat(observed.getOptions().get(0).getObserved(), contains(already));
    ReactiveReply unknown = request(h, present(VRF, "missing", BOTH, false));
    assertThat(unknown.getReason(), equalTo(FailureReason.INVALID_REQUEST));
    assertThat(unknown.getOptions(), empty());
  }

  @Test
  public void testRebindingSharedListPreservesProtectedPrefix() throws IOException {
    String policy =
        "ip prefix-list OLD permit 198.51.100.0/24\n"
            + "ip prefix-list P_ONLY permit 192.0.2.0/24\n"
            + "route-map EXPORT permit 10\n match ip address prefix-list OLD\n!\n"
            + "route-map OTHER deny 10\n match ip address prefix-list OLD\n!\n"
            + "route-map OTHER permit 20\n!\n";
    SimulationSnapshot base =
        network(
            link(G0, LEFT, "") + bgp(100, 1, peer(RIGHT, 200)),
            link(G0, RIGHT, "")
                + link(G1, "10.0.23.1", "")
                + origins(VRF)
                + policy
                + bgp(
                    200,
                    2,
                    peer(LEFT, 100)
                        + NET_P
                        + NET_Q
                        + EXPORT
                        + peer("10.0.23.2", 300)
                        + " neighbor 10.0.23.2 route-map OTHER out\n"),
            link(G0, "10.0.23.2", "") + bgp(300, 3, peer("10.0.23.1", 200)));
    NetworkIntent keepQ = intact(SpecPredicate.Type.REACHABILITY, "r1", Q, null);
    NetworkIntent keepP = intact(SpecPredicate.Type.REACHABILITY, "r3", P, null);
    SymbolicConstraint goal = present(VRF, "r1", ONE, true);
    ConstraintEvaluator before = new ConstraintEvaluator(base);
    assertTrue(before.evaluateIntent(keepQ));
    assertTrue(before.evaluateIntent(keepP));
    assertFalse(before.evaluate(goal));
    ReactiveReply reply =
        request(
            handler(base, ImmutableList.of(keepP, keepQ), new BgpPolicyRepairContributor()), goal);
    List<String> violations = new ArrayList<>();
    for (Option option : matching(reply, o -> o.getResidualViolations().isEmpty())) {
      ConstraintEvaluator after = verify(base, option, goal);
      if (!after.evaluateIntent(keepP) || !after.evaluateIntent(keepQ)) {
        violations.add(StarLoomEdit.bundleKey(option.getEdits()));
      }
    }
    assertThat("options that silently break protected reachability", violations, empty());
  }

  @Test
  public void testIsolationAccountsForAllAvailableBgpPaths() throws IOException {
    SimulationSnapshot base = dualOrigin(" maximum-paths 2\n");
    SymbolicConstraint goal = present(VRF, "r1", ONE, false);
    assertFalse(new ConstraintEvaluator(base).evaluate(goal));
    ReactiveReply reply =
        request(handler(base, ImmutableList.of(), new BgpPolicyRepairContributor()), goal);
    // A search may return no witness. Every conditional guarantee must account for the other peer.
    for (Option option : reply.getOptions()) {
      ConstraintEvaluator after = new ConstraintEvaluator(replay(base, option));
      assertTrue(
          "a surviving advertisement defeats isolation: " + option.getEdits(),
          !after.evaluateAll(option.getAssume()) || after.evaluate(goal));
    }
  }

  @Test
  public void testPartialOfferCannotClaimWholeBundle() throws IOException {
    SimulationSnapshot base = network(link(G0, LEFT, ""), link(G0, RIGHT, "") + origins(VRF));
    SymbolicConstraint goal = present(VRF, "r1", BOTH, true);
    SymbolicConstraint prerequisite = present(VRF, "r2", ONE, true);
    assertTrue(new ConstraintEvaluator(base).evaluate(prerequisite));
    StarLoomEdit edit =
        new StarLoomEdit(
            Kind.ADD_STATIC_ROUTE,
            "r1",
            P.toString(),
            ImmutableMap.of("vrf", VRF, "prefix", P.toString(), "nextHopIp", RIGHT),
            "static to P");
    OfferPayload payload =
        new OfferPayload(
            ChannelKind.CANDIDATE_STATIC_ROUTE,
            ImmutableList.of(edit),
            ImmutableMap.of(
                ONE,
                new RouteProfile(
                    true,
                    RoutingProtocol.STATIC,
                    null,
                    null,
                    null,
                    0L,
                    1L,
                    0L,
                    ImmutableList.of(),
                    Ip.parse(RIGHT),
                    false,
                    "static")),
            ImmutableList.of(prerequisite));
    ReactiveMessenger messenger =
        new ReactiveMessenger(
            "branch",
            5,
            100,
            handler(base, ImmutableList.of(), new MissingChannelRepairContributor()));
    ReactiveReply reply =
        messenger.dispatch(
            ReactiveQuery.offer(
                messenger.nextQueryId(),
                "branch",
                "r2",
                "r1",
                MessageScope.ipv4Default(ImmutableList.of(BOTH)),
                payload,
                ImmutableList.of(goal),
                0));
    for (Option option : reply.getOptions()) {
      ConstraintEvaluator after = new ConstraintEvaluator(replay(base, option));
      assertTrue(
          "an offer for P alone cannot witness P and Q",
          !after.evaluateAll(option.getAssume()) || after.evaluateAll(option.getObserved()));
    }
  }

  @Test
  public void testIbgpPrependCannotIntroduceReceiverAsLoop() throws IOException {
    SimulationSnapshot base =
        chain(200, NET_P, PERMIT + "!\n", "", "", EXPORT + " neighbor 10.0.12.1 next-hop-self\n");
    SymbolicConstraint goal =
        new SymbolicConstraint(bestRoute("r1", ONE, RouteField.AS_PATH_LEN), EQ, ofLong(4));
    ConstraintEvaluator before = new ConstraintEvaluator(base);
    assertTrue(before.evaluate(new SymbolicConstraint(goal.getLhs(), EQ, ofLong(1))));
    ReactiveReply reply = demand(base, goal, new BgpPolicyRepairContributor());
    // With one input, an export edit that invariably fails AS-loop detection cannot be a witness.
    for (Option option : reply.getOptions()) {
      assertTrue(
          "advertisement must survive receiver AS-loop detection: " + option.getEdits(),
          new ConstraintEvaluator(replay(base, option)).evaluate(present(VRF, "r1", ONE, true)));
    }
  }

  @Test
  public void testUnresolvedIbgpNextHopRequestsUnderlayRepair() throws IOException {
    SimulationSnapshot base =
        chain(
            200, NET_P, "", OSPF, "router ospf 1\n passive-interface GigabitEthernet0/0\n!\n", "");
    SymbolicConstraint goal = present(VRF, "r1", ONE, true);
    assertFalse(new ConstraintEvaluator(base).evaluate(goal));
    ReactiveDeviceHandler bgp = handler(base, ImmutableList.of(), new BgpPolicyRepairContributor());
    ReactiveDeviceHandler igp = handler(base, ImmutableList.of(), new IgpRepairContributor());
    // Dispatch the original demand to BGP. Only an underlay subquery gets an IGP contributor.
    // Otherwise IGP can propose the same interface edit directly for the overlay prefix.
    ReactiveMessenger messenger =
        new ReactiveMessenger(
            "branch",
            5,
            100,
            (query, bus) -> {
              if (query.getTo().equals("r1")
                  && !query.getScope().getAllMemberPrefixes().contains(P)) {
                return igp.handle(query, bus);
              }
              return bgp.handle(query, bus);
            });
    ReactiveReply reply =
        messenger.dispatch(
            ReactiveQuery.request(
                messenger.nextQueryId(),
                "branch",
                "trigger",
                "r1",
                MessageScope.ipv4Default(ImmutableList.of(ONE)),
                ImmutableList.of(goal),
                0));
    for (Option option : matching(reply, o -> has(o, Kind.SET_OSPF_PASSIVE))) {
      verify(base, option, goal);
    }
  }

  @Test
  public void testRelativeEcmpContractAdmitsCommonUpstreamPathGrowth() throws IOException {
    SimulationSnapshot base = ibgpDiamond(0, false);
    SimulationSnapshot longer = ibgpDiamond(0, true);
    for (String peer : ImmutableList.of("r2", "r3")) {
      ObservationPoint length = bestRoute(peer, ONE, RouteField.AS_PATH_LEN);
      assertTrue(
          new ConstraintEvaluator(base).evaluate(new SymbolicConstraint(length, EQ, ofLong(1))));
      assertTrue(
          new ConstraintEvaluator(longer).evaluate(new SymbolicConstraint(length, EQ, ofLong(2))));
    }
    assertFalse(new ConstraintEvaluator(longer).evaluate(ecmp()));
    for (Option option :
        matching(
            demand(base, ecmp(), new BgpPolicyRepairContributor()),
            o -> has(o, Kind.SET_RM_ATTRIBUTE))) {
      verify(base, option, ecmp());
      verify(longer, option, ecmp());
    }
  }

  @Test
  public void testReachableIbgpNextHopNeedsOnlyAclRepair() throws IOException {
    String acl =
        "ip access-list extended BLOCK\n deny ip any 192.0.2.0 0.0.0.255\n"
            + " permit ip any any\n!\n";
    SimulationSnapshot base =
        network(
            acl + link(G0, LEFT, " ip access-group BLOCK out\n") + bgp(200, 1, peer(RIGHT, 200)),
            link(G0, RIGHT, "")
                + link(G1, "10.0.23.1", "")
                + bgp(
                    200,
                    2,
                    peer(LEFT, 200)
                        + peer("10.0.23.2", 300)
                        + " neighbor 10.0.12.1 next-hop-self\n"),
            link(G0, "10.0.23.2", "") + origins(VRF) + bgp(300, 3, NET_P + peer("10.0.23.1", 200)));
    SymbolicConstraint nh =
        new SymbolicConstraint(
            bestRoute("r1", ONE, RouteField.NEXT_HOP_IP),
            EQ,
            ConstraintValue.ofIp(Ip.parse(RIGHT)));
    SymbolicConstraint goal = present(VRF, "r1", ONE, true);
    ConstraintEvaluator initial = new ConstraintEvaluator(base);
    assertTrue(initial.evaluate(nh));
    assertFalse(initial.evaluate(goal));
    List<ReactiveQuery> queries = new ArrayList<>();
    ReactiveDeviceHandler handler =
        handler(
            base, ImmutableList.of(), new BgpPolicyRepairContributor(), new AclRepairContributor());
    ReactiveMessenger messenger =
        new ReactiveMessenger(
            "branch",
            5,
            100,
            (query, bus) -> {
              queries.add(query);
              return handler.handle(query, bus);
            });
    ReactiveReply reply =
        messenger.dispatch(
            ReactiveQuery.request(
                messenger.nextQueryId(),
                "branch",
                "trigger",
                "r1",
                MessageScope.ipv4Default(ImmutableList.of(ONE)),
                ImmutableList.of(goal),
                0));
    assertFalse(
        "installed iBGP path already resolves through the connected subnet",
        queries.stream()
            .anyMatch(
                q ->
                    q.getHopDepth() > 0
                        && q.getTo().equals("r1")
                        && q.getScope()
                            .getAllMemberPrefixes()
                            .contains(Prefix.create(Ip.parse(RIGHT), 32))));
    for (Option option : matching(reply, o -> has(o, Kind.FLIP_ACL_LINE))) {
      assertTrue(verify(base, option, goal).evaluate(nh));
    }
  }
}
