package org.batfish.starloom.reactive;

import static org.hamcrest.Matchers.contains;
import static org.hamcrest.Matchers.empty;
import static org.hamcrest.Matchers.equalTo;
import static org.hamcrest.Matchers.greaterThanOrEqualTo;
import static org.hamcrest.Matchers.is;
import static org.hamcrest.Matchers.not;
import static org.junit.Assert.assertThat;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableSet;
import java.io.IOException;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.List;
import java.util.SortedMap;
import org.batfish.datamodel.Configuration;
import org.batfish.datamodel.Prefix;
import org.batfish.datamodel.bgp.community.StandardCommunity;
import org.batfish.starloom.edit.BatfishConfigEditor;
import org.batfish.starloom.model.NetworkIntent;
import org.batfish.starloom.model.PrefixTarget;
import org.batfish.starloom.model.ReactiveMessage.MessageScope;
import org.batfish.starloom.model.ReactiveMessage.Option;
import org.batfish.starloom.model.ReactiveMessage.ReactiveQuery;
import org.batfish.starloom.model.ReactiveMessage.ReactiveReply;
import org.batfish.starloom.model.ReactiveMessage.ReplyStatus;
import org.batfish.starloom.model.SpecPredicate;
import org.batfish.starloom.model.StarLoomEdit;
import org.batfish.starloom.model.SymbolicConstraint;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintOp;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintValue;
import org.batfish.starloom.model.SymbolicConstraint.ObservationPoint;
import org.batfish.starloom.model.SymbolicConstraint.RouteField;
import org.batfish.starloom.reactive.ReactiveAnalysisSupport.BindingRequirement;
import org.batfish.starloom.reactive.ReactiveAnalysisSupport.NumericGoalKind;
import org.batfish.starloom.reactive.ReactiveAnalysisSupport.NumericSolution;
import org.batfish.starloom.reactive.ReactiveAnalysisSupport.PathCandidate;
import org.batfish.starloom.reactive.ReactiveAnalysisSupport.SharedObjectVerdict;
import org.batfish.starloom.sim.BatfishSimulationAdapter;
import org.batfish.starloom.sim.BatfishSimulationAdapter.SimulationSnapshot;
import org.batfish.starloom.sim.PolicySliceInspector;
import org.junit.Rule;
import org.junit.Test;
import org.junit.rules.TemporaryFolder;

/**
 * Self-contained tests for pure-Java Step 3b slice analysis ({@link ReactiveAnalysisSupport},
 * {@link ReactiveDeviceHandler}, and all five pluggable {@link ReactiveRepairContributor}s),
 * verified against real Batfish IBDP re-simulation.
 */
public final class Step3bReactiveHandlerTest {

  private static final Prefix P1 = Prefix.parse("192.0.2.0/24");
  private static final Prefix P2 = Prefix.parse("198.51.100.0/24");
  private static final StandardCommunity COMM_GOLD = StandardCommunity.parse("65001:100");

  @Rule public TemporaryFolder _folder = new TemporaryFolder();

  private SimulationSnapshot simulate(String... hostAndConfigPairs) throws IOException {
    Path dir = _folder.newFolder().toPath();
    for (int i = 0; i < hostAndConfigPairs.length; i += 2) {
      String host = hostAndConfigPairs[i];
      String body = "hostname " + host + "\n!\n" + hostAndConfigPairs[i + 1];
      Files.write(dir.resolve(host + ".cfg"), body.getBytes(StandardCharsets.UTF_8));
    }
    return BatfishSimulationAdapter.simulateFromConfigsDir(dir);
  }

  private static SimulationSnapshot applyAndResimulate(
      SimulationSnapshot base, List<StarLoomEdit> edits) throws IOException {
    SortedMap<String, Configuration> mutated =
        BatfishConfigEditor.applyEdits(base.getConfigurations(), base.getLayer3Topology(), edits);
    return BatfishSimulationAdapter.simulateFromConfigurations(mutated);
  }

  @Test
  public void testPureJavaReactiveAnalysisSupport() {
    // 1. Shared-object conflict detection.
    SharedObjectVerdict ok =
        ReactiveAnalysisSupport.checkSharedObjectEditability(
            ImmutableList.of(
                new BindingRequirement("b1", P1, true), new BindingRequirement("b2", P2, true)));
    assertThat(ok.isEditableInPlace(), is(true));
    assertThat(ok.getConflictingPrefixes(), empty());

    SharedObjectVerdict conflict =
        ReactiveAnalysisSupport.checkSharedObjectEditability(
            ImmutableList.of(
                new BindingRequirement("b1", P2, true), new BindingRequirement("b2", P2, false)));
    assertThat(conflict.hasSharedObjectConflict(), is(true));
    assertThat(conflict.getConflictingPrefixes(), contains(P2));

    // 2. BGP AS-path equalization enumerates BOTH 1-edit families (r1 2->0 AND r2 1->3).
    List<PathCandidate> cands =
        ImmutableList.of(
            new PathCandidate("r1", 5L, 2, 100L, 0L, 1L, 0L, true, false, false),
            new PathCandidate("r2", 3L, 1, 100L, 0L, 1L, 0L, true, false, false));
    List<NumericSolution> sols =
        ReactiveAnalysisSupport.solveNumericPreferences(
            cands, NumericGoalKind.EQUALIZE_BGP_AS_PATH, ImmutableSet.of("r1", "r2"), null);
    assertThat(sols.size(), equalTo(2));
    boolean sawR1Zero = false;
    boolean sawR2Three = false;
    for (NumericSolution s : sols) {
      assertThat(s.getChangedKnobs(), equalTo(1));
      if (Integer.valueOf(0).equals(s.getPrependCounts().get("r1"))) {
        sawR1Zero = true;
      }
      if (Integer.valueOf(3).equals(s.getPrependCounts().get("r2"))) {
        sawR2Three = true;
      }
    }
    assertThat(sawR1Zero && sawR2Three, is(true));

    // 3. Bellman-Ford transitive RelativeFieldRef difference-constraint satisfiability.
    ObservationPoint a =
        ObservationPoint.bestRoute("r1", PrefixTarget.of(P1), RouteField.AS_PATH_LEN);
    ObservationPoint b =
        ObservationPoint.bestRoute("r2", PrefixTarget.of(P1), RouteField.AS_PATH_LEN);
    ObservationPoint c =
        ObservationPoint.bestRoute("r3", PrefixTarget.of(P1), RouteField.AS_PATH_LEN);
    assertThat(
        ReactiveAnalysisSupport.areNumericConstraintsSatisfiable(
            ImmutableList.of(
                new SymbolicConstraint(a, ConstraintOp.LE, ConstraintValue.relativeRef(b, -1L)),
                new SymbolicConstraint(b, ConstraintOp.LE, ConstraintValue.relativeRef(c, 0L)),
                new SymbolicConstraint(c, ConstraintOp.LE, ConstraintValue.relativeRef(a, 0L)))),
        is(false));
    assertThat(
        ReactiveAnalysisSupport.areNumericConstraintsSatisfiable(
            ImmutableList.of(
                new SymbolicConstraint(a, ConstraintOp.LE, ConstraintValue.relativeRef(b, -1L)),
                new SymbolicConstraint(b, ConstraintOp.LE, ConstraintValue.relativeRef(c, 0L)),
                new SymbolicConstraint(c, ConstraintOp.GE, ConstraintValue.relativeRef(a, 1L)))),
        is(true));
  }

  @Test
  public void testSharedObjectConflictForcesRebindOrSplitAndRepairsIbdp() throws IOException {
    String r1 =
        "interface GigabitEthernet0/0\n ip address 10.0.12.1 255.255.255.252\n!\n"
            + "router bgp 100\n bgp router-id 1.1.1.1\n neighbor 10.0.12.2 remote-as 200\n!\n";
    String r2 =
        "interface GigabitEthernet0/0\n ip address 10.0.12.2 255.255.255.252\n!\n"
            + "interface GigabitEthernet0/1\n ip address 10.0.23.1 255.255.255.252\n!\n"
            + "interface Loopback0\n ip address 192.0.2.1 255.255.255.0\n!\n"
            + "interface Loopback1\n ip address 198.51.100.1 255.255.255.0\n!\n"
            + "ip prefix-list PL_SHARED seq 10 permit 192.0.2.0/24\n"
            + "ip prefix-list PL_BOTH seq 10 permit 192.0.2.0/24\n"
            + "ip prefix-list PL_BOTH seq 20 permit 198.51.100.0/24\n"
            + "route-map OUT_R1 permit 10\n match ip address prefix-list PL_SHARED\n!\n"
            + "route-map OUT_R3 permit 10\n match ip address prefix-list PL_SHARED\n!\n"
            + "router bgp 200\n bgp router-id 2.2.2.2\n"
            + " network 192.0.2.0 mask 255.255.255.0\n"
            + " network 198.51.100.0 mask 255.255.255.0\n"
            + " neighbor 10.0.12.1 remote-as 100\n neighbor 10.0.12.1 route-map OUT_R1 out\n"
            + " neighbor 10.0.23.2 remote-as 300\n neighbor 10.0.23.2 route-map OUT_R3 out\n!\n";
    String r3 =
        "interface GigabitEthernet0/0\n ip address 10.0.23.2 255.255.255.252\n!\n"
            + "router bgp 300\n bgp router-id 3.3.3.3\n neighbor 10.0.23.1 remote-as 200\n!\n";

    SimulationSnapshot snap = simulate("r1", r1, "r2", r2, "r3", r3);
    NetworkIntent r3IsoP2 =
        NetworkIntent.fromSpecPredicate(
            new SpecPredicate(
                SpecPredicate.Type.ISOLATION,
                "r3",
                P2,
                null,
                null,
                SpecPredicate.SourceLabel.INTACT));
    NetworkIntent r1ReachP2 =
        NetworkIntent.fromSpecPredicate(
            new SpecPredicate(
                SpecPredicate.Type.REACHABILITY,
                "r1",
                P2,
                null,
                null,
                SpecPredicate.SourceLabel.BROKEN_REMOVED));

    ReactiveDeviceHandler handler =
        new ReactiveDeviceHandler(snap, new PolicySliceInspector(snap), ImmutableList.of(r3IsoP2));
    ReactiveMessenger messenger = new ReactiveMessenger("b0", 3, 50, handler);
    ReactiveReply reply =
        messenger.dispatch(
            ReactiveQuery.request(
                messenger.nextQueryId(),
                "b0",
                "trigger",
                "r1",
                MessageScope.ipv4Default(ImmutableList.of(PrefixTarget.of(P2))),
                r1ReachP2.getGoalConstraints(),
                0));

    assertThat(reply.getStatus(), equalTo(ReplyStatus.CONDITIONAL));
    boolean sawMutateShared = false;
    Option rebindOpt = null;
    Option splitOpt = null;
    for (Option opt : reply.getOptions()) {
      for (StarLoomEdit e : opt.getEdits()) {
        if (e.getKind() == StarLoomEdit.Kind.ADD_PREFIX_LIST_ENTRY
            && "PL_SHARED".equals(e.getTargetObject())) {
          sawMutateShared = true;
        }
      }
      if (opt.getEdits().size() == 1
          && opt.getEdits().get(0).getKind() == StarLoomEdit.Kind.REBIND_RM_OBJECT) {
        rebindOpt = opt;
      }
      if (opt.getEdits().size() == 2
          && opt.getEdits().get(0).getKind() == StarLoomEdit.Kind.CREATE_PREFIX_LIST
          && opt.getEdits().get(1).getKind() == StarLoomEdit.Kind.REBIND_RM_OBJECT) {
        splitOpt = opt;
      }
    }
    assertThat(sawMutateShared, is(false));
    assertThat(rebindOpt != null, is(true));
    assertThat(splitOpt != null, is(true));

    SimulationSnapshot repaired = applyAndResimulate(snap, rebindOpt.getEdits());
    ConstraintEvaluator eval = new ConstraintEvaluator(repaired);
    assertThat(eval.evaluateIntent(r1ReachP2), is(true));
    assertThat(eval.evaluateIntent(r3IsoP2), is(true));
  }

  @Test
  public void testBgpEcmpEmitsBothFamiliesWithParameterizedRelativeRefAssumptions()
      throws IOException {
    String r1 =
        "interface GigabitEthernet0/0\n ip address 10.0.12.1 255.255.255.252\n!\n"
            + "interface GigabitEthernet0/1\n ip address 10.0.13.1 255.255.255.252\n!\n"
            + "router bgp 100\n bgp router-id 1.1.1.1\n bgp bestpath as-path multipath-relax\n"
            + " neighbor 10.0.12.2 remote-as 200\n neighbor 10.0.13.2 remote-as 300\n"
            + " maximum-paths 2\n!\n";
    // r4 originates P1 to BGP transit routers r2 and r3 so both carry real BGP best routes
    // (making parameterized AS_PATH_LEN + MED RelativeFieldRef assumptions well-typed).
    String r2 =
        "interface GigabitEthernet0/0\n ip address 10.0.12.2 255.255.255.252\n!\n"
            + "interface GigabitEthernet0/1\n ip address 10.0.24.1 255.255.255.252\n!\n"
            + "route-map OUT2 permit 10\n set as-path prepend 200 200\n!\n"
            + "router bgp 200\n bgp router-id 2.2.2.2\n"
            + " neighbor 10.0.12.1 remote-as 100\n neighbor 10.0.12.1 route-map OUT2 out\n"
            + " neighbor 10.0.24.2 remote-as 400\n!\n";
    String r3 =
        "interface GigabitEthernet0/0\n ip address 10.0.13.2 255.255.255.252\n!\n"
            + "interface GigabitEthernet0/1\n ip address 10.0.34.1 255.255.255.252\n!\n"
            + "route-map OUT3 permit 10\n!\n"
            + "router bgp 300\n bgp router-id 3.3.3.3\n"
            + " neighbor 10.0.13.1 remote-as 100\n neighbor 10.0.13.1 route-map OUT3 out\n"
            + " neighbor 10.0.34.2 remote-as 400\n!\n";
    String r4 =
        "interface GigabitEthernet0/0\n ip address 10.0.24.2 255.255.255.252\n!\n"
            + "interface GigabitEthernet0/1\n ip address 10.0.34.2 255.255.255.252\n!\n"
            + "interface Loopback0\n ip address 192.0.2.1 255.255.255.0\n!\n"
            + "router bgp 400\n bgp router-id 4.4.4.4\n"
            + " network 192.0.2.0 mask 255.255.255.0\n"
            + " neighbor 10.0.24.1 remote-as 200\n neighbor 10.0.34.1 remote-as 300\n!\n";

    SimulationSnapshot snap = simulate("r1", r1, "r2", r2, "r3", r3, "r4", r4);
    NetworkIntent ecmpIntent =
        NetworkIntent.fromSpecPredicate(
            new SpecPredicate(
                SpecPredicate.Type.LOAD_BALANCING,
                "r1",
                P1,
                null,
                2,
                SpecPredicate.SourceLabel.BROKEN_REMOVED));

    ReactiveDeviceHandler handler =
        new ReactiveDeviceHandler(snap, new PolicySliceInspector(snap), ImmutableList.of());
    ReactiveMessenger messenger = new ReactiveMessenger("b0", 3, 50, handler);
    ReactiveReply reply =
        messenger.dispatch(
            ReactiveQuery.request(
                messenger.nextQueryId(),
                "b0",
                "trigger",
                "r1",
                MessageScope.ipv4Default(ImmutableList.of(PrefixTarget.of(P1))),
                ecmpIntent.getGoalConstraints(),
                0));

    assertThat(reply.getStatus(), equalTo(ReplyStatus.CONDITIONAL));
    int verifiedFamilies = 0;
    for (Option opt : reply.getOptions()) {
      if (opt.getEditCost() == 1) {
        // Verify minimal parameterized symbolic A_R uses RelativeFieldRef (not hardcoded length).
        boolean hasRelativeAsPath =
            opt.getAssume().stream()
                .anyMatch(
                    c ->
                        c.getLhs().getField() == RouteField.AS_PATH_LEN
                            && c.getOp() == ConstraintOp.EQ
                            && c.getRhs().getKind() == ConstraintValue.Kind.RELATIVE_REF);
        assertThat(hasRelativeAsPath, is(true));
        SimulationSnapshot repaired = applyAndResimulate(snap, opt.getEdits());
        ConstraintEvaluator eval = new ConstraintEvaluator(repaired);
        for (SymbolicConstraint a : opt.getAssume()) {
          assertThat("assume must hold: " + a, eval.evaluate(a), is(true));
        }
        assertThat(eval.evaluateIntent(ecmpIntent), is(true));
        verifiedFamilies++;
      }
    }
    assertThat(verifiedFamilies, equalTo(2));
  }

  @Test
  public void testMissingEbgpPeerOfferDetectsResidualAndSynthesizesFilteredOption()
      throws IOException {
    String r1 =
        "interface GigabitEthernet0/0\n ip address 10.0.12.1 255.255.255.252\n!\n"
            + "interface GigabitEthernet0/1\n ip address 10.0.13.1 255.255.255.252\n!\n"
            + "interface Loopback0\n ip address 192.0.2.1 255.255.255.0\n!\n"
            + "interface Loopback1\n ip address 198.51.100.1 255.255.255.0\n!\n"
            + "ip prefix-list PL_P1 permit 192.0.2.0/24\n"
            + "ip prefix-list PL_P2 permit 198.51.100.0/24\n"
            + "route-map ONLY_P1 permit 10\n match ip address prefix-list PL_P1\n!\n"
            + "route-map ONLY_P2 permit 10\n match ip address prefix-list PL_P2\n!\n"
            + "router bgp 100\n bgp router-id 1.1.1.1\n"
            + " network 192.0.2.0 mask 255.255.255.0\n"
            + " network 198.51.100.0 mask 255.255.255.0\n"
            + " neighbor 10.0.12.2 remote-as 200\n neighbor 10.0.12.2 route-map ONLY_P2 out\n!\n";
    String r2 =
        "interface GigabitEthernet0/0\n ip address 10.0.12.2 255.255.255.252\n!\n"
            + "interface GigabitEthernet0/1\n ip address 10.0.23.1 255.255.255.252\n!\n"
            + "router bgp 200\n bgp router-id 2.2.2.2\n"
            + " neighbor 10.0.12.1 remote-as 100\n neighbor 10.0.23.2 remote-as 300\n!\n";
    String r3 =
        "interface GigabitEthernet0/0\n ip address 10.0.23.2 255.255.255.252\n!\n"
            + "interface GigabitEthernet0/1\n ip address 10.0.13.2 255.255.255.252\n!\n"
            + "router bgp 300\n bgp router-id 3.3.3.3\n neighbor 10.0.23.1 remote-as 200\n!\n";

    SimulationSnapshot snap = simulate("r1", r1, "r2", r2, "r3", r3);
    NetworkIntent r3WaypointP2 =
        NetworkIntent.fromSpecPredicate(
            new SpecPredicate(
                SpecPredicate.Type.WAYPOINTING,
                "r3",
                P2,
                "r2",
                null,
                SpecPredicate.SourceLabel.INTACT));
    NetworkIntent r3ReachP1 =
        NetworkIntent.fromSpecPredicate(
            new SpecPredicate(
                SpecPredicate.Type.REACHABILITY,
                "r3",
                P1,
                null,
                null,
                SpecPredicate.SourceLabel.BROKEN_REMOVED));

    ReactiveDeviceHandler handler =
        new ReactiveDeviceHandler(
            snap, new PolicySliceInspector(snap), ImmutableList.of(r3WaypointP2));
    ReactiveMessenger messenger = new ReactiveMessenger("b0", 3, 50, handler);
    ReactiveReply reply =
        messenger.dispatch(
            ReactiveQuery.request(
                messenger.nextQueryId(),
                "b0",
                "trigger",
                "r3",
                MessageScope.ipv4Default(ImmutableList.of(PrefixTarget.of(P1))),
                r3ReachP1.getGoalConstraints(),
                0));

    assertThat(reply.getStatus(), equalTo(ReplyStatus.CONDITIONAL));
    Option barePeerOpt = null;
    Option filteredPeerOpt = null;
    for (Option opt : reply.getOptions()) {
      boolean hasAddPeer =
          opt.getEdits().stream().anyMatch(e -> e.getKind() == StarLoomEdit.Kind.ADD_EBGP_PEER);
      boolean hasAttachRm =
          opt.getEdits().stream()
              .anyMatch(
                  e ->
                      e.getKind() == StarLoomEdit.Kind.ATTACH_PEER_POLICY
                          && "ONLY_P1".equals(e.getTargetObject()));
      if (hasAddPeer && opt.getEdits().size() == 1) {
        barePeerOpt = opt;
      } else if (hasAddPeer && hasAttachRm) {
        filteredPeerOpt = opt;
      }
    }
    assertThat(barePeerOpt != null, is(true));
    assertThat(barePeerOpt.getResidualViolations(), contains(r3WaypointP2));
    assertThat(filteredPeerOpt != null, is(true));
    assertThat(filteredPeerOpt.getResidualViolations(), empty());

    SimulationSnapshot repaired = applyAndResimulate(snap, filteredPeerOpt.getEdits());
    ConstraintEvaluator eval = new ConstraintEvaluator(repaired);
    assertThat(eval.evaluateIntent(r3ReachP1), is(true));
    assertThat(eval.evaluateIntent(r3WaypointP2), is(true));
  }

  @Test
  public void testOspfWaypointWithRelativeMetricAssumptionsAndAclUnblock() throws IOException {
    // Part A: OSPF diamond with point-to-point Loopback0 so OSPF advertises exact 192.0.2.0/24.
    String r1 =
        "interface GigabitEthernet0/0\n ip address 10.0.12.1 255.255.255.252\n"
            + " ip ospf cost 10\n ip ospf 1 area 0\n!\n"
            + "interface GigabitEthernet0/1\n ip address 10.0.13.1 255.255.255.252\n"
            + " ip ospf cost 30\n ip ospf 1 area 0\n!\n"
            + "router ospf 1\n router-id 1.1.1.1\n!\n";
    String r2 =
        "interface GigabitEthernet0/0\n ip address 10.0.12.2 255.255.255.252\n"
            + " ip ospf cost 10\n ip ospf 1 area 0\n!\n"
            + "interface GigabitEthernet0/1\n ip address 10.0.24.1 255.255.255.252\n"
            + " ip ospf cost 10\n ip ospf 1 area 0\n!\n"
            + "router ospf 1\n router-id 2.2.2.2\n!\n";
    String r3 =
        "interface GigabitEthernet0/0\n ip address 10.0.13.2 255.255.255.252\n"
            + " ip ospf cost 10\n ip ospf 1 area 0\n!\n"
            + "interface GigabitEthernet0/1\n ip address 10.0.34.1 255.255.255.252\n"
            + " ip ospf cost 10\n ip ospf 1 area 0\n!\n"
            + "router ospf 1\n router-id 3.3.3.3\n!\n";
    String r4 =
        "interface GigabitEthernet0/0\n ip address 10.0.24.2 255.255.255.252\n"
            + " ip ospf cost 10\n ip ospf 1 area 0\n!\n"
            + "interface GigabitEthernet0/1\n ip address 10.0.34.2 255.255.255.252\n"
            + " ip ospf cost 10\n ip ospf 1 area 0\n!\n"
            + "interface Loopback0\n ip address 192.0.2.1 255.255.255.0\n"
            + " ip ospf network point-to-point\n ip ospf 1 area 0\n!\n"
            + "router ospf 1\n router-id 4.4.4.4\n!\n";

    SimulationSnapshot ospfSnap = simulate("r1", r1, "r2", r2, "r3", r3, "r4", r4);
    NetworkIntent wpR3 =
        NetworkIntent.fromSpecPredicate(
            new SpecPredicate(
                SpecPredicate.Type.WAYPOINTING,
                "r1",
                P1,
                "r3",
                null,
                SpecPredicate.SourceLabel.BROKEN_REMOVED));
    assertThat(new ConstraintEvaluator(ospfSnap).evaluateIntent(wpR3), is(false));

    ReactiveDeviceHandler ospfHandler =
        new ReactiveDeviceHandler(ospfSnap, new PolicySliceInspector(ospfSnap), ImmutableList.of());
    ReactiveMessenger ospfMessenger = new ReactiveMessenger("b0", 2, 30, ospfHandler);
    ReactiveReply ospfReply =
        ospfMessenger.dispatch(
            ReactiveQuery.request(
                ospfMessenger.nextQueryId(),
                "b0",
                "trigger",
                "r1",
                MessageScope.ipv4Default(ImmutableList.of(PrefixTarget.of(P1))),
                wpR3.getGoalConstraints(),
                0));
    assertThat(ospfReply.getStatus(), equalTo(ReplyStatus.CONDITIONAL));
    Option ospfOpt =
        ospfReply.getOptions().stream()
            .filter(
                o ->
                    o.getEdits().stream()
                        .anyMatch(e -> e.getKind() == StarLoomEdit.Kind.SET_OSPF_COST))
            .findFirst()
            .orElse(null);
    assertThat(ospfOpt != null, is(true));
    boolean hasRelativeMetric =
        ospfOpt.getAssume().stream()
            .anyMatch(
                c ->
                    c.getLhs().getField() == RouteField.METRIC
                        && c.getOp() == ConstraintOp.LT
                        && c.getRhs().getKind() == ConstraintValue.Kind.RELATIVE_REF);
    assertThat(hasRelativeMetric, is(true));

    SimulationSnapshot ospfRepaired = applyAndResimulate(ospfSnap, ospfOpt.getEdits());
    assertThat(new ConstraintEvaluator(ospfRepaired).evaluateIntent(wpR3), is(true));

    // Part B: Outgoing ACL blocks P1 on r1 -> r2.
    String aclR1 =
        "ip access-list extended BLOCK_P1\n"
            + " deny ip any 192.0.2.0 0.0.0.255\n"
            + " permit ip any any\n!\n"
            + "interface GigabitEthernet0/0\n ip address 10.0.12.1 255.255.255.252\n"
            + " ip access-group BLOCK_P1 out\n!\n"
            + "router bgp 100\n bgp router-id 1.1.1.1\n neighbor 10.0.12.2 remote-as 200\n!\n";
    String aclR2 =
        "interface GigabitEthernet0/0\n ip address 10.0.12.2 255.255.255.252\n!\n"
            + "interface Loopback0\n ip address 192.0.2.1 255.255.255.0\n!\n"
            + "router bgp 200\n bgp router-id 2.2.2.2\n"
            + " network 192.0.2.0 mask 255.255.255.0\n neighbor 10.0.12.1 remote-as 100\n!\n";

    SimulationSnapshot aclSnap = simulate("r1", aclR1, "r2", aclR2);
    NetworkIntent reachP1 =
        NetworkIntent.fromSpecPredicate(
            new SpecPredicate(
                SpecPredicate.Type.REACHABILITY,
                "r1",
                P1,
                null,
                null,
                SpecPredicate.SourceLabel.BROKEN_REMOVED));
    ReactiveDeviceHandler aclHandler =
        new ReactiveDeviceHandler(aclSnap, new PolicySliceInspector(aclSnap), ImmutableList.of());
    ReactiveMessenger aclMessenger = new ReactiveMessenger("b0", 2, 30, aclHandler);
    ReactiveReply aclReply =
        aclMessenger.dispatch(
            ReactiveQuery.request(
                aclMessenger.nextQueryId(),
                "b0",
                "trigger",
                "r1",
                MessageScope.ipv4Default(ImmutableList.of(PrefixTarget.of(P1))),
                reachP1.getGoalConstraints(),
                0));
    assertThat(aclReply.getStatus(), equalTo(ReplyStatus.CONDITIONAL));
    Option flipAcl =
        aclReply.getOptions().stream()
            .filter(
                o ->
                    o.getEdits().stream()
                        .anyMatch(e -> e.getKind() == StarLoomEdit.Kind.FLIP_ACL_LINE))
            .findFirst()
            .orElse(null);
    assertThat(flipAcl != null, is(true));
    SimulationSnapshot aclRepaired = applyAndResimulate(aclSnap, flipAcl.getEdits());
    assertThat(new ConstraintEvaluator(aclRepaired).evaluateIntent(reachP1), is(true));
  }

  @Test
  public void testCrossProtocolIbgpOverOspfPassiveRecovery() throws IOException {
    // r1 --(iBGP AS 65000 + OSPF passive bug)-- r2 --(eBGP AS 65100)-- r3(P1).
    // r2 advertises P1 to r1 via iBGP with third-party nextHopIp=10.0.23.2 (no next-hop-self).
    // Because r1:Gi0/0 is OSPF passive, r1 lacks an OSPF route to 10.0.23.2/32, so iBGP cannot
    // install P1. BgpPolicyRepairContributor hands off 10.0.23.2/32 via recursive REQUEST to
    // IgpRepairContributor, which emits SET_OSPF_PASSIVE(false).
    String r1 =
        "interface GigabitEthernet0/0\n ip address 10.0.12.1 255.255.255.252\n"
            + " ip ospf 1 area 0\n!\n"
            + "router ospf 1\n router-id 1.1.1.1\n passive-interface GigabitEthernet0/0\n!\n"
            + "router bgp 65000\n bgp router-id 1.1.1.1\n neighbor 10.0.12.2 remote-as 65000\n!\n";
    String r2 =
        "interface GigabitEthernet0/0\n ip address 10.0.12.2 255.255.255.252\n"
            + " ip ospf 1 area 0\n!\n"
            + "interface GigabitEthernet0/1\n ip address 10.0.23.1 255.255.255.252\n"
            + " ip ospf 1 area 0\n!\n"
            + "router ospf 1\n router-id 2.2.2.2\n!\n"
            + "router bgp 65000\n bgp router-id 2.2.2.2\n"
            + " neighbor 10.0.12.1 remote-as 65000\n neighbor 10.0.23.2 remote-as 65100\n!\n";
    String r3 =
        "interface GigabitEthernet0/0\n ip address 10.0.23.2 255.255.255.252\n!\n"
            + "interface Loopback0\n ip address 192.0.2.1 255.255.255.0\n!\n"
            + "router bgp 65100\n bgp router-id 3.3.3.3\n"
            + " network 192.0.2.0 mask 255.255.255.0\n neighbor 10.0.23.1 remote-as 65000\n!\n";

    SimulationSnapshot snap = simulate("r1", r1, "r2", r2, "r3", r3);
    NetworkIntent r1ReachP1 =
        NetworkIntent.fromSpecPredicate(
            new SpecPredicate(
                SpecPredicate.Type.REACHABILITY,
                "r1",
                P1,
                null,
                null,
                SpecPredicate.SourceLabel.BROKEN_REMOVED));
    assertThat(new ConstraintEvaluator(snap).evaluateIntent(r1ReachP1), is(false));

    ReactiveDeviceHandler handler =
        new ReactiveDeviceHandler(snap, new PolicySliceInspector(snap), ImmutableList.of());
    ReactiveMessenger messenger = new ReactiveMessenger("b0", 4, 50, handler);
    ReactiveReply reply =
        messenger.dispatch(
            ReactiveQuery.request(
                messenger.nextQueryId(),
                "b0",
                "trigger",
                "r1",
                MessageScope.ipv4Default(ImmutableList.of(PrefixTarget.of(P1))),
                r1ReachP1.getGoalConstraints(),
                0));
    assertThat(reply.getStatus(), equalTo(ReplyStatus.CONDITIONAL));

    Option ospfUnpassive =
        reply.getOptions().stream()
            .filter(
                o ->
                    o.getEdits().stream()
                        .anyMatch(
                            e ->
                                e.getKind() == StarLoomEdit.Kind.SET_OSPF_PASSIVE
                                    && "r1".equals(e.getDevice())))
            .findFirst()
            .orElse(null);
    assertThat(ospfUnpassive != null, is(true));

    SimulationSnapshot repaired = applyAndResimulate(snap, ospfUnpassive.getEdits());
    assertThat(new ConstraintEvaluator(repaired).evaluateIntent(r1ReachP1), is(true));
  }

  @Test
  public void testMultiPrefixBundleConjunctiveMergeAndControlPlaneCommunityIntent()
      throws IOException {
    // r2 owns Loopback0 (P1) and Loopback1 (P2), neither originated into BGP.
    String r1 =
        "interface GigabitEthernet0/0\n ip address 10.0.12.1 255.255.255.252\n!\n"
            + "router bgp 100\n bgp router-id 1.1.1.1\n neighbor 10.0.12.2 remote-as 200\n!\n";
    String r2 =
        "interface GigabitEthernet0/0\n ip address 10.0.12.2 255.255.255.252\n!\n"
            + "interface Loopback0\n ip address 192.0.2.1 255.255.255.0\n!\n"
            + "interface Loopback1\n ip address 198.51.100.1 255.255.255.0\n!\n"
            + "router bgp 200\n bgp router-id 2.2.2.2\n"
            + " neighbor 10.0.12.1 remote-as 100\n neighbor 10.0.12.1 send-community\n!\n";

    SimulationSnapshot snap = simulate("r1", r1, "r2", r2);
    PrefixTarget both = PrefixTarget.bundle(ImmutableList.of(P1, P2));
    SymbolicConstraint reachBoth =
        new SymbolicConstraint(
            ObservationPoint.forwarding("r1", both, RouteField.PRESENT),
            ConstraintOp.EQ,
            ConstraintValue.ofBool(true));

    ReactiveDeviceHandler handler =
        new ReactiveDeviceHandler(snap, new PolicySliceInspector(snap), ImmutableList.of());
    ReactiveMessenger messenger = new ReactiveMessenger("b0", 3, 50, handler);
    ReactiveReply reply =
        messenger.dispatch(
            ReactiveQuery.request(
                messenger.nextQueryId(),
                "b0",
                "trigger",
                "r1",
                MessageScope.ipv4Default(ImmutableList.of(both)),
                ImmutableList.of(reachBoth),
                0));
    assertThat(reply.getStatus(), equalTo(ReplyStatus.CONDITIONAL));

    // Pointwise universal bundle MUST conjunctively merge ADD_BGP_NETWORK for BOTH P1 and P2.
    Option dualOrig =
        reply.getOptions().stream()
            .filter(
                o ->
                    o.getEdits().size() == 2
                        && o.getEdits().stream()
                            .allMatch(e -> e.getKind() == StarLoomEdit.Kind.ADD_BGP_NETWORK))
            .findFirst()
            .orElse(null);
    assertThat(dualOrig != null, is(true));

    SimulationSnapshot origRepaired = applyAndResimulate(snap, dualOrig.getEdits());
    assertThat(new ConstraintEvaluator(origRepaired).evaluate(reachBoth), is(true));

    // Now test a non-Cornetto control-plane community intent on origRepaired.
    NetworkIntent wantGold =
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
    ReactiveDeviceHandler commHandler =
        new ReactiveDeviceHandler(
            origRepaired, new PolicySliceInspector(origRepaired), ImmutableList.of());
    ReactiveMessenger commMessenger = new ReactiveMessenger("b1", 3, 50, commHandler);
    ReactiveReply commReply =
        commMessenger.dispatch(
            ReactiveQuery.request(
                commMessenger.nextQueryId(),
                "b1",
                "trigger",
                "r1",
                MessageScope.ipv4Default(ImmutableList.of(PrefixTarget.of(P1))),
                wantGold.getGoalConstraints(),
                0));
    assertThat(commReply.getStatus(), equalTo(ReplyStatus.CONDITIONAL));
    assertThat(commReply.getOptions().size(), greaterThanOrEqualTo(1));
    assertThat(commReply.getOptions(), is(not(empty())));

    SimulationSnapshot commRepaired =
        applyAndResimulate(origRepaired, commReply.getOptions().get(0).getEdits());
    assertThat(new ConstraintEvaluator(commRepaired).evaluateIntent(wantGold), is(true));
  }
}
