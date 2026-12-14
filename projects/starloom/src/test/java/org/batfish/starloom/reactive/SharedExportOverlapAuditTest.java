package org.batfish.starloom.reactive;

import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertNotNull;
import static org.junit.Assert.assertTrue;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableMap;
import com.google.common.collect.ImmutableSet;
import java.io.IOException;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.Arrays;
import java.util.Collection;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.TreeSet;
import org.batfish.datamodel.Bgpv4Route;
import org.batfish.datamodel.Configuration;
import org.batfish.datamodel.Prefix;
import org.batfish.datamodel.bgp.community.StandardCommunity;
import org.batfish.starloom.edit.BatfishConfigEditor;
import org.batfish.starloom.model.DeviceContract;
import org.batfish.starloom.model.NetworkIntent;
import org.batfish.starloom.model.PrefixTarget;
import org.batfish.starloom.model.ReactiveMessage.Option;
import org.batfish.starloom.model.SpecPredicate;
import org.batfish.starloom.model.SpecPredicate.Type;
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
import org.batfish.starloom.reactive.StarLoomEngine.StarLoomResult;
import org.batfish.starloom.sim.BatfishSimulationAdapter;
import org.batfish.starloom.sim.BatfishSimulationAdapter.SimulationSnapshot;
import org.batfish.starloom.sim.PolicySliceInspector;
import org.batfish.starloom.sim.PolicySliceInspector.ConfigUsage;
import org.junit.Rule;
import org.junit.Test;
import org.junit.rules.TemporaryFolder;

/** Physical policy aliases at the two-stage BEST_ROUTE and FORWARDING slice boundary. */
public final class SharedExportOverlapAuditTest {
  private static final String VRF = Configuration.DEFAULT_VRF_NAME;
  private static final Prefix P = Prefix.parse("192.0.2.0/24");
  private static final Prefix Q = Prefix.parse("198.51.100.0/24");
  private static final String RM = "RM_SHARED";
  private static final String PL = "PL_SHARED";
  private static final String CL = "CL_SHARED";
  private static final String LEFT = "RM_TO_R1";
  private static final String RIGHT = "RM_TO_R3";
  private static final String RM_KEY = "r2|route_map|" + RM;
  private static final Set<String> BOTH = ImmutableSet.of("r1|default", "r3|default");
  private static final String ORIGIN =
      "interface Loopback0\n ip address 192.0.2.1 255.255.255.0\n!\n"
          + "interface Loopback1\n ip address 198.51.100.1 255.255.255.0\n!\n";
  private static final String NETWORKS =
      " network 192.0.2.0 mask 255.255.255.0\n network 198.51.100.0 mask 255.255.255.0\n";
  private static final String ONLY_Q = "ip prefix-list " + PL + " permit " + Q + "\n";
  private static final String MATCH_PL = " match ip address prefix-list " + PL + "\n";
  private static final String MATCH_CL = " match community " + CL + "\n";
  private static final String BLUE = "BLUE";
  private static final String ACL = "EDGE_IN";
  private static final String ACL_KEY = "r2|acl|" + ACL;

  @Rule public TemporaryFolder _folder = new TemporaryFolder();

  private SimulationSnapshot simulate(String... bodies) throws IOException {
    Path dir = _folder.newFolder().toPath();
    for (int i = 0; i < bodies.length; i++) {
      String host = "r" + (i + 1);
      Files.write(
          dir.resolve(host + ".cfg"),
          ("hostname " + host + "\n!\n" + bodies[i] + "\n!\n").getBytes(StandardCharsets.UTF_8));
    }
    return BatfishSimulationAdapter.simulateFromConfigsDir(dir);
  }

  private static String link(int port, String ip) {
    return "interface GigabitEthernet0/" + port + "\n ip address " + ip + " 255.255.255.252\n";
  }

  private static String bgp(int asn) {
    return "!\nrouter bgp " + asn + "\n bgp router-id " + asn + ".0.0.1\n";
  }

  private static String peer(String ip, int asn) {
    return " neighbor " + ip + " remote-as " + asn + "\n neighbor " + ip + " send-community\n";
  }

  private static String attach(String ip, String rm, String dir) {
    return " neighbor " + ip + " route-map " + rm + " " + dir + "\n";
  }

  private static String clause(String rm, String action, int seq, String body) {
    return "route-map " + rm + " " + action + " " + seq + "\n" + body + "!\n";
  }

  private static String r1() {
    return link(0, "10.0.12.1") + bgp(1) + peer("10.0.12.2", 2);
  }

  private static String r3() {
    return link(0, "10.0.23.2") + bgp(3) + peer("10.0.23.1", 2);
  }

  private static String upstream(String policy, String left, String right) {
    return link(0, "10.0.12.2")
        + link(1, "10.0.23.1")
        + "!\n"
        + policy
        + bgp(2)
        + peer("10.0.12.1", 1)
        + peer("10.0.23.2", 3)
        + attach("10.0.12.1", left, "out")
        + attach("10.0.23.2", right, "out");
  }

  private SimulationSnapshot shared(String policy) throws IOException {
    return simulate(r1(), ORIGIN + upstream(policy, RM, RM) + NETWORKS, r3());
  }

  private static NetworkIntent spec(Type type, String dev, Prefix p) {
    return spec(type, dev, p, VRF);
  }

  private static NetworkIntent spec(Type type, String dev, Prefix p, String vrf) {
    return NetworkIntent.fromSpecPredicate(
        new SpecPredicate(type, dev, p, null, null, SpecPredicate.SourceLabel.INTACT), vrf);
  }

  private static NetworkIntent reach(String dev, Prefix p) {
    return spec(Type.REACHABILITY, dev, p);
  }

  private static NetworkIntent isolate(String dev, Prefix p) {
    return spec(Type.ISOLATION, dev, p);
  }

  private static SymbolicConstraint present(String dev, Prefix p) {
    return present(VRF, dev, p);
  }

  private static SymbolicConstraint present(String vrf, String dev, Prefix p) {
    return new SymbolicConstraint(
        ObservationPoint.bestRoute(vrf, dev, PrefixTarget.of(p), RouteField.PRESENT),
        ConstraintOp.EQ,
        ConstraintValue.ofBool(true));
  }

  private static NetworkIntent numeric(String dev, Prefix p, RouteField field, long value) {
    return numeric(VRF, dev, p, field, value);
  }

  private static NetworkIntent numeric(
      String vrf, String dev, Prefix p, RouteField field, long value) {
    SymbolicConstraint c =
        new SymbolicConstraint(
            ObservationPoint.bestRoute(vrf, dev, PrefixTarget.of(p), field),
            ConstraintOp.EQ,
            ConstraintValue.ofLong(value));
    return NetworkIntent.ofConstraints(
        c.canonicalKey(), "route", dev, vrf, PrefixTarget.of(p), ImmutableList.of(c));
  }

  private static SimulationSnapshot replay(SimulationSnapshot base, List<StarLoomEdit> edits)
      throws IOException {
    return BatfishSimulationAdapter.simulateFromConfigurations(
        BatfishConfigEditor.applyEdits(base.getConfigurations(), base.getLayer3Topology(), edits));
  }

  private static SimulationSnapshot witness(SimulationSnapshot base, RepairSolution sol)
      throws IOException {
    return sol.getRepairedSnapshot() != null
        ? sol.getRepairedSnapshot()
        : replay(base, sol.getNormalizedEdits());
  }

  private static void holds(SimulationSnapshot snap, NetworkIntent... intents) {
    ConstraintEvaluator eval = new ConstraintEvaluator(snap);
    for (NetworkIntent intent : intents) {
      assertTrue(intent.toString(), eval.evaluateIntent(intent));
    }
  }

  private static void baseline(
      SimulationSnapshot base, NetworkIntent repair, NetworkIntent... keep) {
    assertFalse(repair.toString(), new ConstraintEvaluator(base).evaluateIntent(repair));
    holds(base, keep);
  }

  private static List<RepairSolution> solve(
      SimulationSnapshot base, ReactiveRepairContributor contributor, NetworkIntent... intents)
      throws IOException {
    StarLoomResult result =
        StarLoomEngine.solveIntents(
            base,
            ImmutableList.copyOf(intents),
            EngineConfig.builder().setContributors(ImmutableList.of(contributor)).build());
    assertTrue("No verified repair: " + result.getTerminationReason(), result.isSolved());
    for (RepairSolution sol : result.getSolutions()) {
      holds(replay(base, sol.getNormalizedEdits()), intents);
      assertTrue(sol.getContractWitnessErrors().toString(), sol.isContractsWitnessed());
    }
    assertFalse(result.getSolutions().isEmpty());
    return result.getSolutions();
  }

  private static SynthesisResult synth(
      SimulationSnapshot after,
      List<StarLoomEdit> edits,
      List<DerivationStep> steps,
      NetworkIntent repair,
      NetworkIntent... keep) {
    holds(after, repair);
    holds(after, keep);
    List<NetworkIntent> all = ImmutableList.<NetworkIntent>builder().add(repair).add(keep).build();
    SynthesisResult result =
        ContractSynthesizer.synthesize(
            after, new PolicySliceInspector(after), all, ImmutableList.of(repair), edits, steps);
    assertTrue(result.getWitnessErrors().toString(), result.isDependencyGraphAcyclic());
    assertTrue(result.getWitnessErrors().toString(), result.isAllWitnessed());
    return result;
  }

  private static void guard(Map<String, DeviceContract> contracts, NetworkIntent intact) {
    DeviceContract sibling = contracts.get("r3|default");
    assertNotNull("Missing r3 contract", sibling);
    assertTrue(sibling.getProtectedPrefixes().containsAll(intact.getTarget().getMembers()));
    assertTrue(sibling.getGuarantees().containsAll(intact.getGoalConstraints()));
    SymbolicConstraint provider = present("r2", intact.getTarget().getRepresentative());
    assertTrue(sibling.getAssumptions().toString(), sibling.getAssumptions().contains(provider));
    assertTrue(contracts.get("r2|default").getGuarantees().contains(provider));
  }

  private static void usages(
      PolicySliceInspector index, String key, String vrf, Prefix p, String... edges) {
    Set<String> found = new TreeSet<>();
    for (ConfigUsage usage : index.getUsagesForConfig(key)) {
      if (vrf.equals(usage.vrf) && p.equals(usage.prefix)) {
        assertEquals(key.substring(0, key.indexOf('|')), usage.ownerDevice);
        found.add(usage.peerDevice + "/" + usage.direction);
      }
    }
    assertEquals(ImmutableSet.copyOf(edges), found);
  }

  private static Collection<Option> unblock(
      SimulationSnapshot base, NetworkIntent repair, NetworkIntent... keep) {
    PolicySliceInspector index = new PolicySliceInspector(base);
    Map<String, Option> options = new LinkedHashMap<>();
    PolicyObjectRepairHelper.proposeUnblockPolicyEdits(
        "r2",
        "r1",
        "out",
        index.getExportTrace(repair.getVrf(), "r2", "r1", P),
        P,
        present(repair.getVrf(), "r2", P),
        repair.getGoalConstraints().first(),
        new ReactiveContext(base, index, ImmutableList.copyOf(keep)),
        options);
    return options.values();
  }

  private static boolean has(List<StarLoomEdit> edits, Kind kind) {
    return edits.stream().anyMatch(e -> e.getKind() == kind);
  }

  private static Option withKind(Collection<Option> options, Kind kind) {
    for (Option option : options) {
      if (has(option.getEdits(), kind)) {
        return option;
      }
    }
    throw new AssertionError("Missing candidate with " + kind + " among " + options);
  }

  @Test
  public void explicitDenySamePrefixRequiresIndependentPeerBinding() throws IOException {
    SimulationSnapshot base = shared(clause(RM, "deny", 1, ""));
    NetworkIntent repair = reach("r1", P);
    NetworkIntent keep = isolate("r3", P);
    baseline(base, repair, keep);
    for (RepairSolution sol : solve(base, new BgpPolicyRepairContributor(), repair, keep)) {
      assertTrue(has(sol.getNormalizedEdits(), Kind.ATTACH_PEER_POLICY));
      PolicySliceInspector after = new PolicySliceInspector(witness(base, sol));
      String dedicated = after.getExportTrace("r2", "r1", P).policyName;
      assertFalse(RM.equals(dedicated));
      assertEquals(RM, after.getExportTrace("r2", "r3", P).policyName);
      assertEquals(
          ImmutableSet.of("r1|default"),
          after.getAffectedConsumerSlicesForConfig("r2|route_map|" + dedicated));
      assertTrue(
          sol.getSharedObjectSliceOverlaps().toString(),
          sol.getSharedObjectSliceOverlaps().isEmpty());
    }
  }

  @Test
  public void explicitDenyDifferentPrefixKeepsSiblingIsolated() throws IOException {
    SimulationSnapshot base = shared(clause(RM, "deny", 10, ""));
    NetworkIntent repair = reach("r1", P);
    NetworkIntent keep = isolate("r3", Q);
    baseline(base, repair, keep);
    solve(base, new BgpPolicyRepairContributor(), repair, keep);
  }

  @Test
  public void explicitDenySplitPreservesOtherMatchingRoutesOnTarget() throws IOException {
    SimulationSnapshot base = shared(clause(RM, "deny", 1, ""));
    NetworkIntent repair = reach("r1", P);
    NetworkIntent sibling = isolate("r3", P);
    NetworkIntent other = isolate("r1", Q);
    baseline(base, repair, sibling, other);
    for (Option opt : unblock(base, repair, sibling, other)) {
      if (has(opt.getEdits(), Kind.ATTACH_PEER_POLICY)) {
        SimulationSnapshot after = replay(base, opt.getEdits());
        ConstraintEvaluator eval = new ConstraintEvaluator(after);
        if (eval.evaluateIntent(repair)
            && eval.evaluateIntent(other)
            && eval.evaluateIntent(sibling)) {
          return;
        }
      }
    }
    throw new AssertionError("No dedicated permit for P preserves the target peer's deny for Q");
  }

  @Test
  public void implicitDenySplitPreservesSeqOneAndFiveAndSiblingIsolation() throws IOException {
    String policy =
        ONLY_Q
            + clause(RM, "permit", 1, MATCH_PL + " set metric 37\n")
            + clause(RM, "deny", 5, " match ip address prefix-list UNUSED\n");
    SimulationSnapshot base = shared("ip prefix-list UNUSED permit 203.0.113.0/24\n" + policy);
    NetworkIntent repair = reach("r1", P);
    NetworkIntent keep = isolate("r3", P);
    NetworkIntent metric = numeric("r1", Q, RouteField.MED, 37);
    baseline(base, repair, keep, metric);
    assertEquals(
        "implicit_deny",
        new PolicySliceInspector(base).getExportTrace("r2", "r1", P).matchedAction);
    Option clone = withKind(unblock(base, repair, keep, metric), Kind.ATTACH_PEER_POLICY);
    holds(replay(base, clone.getEdits()), repair, keep, metric, reach("r3", Q));
  }

  @Test
  public void denyInsertionOnExportKeepsSiblingReachability() throws IOException {
    SimulationSnapshot base =
        shared(ONLY_Q + clause(RM, "permit", 1, MATCH_PL) + clause(RM, "permit", 5, ""));
    NetworkIntent repair = isolate("r1", P);
    NetworkIntent keep = reach("r3", P);
    baseline(base, repair, keep, reach("r1", Q));
    PolicySliceInspector index = new PolicySliceInspector(base);
    Option split =
        withKind(
            PolicyObjectRepairHelper.buildDenyPeerPrefixOptions(
                "r2",
                "r1",
                "out",
                VRF,
                P,
                ImmutableList.of(),
                repair.getGoalConstraints().first(),
                new ReactiveContext(base, index, ImmutableList.of(keep))),
            Kind.ATTACH_PEER_POLICY);
    holds(replay(base, split.getEdits()), repair, keep, reach("r1", Q));
  }

  @Test
  public void inPlaceExplicitUnblockReportsExactlyTwoSlices() throws IOException {
    SimulationSnapshot base = shared(clause(RM, "deny", 10, ""));
    NetworkIntent repair = reach("r1", P);
    baseline(base, repair);
    for (RepairSolution sol : solve(base, new BgpPolicyRepairContributor(), repair)) {
      assertEquals(ImmutableMap.of(RM_KEY, BOTH), sol.getSharedObjectSliceOverlaps());
      SynthesisResult result =
          synth(
              witness(base, sol),
              sol.getNormalizedEdits(),
              sol.getDerivationSteps(),
              repair);
      assertEquals(result.getSharedObjectSliceOverlaps(), sol.getSharedObjectSliceOverlaps());
    }
  }

  // r4 supplies route P with 4:10 and route Q with 4:20 to r2.
  private SimulationSnapshot tagged(String policy, String left, String right) throws IOException {
    String tag =
        ONLY_Q
            + clause("TAG", "permit", 1, MATCH_PL + " set community 4:20\n")
            + clause("TAG", "permit", 5, " set community 4:10\n");
    return simulate(
        r1(),
        link(2, "10.0.24.1") + upstream(policy, left, right) + peer("10.0.24.2", 4),
        r3(),
        ORIGIN
            + link(0, "10.0.24.2")
            + "!\n"
            + tag
            + bgp(4)
            + NETWORKS
            + peer("10.0.24.1", 2)
            + attach("10.0.24.1", "TAG", "out"));
  }

  private SimulationSnapshot lists(boolean communities) throws IOException {
    String guard = communities ? MATCH_CL : MATCH_PL;
    String definitions =
        communities
            ? "ip community-list standard "
                + CL
                + " permit 4:20\n"
                + "ip community-list standard BOTH_TAGS permit 4:10\n"
                + "ip community-list standard BOTH_TAGS permit 4:20\n"
            : ONLY_Q;
    return tagged(
        definitions + clause(LEFT, "permit", 10, guard) + clause(RIGHT, "permit", 10, guard),
        LEFT,
        RIGHT);
  }

  private void listInPlace(boolean communities) throws IOException {
    SimulationSnapshot base = lists(communities);
    NetworkIntent repair = reach("r1", P);
    NetworkIntent intact = reach("r3", Q);
    baseline(base, repair, intact);
    String key = communities ? "r2|community_list|" + CL : "r2|prefix_list|" + PL;
    PolicySliceInspector index = new PolicySliceInspector(base);
    assertEquals(BOTH, index.getAffectedConsumerSlicesForConfig(key));
    usages(index, key, VRF, Q, "r1/export", "r3/export");
    Option opt =
        withKind(
            unblock(base, repair, intact),
            communities ? Kind.ADD_COMMUNITY_LIST_ENTRY : Kind.ADD_PREFIX_LIST_ENTRY);
    SimulationSnapshot after = replay(base, opt.getEdits());
    SynthesisResult result =
        synth(
            after,
            opt.getEdits(),
            ImmutableList.of(new DerivationStep(1, "r1", VRF, opt)),
            repair,
            intact);
    assertEquals(ImmutableMap.of(key, BOTH), result.getSharedObjectSliceOverlaps());
    guard(result.getContracts(), intact);
    if (communities) {
      SymbolicConstraint tag =
          new SymbolicConstraint(
              ObservationPoint.bestRoute("r2", PrefixTarget.of(Q), RouteField.COMMUNITIES),
              ConstraintOp.CONTAINS,
              ConstraintValue.ofCommunity(StandardCommunity.parse("4:20")));
      assertTrue(result.getContracts().get("r3|default").getAssumptions().contains(tag));
      assertTrue(result.getContracts().get("r2|default").getGuarantees().contains(tag));
    }
  }

  private void listRebind(boolean communities) throws IOException {
    SimulationSnapshot base = lists(communities);
    NetworkIntent repair = reach("r1", P);
    NetworkIntent intact = isolate("r3", P);
    baseline(base, repair, intact, reach("r1", Q));
    Option unsafe =
        withKind(
            unblock(base, repair),
            communities ? Kind.ADD_COMMUNITY_LIST_ENTRY : Kind.ADD_PREFIX_LIST_ENTRY);
    SimulationSnapshot regression = replay(base, unsafe.getEdits());
    holds(regression, repair);
    assertFalse(new ConstraintEvaluator(regression).evaluateIntent(intact));
    Option safe = withKind(unblock(base, repair, intact, reach("r1", Q)), Kind.REBIND_RM_OBJECT);
    SimulationSnapshot after = replay(base, safe.getEdits());
    holds(after, repair, intact, reach("r1", Q), reach("r3", Q));
    String key = communities ? "r2|community_list|" + CL : "r2|prefix_list|" + PL;
    assertEquals(
        ImmutableSet.of("r3|default"),
        new PolicySliceInspector(after).getAffectedConsumerSlicesForConfig(key));
    assertTrue(
        synth(after, safe.getEdits(), ImmutableList.of(), repair, intact)
            .getSharedObjectSliceOverlaps()
            .isEmpty());
  }

  @Test
  public void sharedPrefixListInPlaceClosesSiblingContract() throws IOException {
    listInPlace(false);
  }

  @Test
  public void sharedCommunityListInPlaceClosesSiblingContract() throws IOException {
    listInPlace(true);
  }

  @Test
  public void sharedPrefixListConflictRebindsOnlyLeftMap() throws IOException {
    listRebind(false);
  }

  @Test
  public void sharedCommunityListConflictRebindsOnlyLeftMap() throws IOException {
    listRebind(true);
  }

  @Test
  public void implicitDenyDifferentPrefixKeepsSiblingIsolated() throws IOException {
    String policy =
        "ip prefix-list " + PL + " permit 203.0.113.0/24\n" + clause(RM, "permit", 10, MATCH_PL);
    SimulationSnapshot base = shared(policy);
    NetworkIntent repair = reach("r1", P);
    NetworkIntent keep = isolate("r3", Q);
    baseline(base, repair, keep);
    assertEquals(
        "implicit_deny",
        new PolicySliceInspector(base).getExportTrace("r2", "r1", P).matchedAction);
    solve(base, new BgpPolicyRepairContributor(), repair, keep);
  }

  @Test
  public void explicitDenyBeforeUnrelatedPermitSplitActuallyUnblocks() throws IOException {
    SimulationSnapshot base =
        shared(
            "ip prefix-list ONLY_P permit "
                + P
                + "\n"
                + ONLY_Q
                + clause(RM, "deny", 1, " match ip address prefix-list ONLY_P\n")
                + clause(RM, "permit", 10, MATCH_PL));
    NetworkIntent repair = reach("r1", P);
    NetworkIntent sibling = isolate("r3", P);
    NetworkIntent other = reach("r1", Q);
    baseline(base, repair, sibling, other);
    Option clone = withKind(unblock(base, repair, sibling, other), Kind.ATTACH_PEER_POLICY);
    holds(replay(base, clone.getEdits()), repair, sibling, other);
  }

  private static Option inPlaceAttribute(Collection<Option> options) {
    for (Option option : options) {
      if (option.getEdits().size() == 1 && has(option.getEdits(), Kind.SET_RM_ATTRIBUTE)) {
        return option;
      }
    }
    throw new AssertionError("Missing in-place attribute edit");
  }

  private static Collection<Option> tune(
      SimulationSnapshot base,
      String peerDevice,
      String direction,
      String attribute,
      String value,
      NetworkIntent repair,
      NetworkIntent... keep) {
    Map<String, Option> options = new LinkedHashMap<>();
    PolicyObjectRepairHelper.proposeSetPeerAttribute(
        "r2",
        peerDevice,
        direction,
        repair.getVrf(),
        repair.getTarget().getRepresentative(),
        attribute,
        value,
        repair.getGoalConstraints().first(),
        new ReactiveContext(base, new PolicySliceInspector(base), ImmutableList.copyOf(keep)),
        options);
    return options.values();
  }

  private static void attributes(
      SimulationSnapshot snapshot, String dev, Prefix p, long lp, long med, String tag) {
    Bgpv4Route route = new PolicySliceInspector(snapshot).getBgpBest(dev, p);
    assertNotNull(dev + " " + p, route);
    assertEquals(dev + " LP for " + p, lp, route.getLocalPreference());
    assertEquals(dev + " MED for " + p, med, route.getMetric().longValue());
    assertEquals(
        dev + " communities for " + p,
        ImmutableSet.of(StandardCommunity.parse(tag)),
        route.getStandardCommunities());
  }

  @Test
  public void attributeClonePreservesCommunitiesLocalPrefAndMed() throws IOException {
    // iBGP lets the receivers independently observe every exported attribute, including LP.
    String policy =
        ONLY_Q
            + clause(
                RM,
                "permit",
                5,
                MATCH_PL + " set local-preference 145\n set metric 47\n set community 2:47\n")
            + clause(
                RM,
                "permit",
                10,
                " set local-preference 135\n set metric 37\n set community 2:37\n");
    String hub =
        ORIGIN
            + link(0, "10.0.12.2")
            + link(1, "10.0.23.1")
            + "!\n"
            + policy
            + bgp(2)
            + NETWORKS
            + peer("10.0.12.1", 2)
            + peer("10.0.23.2", 2)
            + attach("10.0.12.1", RM, "out")
            + attach("10.0.23.2", RM, "out");
    SimulationSnapshot base =
        simulate(
            link(0, "10.0.12.1") + bgp(2).replace("2.0.0.1", "1.0.0.1") + peer("10.0.12.2", 2),
            hub,
            link(0, "10.0.23.2") + bgp(2).replace("2.0.0.1", "3.0.0.1") + peer("10.0.23.1", 2));
    NetworkIntent repair = numeric("r1", P, RouteField.MED, 80);
    NetworkIntent keep = numeric("r3", P, RouteField.MED, 37);
    baseline(base, repair, keep);
    for (String dev : ImmutableList.of("r1", "r3")) {
      attributes(base, dev, P, 135, 37, "2:37");
      attributes(base, dev, Q, 145, 47, "2:47");
    }
    Option clone =
        withKind(tune(base, "r1", "out", "med", "80", repair, keep), Kind.ATTACH_PEER_POLICY);
    SimulationSnapshot after = replay(base, clone.getEdits());
    attributes(after, "r1", P, 135, 80, "2:37");
    attributes(after, "r3", P, 135, 37, "2:37");
    for (String dev : ImmutableList.of("r1", "r3")) {
      attributes(after, dev, Q, 145, 47, "2:47");
    }
    assertTrue(
        synth(
                after,
                clone.getEdits(),
                ImmutableList.of(new DerivationStep(1, "r1", VRF, clone)),
                repair,
                keep)
            .getSharedObjectSliceOverlaps()
            .isEmpty());
  }

  private SimulationSnapshot sharedAcl() throws IOException {
    String binding = " ip access-group " + ACL + " in\n!\n";
    String filter =
        "ip access-list extended "
            + ACL
            + "\n deny ip any 192.0.2.0 0.0.0.255\n permit ip any any\n!\n";
    return simulate(
        r1(),
        ORIGIN
            + filter
            + link(0, "10.0.12.2")
            + binding
            + link(1, "10.0.23.1")
            + binding
            + bgp(2)
            + NETWORKS
            + peer("10.0.12.1", 1)
            + peer("10.0.23.2", 3),
        r3());
  }

  @Test
  public void sharedIngressAclEditAffectsBothForwardingSlices() throws IOException {
    SimulationSnapshot base = sharedAcl();
    NetworkIntent repair = reach("r1", P);
    NetworkIntent intact = reach("r3", Q);
    baseline(base, repair, intact, isolate("r3", P));
    PolicySliceInspector before = new PolicySliceInspector(base);
    assertEquals(BOTH, before.getAffectedConsumerSlicesForConfig(ACL_KEY));
    usages(before, ACL_KEY, VRF, P, "r1/acl_in", "r3/acl_in");
    List<StarLoomEdit> edits =
        ImmutableList.of(
            new StarLoomEdit(
                Kind.FLIP_ACL_LINE,
                "r2",
                ACL,
                ImmutableMap.of("index", "0"),
                "permit P on the shared ACL"));
    SimulationSnapshot after = replay(base, edits);
    holds(after, repair, reach("r3", P), intact);
    SynthesisResult result = synth(after, edits, ImmutableList.of(), repair, intact);
    assertEquals(ImmutableMap.of(ACL_KEY, BOTH), result.getSharedObjectSliceOverlaps());
    guard(result.getContracts(), intact);
  }

  @Test
  public void singleInterfaceAclRepairKeepsSiblingFilterAndHasNoOverlap() throws IOException {
    SimulationSnapshot base = sharedAcl();
    NetworkIntent repair = reach("r1", P);
    NetworkIntent keep = isolate("r3", P);
    baseline(base, repair, keep);
    for (RepairSolution sol : solve(base, new AclRepairContributor(), repair, keep)) {
      assertEquals(
          ImmutableSet.of("r3|default"),
          new PolicySliceInspector(witness(base, sol))
              .getAffectedConsumerSlicesForConfig(ACL_KEY));
      assertTrue(sol.getSharedObjectSliceOverlaps().isEmpty());
    }
  }

  @Test
  public void mixedImportAndExportShareTwoDistinctConsumers() throws IOException {
    String policy = clause(RM, "permit", 10, " set metric 37\n");
    String center =
        link(0, "10.0.12.2")
            + link(1, "10.0.23.1")
            + "!\n"
            + policy
            + bgp(2)
            + peer("10.0.12.1", 1)
            + peer("10.0.23.2", 3)
            + attach("10.0.12.1", RM, "out")
            + attach("10.0.23.2", RM, "in");
    SimulationSnapshot base = simulate(r1(), center, ORIGIN + r3() + NETWORKS);
    NetworkIntent repair = numeric("r1", P, RouteField.MED, 80);
    NetworkIntent keep = numeric("r2", P, RouteField.MED, 37);
    baseline(base, repair, keep);
    PolicySliceInspector before = new PolicySliceInspector(base);
    assertEquals(
        ImmutableSet.of("r1|default", "r2|default"),
        before.getAffectedConsumerSlicesForConfig(RM_KEY));
    usages(before, RM_KEY, VRF, P, "r1/export", "r3/import");
    Collection<Option> options = tune(base, "r1", "out", "med", "80", repair, keep);
    Option inPlace = inPlaceAttribute(tune(base, "r1", "out", "med", "80", repair));
    SimulationSnapshot regression = replay(base, inPlace.getEdits());
    holds(regression, repair);
    assertFalse(new ConstraintEvaluator(regression).evaluateIntent(keep));
    Option split = withKind(options, Kind.ATTACH_PEER_POLICY);
    SimulationSnapshot after = replay(base, split.getEdits());
    assertEquals(
        ImmutableSet.of("r2|default"),
        new PolicySliceInspector(after).getAffectedConsumerSlicesForConfig(RM_KEY));
    assertTrue(
        synth(after, split.getEdits(), ImmutableList.of(), repair, keep)
            .getSharedObjectSliceOverlaps()
            .isEmpty());
  }

  private static String blue(String body, int asn) {
    return "ip vrf BLUE\n rd 2:1\n!\n"
        + body.replace("\n ip address ", "\n ip vrf forwarding BLUE\n ip address ")
            .replace(
                bgp(asn),
                bgp(asn) + " address-family ipv4 vrf BLUE\n bgp router-id " + asn + ".0.0.1\n")
        + " exit-address-family\n";
  }

  private SimulationSnapshot blueExports(String policy) throws IOException {
    return simulate(
        blue(r1(), 1), blue(ORIGIN + upstream(policy, RM, RM) + NETWORKS, 2), blue(r3(), 3));
  }

  @Test
  public void blueExportEditAndSiblingContractsStayInBlue() throws IOException {
    SimulationSnapshot base =
        blueExports(ONLY_Q + clause(RM, "permit", 5, MATCH_PL) + clause(RM, "deny", 10, ""));
    NetworkIntent repair = spec(Type.REACHABILITY, "r1", P, BLUE);
    NetworkIntent keep = spec(Type.REACHABILITY, "r3", Q, BLUE);
    baseline(base, repair, keep);
    PolicySliceInspector before = new PolicySliceInspector(base);
    Set<String> consumers = ImmutableSet.of("r1|BLUE", "r3|BLUE");
    assertEquals(consumers, before.getAffectedConsumerSlicesForConfig(RM_KEY));
    usages(before, RM_KEY, BLUE, Q, "r1/export", "r3/export");
    Option flip = withKind(unblock(base, repair, keep), Kind.FLIP_RM_CLAUSE);
    SimulationSnapshot after = replay(base, flip.getEdits());
    SynthesisResult result =
        synth(
            after,
            flip.getEdits(),
            ImmutableList.of(new DerivationStep(1, "r1", BLUE, flip)),
            repair,
            keep);
    assertEquals(ImmutableMap.of(RM_KEY, consumers), result.getSharedObjectSliceOverlaps());
    assertTrue(result.getContracts().get("r3|BLUE").getProtectedPrefixes().contains(Q));
    assertEquals(ImmutableSet.of("r1|BLUE", "r2|BLUE", "r3|BLUE"), result.getContracts().keySet());
  }

  @Test
  public void blueAttributeSplitPreservesOtherClauseAndSibling() throws IOException {
    SimulationSnapshot base =
        blueExports(
            ONLY_Q
                + clause(RM, "permit", 5, MATCH_PL + " set metric 47\n")
                + clause(RM, "permit", 10, " set metric 37\n"));
    NetworkIntent repair = numeric(BLUE, "r1", P, RouteField.MED, 80);
    NetworkIntent sibling = numeric(BLUE, "r3", P, RouteField.MED, 37);
    NetworkIntent other = numeric(BLUE, "r1", Q, RouteField.MED, 47);
    baseline(base, repair, sibling, other);
    Option split =
        withKind(
            tune(base, "r1", "out", "med", "80", repair, sibling, other), Kind.ATTACH_PEER_POLICY);
    SimulationSnapshot after = replay(base, split.getEdits());
    holds(after, repair, sibling);
    assertEquals(
        "Q must retain the MED from BLUE's original export clause",
        Long.valueOf(47),
        new ConstraintEvaluator(after).findOverallBestRoute("r1", BLUE, Q).getMetric());
  }

  @Test
  public void transitSiblingProtectsRouteForDownstreamIntactIntent() throws IOException {
    String policy = ONLY_Q + clause(RM, "permit", 5, MATCH_PL) + clause(RM, "deny", 10, "");
    SimulationSnapshot base =
        simulate(
            r1(),
            ORIGIN + upstream(policy, RM, RM) + NETWORKS,
            link(1, "10.0.34.1") + r3() + peer("10.0.34.2", 4),
            link(0, "10.0.34.2") + bgp(4) + peer("10.0.34.1", 3));
    NetworkIntent repair = reach("r1", P);
    NetworkIntent keep = reach("r4", Q);
    baseline(base, repair, keep, reach("r3", Q));
    List<StarLoomEdit> edits =
        ImmutableList.of(
            new StarLoomEdit(
                Kind.FLIP_RM_CLAUSE,
                "r2",
                RM,
                ImmutableMap.of("seq", "10"),
                "admit P on the shared export"));
    SynthesisResult result = synth(replay(base, edits), edits, ImmutableList.of(), repair, keep);
    assertEquals(ImmutableMap.of(RM_KEY, BOTH), result.getSharedObjectSliceOverlaps());
    DeviceContract transit = result.getContracts().get("r3|default");
    assertNotNull("Missing contract on the transit sibling", transit);
    assertTrue(transit.getProtectedPrefixes().contains(Q));
    assertTrue(transit.getGuarantees().contains(present("r3", Q)));
    assertTrue(transit.getAssumptions().contains(present("r2", Q)));
    assertTrue(result.getContracts().get("r2|default").getGuarantees().contains(present("r2", Q)));
  }

  private SimulationSnapshot sharedImports() throws IOException {
    String center =
        link(0, "10.0.12.2")
            + link(1, "10.0.23.1")
            + "!\n"
            + clause(RM, "permit", 10, " set local-preference 130\n")
            + bgp(2)
            + peer("10.0.12.1", 1)
            + peer("10.0.23.2", 3)
            + attach("10.0.12.1", RM, "in")
            + attach("10.0.23.2", RM, "in");
    return simulate(
        "interface Loopback0\n ip address 192.0.2.1 255.255.255.0\n!\n"
            + r1()
            + " network 192.0.2.0 mask 255.255.255.0\n",
        center,
        "interface Loopback0\n ip address 198.51.100.1 255.255.255.0\n!\n"
            + r3()
            + " network 198.51.100.0 mask 255.255.255.0\n");
  }

  @Test
  public void twoImportsOnOneSliceDoNotCountAsCrossSliceOverlap() throws IOException {
    SimulationSnapshot base = sharedImports();
    NetworkIntent repair = numeric("r2", P, RouteField.LOCAL_PREF, 180);
    NetworkIntent keep = reach("r2", Q);
    baseline(base, repair, keep);
    PolicySliceInspector before = new PolicySliceInspector(base);
    assertEquals(ImmutableSet.of("r2|default"), before.getAffectedConsumerSlicesForConfig(RM_KEY));
    usages(before, RM_KEY, VRF, P, "r1/import");
    usages(before, RM_KEY, VRF, Q, "r3/import");
    Option inPlace = inPlaceAttribute(tune(base, "r1", "in", "localPref", "180", repair, keep));
    SynthesisResult result =
        synth(
            replay(base, inPlace.getEdits()), inPlace.getEdits(), ImmutableList.of(), repair, keep);
    assertTrue(result.getSharedObjectSliceOverlaps().isEmpty());
  }

  @Test
  public void twoImportsOnOneSliceCanTuneOnePeerIndependently() throws IOException {
    SimulationSnapshot base = sharedImports();
    NetworkIntent repair = numeric("r2", P, RouteField.LOCAL_PREF, 180);
    NetworkIntent keep = numeric("r2", Q, RouteField.LOCAL_PREF, 130);
    baseline(base, repair, keep);
    for (Option option : tune(base, "r1", "in", "localPref", "180", repair, keep)) {
      ConstraintEvaluator eval = new ConstraintEvaluator(replay(base, option.getEdits()));
      if (eval.evaluateIntent(repair) && eval.evaluateIntent(keep)) {
        return;
      }
    }
    throw new AssertionError("No import tuning option raises r1's LP while preserving r3's LP");
  }

  private static void communities(SimulationSnapshot snap, String dev, Prefix p, String... tags) {
    Bgpv4Route best = new PolicySliceInspector(snap).getBgpBest(dev, p);
    assertNotNull(dev + " must have " + p, best);
    Set<StandardCommunity> expected =
        Arrays.stream(tags).map(StandardCommunity::parse).collect(ImmutableSet.toImmutableSet());
    assertEquals(dev + " " + p, expected, best.getStandardCommunities());
  }

  private void cloneWithCommunityAction(String definitions, String action, String... expected)
      throws IOException {
    String policy = definitions + clause(RM, "permit", 10, action + " set metric 37\n");
    SimulationSnapshot base = tagged(policy, RM, RM);
    NetworkIntent repair = numeric("r1", P, RouteField.MED, 80);
    NetworkIntent keep = numeric("r3", P, RouteField.MED, 37);
    baseline(base, repair, keep);
    communities(base, "r2", P, "4:10");
    communities(base, "r1", P, expected);
    communities(base, "r3", P, expected);
    Option clone =
        withKind(tune(base, "r1", "out", "med", "80", repair, keep), Kind.ATTACH_PEER_POLICY);
    SimulationSnapshot after = replay(base, clone.getEdits());
    holds(after, repair, keep);
    communities(after, "r3", P, expected);
    communities(after, "r1", P, expected);
  }

  @Test
  public void attributeCloneRetainsAdditiveCommunityAndUpstreamTag() throws IOException {
    cloneWithCommunityAction("", " set community 2:37 additive\n", "2:37", "4:10");
  }

  @Test
  public void attributeCloneRetainsNamedCommunityDeletion() throws IOException {
    cloneWithCommunityAction(
        "ip community-list standard STRIP permit 4:10\n", " set comm-list STRIP delete\n");
  }

  @Test
  public void clearAllCommunitiesOnOriginalAndClonedExport() throws IOException {
    cloneWithCommunityAction("", " set community none\n");
  }

  @Test
  public void attributeTuningPreservesOtherPrefixInSameTargetClause() throws IOException {
    SimulationSnapshot base = shared(clause(RM, "permit", 1, " set metric 37\n"));
    NetworkIntent repair = numeric("r1", P, RouteField.MED, 80);
    NetworkIntent sibling = numeric("r3", P, RouteField.MED, 37);
    NetworkIntent other = numeric("r1", Q, RouteField.MED, 37);
    baseline(base, repair, sibling, other);
    for (Option option : tune(base, "r1", "out", "med", "80", repair, sibling, other)) {
      ConstraintEvaluator eval = new ConstraintEvaluator(replay(base, option.getEdits()));
      if (eval.evaluateIntent(repair)
          && eval.evaluateIntent(sibling)
          && eval.evaluateIntent(other)) {
        return;
      }
    }
    throw new AssertionError("No export tuning option changes MED on just r1's P");
  }

  @Test
  public void blueEngineDiscoversReplayableExportSplit() throws IOException {
    SimulationSnapshot base = blueExports(clause(RM, "deny", 1, ""));
    NetworkIntent repair = spec(Type.REACHABILITY, "r1", P, BLUE);
    NetworkIntent keep = spec(Type.ISOLATION, "r3", P, BLUE);
    baseline(base, repair, keep);
    Option feasible = withKind(unblock(base, repair, keep), Kind.ATTACH_PEER_POLICY);
    holds(replay(base, feasible.getEdits()), repair, keep);
    solve(base, new BgpPolicyRepairContributor(), repair, keep);
  }

  @Test
  public void untouchedOriginalSharedByTwoRemainingPeersIsExcludedAfterSplit() throws IOException {
    SimulationSnapshot base =
        simulate(
            r1(),
            ORIGIN
                + link(2, "10.0.24.1")
                + upstream(clause(RM, "deny", 1, ""), RM, RM)
                + NETWORKS
                + peer("10.0.24.2", 4)
                + attach("10.0.24.2", RM, "out"),
            r3(),
            link(0, "10.0.24.2") + bgp(4) + peer("10.0.24.1", 2));
    NetworkIntent repair = reach("r1", P);
    NetworkIntent third = isolate("r3", P);
    NetworkIntent fourth = isolate("r4", P);
    baseline(base, repair, third, fourth);
    Option split = withKind(unblock(base, repair, third, fourth), Kind.ATTACH_PEER_POLICY);
    SimulationSnapshot after = replay(base, split.getEdits());
    assertEquals(
        ImmutableSet.of("r3|default", "r4|default"),
        new PolicySliceInspector(after).getAffectedConsumerSlicesForConfig(RM_KEY));
    SynthesisResult result =
        synth(
            after,
            split.getEdits(),
            ImmutableList.of(new DerivationStep(1, "r1", VRF, split)),
            repair,
            third,
            fourth);
    assertTrue(
        result.getSharedObjectSliceOverlaps().toString(),
        result.getSharedObjectSliceOverlaps().isEmpty());
  }
}
