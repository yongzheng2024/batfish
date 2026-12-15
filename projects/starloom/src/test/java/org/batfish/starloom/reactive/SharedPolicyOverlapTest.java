package org.batfish.starloom.reactive;

import static org.batfish.starloom.fixtures.ConcreteReplay.replay;
import static org.batfish.starloom.fixtures.ConcreteReplay.witness;
import static org.batfish.starloom.fixtures.IosFixtures.communityPeer;
import static org.batfish.starloom.fixtures.IosFixtures.routers;
import static org.batfish.starloom.reactive.SharedPolicyFixtures.BLUE;
import static org.batfish.starloom.reactive.SharedPolicyFixtures.CL;
import static org.batfish.starloom.reactive.SharedPolicyFixtures.MATCH_PL;
import static org.batfish.starloom.reactive.SharedPolicyFixtures.NETWORKS;
import static org.batfish.starloom.reactive.SharedPolicyFixtures.ONLY_Q;
import static org.batfish.starloom.reactive.SharedPolicyFixtures.ORIGIN;
import static org.batfish.starloom.reactive.SharedPolicyFixtures.P;
import static org.batfish.starloom.reactive.SharedPolicyFixtures.PL;
import static org.batfish.starloom.reactive.SharedPolicyFixtures.Q;
import static org.batfish.starloom.reactive.SharedPolicyFixtures.RM;
import static org.batfish.starloom.reactive.SharedPolicyFixtures.VRF;
import static org.batfish.starloom.reactive.SharedPolicyFixtures.attach;
import static org.batfish.starloom.reactive.SharedPolicyFixtures.baseline;
import static org.batfish.starloom.reactive.SharedPolicyFixtures.bgp;
import static org.batfish.starloom.reactive.SharedPolicyFixtures.blueExports;
import static org.batfish.starloom.reactive.SharedPolicyFixtures.clause;
import static org.batfish.starloom.reactive.SharedPolicyFixtures.has;
import static org.batfish.starloom.reactive.SharedPolicyFixtures.holds;
import static org.batfish.starloom.reactive.SharedPolicyFixtures.isolate;
import static org.batfish.starloom.reactive.SharedPolicyFixtures.link;
import static org.batfish.starloom.reactive.SharedPolicyFixtures.lists;
import static org.batfish.starloom.reactive.SharedPolicyFixtures.numeric;
import static org.batfish.starloom.reactive.SharedPolicyFixtures.present;
import static org.batfish.starloom.reactive.SharedPolicyFixtures.r1;
import static org.batfish.starloom.reactive.SharedPolicyFixtures.r3;
import static org.batfish.starloom.reactive.SharedPolicyFixtures.reach;
import static org.batfish.starloom.reactive.SharedPolicyFixtures.shared;
import static org.batfish.starloom.reactive.SharedPolicyFixtures.sharedImports;
import static org.batfish.starloom.reactive.SharedPolicyFixtures.solve;
import static org.batfish.starloom.reactive.SharedPolicyFixtures.spec;
import static org.batfish.starloom.reactive.SharedPolicyFixtures.synth;
import static org.batfish.starloom.reactive.SharedPolicyFixtures.tune;
import static org.batfish.starloom.reactive.SharedPolicyFixtures.unblock;
import static org.batfish.starloom.reactive.SharedPolicyFixtures.upstream;
import static org.batfish.starloom.reactive.SharedPolicyFixtures.withKind;
import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertNotNull;
import static org.junit.Assert.assertTrue;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableMap;
import com.google.common.collect.ImmutableSet;
import java.io.IOException;
import java.util.Collection;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.TreeSet;
import org.batfish.datamodel.Prefix;
import org.batfish.datamodel.bgp.community.StandardCommunity;
import org.batfish.starloom.model.DeviceContract;
import org.batfish.starloom.model.NetworkIntent;
import org.batfish.starloom.model.PrefixTarget;
import org.batfish.starloom.model.ReactiveMessage.Option;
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
import org.batfish.starloom.reactive.StarLoomEngine.RepairSolution;
import org.batfish.starloom.sim.BatfishSimulationAdapter.SimulationSnapshot;
import org.batfish.starloom.sim.PolicySliceInspector;
import org.batfish.starloom.sim.PolicySliceInspector.ConfigUsage;
import org.junit.Test;

/** Affected slices and contracts for shared policy and ACL writes. */
public final class SharedPolicyOverlapTest {
  private static final String RM_KEY = "r2|route_map|" + RM;
  private static final Set<String> BOTH = ImmutableSet.of("r1|default", "r3|default");
  private static final String ACL = "EDGE_IN";
  private static final String ACL_KEY = "r2|acl|" + ACL;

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

  @Test
  public void inPlaceExplicitUnblockReportsExactlyTwoSlices() throws IOException {
    SimulationSnapshot base = shared(clause(RM, "deny", 10, ""));
    NetworkIntent repair = reach("r1", P);
    baseline(base, repair);
    for (RepairSolution sol : solve(base, new BgpPolicyRepairContributor(), repair)) {
      assertEquals(ImmutableMap.of(RM_KEY, BOTH), sol.getSharedObjectSliceOverlaps());
      SynthesisResult result =
          synth(witness(base, sol), sol.getNormalizedEdits(), sol.getDerivationSteps(), repair);
      assertEquals(result.getSharedObjectSliceOverlaps(), sol.getSharedObjectSliceOverlaps());
    }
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

  @Test
  public void sharedPrefixListInPlaceClosesSiblingContract() throws IOException {
    listInPlace(false);
  }

  @Test
  public void sharedCommunityListInPlaceClosesSiblingContract() throws IOException {
    listInPlace(true);
  }

  private static Option inPlaceAttribute(Collection<Option> options) {
    for (Option option : options) {
      if (option.getEdits().size() == 1 && has(option.getEdits(), Kind.SET_RM_ATTRIBUTE)) {
        return option;
      }
    }
    throw new AssertionError("Missing in-place attribute edit");
  }

  private SimulationSnapshot sharedAcl() throws IOException {
    String binding = " ip access-group " + ACL + " in\n!\n";
    String filter =
        "ip access-list extended "
            + ACL
            + "\n deny ip any 192.0.2.0 0.0.0.255\n permit ip any any\n!\n";
    return routers(
        r1(),
        ORIGIN
            + filter
            + link(0, "10.0.12.2")
            + binding
            + link(1, "10.0.23.1")
            + binding
            + bgp(2)
            + NETWORKS
            + communityPeer("10.0.12.1", 1)
            + communityPeer("10.0.23.2", 3),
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
          new PolicySliceInspector(witness(base, sol)).getAffectedConsumerSlicesForConfig(ACL_KEY));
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
            + communityPeer("10.0.12.1", 1)
            + communityPeer("10.0.23.2", 3)
            + attach("10.0.12.1", RM, "out")
            + attach("10.0.23.2", RM, "in");
    SimulationSnapshot base = routers(r1(), center, ORIGIN + r3() + NETWORKS);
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
  public void transitSiblingProtectsRouteForDownstreamIntactIntent() throws IOException {
    String policy = ONLY_Q + clause(RM, "permit", 5, MATCH_PL) + clause(RM, "deny", 10, "");
    SimulationSnapshot base =
        routers(
            r1(),
            ORIGIN + upstream(policy, RM, RM) + NETWORKS,
            link(1, "10.0.34.1") + r3() + communityPeer("10.0.34.2", 4),
            link(0, "10.0.34.2") + bgp(4) + communityPeer("10.0.34.1", 3));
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
  public void untouchedOriginalSharedByTwoRemainingPeersIsExcludedAfterSplit() throws IOException {
    SimulationSnapshot base =
        routers(
            r1(),
            ORIGIN
                + link(2, "10.0.24.1")
                + upstream(clause(RM, "deny", 1, ""), RM, RM)
                + NETWORKS
                + communityPeer("10.0.24.2", 4)
                + attach("10.0.24.2", RM, "out"),
            r3(),
            link(0, "10.0.24.2") + bgp(4) + communityPeer("10.0.24.1", 2));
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
