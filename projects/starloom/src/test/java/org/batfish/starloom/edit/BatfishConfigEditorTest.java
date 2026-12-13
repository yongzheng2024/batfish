package org.batfish.starloom.edit;

import static org.hamcrest.Matchers.contains;
import static org.hamcrest.Matchers.empty;
import static org.hamcrest.Matchers.equalTo;
import static org.hamcrest.Matchers.is;
import static org.hamcrest.Matchers.not;
import static org.hamcrest.Matchers.notNullValue;
import static org.junit.Assert.assertThat;
import static org.junit.Assume.assumeTrue;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableMap;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.Paths;
import java.util.List;
import java.util.SortedMap;
import java.util.TreeMap;
import org.batfish.datamodel.Configuration;
import org.batfish.datamodel.ConfigurationFormat;
import org.batfish.datamodel.Prefix;
import org.batfish.datamodel.RouteFilterList;
import org.batfish.datamodel.Topology;
import org.batfish.starloom.model.SpecPredicate;
import org.batfish.starloom.model.StarLoomEdit;
import org.batfish.starloom.sim.BatfishSimulationAdapter;
import org.batfish.starloom.sim.PolicySliceInspector;
import org.junit.Test;

/**
 * Verifies the 4-phase, multi-domain {@link BatfishConfigEditor} architecture and {@link
 * PolicySliceInspector} against real Batfish IBDP across BGP, policy objects/attributes, missing
 * originations, missing peers, static routes, and interface ACLs.
 */
public class BatfishConfigEditorTest {

  private static final String DEFAULT_CORNETTO_DIR =
      "/home/deza/codes/codex/netx/benchmarks/cornetto/cornetto-benchmark/main_dataset";

  private static final Path CORNETTO_MAIN =
      Paths.get(System.getenv().getOrDefault("CORNETTO_DATASET_DIR", DEFAULT_CORNETTO_DIR));

  @Test
  public void testScenario304SetRmAttributeRecoversAll131Specs() throws Exception {
    assumeTrue(Files.isDirectory(CORNETTO_MAIN));
    Path dir = CORNETTO_MAIN.resolve("scenario-304");
    List<SpecPredicate> specs =
        SpecPredicate.loadCornettoCsv(dir.resolve("specifications/specifications_100pct.csv"));
    BatfishSimulationAdapter.SimulationSnapshot base =
        BatfishSimulationAdapter.simulateFromConfigsDir(dir.resolve("final_configs/configs"));

    PolicySliceInspector inspector = new PolicySliceInspector(base);
    PolicySliceInspector.ClauseTrace r3Gold =
        inspector.getImportTrace("r3", "r2", Prefix.parse("203.0.113.0/24"));
    assertThat(r3Gold, notNullValue());
    assertThat(r3Gold.policyName, equalTo("R3_IN_FROM_R2"));
    assertThat(r3Gold.matchedSeq, equalTo(20));

    List<StarLoomEdit> edits =
        ImmutableList.of(
            new StarLoomEdit(
                StarLoomEdit.Kind.SET_RM_ATTRIBUTE,
                "r1",
                "R1_OUT_TO_R3",
                ImmutableMap.of("seq", "20", "attribute", "asPathPrepend", "value", ""),
                "r1 seq20 prepend 1->0"),
            new StarLoomEdit(
                StarLoomEdit.Kind.SET_RM_ATTRIBUTE,
                "r3",
                "R3_IN_FROM_R2",
                ImmutableMap.of("seq", "20", "attribute", "asPathPrepend", "value", "200"),
                "r3 seq20 prepend 0->1"));

    SortedMap<String, Configuration> mutated =
        BatfishConfigEditor.applyEdits(base.getConfigurations(), base.getLayer3Topology(), edits);
    BatfishSimulationAdapter.SimulationSnapshot repaired =
        BatfishSimulationAdapter.simulateFromConfigurations(mutated);

    for (SpecPredicate sp : specs) {
      assertThat("Failed " + sp, repaired.evaluatePredicate(sp), equalTo(sp.expectedInRepaired()));
    }
  }

  @Test
  public void testScenario305OrthogonalCreatePrefixListAndRebindRecoverAll130Specs()
      throws Exception {
    assumeTrue(Files.isDirectory(CORNETTO_MAIN));
    Path dir = CORNETTO_MAIN.resolve("scenario-305");
    List<SpecPredicate> specs =
        SpecPredicate.loadCornettoCsv(dir.resolve("specifications/specifications_100pct.csv"));
    BatfishSimulationAdapter.SimulationSnapshot base =
        BatfishSimulationAdapter.simulateFromConfigsDir(dir.resolve("final_configs/configs"));

    // Pass Phase 3 REBIND before Phase 1 CREATE_PREFIX_LIST to verify 4-phase dependency ordering.
    List<StarLoomEdit> edits =
        ImmutableList.of(
            new StarLoomEdit(
                StarLoomEdit.Kind.REBIND_RM_OBJECT,
                "r3",
                "R3_IN_FROM_R2",
                ImmutableMap.of(
                    "seq",
                    "18",
                    "objectType",
                    "prefix_list",
                    "oldObject",
                    "ISP2_DIRECT",
                    "newObject",
                    "ISP2_VIA_R1_SPLIT"),
                "r3 seq18 rebind to newly created prefix-list"),
            new StarLoomEdit(
                StarLoomEdit.Kind.CREATE_PREFIX_LIST,
                "r3",
                "ISP2_VIA_R1_SPLIT",
                ImmutableMap.of("action", "PERMIT", "prefixes", "203.0.116.0/24"),
                "r3 create dedicated prefix-list for waypoint prefix"),
            new StarLoomEdit(
                StarLoomEdit.Kind.ADD_RM_CLAUSE,
                "r1",
                "R1_OUT_TO_R3",
                ImmutableMap.of("seq", "20", "action", "PERMIT", "matchCommunityLists", "200100"),
                "r1 restore permit 20 for 200100"));

    SortedMap<String, Configuration> mutated =
        BatfishConfigEditor.applyEdits(base.getConfigurations(), base.getLayer3Topology(), edits);
    BatfishSimulationAdapter.SimulationSnapshot repaired =
        BatfishSimulationAdapter.simulateFromConfigurations(mutated);

    for (SpecPredicate sp : specs) {
      assertThat("Failed " + sp, repaired.evaluatePredicate(sp), equalTo(sp.expectedInRepaired()));
    }
  }

  @Test
  public void testScenario306MissingOriginationAndDeleteClauseRecoverAll136Specs()
      throws Exception {
    assumeTrue(Files.isDirectory(CORNETTO_MAIN));
    Path dir = CORNETTO_MAIN.resolve("scenario-306");
    List<SpecPredicate> specs =
        SpecPredicate.loadCornettoCsv(dir.resolve("specifications/specifications_100pct.csv"));
    BatfishSimulationAdapter.SimulationSnapshot base =
        BatfishSimulationAdapter.simulateFromConfigsDir(dir.resolve("final_configs/configs"));

    List<StarLoomEdit> edits =
        ImmutableList.of(
            new StarLoomEdit(
                StarLoomEdit.Kind.ADD_BGP_NETWORK,
                "isp1",
                "router_bgp",
                ImmutableMap.of("prefix", "198.51.101.0/24"),
                "isp1 add network 198.51.101.0/24"),
            new StarLoomEdit(
                StarLoomEdit.Kind.DELETE_RM_CLAUSE,
                "r3",
                "R3_IN_FROM_R2",
                ImmutableMap.of("seq", "12"),
                "r3 delete deny 12"));

    SortedMap<String, Configuration> mutated =
        BatfishConfigEditor.applyEdits(base.getConfigurations(), base.getLayer3Topology(), edits);
    BatfishSimulationAdapter.SimulationSnapshot repaired =
        BatfishSimulationAdapter.simulateFromConfigurations(mutated);

    for (SpecPredicate sp : specs) {
      assertThat("Failed " + sp, repaired.evaluatePredicate(sp), equalTo(sp.expectedInRepaired()));
    }
  }

  @Test
  public void testMissingPeerDiscoveryAndFourPhaseRecoveryOnScenario301() throws Exception {
    assumeTrue(Files.isDirectory(CORNETTO_MAIN));
    Path dir = CORNETTO_MAIN.resolve("scenario-301");
    List<SpecPredicate> specs =
        SpecPredicate.loadCornettoCsv(dir.resolve("specifications/specifications_100pct.csv"));
    BatfishSimulationAdapter.SimulationSnapshot golden =
        BatfishSimulationAdapter.simulateFromConfigsDir(dir.resolve("final_configs/configs"));

    SortedMap<String, Configuration> broken =
        BgpEditApplier.removeBgpPeer(golden.getConfigurations(), "r1", "r3");
    BatfishSimulationAdapter.SimulationSnapshot brokenSnap =
        BatfishSimulationAdapter.simulateFromConfigurations(broken);
    PolicySliceInspector brokenInspector = new PolicySliceInspector(brokenSnap);
    assertThat(brokenInspector.getCandidateEbgpNeighbors("r1"), contains("r3"));
    assertThat(brokenInspector.getCandidateEbgpNeighbors("r3"), contains("r1"));

    // Pass Phase 2 ATTACH before Phase 0 ADD_EBGP_PEER to verify deterministic phase ordering.
    List<StarLoomEdit> edits =
        ImmutableList.of(
            new StarLoomEdit(
                StarLoomEdit.Kind.ATTACH_PEER_POLICY,
                "r1",
                "R1_OUT_TO_R3",
                ImmutableMap.of("peerDevice", "r3", "direction", "out", "routeMap", "R1_OUT_TO_R3"),
                "attach R1_OUT_TO_R3"),
            new StarLoomEdit(
                StarLoomEdit.Kind.ADD_EBGP_PEER,
                "r1",
                "bgp_peer_r3",
                ImmutableMap.of("peerDevice", "r3"),
                "add eBGP peer r1<->r3"));

    SortedMap<String, Configuration> repairedCfgs =
        BatfishConfigEditor.applyEdits(
            brokenSnap.getConfigurations(), brokenSnap.getLayer3Topology(), edits);
    BatfishSimulationAdapter.SimulationSnapshot repaired =
        BatfishSimulationAdapter.simulateFromConfigurations(repairedCfgs);

    for (SpecPredicate sp : specs) {
      assertThat("Failed " + sp, repaired.evaluatePredicate(sp), equalTo(sp.expectedInRepaired()));
    }
  }

  @Test
  public void testAclFourPhaseCompositionAndStaticRouteEdits() throws Exception {
    assumeTrue(Files.isDirectory(CORNETTO_MAIN));
    Path dir = CORNETTO_MAIN.resolve("scenario-301");
    BatfishSimulationAdapter.SimulationSnapshot base =
        BatfishSimulationAdapter.simulateFromConfigsDir(dir.resolve("final_configs/configs"));

    Prefix targetPrefix = Prefix.parse("203.0.113.0/24");
    SpecPredicate customerReach =
        new SpecPredicate(
            SpecPredicate.Type.REACHABILITY,
            "customer",
            targetPrefix,
            null,
            null,
            SpecPredicate.SourceLabel.INTACT);
    assertThat(base.evaluatePredicate(customerReach), is(true));

    // Find customer's active uplink interface toward r3.
    String uplink =
        base.getLayer3Topology().getEdges().stream()
            .filter(e -> e.getNode1().equals("customer") && e.getNode2().equals("r3"))
            .map(e -> e.getInt1())
            .findFirst()
            .orElseThrow(AssertionError::new);

    // Reverse Phase 3 -> Phase 2 -> Phase 1 order: ADD_ACL_LINE (deny + permit any), ATTACH,
    // CREATE.
    List<StarLoomEdit> blockEdits =
        ImmutableList.of(
            new StarLoomEdit(
                StarLoomEdit.Kind.ADD_ACL_LINE,
                "customer",
                "BLOCK_TEST",
                ImmutableMap.of(
                    "index", "0", "action", "DENY", "dstPrefix", targetPrefix.toString()),
                "deny target prefix"),
            new StarLoomEdit(
                StarLoomEdit.Kind.ADD_ACL_LINE,
                "customer",
                "BLOCK_TEST",
                ImmutableMap.of("index", "1", "action", "PERMIT"),
                "permit all other traffic"),
            new StarLoomEdit(
                StarLoomEdit.Kind.ATTACH_INTERFACE_ACL,
                "customer",
                uplink,
                ImmutableMap.of("direction", "out", "aclName", "BLOCK_TEST"),
                "attach outgoing ACL"),
            new StarLoomEdit(
                StarLoomEdit.Kind.CREATE_ACL,
                "customer",
                "BLOCK_TEST",
                ImmutableMap.of(),
                "create ACL"));

    BatfishSimulationAdapter.SimulationSnapshot blockedSnap =
        BatfishSimulationAdapter.simulateFromConfigurations(
            BatfishConfigEditor.applyEdits(
                base.getConfigurations(), base.getLayer3Topology(), blockEdits));
    assertThat(blockedSnap.evaluatePredicate(customerReach), is(false));
    PolicySliceInspector blockedInspector = new PolicySliceInspector(blockedSnap);
    assertThat(blockedInspector.getAclBlockedRows("customer", targetPrefix), is(not(empty())));

    // Flip the DENY ACL line to PERMIT and verify reachability is restored.
    BatfishSimulationAdapter.SimulationSnapshot unblockedSnap =
        BatfishSimulationAdapter.simulateFromConfigurations(
            BatfishConfigEditor.applyEdits(
                blockedSnap.getConfigurations(),
                blockedSnap.getLayer3Topology(),
                ImmutableList.of(
                    new StarLoomEdit(
                        StarLoomEdit.Kind.FLIP_ACL_LINE,
                        "customer",
                        "BLOCK_TEST",
                        ImmutableMap.of("index", "0"),
                        "flip deny to permit"))));
    assertThat(unblockedSnap.evaluatePredicate(customerReach), is(true));

    // Add a static discard route on customer for targetPrefix, then delete it.
    BatfishSimulationAdapter.SimulationSnapshot nullRouted =
        BatfishSimulationAdapter.simulateFromConfigurations(
            BatfishConfigEditor.applyEdits(
                base.getConfigurations(),
                base.getLayer3Topology(),
                ImmutableList.of(
                    new StarLoomEdit(
                        StarLoomEdit.Kind.ADD_STATIC_ROUTE,
                        "customer",
                        "static_discard",
                        ImmutableMap.of("prefix", targetPrefix.toString(), "discard", "true"),
                        "add static discard route"))));
    assertThat(nullRouted.evaluatePredicate(customerReach), is(false));

    BatfishSimulationAdapter.SimulationSnapshot restored =
        BatfishSimulationAdapter.simulateFromConfigurations(
            BatfishConfigEditor.applyEdits(
                nullRouted.getConfigurations(),
                nullRouted.getLayer3Topology(),
                ImmutableList.of(
                    new StarLoomEdit(
                        StarLoomEdit.Kind.DELETE_STATIC_ROUTE,
                        "customer",
                        "static_discard",
                        ImmutableMap.of("prefix", targetPrefix.toString()),
                        "delete static discard route"))));
    assertThat(restored.evaluatePredicate(customerReach), is(true));
  }

  @Test
  public void testBidirectionalPeerCanonicalDeduplicationAndPrefixRangeEntry() {
    StarLoomEdit r1ToR3 =
        new StarLoomEdit(
            StarLoomEdit.Kind.ADD_EBGP_PEER,
            "r1",
            "bgp_peer_r3",
            ImmutableMap.of("peerDevice", "r3"),
            "add eBGP r1<->r3");
    StarLoomEdit r3ToR1 =
        new StarLoomEdit(
            StarLoomEdit.Kind.ADD_EBGP_PEER,
            "r3",
            "bgp_peer_r1",
            ImmutableMap.of("peerDevice", "r1"),
            "add eBGP r3<->r1");
    List<StarLoomEdit> normalized = StarLoomEdit.normalize(ImmutableList.of(r1ToR3, r3ToR1));
    assertThat(normalized.size(), equalTo(1));
    assertThat(StarLoomEdit.totalCost(ImmutableList.of(r1ToR3, r3ToR1)), equalTo(6));

    Configuration cfg =
        Configuration.builder()
            .setHostname("r1")
            .setConfigurationFormat(ConfigurationFormat.CISCO_IOS)
            .build();
    SortedMap<String, Configuration> mutated =
        BatfishConfigEditor.applyEdits(
            new TreeMap<>(ImmutableMap.of("r1", cfg)),
            Topology.EMPTY,
            ImmutableList.of(
                new StarLoomEdit(
                    StarLoomEdit.Kind.ADD_PREFIX_LIST_ENTRY,
                    "r1",
                    "RANGE_PL",
                    ImmutableMap.of(
                        "action", "PERMIT", "prefix", "203.0.112.0/22", "ge", "24", "le", "24"),
                    "permit /24 subnets inside 203.0.112.0/22")));
    RouteFilterList pl = mutated.get("r1").getRouteFilterLists().get("RANGE_PL");
    assertThat(pl, notNullValue());
    assertThat(pl.permits(Prefix.parse("203.0.113.0/24")), is(true));
    assertThat(pl.permits(Prefix.parse("203.0.112.0/22")), is(false));
    assertThat(pl.permits(Prefix.parse("192.0.2.0/24")), is(false));
  }
}
