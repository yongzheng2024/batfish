package org.batfish.starloom.reactive;

import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertNotNull;
import static org.junit.Assert.assertTrue;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableMap;
import java.io.IOException;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.concurrent.atomic.AtomicInteger;
import java.util.stream.Collectors;
import org.batfish.datamodel.Configuration;
import org.batfish.datamodel.Prefix;
import org.batfish.starloom.model.BehavioralAction;
import org.batfish.starloom.model.BehavioralAction.ActionKind;
import org.batfish.starloom.model.NetworkIntent;
import org.batfish.starloom.model.PrefixTarget;
import org.batfish.starloom.model.ReactiveMessage.MessageScope;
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
import org.batfish.starloom.reactive.ReactiveContext.ReactiveMode;
import org.batfish.starloom.reactive.ReactiveMessenger.SharedReplyCache;
import org.batfish.starloom.reactive.SimulationBackend.SimulationMode;
import org.batfish.starloom.reactive.StarLoomEngine.EngineConfig;
import org.batfish.starloom.reactive.StarLoomEngine.RepairSolution;
import org.batfish.starloom.reactive.StarLoomEngine.SearchMode;
import org.batfish.starloom.reactive.StarLoomEngine.StarLoomResult;
import org.batfish.starloom.sim.BatfishSimulationAdapter;
import org.batfish.starloom.sim.BatfishSimulationAdapter.SimulationSnapshot;
import org.batfish.starloom.sim.PolicySliceInspector;
import org.junit.Rule;
import org.junit.Test;
import org.junit.rules.TemporaryFolder;

/**
 * Targeted tests for M2 (pure-symbolic depth {@code >= 2} expansion via {@code
 * SymbolicSnapshotOverlay}) and M3 (protocol-level {@link BehavioralAction} canonicalization and
 * sound {@link SharedReplyCache} memoization).
 */
public class M2M3ArchitectureTest {

  private static final String VRF = Configuration.DEFAULT_VRF_NAME;
  private static final Prefix P = Prefix.parse("203.0.113.0/24");
  private static final Prefix Q = Prefix.parse("198.51.100.0/24");

  @Rule public TemporaryFolder _folder = new TemporaryFolder();

  private SimulationSnapshot simulate(Map<String, String> configs) throws IOException {
    Path dir = _folder.newFolder().toPath();
    for (Map.Entry<String, String> e : configs.entrySet()) {
      Files.write(dir.resolve(e.getKey() + ".cfg"), e.getValue().getBytes(StandardCharsets.UTF_8));
    }
    return BatfishSimulationAdapter.simulateFromConfigsDir(dir);
  }

  private static NetworkIntent reachIntent(String device, Prefix prefix) {
    return NetworkIntent.fromSpecPredicate(
        new SpecPredicate(
            SpecPredicate.Type.REACHABILITY,
            device,
            prefix,
            null,
            null,
            SpecPredicate.SourceLabel.BROKEN_REMOVED));
  }

  private static NetworkIntent isoIntent(String device, Prefix prefix) {
    return NetworkIntent.fromSpecPredicate(
        new SpecPredicate(
            SpecPredicate.Type.ISOLATION,
            device,
            prefix,
            null,
            null,
            SpecPredicate.SourceLabel.INTACT));
  }

  private static String r1Base(String importRmBody) {
    return "hostname r1\n"
        + "interface GigabitEthernet0/0\n"
        + " ip address 10.0.12.1 255.255.255.252\n"
        + "!\n"
        + importRmBody
        + "router bgp 65001\n"
        + " neighbor 10.0.12.2 remote-as 65002\n"
        + " address-family ipv4\n"
        + "  neighbor 10.0.12.2 activate\n"
        + "  neighbor 10.0.12.2 route-map IN_R2 in\n"
        + " exit-address-family\n"
        + "!\n";
  }

  private static String r2Origin(boolean blockExport) {
    String exportRm =
        blockExport
            ? "ip prefix-list PL_P seq 10 permit 203.0.113.0/24\n"
                + "route-map OUT_R1 deny 10\n"
                + " match ip address prefix-list PL_P\n"
                + "!\n"
                + "route-map OUT_R1 permit 20\n"
                + "!\n"
            : "";
    String attach = blockExport ? "  neighbor 10.0.12.1 route-map OUT_R1 out\n" : "";
    return "hostname r2\n"
        + "interface Loopback0\n"
        + " ip address 203.0.113.1 255.255.255.0\n"
        + "!\n"
        + "interface Loopback1\n"
        + " ip address 198.51.100.1 255.255.255.0\n"
        + "!\n"
        + "interface GigabitEthernet0/0\n"
        + " ip address 10.0.12.2 255.255.255.252\n"
        + "!\n"
        + exportRm
        + "router bgp 65002\n"
        + " neighbor 10.0.12.1 remote-as 65001\n"
        + " address-family ipv4\n"
        + "  network 203.0.113.0 mask 255.255.255.0\n"
        + "  network 198.51.100.0 mask 255.255.255.0\n"
        + "  neighbor 10.0.12.1 activate\n"
        + attach
        + " exit-address-family\n"
        + "!\n";
  }

  @Test
  public void testM2PureSymbolicDepth2CascadeUsesZeroConcreteSimulations() throws IOException {
    // r2 blocks export of P (clause 10 deny), AND r1 blocks import of P (clause 10 deny).
    // Fixing export alone exposes the hidden import deny at depth 2.
    String r1Cfg =
        r1Base(
            "ip prefix-list PL_P seq 10 permit 203.0.113.0/24\n"
                + "route-map IN_R2 deny 10\n"
                + " match ip address prefix-list PL_P\n"
                + "!\n"
                + "route-map IN_R2 permit 20\n"
                + "!\n");
    SimulationSnapshot base = simulate(ImmutableMap.of("r1", r1Cfg, "r2", r2Origin(true)));

    StarLoomResult symRes =
        StarLoomEngine.solveIntents(
            base,
            ImmutableList.of(reachIntent("r1", P)),
            EngineConfig.builder()
                .setSimulationMode(SimulationMode.SELECTIVE_SYMBOLIC)
                .setSearchMode(SearchMode.FIRST_OPTIMAL)
                .setContributors(ImmutableList.of(new BgpPolicyRepairContributor()))
                .setMaxDepth(3)
                .setMaxCost(8)
                .build());

    assertTrue(symRes.isSolved());
    assertEquals("Pure-symbolic depth-2 cascade must use 0 Batfish IBDP passes", 0,
        symRes.getConcreteSimulationsRun());
    assertTrue(symRes.getSymbolicSimulationsRun() >= 2);
    RepairSolution best = symRes.getBestSolution();
    assertNotNull(best);
    assertEquals(4, best.getTotalCost());
    assertEquals(2, best.getNormalizedEdits().size());
    assertTrue(best.isDependencyGraphAcyclic());
    assertTrue(best.isContractsWitnessed());
    assertFalse(best.getContracts().isEmpty());

    // Parity check against Concrete Batfish backend.
    StarLoomResult concRes =
        StarLoomEngine.solveIntents(
            base,
            ImmutableList.of(reachIntent("r1", P)),
            EngineConfig.builder()
                .setSimulationMode(SimulationMode.CONCRETE)
                .setSearchMode(SearchMode.FIRST_OPTIMAL)
                .setContributors(ImmutableList.of(new BgpPolicyRepairContributor()))
                .setMaxDepth(3)
                .setMaxCost(8)
                .build());
    assertTrue(concRes.isSolved());
    assertEquals(concRes.getBestCost(), symRes.getBestCost());
  }

  @Test
  public void testM3ExplicitDenyFallThroughSemanticsInAbstractMode() throws IOException {
    // Case A: deny 10 followed by permit 20 -> deleting clause 10 falls through to permit 20.
    String withFollowupPermit =
        r1Base(
            "ip prefix-list PL_P seq 10 permit 203.0.113.0/24\n"
                + "route-map IN_R2 deny 10\n"
                + " match ip address prefix-list PL_P\n"
                + "!\n"
                + "route-map IN_R2 permit 20\n"
                + "!\n");
    SimulationSnapshot snapA =
        simulate(ImmutableMap.of("r1", withFollowupPermit, "r2", r2Origin(false)));
    Set<Kind> kindsAbstractA =
        dispatchKinds(snapA, ImmutableList.of(), ReactiveMode.ABSTRACT_BEHAVIORAL);
    Set<Kind> kindsConcreteA = dispatchKinds(snapA, ImmutableList.of(), ReactiveMode.CONCRETE_CLI);
    assertTrue(kindsAbstractA.contains(Kind.DELETE_RM_CLAUSE));
    assertFalse(
        "Abstract mode skips redundant FLIP_RM_CLAUSE when delete falls through to PERMIT",
        kindsAbstractA.contains(Kind.FLIP_RM_CLAUSE));
    assertTrue(kindsConcreteA.contains(Kind.DELETE_RM_CLAUSE));
    assertTrue(kindsConcreteA.contains(Kind.FLIP_RM_CLAUSE));

    // Case B: deny 10 with NO subsequent permit clause -> deleting falls through to implicit deny!
    String noFollowupPermit =
        r1Base(
            "ip prefix-list PL_P seq 10 permit 203.0.113.0/24\n"
                + "route-map IN_R2 deny 10\n"
                + " match ip address prefix-list PL_P\n"
                + "!\n");
    SimulationSnapshot snapB =
        simulate(ImmutableMap.of("r1", noFollowupPermit, "r2", r2Origin(false)));
    Set<Kind> kindsAbstractB =
        dispatchKinds(snapB, ImmutableList.of(), ReactiveMode.ABSTRACT_BEHAVIORAL);
    assertTrue(
        "Abstract mode selects FLIP_RM_CLAUSE when deleting would hit implicit deny",
        kindsAbstractB.contains(Kind.FLIP_RM_CLAUSE));
    assertFalse(
        "Abstract mode omits ineffective DELETE_RM_CLAUSE when no subsequent permit exists",
        kindsAbstractB.contains(Kind.DELETE_RM_CLAUSE));

    // Case C: deny 10 matches both P (repair) and Q (intact isolation) -> must keep insert-before!
    String sharedDeny =
        r1Base(
            "ip prefix-list PL_BOTH seq 10 permit 203.0.113.0/24\n"
                + "ip prefix-list PL_BOTH seq 20 permit 198.51.100.0/24\n"
                + "route-map IN_R2 deny 10\n"
                + " match ip address prefix-list PL_BOTH\n"
                + "!\n"
                + "route-map IN_R2 permit 20\n"
                + "!\n");
    SimulationSnapshot snapC = simulate(ImmutableMap.of("r1", sharedDeny, "r2", r2Origin(false)));
    Set<Kind> kindsAbstractC =
        dispatchKinds(
            snapC, ImmutableList.of(isoIntent("r1", Q)), ReactiveMode.ABSTRACT_BEHAVIORAL);
    assertFalse(kindsAbstractC.contains(Kind.DELETE_RM_CLAUSE));
    assertFalse(kindsAbstractC.contains(Kind.FLIP_RM_CLAUSE));
    assertTrue(kindsAbstractC.contains(Kind.ADD_RM_CLAUSE));
  }

  private static Set<Kind> dispatchKinds(
      SimulationSnapshot snap, List<NetworkIntent> intact, ReactiveMode mode) {
    PolicySliceInspector inspector = new PolicySliceInspector(snap);
    ReactiveContext ctx = new ReactiveContext(snap, inspector, intact, mode);
    ReactiveDeviceHandler handler =
        new ReactiveDeviceHandler(
            ctx, ImmutableList.of(new BgpPolicyRepairContributor()), 24, 48);
    ReactiveMessenger messenger = new ReactiveMessenger("b0", 3, 64, handler);
    SymbolicConstraint goal =
        new SymbolicConstraint(
            ObservationPoint.bestRoute(VRF, "r1", PrefixTarget.of(P), RouteField.PRESENT),
            ConstraintOp.EQ,
            ConstraintValue.ofBool(true));
    ReactiveQuery q =
        ReactiveQuery.request(
            messenger.nextQueryId(),
            "b0",
            "engine_trigger",
            "r1",
            new MessageScope(VRF, "ipv4-unicast", ImmutableList.of(PrefixTarget.of(P))),
            ImmutableList.of(goal),
            0);
    ReactiveReply reply = messenger.dispatch(q);
    assertEquals(ReplyStatus.CONDITIONAL, reply.getStatus());
    return reply.getOptions().stream()
        .flatMap(o -> o.getEdits().stream())
        .map(StarLoomEdit::getKind)
        .collect(Collectors.toSet());
  }

  @Test
  public void testM3BehavioralActionClassificationAndSharedReplyCache() {
    StarLoomEdit orig =
        new StarLoomEdit(
            Kind.ADD_BGP_NETWORK, "isp1", "bgp", ImmutableMap.of("prefix", P.toString()), "orig");
    StarLoomEdit del =
        new StarLoomEdit(Kind.DELETE_RM_CLAUSE, "r3", "RM", ImmutableMap.of("seq", "10"), "del");
    StarLoomEdit flip =
        new StarLoomEdit(Kind.FLIP_RM_CLAUSE, "r3", "RM", ImmutableMap.of("seq", "10"), "flip");
    StarLoomEdit ospf =
        new StarLoomEdit(
            Kind.SET_OSPF_COST, "r1", "GigabitEthernet0/0", ImmutableMap.of("cost", "5"), "ospf");

    assertEquals(ActionKind.ORIGINATE_PREFIX, BehavioralAction.fromEdit(orig).getKind());
    assertEquals(ActionKind.TUNE_IGP_LINK, BehavioralAction.fromEdit(ospf).getKind());
    assertEquals(
        "DELETE and FLIP on the same (device, rm, seq) share the same behavioral action key",
        BehavioralAction.fromEdit(del),
        BehavioralAction.fromEdit(flip));

    // SharedReplyCache reuses untainted leaf replies across distinct branch messengers.
    SharedReplyCache shared = new SharedReplyCache();
    AtomicInteger calls = new AtomicInteger();
    SymbolicConstraint wantP =
        new SymbolicConstraint(
            ObservationPoint.bestRoute(VRF, "leaf", PrefixTarget.of(P), RouteField.PRESENT),
            ConstraintOp.EQ,
            ConstraintValue.ofBool(true));
    MessageScope scope =
        new MessageScope(VRF, "ipv4-unicast", ImmutableList.of(PrefixTarget.of(P)));

    ReactiveMessenger.QueryHandler h =
        (q, bus) -> {
          calls.incrementAndGet();
          if ("mid".equals(q.getTo())) {
            bus.dispatch(
                ReactiveQuery.request(
                    bus.nextQueryId(),
                    q.getBranchId(),
                    "mid",
                    "leaf",
                    scope,
                    ImmutableList.of(wantP),
                    q.getHopDepth() + 1));
          }
          return ReactiveReply.observed(q, q.getProve());
        };

    ReactiveMessenger m1 = new ReactiveMessenger("b1", 2, 16, h, shared);
    ReactiveReply r1 =
        m1.dispatch(
            ReactiveQuery.request(
                m1.nextQueryId(), "b1", "src1", "mid", scope, ImmutableList.of(wantP), 0));
    assertEquals(ReplyStatus.OBSERVED, r1.getStatus());
    assertEquals(2, calls.get());
    assertEquals(2, shared.size());

    // Second messenger on a different branch reuses the cached "mid" reply in O(1) when depth fits.
    ReactiveMessenger m2 = new ReactiveMessenger("b2", 2, 16, h, shared);
    ReactiveReply r2 =
        m2.dispatch(
            ReactiveQuery.request(
                m2.nextQueryId(), "b2", "src2", "mid", scope, ImmutableList.of(wantP), 1));
    assertEquals(ReplyStatus.OBSERVED, r2.getStatus());
    assertEquals("src2", r2.getTo());
    assertEquals("mid", r2.getFrom());
    assertEquals("b2", r2.getBranchId());
    assertEquals(1, m2.getCacheHits());
    assertEquals(2, calls.get());

    // At hopDepth=2 with maxHopDepth=2, cached subtree needed +1 relative hop (2+1 > 2) -> must NOT
    // serve stale cache hit; must dispatch and hit DEPTH_LIMIT on child.
    ReactiveMessenger m3 = new ReactiveMessenger("b3", 2, 16, h, shared);
    m3.dispatch(
        ReactiveQuery.request(
            m3.nextQueryId(), "b3", "src3", "mid", scope, ImmutableList.of(wantP), 2));
    assertEquals(0, m3.getCacheHits());
    assertEquals(1, m3.getDepthCutoffs());
  }
}
