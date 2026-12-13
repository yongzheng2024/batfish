package org.batfish.starloom.reactive;

import static org.hamcrest.Matchers.contains;
import static org.hamcrest.Matchers.empty;
import static org.hamcrest.Matchers.equalTo;
import static org.hamcrest.Matchers.hasItem;
import static org.hamcrest.Matchers.is;
import static org.hamcrest.Matchers.not;
import static org.hamcrest.Matchers.nullValue;
import static org.junit.Assert.assertThat;
import static org.junit.Assert.fail;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableMap;
import com.google.common.collect.ImmutableSet;
import java.io.IOException;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.concurrent.atomic.AtomicBoolean;
import java.util.concurrent.atomic.AtomicInteger;
import org.batfish.datamodel.Prefix;
import org.batfish.datamodel.RoutingProtocol;
import org.batfish.datamodel.bgp.community.StandardCommunity;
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
import org.batfish.starloom.model.SymbolicConstraint;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintOp;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintValue;
import org.batfish.starloom.model.SymbolicConstraint.ObservationPoint;
import org.batfish.starloom.model.SymbolicConstraint.RouteField;
import org.batfish.starloom.sim.BatfishSimulationAdapter;
import org.batfish.starloom.sim.BatfishSimulationAdapter.SimulationSnapshot;
import org.batfish.starloom.sim.ForwardingGraph;
import org.batfish.starloom.sim.PolicySliceInspector;
import org.junit.Test;

/**
 * Self-contained tests for Step 3a protocol models, distributed messenger invariants, symbolic
 * constraint evaluation, trigger localization, and VRF/ECMP forwarding-graph isolation.
 */
public class Step3aReactiveProtocolTest {

  private static final Prefix P1 = Prefix.parse("192.0.2.0/24");
  private static final Prefix P2 = Prefix.parse("198.51.100.0/24");
  private static final Prefix ABSENT = Prefix.parse("203.0.113.0/24");
  private static final StandardCommunity COMM_GOLD = StandardCommunity.parse("65001:100");

  private static SimulationSnapshot simulate(String... bodies) throws IOException {
    Path dir = Files.createTempDirectory("starloom-step3a-");
    try {
      for (int i = 0; i < bodies.length; i++) {
        String host = "r" + (i + 1);
        String cfg = "version 15.2\nhostname " + host + "\n!\n" + bodies[i] + "end\n";
        Files.write(dir.resolve(host + ".cfg"), cfg.getBytes(StandardCharsets.UTF_8));
      }
      return BatfishSimulationAdapter.simulateFromConfigsDir(dir);
    } finally {
      for (int i = 1; i <= bodies.length; i++) {
        Files.deleteIfExists(dir.resolve("r" + i + ".cfg"));
      }
      Files.deleteIfExists(dir);
    }
  }

  @Test
  public void testPrefixTargetBundlePecAndSplit() {
    PrefixTarget single = PrefixTarget.bundle(ImmutableList.of(P1));
    assertThat(single.getKind(), equalTo(PrefixTarget.Kind.SINGLE));
    assertThat(single.getRepresentative(), equalTo(P1));

    PrefixTarget bundle = PrefixTarget.bundle(ImmutableList.of(P2, P1));
    assertThat(bundle.getKind(), equalTo(PrefixTarget.Kind.BUNDLE));
    assertThat(bundle.getRepresentative(), equalTo(P1));
    assertThat(bundle.without(ImmutableList.of(P1)), equalTo(PrefixTarget.of(P2)));
    assertThat(bundle.without(ImmutableList.of(P1, P2)), nullValue());

    PrefixTarget pec = PrefixTarget.pec("gold_ecmp", ImmutableList.of(P1, P2));
    assertThat(pec.getKind(), equalTo(PrefixTarget.Kind.PEC));
    assertThat(pec.contains(P2), is(true));
  }

  @Test
  public void testSymbolicConstraintTypeValidation() {
    try {
      new SymbolicConstraint(
          ObservationPoint.bestRoute("r1", PrefixTarget.of(P1), RouteField.LOCAL_PREF),
          ConstraintOp.CONTAINS,
          ConstraintValue.ofLong(100L));
      fail("Expected invalid operator on numeric field to fail");
    } catch (IllegalArgumentException expected) {
      assertThat(expected.getMessage().contains("does not support"), is(true));
    }

    try {
      new SymbolicConstraint(
          ObservationPoint.forwarding("r1", PrefixTarget.of(P1), RouteField.AS_PATH_LEN),
          ConstraintOp.EQ,
          ConstraintValue.ofLong(2L));
      fail("Expected BEST_ROUTE-only field at FORWARDING stage to fail");
    } catch (IllegalArgumentException expected) {
      assertThat(expected.getMessage().contains("not valid at stage"), is(true));
    }

    try {
      new SymbolicConstraint(
          ObservationPoint.forwarding("r1", PrefixTarget.of(P1), RouteField.WAYPOINT_ALL_PATHS),
          ConstraintOp.EQ,
          ConstraintValue.ofBool(true));
      fail("Expected WAYPOINT_ALL_PATHS without waypoint qualifier to fail");
    } catch (IllegalArgumentException expected) {
      assertThat(expected.getMessage().contains("waypoint"), is(true));
    }
  }

  @Test
  public void testConstraintEvaluatorAbsentSemanticsBundleAndRelativeRef() throws IOException {
    // r1 receives P1 and P2 via eBGP from r2 (AS 200) and r3 (AS 300) with ECMP multipath-relax.
    String r1 =
        "interface GigabitEthernet0/0\n ip address 10.0.12.1 255.255.255.252\n!\n"
            + "interface GigabitEthernet0/1\n ip address 10.0.13.1 255.255.255.252\n!\n"
            + "router bgp 100\n bgp router-id 1.1.1.1\n bgp bestpath as-path multipath-relax\n"
            + " neighbor 10.0.12.2 remote-as 200\n neighbor 10.0.13.2 remote-as 300\n"
            + " maximum-paths 2\n!\n";
    String r2 =
        "interface GigabitEthernet0/0\n ip address 10.0.12.2 255.255.255.252\n!\n"
            + "interface Loopback0\n ip address 192.0.2.1 255.255.255.0\n!\n"
            + "interface Loopback1\n ip address 198.51.100.1 255.255.255.0\n!\n"
            + "ip prefix-list P2_ONLY seq 10 permit 198.51.100.0/24\n!\n"
            + "route-map TAG permit 10\n match ip address prefix-list P2_ONLY\n"
            + " set community 65001:100\n set metric 15\n!\n"
            + "route-map TAG permit 20\n!\n"
            + "router bgp 200\n bgp router-id 2.2.2.2\n"
            + " network 192.0.2.0 mask 255.255.255.0\n"
            + " network 198.51.100.0 mask 255.255.255.0\n"
            + " neighbor 10.0.12.1 remote-as 100\n neighbor 10.0.12.1 send-community\n"
            + " neighbor 10.0.12.1 route-map TAG out\n!\n";
    String r3 =
        "interface GigabitEthernet0/0\n ip address 10.0.13.2 255.255.255.252\n!\n"
            + "interface Loopback0\n ip address 192.0.2.1 255.255.255.0\n!\n"
            + "router bgp 300\n bgp router-id 3.3.3.3\n"
            + " network 192.0.2.0 mask 255.255.255.0\n"
            + " neighbor 10.0.13.1 remote-as 100\n!\n";

    SimulationSnapshot snap = simulate(r1, r2, r3);
    PolicySliceInspector inspector = new PolicySliceInspector(snap);
    ConstraintEvaluator eval = new ConstraintEvaluator(snap, inspector);

    // Best-route fields on present prefix P1.
    assertThat(
        eval.evaluate(
            new SymbolicConstraint(
                ObservationPoint.bestRoute("r1", PrefixTarget.of(P1), RouteField.PRESENT),
                ConstraintOp.EQ,
                ConstraintValue.ofBool(true))),
        is(true));
    assertThat(
        eval.evaluate(
            new SymbolicConstraint(
                ObservationPoint.bestRoute("r1", PrefixTarget.of(P1), RouteField.PROTOCOL),
                ConstraintOp.EQ,
                ConstraintValue.ofProtocol(RoutingProtocol.BGP))),
        is(true));
    assertThat(
        eval.evaluate(
            new SymbolicConstraint(
                ObservationPoint.bestRoute("r1", PrefixTarget.of(P2), RouteField.COMMUNITIES),
                ConstraintOp.CONTAINS,
                ConstraintValue.ofCommunity(COMM_GOLD))),
        is(true));
    assertThat(
        eval.evaluate(
            new SymbolicConstraint(
                ObservationPoint.bestRoute("r1", PrefixTarget.of(P2), RouteField.MED),
                ConstraintOp.EQ,
                ConstraintValue.ofLong(15L))),
        is(true));

    // Forwarding ECMP & relative cross-route comparison.
    assertThat(
        eval.evaluate(
            new SymbolicConstraint(
                ObservationPoint.forwarding("r1", PrefixTarget.of(P1), RouteField.NEXT_HOP_COUNT),
                ConstraintOp.EQ,
                ConstraintValue.ofLong(2L))),
        is(true));
    assertThat(
        eval.evaluate(
            new SymbolicConstraint(
                ObservationPoint.forwarding("r1", PrefixTarget.of(P1), RouteField.NEXT_HOPS),
                ConstraintOp.EQ,
                ConstraintValue.ofStringSet(ImmutableSet.of("r2", "r3")))),
        is(true));
    assertThat(
        eval.evaluate(
            new SymbolicConstraint(
                ObservationPoint.bestRoute("r1", PrefixTarget.of(P2), RouteField.MED),
                ConstraintOp.EQ,
                ConstraintValue.relativeRef(
                    ObservationPoint.bestRoute("r1", PrefixTarget.of(P1), RouteField.MED), 15L))),
        is(true));
    assertThat(
        eval.evaluate(
            new SymbolicConstraint(
                ObservationPoint.bestRoute("r1", PrefixTarget.of(P1), RouteField.AS_PATH_LEN),
                ConstraintOp.EQ,
                ConstraintValue.relativeRef(
                    ObservationPoint.bestRoute("r1", PrefixTarget.of(P2), RouteField.AS_PATH_LEN),
                    0L))),
        is(true));
    // r2's overall best route for P1 is CONNECTED (Loopback0), so BGP-only AS_PATH_LEN is false.
    assertThat(
        eval.evaluate(
            new SymbolicConstraint(
                ObservationPoint.bestRoute("r2", PrefixTarget.of(P1), RouteField.PROTOCOL),
                ConstraintOp.EQ,
                ConstraintValue.ofProtocol(RoutingProtocol.CONNECTED))),
        is(true));
    assertThat(
        eval.evaluate(
            new SymbolicConstraint(
                ObservationPoint.bestRoute("r2", PrefixTarget.of(P1), RouteField.AS_PATH_LEN),
                ConstraintOp.EQ,
                ConstraintValue.ofLong(0L))),
        is(false));

    // Pointwise universal bundle semantics: P1 and P2 both present on r1, but only P1 has ECMP k=2.
    PrefixTarget both = PrefixTarget.bundle(ImmutableList.of(P1, P2));
    assertThat(
        eval.evaluate(
            new SymbolicConstraint(
                ObservationPoint.forwarding("r1", both, RouteField.PRESENT),
                ConstraintOp.EQ,
                ConstraintValue.ofBool(true))),
        is(true));
    assertThat(
        eval.evaluate(
            new SymbolicConstraint(
                ObservationPoint.forwarding("r1", both, RouteField.NEXT_HOP_COUNT),
                ConstraintOp.EQ,
                ConstraintValue.ofLong(2L))),
        is(false));

    // Strict absent-route semantics: ABSENT must NOT satisfy LOCAL_PREF NE 100 or NOT_CONTAINS.
    assertThat(
        eval.evaluate(
            new SymbolicConstraint(
                ObservationPoint.bestRoute("r1", PrefixTarget.of(ABSENT), RouteField.PRESENT),
                ConstraintOp.EQ,
                ConstraintValue.ofBool(false))),
        is(true));
    assertThat(
        eval.evaluate(
            new SymbolicConstraint(
                ObservationPoint.bestRoute("r1", PrefixTarget.of(ABSENT), RouteField.LOCAL_PREF),
                ConstraintOp.NE,
                ConstraintValue.ofLong(100L))),
        is(false));
    assertThat(
        eval.evaluate(
            new SymbolicConstraint(
                ObservationPoint.bestRoute("r1", PrefixTarget.of(ABSENT), RouteField.COMMUNITIES),
                ConstraintOp.NOT_CONTAINS,
                ConstraintValue.ofCommunity(COMM_GOLD))),
        is(false));
  }

  @Test
  public void testTriggerLocalizerGuardrailBundlingAndNegatedPredicates() throws IOException {
    // r2 shares a single prefix-list SHARED across P1 (permitted) and P2 (missing), exporting to
    // r1.
    String r1 =
        "interface GigabitEthernet0/0\n ip address 10.0.12.1 255.255.255.252\n!\n"
            + "router bgp 100\n bgp router-id 1.1.1.1\n neighbor 10.0.12.2 remote-as 200\n!\n";
    String r2 =
        "interface GigabitEthernet0/0\n ip address 10.0.12.2 255.255.255.252\n!\n"
            + "interface Loopback0\n ip address 192.0.2.1 255.255.255.0\n!\n"
            + "interface Loopback1\n ip address 198.51.100.1 255.255.255.0\n!\n"
            + "ip prefix-list SHARED permit 192.0.2.0/24\n"
            + "route-map OUT permit 10\n match ip address prefix-list SHARED\n!\n"
            + "router bgp 200\n bgp router-id 2.2.2.2\n"
            + " network 192.0.2.0 mask 255.255.255.0\n"
            + " network 198.51.100.0 mask 255.255.255.0\n"
            + " neighbor 10.0.12.1 remote-as 100\n neighbor 10.0.12.1 route-map OUT out\n!\n";

    SimulationSnapshot snap = simulate(r1, r2);
    PolicySliceInspector inspector = new PolicySliceInspector(snap);

    SpecPredicate p1Intact =
        new SpecPredicate(
            SpecPredicate.Type.REACHABILITY,
            "r1",
            P1,
            null,
            null,
            SpecPredicate.SourceLabel.INTACT);
    SpecPredicate p2Violated =
        new SpecPredicate(
            SpecPredicate.Type.REACHABILITY,
            "r1",
            P2,
            null,
            null,
            SpecPredicate.SourceLabel.BROKEN_REMOVED);

    // Intact-only input yields zero triggers.
    TriggerLocalizer.LocalizationResult intactOnly =
        TriggerLocalizer.localize(snap, inspector, ImmutableList.of(p1Intact));
    assertThat(intactOnly.isAllSatisfied(), is(true));
    assertThat(intactOnly.getTriggers(), empty());

    // Combined input localizes r1 for P2 and bundles P1 as a protected guardrail via SHARED.
    TriggerLocalizer.LocalizationResult loc =
        TriggerLocalizer.localize(snap, inspector, ImmutableList.of(p1Intact, p2Violated));
    assertThat(loc.getIntactSpecs(), contains(p1Intact));
    assertThat(loc.getViolatedSpecs(), contains(p2Violated));
    assertThat(loc.getTriggers().size(), equalTo(1));

    TriggerLocalizer.DeviceTrigger trigger = loc.getTriggers().get(0);
    assertThat(trigger.getDevice(), equalTo("r1"));
    assertThat(trigger.getRepairPrefixes(), contains(P2));
    assertThat(trigger.getProtectedPrefixes(), hasItem(P1));
    assertThat(trigger.getLocalGoals(), is(not(empty())));
  }

  @Test
  public void testReactiveMessengerFencingCacheCycleIsolationAndOccMerge() {
    MessageScope scope = MessageScope.ipv4Default(ImmutableList.of(PrefixTarget.of(P1)));
    SymbolicConstraint wantP1 =
        new SymbolicConstraint(
            ObservationPoint.bestRoute("r2", PrefixTarget.of(P1), RouteField.PRESENT),
            ConstraintOp.EQ,
            ConstraintValue.ofBool(true));

    // 1. Cycle isolation + subtree-cutoff cache-poisoning prevention.
    AtomicInteger invocations = new AtomicInteger(0);
    AtomicBoolean triggerCycleOnce = new AtomicBoolean(true);
    ReactiveMessenger messenger =
        new ReactiveMessenger(
            "b0",
            4,
            20,
            (query, m) -> {
              invocations.incrementAndGet();
              if (triggerCycleOnce.compareAndSet(true, false)) {
                // Reverse hop r2 -> r1 with tighter numeric constraint on same (vrf, P1):
                // device-prefix cycle detection must catch this immediately as CYCLE.
                SymbolicConstraint tighter =
                    new SymbolicConstraint(
                        ObservationPoint.bestRoute(
                            "r1", PrefixTarget.of(P1), RouteField.AS_PATH_LEN),
                        ConstraintOp.LE,
                        ConstraintValue.ofLong(2L));
                ReactiveQuery cyclic =
                    ReactiveQuery.request(
                        m.nextQueryId(),
                        query.getBranchId(),
                        "r2",
                        "r1",
                        query.getScope(),
                        ImmutableList.of(tighter),
                        query.getHopDepth() + 1);
                ReactiveReply cycReply = m.dispatch(cyclic);
                assertThat(cycReply.getStatus(), equalTo(ReplyStatus.UNKNOWN));
                assertThat(cycReply.getReason(), equalTo(FailureReason.CYCLE));
                assertThat(cycReply.isCacheable(), is(false));

                // Different prefix P2 back to r1 must NOT be treated as a false cycle.
                MessageScope p2Scope =
                    MessageScope.ipv4Default(ImmutableList.of(PrefixTarget.of(P2)));
                SymbolicConstraint wantP2 =
                    new SymbolicConstraint(
                        ObservationPoint.bestRoute("r1", PrefixTarget.of(P2), RouteField.PRESENT),
                        ConstraintOp.EQ,
                        ConstraintValue.ofBool(true));
                ReactiveReply p2Reply =
                    m.dispatch(
                        ReactiveQuery.request(
                            m.nextQueryId(),
                            query.getBranchId(),
                            "r2",
                            "r1",
                            p2Scope,
                            ImmutableList.of(wantP2),
                            query.getHopDepth() + 1));
                assertThat(p2Reply.getStatus(), equalTo(ReplyStatus.OBSERVED));
              }
              return ReactiveReply.observed(query, ImmutableList.of(wantP1));
            });

    // Stale branch fencing rejects mismatched branchId.
    ReactiveQuery stale =
        ReactiveQuery.request(
            "q_stale", "old_branch", "r1", "r2", scope, ImmutableList.of(wantP1), 0);
    ReactiveReply staleReply = messenger.dispatch(stale);
    assertThat(staleReply.getStatus(), equalTo(ReplyStatus.INVALID));
    assertThat(staleReply.getReason(), equalTo(FailureReason.STALE_BRANCH));

    // q1 runs handler (+ nested P2 query), hits inner CYCLE -> reply must NOT be cached.
    ReactiveQuery q1 =
        ReactiveQuery.request(
            messenger.nextQueryId(), "b0", "r1", "r2", scope, ImmutableList.of(wantP1), 0);
    ReactiveReply r1 = messenger.dispatch(q1);
    assertThat(r1.getStatus(), equalTo(ReplyStatus.OBSERVED));
    assertThat(messenger.getCycleCount(), equalTo(1));
    assertThat(messenger.hasUnresolvedCutoffs(), is(true));
    assertThat(invocations.get(), equalTo(2)); // q1 + nested P2

    // q2 runs cleanly without subtree cutoffs -> invokes handler once and caches clean reply.
    ReactiveQuery q2 =
        ReactiveQuery.request(
            messenger.nextQueryId(), "b0", "r1", "r2", scope, ImmutableList.of(wantP1), 1);
    ReactiveReply r2 = messenger.dispatch(q2);
    assertThat(r2.getStatus(), equalTo(ReplyStatus.OBSERVED));
    assertThat(messenger.getCacheHits(), equalTo(0));
    assertThat(invocations.get(), equalTo(3));

    // q3 with different queryId/hopDepth hits the clean cache without re-invoking handler.
    ReactiveQuery q3 =
        ReactiveQuery.request(
            messenger.nextQueryId(), "b0", "r1", "r2", scope, ImmutableList.of(wantP1), 2);
    ReactiveReply r3 = messenger.dispatch(q3);
    assertThat(r3.getStatus(), equalTo(ReplyStatus.OBSERVED));
    assertThat(r3.getQueryId(), equalTo(q3.getQueryId()));
    assertThat(messenger.getCacheHits(), equalTo(1));
    assertThat(invocations.get(), equalTo(3));

    // Depth cutoff returns UNKNOWN / DEPTH_LIMIT on uncached query.
    ReactiveQuery tooDeep =
        ReactiveQuery.request(
            messenger.nextQueryId(),
            "b0",
            "r1",
            "r3",
            scope,
            ImmutableList.of(
                new SymbolicConstraint(
                    ObservationPoint.bestRoute("r3", PrefixTarget.of(P1), RouteField.PRESENT),
                    ConstraintOp.EQ,
                    ConstraintValue.ofBool(true))),
            5);
    ReactiveReply deepReply = messenger.dispatch(tooDeep);
    assertThat(deepReply.getStatus(), equalTo(ReplyStatus.UNKNOWN));
    assertThat(deepReply.getReason(), equalTo(FailureReason.DEPTH_LIMIT));
    assertThat(messenger.getDepthCutoffs(), equalTo(1));

    // OFFER canonical key sanity check (including CANDIDATE_STATIC_ROUTE channel).
    OfferPayload offer =
        new OfferPayload(
            ChannelKind.CANDIDATE_STATIC_ROUTE,
            ImmutableList.of(),
            ImmutableMap.of(PrefixTarget.of(P1), RouteProfile.absent()),
            ImmutableList.of());
    ReactiveQuery offerQuery =
        ReactiveQuery.offer(
            messenger.nextQueryId(), "b0", "r2", "r1", scope, offer, ImmutableList.of(wantP1), 0);
    assertThat(offerQuery.getOfferPayload(), equalTo(offer));

    // 2. Optimistic Concurrency Control: Write-Write, delete-vs-mutate, multi-VRF, assumptions.
    StarLoomEdit prepZero =
        new StarLoomEdit(
            StarLoomEdit.Kind.SET_RM_ATTRIBUTE,
            "r1",
            "RM_OUT",
            ImmutableMap.of("seq", "20", "attribute", "asPathPrepend", "value", ""),
            "prepend 0");
    StarLoomEdit prepTwo =
        new StarLoomEdit(
            StarLoomEdit.Kind.SET_RM_ATTRIBUTE,
            "r1",
            "RM_OUT",
            ImmutableMap.of("seq", "20", "attribute", "asPathPrepend", "value", "100 100"),
            "prepend 2");
    StarLoomEdit delSeq20 =
        new StarLoomEdit(
            StarLoomEdit.Kind.DELETE_RM_CLAUSE,
            "r1",
            "RM_OUT",
            ImmutableMap.of("seq", "20"),
            "delete seq 20");
    Option optA =
        new Option(
            "t1",
            ImmutableList.of(
                new SymbolicConstraint(
                    ObservationPoint.bestRoute("r2", PrefixTarget.of(P1), RouteField.AS_PATH_LEN),
                    ConstraintOp.GE,
                    ConstraintValue.ofLong(4L))),
            ImmutableList.of(),
            ImmutableList.of(prepZero),
            ImmutableList.of(),
            ImmutableList.of("r1|route_map|RM_OUT"),
            ImmutableList.of());
    Option optConflict =
        new Option(
            "t2",
            ImmutableList.of(),
            ImmutableList.of(),
            ImmutableList.of(prepTwo),
            ImmutableList.of(),
            ImmutableList.of("r1|route_map|RM_OUT"),
            ImmutableList.of());
    Option optDeleteClause =
        new Option(
            "t_del",
            ImmutableList.of(),
            ImmutableList.of(),
            ImmutableList.of(delSeq20),
            ImmutableList.of(),
            ImmutableList.of("r1|route_map|RM_OUT"),
            ImmutableList.of());
    Option optReader =
        new Option(
            "t3",
            ImmutableList.of(),
            ImmutableList.of(),
            ImmutableList.of(),
            ImmutableList.of("r1|route_map|RM_OUT"),
            ImmutableList.of(),
            ImmutableList.of());
    Option optBadAssume =
        new Option(
            "t_assume",
            ImmutableList.of(
                new SymbolicConstraint(
                    ObservationPoint.bestRoute("r2", PrefixTarget.of(P1), RouteField.AS_PATH_LEN),
                    ConstraintOp.LE,
                    ConstraintValue.ofLong(2L))),
            ImmutableList.of(),
            ImmutableList.of(),
            ImmutableList.of(),
            ImmutableList.of(),
            ImmutableList.of());

    ReactiveMessenger.MergeResult ww =
        ReactiveMessenger.mergeOptions(ImmutableList.of(optA, optConflict));
    assertThat(ww.isCompatible(), is(false));
    assertThat(ww.getWriteWriteConflicts(), is(not(empty())));

    ReactiveMessenger.MergeResult delVsMut =
        ReactiveMessenger.mergeOptions(ImmutableList.of(optA, optDeleteClause));
    assertThat(delVsMut.isCompatible(), is(false));
    assertThat(delVsMut.getWriteWriteConflicts(), is(not(empty())));

    ReactiveMessenger.MergeResult assumeConflict =
        ReactiveMessenger.mergeOptions(ImmutableList.of(optA, optBadAssume));
    assertThat(assumeConflict.isCompatible(), is(false));
    assertThat(assumeConflict.getAssumptionConflicts(), is(not(empty())));

    ReactiveMessenger.MergeResult rw =
        ReactiveMessenger.mergeOptions(ImmutableList.of(optA, optReader));
    assertThat(rw.isCompatible(), is(true));
    assertThat(rw.hasReadWriteHazards(), is(true));
    assertThat(rw.getReadWriteHazards(), contains("r1|route_map|RM_OUT"));
    assertThat(rw.getMergedAssumes().size(), equalTo(1));

    // Multi-VRF peer policy attachments on distinct VRFs must NOT falsely collide.
    Option vrfA =
        new Option(
            "vrf_a",
            ImmutableList.of(),
            ImmutableList.of(),
            ImmutableList.of(
                new StarLoomEdit(
                    StarLoomEdit.Kind.ATTACH_PEER_POLICY,
                    "r1",
                    "RM_A",
                    ImmutableMap.of(
                        "vrf", "VRF_A", "peerDevice", "r2", "direction", "out", "routeMap", "RM_A"),
                    "attach RM_A")),
            ImmutableList.of(),
            ImmutableList.of("r1|bgp|VRF_A"),
            ImmutableList.of());
    Option vrfB =
        new Option(
            "vrf_b",
            ImmutableList.of(),
            ImmutableList.of(),
            ImmutableList.of(
                new StarLoomEdit(
                    StarLoomEdit.Kind.ATTACH_PEER_POLICY,
                    "r1",
                    "RM_B",
                    ImmutableMap.of(
                        "vrf", "VRF_B", "peerDevice", "r2", "direction", "out", "routeMap", "RM_B"),
                    "attach RM_B")),
            ImmutableList.of(),
            ImmutableList.of("r1|bgp|VRF_B"),
            ImmutableList.of());
    assertThat(
        ReactiveMessenger.mergeOptions(ImmutableList.of(vrfA, vrfB)).isCompatible(), is(true));
  }

  @Test
  public void testForwardingGraphIsolatesVrfsAndPreservesPermittedEcmpEgress() throws IOException {
    // 1. ECMP on r1 toward r2 (blocked by outgoing ACL) and r3 (permitted): r3 edge must survive!
    String r1 =
        "ip access-list extended BLOCK_P1\n"
            + " deny ip any 192.0.2.0 0.0.0.255\n"
            + " permit ip any any\n"
            + "!\n"
            + "interface GigabitEthernet0/0\n"
            + " ip address 10.0.12.1 255.255.255.252\n"
            + " ip access-group BLOCK_P1 out\n"
            + "!\n"
            + "interface GigabitEthernet0/1\n"
            + " ip address 10.0.13.1 255.255.255.252\n"
            + "!\n"
            + "ip vrf BLUE\n"
            + " rd 100:1\n"
            + "!\n"
            + "interface Loopback99\n"
            + " ip vrf forwarding BLUE\n"
            + " ip address 192.0.2.1 255.255.255.0\n"
            + "!\n"
            + "router bgp 100\n"
            + " bgp router-id 1.1.1.1\n"
            + " bgp bestpath as-path multipath-relax\n"
            + " neighbor 10.0.12.2 remote-as 200\n"
            + " neighbor 10.0.13.2 remote-as 300\n"
            + " maximum-paths 2\n"
            + "!\n";
    String r2 =
        "interface GigabitEthernet0/0\n ip address 10.0.12.2 255.255.255.252\n!\n"
            + "interface Loopback0\n ip address 192.0.2.1 255.255.255.0\n!\n"
            + "router bgp 200\n bgp router-id 2.2.2.2\n"
            + " network 192.0.2.0 mask 255.255.255.0\n neighbor 10.0.12.1 remote-as 100\n!\n";
    String r3 =
        "interface GigabitEthernet0/0\n ip address 10.0.13.2 255.255.255.252\n!\n"
            + "interface Loopback0\n ip address 192.0.2.1 255.255.255.0\n!\n"
            + "router bgp 300\n bgp router-id 3.3.3.3\n"
            + " network 192.0.2.0 mask 255.255.255.0\n neighbor 10.0.13.1 remote-as 100\n!\n";

    SimulationSnapshot snap = simulate(r1, r2, r3);
    // Default VRF: r1 still reaches P1 via r3 only (r2 blocked by Gi0/0 outgoing ACL).
    ForwardingGraph defaultGraph = snap.getForwardingGraphs("default").get(P1);
    assertThat(defaultGraph.getForwardedTargets("r1"), contains("r3"));
    assertThat(defaultGraph.getReachableNodes(), hasItem("r1"));
    // BLUE VRF: r1 accepts P1 locally on Loopback99 without colliding with default VRF graph.
    ForwardingGraph blueGraph = snap.getForwardingGraphs("BLUE").get(P1);
    assertThat(blueGraph.getReachableNodes(), contains("r1"));
    assertThat(blueGraph.getForwardedTargets("r1"), empty());
    // Scoped DATA_PLANE_PERMITTED distinguishes blocked Gi0/0 (r2) from permitted Gi0/1 (r3).
    ConstraintEvaluator eval = new ConstraintEvaluator(snap);
    assertThat(
        eval.evaluate(
            new SymbolicConstraint(
                ObservationPoint.forwardingScoped(
                    "r1",
                    PrefixTarget.of(P1),
                    RouteField.DATA_PLANE_PERMITTED,
                    "GigabitEthernet0/0"),
                ConstraintOp.EQ,
                ConstraintValue.ofBool(false))),
        is(true));
    assertThat(
        eval.evaluate(
            new SymbolicConstraint(
                ObservationPoint.forwardingScoped(
                    "r1", PrefixTarget.of(P1), RouteField.DATA_PLANE_PERMITTED, "r2"),
                ConstraintOp.EQ,
                ConstraintValue.ofBool(false))),
        is(true));
    assertThat(
        eval.evaluate(
            new SymbolicConstraint(
                ObservationPoint.forwardingScoped(
                    "r1", PrefixTarget.of(P1), RouteField.DATA_PLANE_PERMITTED, "r3"),
                ConstraintOp.EQ,
                ConstraintValue.ofBool(true))),
        is(true));
    // Unknown device must never vacuously satisfy PRESENT == false.
    assertThat(
        eval.evaluate(
            new SymbolicConstraint(
                ObservationPoint.forwarding("nonexistent", PrefixTarget.of(P1), RouteField.PRESENT),
                ConstraintOp.EQ,
                ConstraintValue.ofBool(false))),
        is(false));
  }

  @Test
  public void testPropertyAgnosticIntentsAndIsolationNegatedLoadBalancingConsistency()
      throws IOException {
    // r1 has eBGP route for P1 (AD 20, no gold community), no route for P2, and static route for
    // P2 in VRF BLUE (AD 1, tag 42).
    String r1 =
        "ip vrf BLUE\n rd 100:1\n!\n"
            + "interface GigabitEthernet0/0\n ip address 10.0.12.1 255.255.255.252\n!\n"
            + "interface Loopback10\n ip vrf forwarding BLUE\n"
            + " ip address 10.99.0.1 255.255.255.0\n!\n"
            + "ip route vrf BLUE 198.51.100.0 255.255.255.0 Null0 tag 42\n"
            + "router bgp 100\n bgp router-id 1.1.1.1\n neighbor 10.0.12.2 remote-as 200\n!\n";
    String r2 =
        "interface GigabitEthernet0/0\n ip address 10.0.12.2 255.255.255.252\n!\n"
            + "interface Loopback0\n ip address 192.0.2.1 255.255.255.0\n!\n"
            + "router bgp 200\n bgp router-id 2.2.2.2\n"
            + " network 192.0.2.0 mask 255.255.255.0\n neighbor 10.0.12.1 remote-as 100\n!\n";

    SimulationSnapshot snap = simulate(r1, r2);
    PolicySliceInspector inspector = new PolicySliceInspector(snap);
    ConstraintEvaluator eval = new ConstraintEvaluator(snap);

    // 1. Control-plane intents across multiple VRFs (beyond Cornetto's 4 forwarding predicates).
    NetworkIntent wantGoldCommunity =
        NetworkIntent.ofConstraints(
            "bgp_gold_p1",
            "bgp_policy",
            "r1",
            PrefixTarget.of(P1),
            ImmutableList.of(
                new SymbolicConstraint(
                    ObservationPoint.bestRoute("r1", PrefixTarget.of(P1), RouteField.COMMUNITIES),
                    ConstraintOp.CONTAINS,
                    ConstraintValue.ofCommunity(COMM_GOLD))));
    NetworkIntent blueStaticTagIntact =
        NetworkIntent.ofConstraints(
            "blue_static_tag",
            "static_policy",
            "r1",
            "BLUE",
            PrefixTarget.of(P2),
            ImmutableList.of(
                new SymbolicConstraint(
                    ObservationPoint.bestRoute(
                        "BLUE", "r1", PrefixTarget.of(P2), RouteField.ADMIN_DISTANCE),
                    ConstraintOp.EQ,
                    ConstraintValue.ofLong(1L)),
                new SymbolicConstraint(
                    ObservationPoint.bestRoute("BLUE", "r1", PrefixTarget.of(P2), RouteField.TAG),
                    ConstraintOp.EQ,
                    ConstraintValue.ofLong(42L))));

    // 2. ISOLATION (satisfied on P2 in default VRF) & negated LOAD_BALANCING (satisfied when P2 is
    // absent) must BOTH evaluate to true without goal contradiction.
    NetworkIntent isolationP2 =
        NetworkIntent.fromSpecPredicate(
            new SpecPredicate(
                SpecPredicate.Type.ISOLATION,
                "r1",
                P2,
                null,
                null,
                SpecPredicate.SourceLabel.INTACT));
    NetworkIntent negatedLbP2 =
        NetworkIntent.fromSpecPredicate(
            new SpecPredicate(
                SpecPredicate.Type.LOAD_BALANCING,
                "r1",
                P2,
                null,
                2,
                SpecPredicate.SourceLabel.BROKEN_ADDED));

    assertThat(eval.evaluateIntent(wantGoldCommunity), is(false));
    assertThat(eval.evaluateIntent(blueStaticTagIntact), is(true));
    assertThat(eval.evaluateIntent(isolationP2), is(true));
    assertThat(eval.evaluateIntent(negatedLbP2), is(true));

    TriggerLocalizer.LocalizationResult loc =
        TriggerLocalizer.localizeIntents(
            snap,
            inspector,
            ImmutableList.of(wantGoldCommunity, blueStaticTagIntact, isolationP2, negatedLbP2));
    assertThat(loc.getViolatedIntents(), contains(wantGoldCommunity));
    assertThat(loc.getIntactIntents().size(), equalTo(3));
    assertThat(loc.getTriggers().size(), equalTo(1));
    assertThat(loc.getTriggers().get(0).getVrf(), equalTo("default"));
    assertThat(loc.getTriggers().get(0).getRepairPrefixes(), contains(P1));
  }
}
