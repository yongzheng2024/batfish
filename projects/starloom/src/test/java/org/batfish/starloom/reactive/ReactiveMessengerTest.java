package org.batfish.starloom.reactive;

import static org.batfish.starloom.reactive.MessageFixtures.BOTH;
import static org.batfish.starloom.reactive.MessageFixtures.BRANCH;
import static org.batfish.starloom.reactive.MessageFixtures.P;
import static org.batfish.starloom.reactive.MessageFixtures.Q;
import static org.batfish.starloom.reactive.MessageFixtures.R;
import static org.batfish.starloom.reactive.MessageFixtures.R1;
import static org.batfish.starloom.reactive.MessageFixtures.R2;
import static org.batfish.starloom.reactive.MessageFixtures.R3;
import static org.batfish.starloom.reactive.MessageFixtures.edit;
import static org.batfish.starloom.reactive.MessageFixtures.edits;
import static org.batfish.starloom.reactive.MessageFixtures.offer;
import static org.batfish.starloom.reactive.MessageFixtures.request;
import static org.hamcrest.Matchers.contains;
import static org.hamcrest.Matchers.empty;
import static org.hamcrest.Matchers.equalTo;
import static org.hamcrest.Matchers.is;
import static org.hamcrest.Matchers.not;
import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertThat;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableMap;
import java.util.EnumSet;
import java.util.concurrent.atomic.AtomicBoolean;
import java.util.concurrent.atomic.AtomicInteger;
import org.batfish.datamodel.Prefix;
import org.batfish.starloom.model.PrefixTarget;
import org.batfish.starloom.model.ReactiveMessage.ChannelKind;
import org.batfish.starloom.model.ReactiveMessage.FailureReason;
import org.batfish.starloom.model.ReactiveMessage.MessageScope;
import org.batfish.starloom.model.ReactiveMessage.OfferPayload;
import org.batfish.starloom.model.ReactiveMessage.Option;
import org.batfish.starloom.model.ReactiveMessage.QueryMode;
import org.batfish.starloom.model.ReactiveMessage.ReactiveQuery;
import org.batfish.starloom.model.ReactiveMessage.ReactiveReply;
import org.batfish.starloom.model.ReactiveMessage.ReplyStatus;
import org.batfish.starloom.model.ReactiveMessage.RouteProfile;
import org.batfish.starloom.model.StarLoomEdit;
import org.batfish.starloom.model.StarLoomEdit.Kind;
import org.batfish.starloom.model.SymbolicConstraint;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintOp;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintValue;
import org.batfish.starloom.model.SymbolicConstraint.ObservationPoint;
import org.batfish.starloom.model.SymbolicConstraint.RouteField;
import org.junit.Test;

/** Dispatch, cycle detection, reply fencing and cutoff propagation. */
public final class ReactiveMessengerTest {
  private static final Prefix P1 = Prefix.parse("192.0.2.0/24");
  private static final Prefix P2 = Prefix.parse("198.51.100.0/24");

  private static ReactiveReply observed(ReactiveQuery q) {
    return ReactiveReply.observed(q, q.getProve());
  }

  @Test
  public void testActiveConsumerEvaluatesCandidateOffer() {
    // r2 is solving r1's demand. Inspecting a supply profile from r3 at r2 makes no recursive
    // demand on r2. Replaying the very same active offer, however, would recurse forever.
    ReactiveMessenger m =
        new ReactiveMessenger(
            BRANCH,
            4,
            8,
            (q, bus) -> {
              if (q.getMode() == QueryMode.REQUEST) {
                assertEquals(
                    ReplyStatus.OBSERVED,
                    bus.dispatch(offer(bus.nextQueryId(), R3, R2, 1)).getStatus());
              } else {
                assertEquals(
                    FailureReason.CYCLE,
                    bus.dispatch(offer(bus.nextQueryId(), R3, R2, 2)).getReason());
              }
              return observed(q);
            });
    m.dispatch(request("root", R1, R2, P, 0));
    assertEquals(2, m.getTotalDispatched());
    assertEquals(1, m.getCycleCount());
  }

  @Test
  public void testThreeRouterCycleUsesAllMembersAndTaintsAncestors() {
    PrefixTarget pec =
        PrefixTarget.pec("q-and-r", ImmutableList.of(Q.getRepresentative(), R.getRepresentative()));
    AtomicInteger roots = new AtomicInteger();
    ReactiveMessenger m =
        new ReactiveMessenger(
            BRANCH,
            4,
            10,
            (q, bus) -> {
              if (q.getTo().equals(R2)) {
                roots.incrementAndGet();
                bus.dispatch(request(bus.nextQueryId(), R2, R3, pec, 1));
              } else if (q.getTo().equals(R3)) {
                assertEquals(
                    FailureReason.CYCLE,
                    bus.dispatch(request(bus.nextQueryId(), R3, R1, Q, 2)).getReason());
                assertEquals(
                    ReplyStatus.OBSERVED,
                    bus.dispatch(request(bus.nextQueryId(), R3, R1, R, 2)).getStatus());
              }
              return observed(q);
            });
    m.dispatch(request("one", R1, R2, BOTH, 0));
    m.dispatch(request("two", R1, R2, BOTH, 0));
    assertEquals(2, roots.get());
    assertEquals(2, m.getCycleCount());
    assertEquals(1, m.getCacheHits()); // Only the disjoint r3 -> r1 leaf is reusable.
  }

  @Test
  public void testDiamondReusesOnlySharedOutgoingQuery() {
    AtomicInteger leafCalls = new AtomicInteger();
    ReactiveMessenger m =
        new ReactiveMessenger(
            BRANCH,
            6,
            12,
            (q, bus) -> {
              int next = q.getHopDepth() + 1;
              String to = q.getTo();
              if ("fork".equals(to)) {
                for (String arm : ImmutableList.of("left", "right")) {
                  bus.dispatch(request(bus.nextQueryId(), to, arm, P, next));
                }
              } else if ("left".equals(to) || "right".equals(to)) {
                bus.dispatch(request(bus.nextQueryId(), to, "join", P, next));
              } else if ("join".equals(to)) {
                ReactiveQuery leaf = request(bus.nextQueryId(), to, "leaf", P, next);
                ReactiveReply reply = bus.dispatch(leaf);
                assertEquals(leaf.getQueryId(), reply.getQueryId());
                assertEquals("leaf", reply.getFrom());
                assertEquals("join", reply.getTo());
              } else {
                leafCalls.incrementAndGet();
              }
              return observed(q);
            });
    m.dispatch(request("root", R1, "fork", P, 0));
    assertEquals(6, m.getTotalDispatched());
    assertEquals(1, leafCalls.get());
    assertEquals(1, m.getCacheHits());
    assertFalse(m.hasUnresolvedCutoffs());
  }

  @Test
  public void testDepthCutoffDoesNotCacheAncestor() {
    ReactiveMessenger m =
        new ReactiveMessenger(
            BRANCH,
            2,
            8,
            (q, bus) -> {
              if (q.getTo().equals(R2)) {
                ReactiveReply child =
                    bus.dispatch(request(bus.nextQueryId(), R2, R3, P, q.getHopDepth() + 1));
                if (q.getHopDepth() == 2) {
                  assertEquals(FailureReason.DEPTH_LIMIT, child.getReason());
                } else {
                  assertEquals(ReplyStatus.OBSERVED, child.getStatus());
                }
              }
              return observed(q);
            });
    m.dispatch(request("deep", R1, R2, P, 2));
    m.dispatch(request("shallow", R1, R2, P, 0));
    m.dispatch(request("again", R1, R2, P, 0));
    assertEquals(3, m.getTotalDispatched());
    assertEquals(1, m.getCacheHits());
  }

  @Test
  public void testBudgetCutoffDoesNotCacheAncestor() {
    ReactiveMessenger m =
        new ReactiveMessenger(
            BRANCH,
            4,
            1,
            (q, bus) -> {
              assertEquals(
                  FailureReason.BUDGET_EXCEEDED,
                  bus.dispatch(request(bus.nextQueryId(), R2, R3, P, 1)).getReason());
              return observed(q);
            });
    assertEquals(ReplyStatus.OBSERVED, m.dispatch(request("first", R1, R2, P, 0)).getStatus());
    assertEquals(
        FailureReason.BUDGET_EXCEEDED, m.dispatch(request("retry", R1, R2, P, 0)).getReason());
    assertEquals(2, m.getBudgetCutoffs());
    assertEquals(0, m.getCacheHits());
  }

  private static void checkFencing(String id, String branch, String sender, String recipient) {
    ReactiveMessenger m =
        new ReactiveMessenger(
            BRANCH,
            1,
            2,
            (q, bus) ->
                new ReactiveReply(
                    id,
                    branch,
                    sender,
                    recipient,
                    ReplyStatus.OBSERVED,
                    null,
                    observed(q).getOptions()));
    ReactiveQuery query = request("id", R1, R2, P, 0);
    assertEquals(ReplyStatus.INVALID, m.dispatch(query).getStatus());
    assertEquals(ReplyStatus.INVALID, m.dispatch(query).getStatus());
    assertEquals(0, m.getCacheHits());
  }

  @Test
  public void testExactOfferRecursion() {
    ReactiveMessenger m =
        new ReactiveMessenger(
            BRANCH,
            3,
            4,
            (q, bus) -> {
              ReactiveReply replay = bus.dispatch(offer(bus.nextQueryId(), R3, R1, 1));
              assertEquals(FailureReason.CYCLE, replay.getReason());
              return observed(q);
            });
    m.dispatch(offer("root", R3, R1, 0));
    assertEquals(1, m.getTotalDispatched());
  }

  @Test
  public void testFencedQueryAfterBudgetExhaustion() {
    ReactiveMessenger m = new ReactiveMessenger(BRANCH, 1, 1, (q, bus) -> observed(q));
    ReactiveQuery live = request("live", R1, R2, P, 0);
    m.dispatch(live);
    ReactiveQuery stale =
        ReactiveQuery.request("stale", "old", R1, R2, live.getScope(), live.getProve(), 0);
    assertEquals(FailureReason.STALE_BRANCH, m.dispatch(stale).getReason());
    assertEquals(ReplyStatus.OBSERVED, m.dispatch(live).getStatus());
    assertEquals(1, m.getCacheHits());
    assertEquals(0, m.getBudgetCutoffs());
  }

  @Test
  public void testRemoteCutoffDoesNotCacheAncestor() {
    // A remote handler can report a cutoff without consuming the local dispatcher's budget.
    EnumSet<FailureReason> stale = EnumSet.noneOf(FailureReason.class);
    for (FailureReason reason :
        ImmutableList.of(
            FailureReason.CYCLE, FailureReason.DEPTH_LIMIT, FailureReason.BUDGET_EXCEEDED)) {
      AtomicInteger attempts = new AtomicInteger();
      ReactiveMessenger m =
          new ReactiveMessenger(
              BRANCH,
              5,
              10,
              (q, bus) -> {
                if (R3.equals(q.getTo()) && attempts.incrementAndGet() == 1) {
                  return ReactiveReply.unknown(q, reason);
                }
                if (R2.equals(q.getTo())) {
                  ReactiveReply child = bus.dispatch(request(bus.nextQueryId(), R2, R3, P, 1));
                  if (child.getStatus() == ReplyStatus.UNKNOWN) {
                    // A local edit is still a viable alternative to the incomplete provider search.
                    return ReactiveReply.conditional(
                        q,
                        ImmutableList.of(
                            edits(
                                edit(
                                    Kind.ADD_STATIC_ROUTE,
                                    "rib",
                                    "prefix",
                                    P.getRepresentative().toString(),
                                    "nextHopIp",
                                    "10.0.12.2"))));
                  }
                }
                return observed(q);
              });
      assertEquals(ReplyStatus.CONDITIONAL, m.dispatch(request("first", R1, R2, P, 0)).getStatus());
      if (m.dispatch(request("retry", R1, R2, P, 0)).getStatus() != ReplyStatus.OBSERVED) {
        stale.add(reason);
      }
    }
    assertThat(stale, empty());
  }

  @Test
  public void testReplyEpochAndIdFencing() {
    checkFencing("old-id", BRANCH, R2, R1);
    checkFencing("id", "old-branch", R2, R1);
  }

  @Test
  public void testReplySenderFencing() {
    checkFencing("id", BRANCH, R3, R1);
  }

  @Test
  public void testReplyRecipientFencing() {
    checkFencing("id", BRANCH, R2, R3);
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
}
