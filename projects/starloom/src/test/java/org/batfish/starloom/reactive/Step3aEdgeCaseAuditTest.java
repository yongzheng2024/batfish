package org.batfish.starloom.reactive;

import static org.batfish.starloom.model.SymbolicConstraint.ConstraintOp.CONTAINS;
import static org.batfish.starloom.model.SymbolicConstraint.ConstraintOp.CONTAINS_ALL;
import static org.batfish.starloom.model.SymbolicConstraint.ConstraintOp.DISJOINT_FROM;
import static org.batfish.starloom.model.SymbolicConstraint.ConstraintOp.EQ;
import static org.batfish.starloom.model.SymbolicConstraint.ConstraintOp.GE;
import static org.batfish.starloom.model.SymbolicConstraint.ConstraintOp.GT;
import static org.batfish.starloom.model.SymbolicConstraint.ConstraintOp.LE;
import static org.batfish.starloom.model.SymbolicConstraint.ConstraintOp.LT;
import static org.batfish.starloom.model.SymbolicConstraint.ConstraintOp.NE;
import static org.batfish.starloom.model.SymbolicConstraint.ConstraintOp.NOT_CONTAINS;
import static org.batfish.starloom.model.SymbolicConstraint.ConstraintValue.ofBool;
import static org.batfish.starloom.model.SymbolicConstraint.ConstraintValue.ofLong;
import static org.batfish.starloom.model.SymbolicConstraint.ObservationPoint.bestRoute;
import static org.batfish.starloom.model.SymbolicConstraint.ObservationPoint.forwarding;
import static org.batfish.starloom.model.SymbolicConstraint.ObservationPoint.forwardingScoped;
import static org.hamcrest.Matchers.contains;
import static org.hamcrest.Matchers.containsInAnyOrder;
import static org.hamcrest.Matchers.empty;
import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertNull;
import static org.junit.Assert.assertThat;
import static org.junit.Assert.assertTrue;
import static org.junit.Assert.fail;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableMap;
import com.google.common.collect.ImmutableSet;
import java.io.IOException;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.util.Arrays;
import java.util.EnumSet;
import java.util.concurrent.atomic.AtomicInteger;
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
import org.batfish.starloom.model.ReactiveMessage.QueryMode;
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
import org.batfish.starloom.reactive.ReactiveMessenger.MergeResult;
import org.batfish.starloom.reactive.TriggerLocalizer.DeviceTrigger;
import org.batfish.starloom.reactive.TriggerLocalizer.LocalizationResult;
import org.batfish.starloom.sim.BatfishSimulationAdapter;
import org.batfish.starloom.sim.BatfishSimulationAdapter.SimulationSnapshot;
import org.batfish.starloom.sim.PolicySliceInspector;
import org.junit.BeforeClass;
import org.junit.ClassRule;
import org.junit.Test;
import org.junit.rules.TemporaryFolder;

/** Protocol, merge, and multi-VRF regression tests for the Step 3a reactive engine. */
public class Step3aEdgeCaseAuditTest {
  private static final String A = "VRF_A";
  private static final String B = "VRF_B";
  private static final String DEFAULT = "default";
  private static final String R1 = "r1";
  private static final String R2 = "r2";
  private static final String R3 = "r3";
  private static final PrefixTarget P = PrefixTarget.of(Prefix.parse("192.0.2.1/32"));
  private static final PrefixTarget Q = PrefixTarget.of(Prefix.parse("192.0.2.2/32"));
  private static final PrefixTarget R = PrefixTarget.of(Prefix.parse("192.0.2.3/32"));
  private static final PrefixTarget MISSING = PrefixTarget.of(Prefix.parse("198.51.100.1/32"));
  private static final PrefixTarget BOTH =
      PrefixTarget.bundle(ImmutableList.of(P.getRepresentative(), Q.getRepresentative()));
  private static final String BRANCH = "snapshot-7";

  private static SymbolicConstraint eq(ObservationPoint lhs, ConstraintValue rhs) {
    return new SymbolicConstraint(lhs, EQ, rhs);
  }

  private static ReactiveQuery request(
      String id, String from, String to, PrefixTarget target, int depth) {
    return ReactiveQuery.request(
        id,
        BRANCH,
        from,
        to,
        MessageScope.ipv4Default(ImmutableList.of(target)),
        ImmutableList.of(eq(bestRoute(to, target, RouteField.PRESENT), ofBool(true))),
        depth);
  }

  private static ReactiveReply observed(ReactiveQuery q) {
    return ReactiveReply.observed(q, q.getProve());
  }

  private static ReactiveQuery offer(String id, String provider, String consumer, int depth) {
    RouteProfile route =
        new RouteProfile(
            true,
            RoutingProtocol.BGP,
            1L,
            100L,
            0L,
            0L,
            20L,
            0L,
            ImmutableSet.of(),
            Ip.parse("10.0.0.1"),
            false,
            "bgp");
    OfferPayload payload =
        new OfferPayload(
            ChannelKind.CANDIDATE_EBGP_PEER,
            ImmutableList.of(),
            ImmutableMap.of(P, route),
            ImmutableList.of());
    return ReactiveQuery.offer(
        id,
        BRANCH,
        provider,
        consumer,
        MessageScope.ipv4Default(ImmutableList.of(P)),
        payload,
        ImmutableList.of(eq(bestRoute(consumer, P, RouteField.PRESENT), ofBool(true))),
        depth);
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

  private static StarLoomEdit editOn(String device, Kind kind, String object, String... pairs) {
    ImmutableMap.Builder<String, String> params = ImmutableMap.builder();
    for (int i = 0; i < pairs.length; i += 2) {
      params.put(pairs[i], pairs[i + 1]);
    }
    return new StarLoomEdit(kind, device, object, params.build(), kind + " " + object);
  }

  private static StarLoomEdit edit(Kind kind, String object, String... pairs) {
    return editOn(R1, kind, object, pairs);
  }

  private static Option edits(StarLoomEdit... edits) {
    return new Option(
        "candidate",
        ImmutableList.of(),
        ImmutableList.of(),
        Arrays.asList(edits),
        ImmutableSet.of(),
        ImmutableSet.of(),
        ImmutableList.of());
  }

  private static MergeResult merge(StarLoomEdit left, StarLoomEdit right) {
    return ReactiveMessenger.mergeOptions(ImmutableList.of(edits(left), edits(right)));
  }

  private static void checkWrites(boolean compatible, StarLoomEdit left, StarLoomEdit right) {
    for (MergeResult result : ImmutableList.of(merge(left, right), merge(right, left))) {
      String context = left.canonicalKey() + " and " + right.canonicalKey();
      assertEquals(context, compatible, result.isCompatible());
      assertEquals(context, compatible, result.getWriteWriteConflicts().isEmpty());
    }
  }

  @Test
  public void testBidirectionalPeerCreation() {
    StarLoomEdit ebgp = edit(Kind.ADD_EBGP_PEER, R2, "peerDevice", R2);
    StarLoomEdit ibgp = edit(Kind.ADD_IBGP_PEER, R2, "peerDevice", R2);
    for (StarLoomEdit local : ImmutableList.of(ebgp, ibgp)) {
      StarLoomEdit reverse = editOn(R2, local.getKind(), R1, "peerDevice", R1);
      checkWrites(true, local, reverse);
      assertEquals(1, merge(local, reverse).getMergedEdits().size());
    }
    checkWrites(false, ebgp, editOn(R2, Kind.ADD_IBGP_PEER, R1, "peerDevice", R1));
    checkWrites(true, ibgp, edit(Kind.ADD_IBGP_PEER, R3, "peerDevice", R3));
  }

  @Test
  public void testOriginationAndObjectCreation() {
    for (Kind kind : ImmutableList.of(Kind.CREATE_ACL, Kind.CREATE_ROUTE_MAP)) {
      // These two appliers take only a name. Duplicate creates are the same operation.
      StarLoomEdit create = edit(kind, "shared");
      assertEquals(1, merge(create, edit(kind, "shared")).getMergedEdits().size());
      checkWrites(true, create, edit(kind, "other"));
    }
    for (Kind kind : ImmutableList.of(Kind.CREATE_PREFIX_LIST, Kind.CREATE_COMMUNITY_LIST)) {
      String key = kind == Kind.CREATE_PREFIX_LIST ? "prefixes" : "communities";
      String value = kind == Kind.CREATE_PREFIX_LIST ? "192.0.2.1/32" : "65000:1";
      checkWrites(
          false,
          edit(kind, "shared", key, value, "action", "PERMIT"),
          edit(kind, "shared", key, value, "action", "DENY"));
    }
    StarLoomEdit net = edit(Kind.ADD_BGP_NETWORK, "bgp", "prefix", "192.0.2.1/32");
    assertEquals(1, merge(net, net).getMergedEdits().size());
    checkWrites(true, net, edit(Kind.ADD_BGP_NETWORK, "bgp", "prefix", "192.0.2.2/32"));
  }

  @Test
  public void testStaticRouteSelectors() {
    String p = P.getRepresentative().toString();
    StarLoomEdit add =
        edit(
            Kind.ADD_STATIC_ROUTE,
            "rib",
            "prefix",
            p,
            "vrf",
            A,
            "nextHopIp",
            "10.0.0.2",
            "nextHopInterface",
            "Gi0/0");
    checkWrites(
        false,
        add,
        edit(
            Kind.DELETE_STATIC_ROUTE,
            "rib",
            "prefix",
            p,
            "vrf",
            A,
            "nextHopIp",
            "10.0.0.2",
            "nextHopInterface",
            "Gi0/0"));
    checkWrites(true, add, edit(Kind.DELETE_STATIC_ROUTE, "rib", "prefix", p, "vrf", B));
    checkWrites(
        true,
        add,
        edit(Kind.DELETE_STATIC_ROUTE, "rib", "prefix", p, "vrf", A, "nextHopIp", "10.0.0.3"));
    checkWrites(false, add, edit(Kind.DELETE_STATIC_ROUTE, "rib", "prefix", p, "vrf", A));
    checkWrites(
        false,
        add,
        edit(Kind.DELETE_STATIC_ROUTE, "rib", "prefix", p, "vrf", A, "nextHopInterface", "Gi0/0"));
  }

  @Test
  public void testStaticDeleteAdminFilter() {
    String p = P.getRepresentative().toString();
    StarLoomEdit add =
        edit(Kind.ADD_STATIC_ROUTE, "rib", "prefix", p, "nextHopIp", "10.0.0.2", "admin", "5");
    checkWrites(
        true,
        add,
        edit(Kind.DELETE_STATIC_ROUTE, "rib", "prefix", p, "nextHopIp", "10.0.0.2", "admin", "9"));
  }

  @Test
  public void testIgpFieldsAndLevels() {
    StarLoomEdit cost = edit(Kind.SET_OSPF_COST, "Gi0/0", "cost", "7");
    StarLoomEdit passive = edit(Kind.SET_OSPF_PASSIVE, "Gi0/0", "passive", "false");
    checkWrites(true, cost, passive);
    checkWrites(false, cost, edit(Kind.SET_OSPF_COST, "Gi0/0", "cost", "9"));
    checkWrites(false, passive, edit(Kind.SET_OSPF_PASSIVE, "Gi0/0", "passive", "true"));
    StarLoomEdit l1 = edit(Kind.SET_ISIS_METRIC, "Gi0/0", "level", "l1", "metric", "7");
    checkWrites(true, l1, edit(Kind.SET_ISIS_METRIC, "Gi0/0", "level", "l2", "metric", "9"));
    checkWrites(false, l1, edit(Kind.SET_ISIS_METRIC, "Gi0/0", "metric", "9"));
  }

  private static StarLoomEdit attachPeer(String vrf, String map) {
    return edit(
        Kind.ATTACH_PEER_POLICY,
        map,
        "peerDevice",
        R2,
        "vrf",
        vrf,
        "direction",
        "in",
        "routeMap",
        map);
  }

  @Test
  public void testPeerPolicySlots() {
    StarLoomEdit attach = attachPeer(A, "MAP1");
    checkWrites(true, attach, attachPeer(B, "MAP2"));
    checkWrites(false, attach, attachPeer(A, "MAP2"));
    checkWrites(
        false,
        attach,
        edit(Kind.DETACH_PEER_POLICY, "peer", "vrf", A, "peerDevice", R2, "direction", "in"));
  }

  @Test
  public void testPeerPolicyDirectionAliases() {
    checkWrites(
        false,
        attachPeer(A, "MAP1"),
        edit(Kind.DETACH_PEER_POLICY, "peer", "vrf", A, "peerDevice", R2, "direction", "import"));
  }

  @Test
  public void testInterfaceAclDirectionSlots() {
    StarLoomEdit attach =
        edit(Kind.ATTACH_INTERFACE_ACL, "Gi0/0", "direction", "in", "aclName", "FILTER");
    checkWrites(true, attach, edit(Kind.DETACH_INTERFACE_ACL, "Gi0/0", "direction", "out"));
    checkWrites(false, attach, edit(Kind.DETACH_INTERFACE_ACL, "Gi0/0", "direction", "in"));
    checkWrites(false, attach, edit(Kind.DETACH_INTERFACE_ACL, "Gi0/0", "direction", "incoming"));
  }

  @Test
  public void testPrefixEntryMatchRanges() {
    StarLoomEdit permit =
        edit(
            Kind.ADD_PREFIX_LIST_ENTRY,
            "PL",
            "prefix",
            "192.0.2.0/24",
            "ge",
            "27",
            "le",
            "29",
            "action",
            "PERMIT");
    checkWrites(
        true,
        permit,
        edit(
            Kind.ADD_PREFIX_LIST_ENTRY,
            "PL",
            "prefix",
            "192.0.2.0/24",
            "ge",
            "30",
            "le",
            "32",
            "action",
            "DENY"));
    checkWrites(
        false,
        permit,
        edit(
            Kind.ADD_PREFIX_LIST_ENTRY,
            "PL",
            "prefix",
            "192.0.2.0/24",
            "ge",
            "27",
            "le",
            "29",
            "action",
            "DENY"));
  }

  @Test
  public void testEquivalentPrefixEntryRanges() {
    // With ge and no le, the IOS upper bound is 32.
    checkWrites(
        false,
        edit(
            Kind.ADD_PREFIX_LIST_ENTRY,
            "PL",
            "prefix",
            "192.0.2.0/24",
            "ge",
            "27",
            "action",
            "PERMIT"),
        edit(
            Kind.ADD_PREFIX_LIST_ENTRY,
            "PL",
            "prefix",
            "192.0.2.0/24",
            "ge",
            "27",
            "le",
            "32",
            "action",
            "DENY"));
  }

  @Test
  public void testCommunityEntryMatchIdentity() {
    StarLoomEdit permit =
        edit(Kind.ADD_COMMUNITY_LIST_ENTRY, "CL", "communities", "65000:1", "action", "PERMIT");
    checkWrites(
        false,
        permit,
        edit(Kind.ADD_COMMUNITY_LIST_ENTRY, "CL", "communities", "65000:1", "action", "DENY"));
    checkWrites(
        true,
        permit,
        edit(Kind.ADD_COMMUNITY_LIST_ENTRY, "CL", "communities", "65000:2", "action", "PERMIT"));
  }

  @Test
  public void testRouteMapClauseDeletion() {
    StarLoomEdit delete = edit(Kind.DELETE_RM_CLAUSE, "RM", "seq", "10");
    for (StarLoomEdit other :
        ImmutableList.of(
            edit(Kind.ADD_RM_CLAUSE, "RM", "seq", "10", "action", "PERMIT"),
            edit(Kind.FLIP_RM_CLAUSE, "RM", "seq", "10"),
            edit(Kind.SET_RM_ATTRIBUTE, "RM", "seq", "10", "attribute", "med", "value", "7"),
            edit(
                Kind.REBIND_RM_OBJECT,
                "RM",
                "seq",
                "10",
                "oldObject",
                "PL1",
                "newObject",
                "PL2"))) {
      checkWrites(false, delete, other);
      checkWrites(true, edit(Kind.DELETE_RM_CLAUSE, "RM", "seq", "20"), other);
    }
  }

  @Test
  public void testRouteMapAttributeAliases() {
    checkWrites(
        false,
        edit(Kind.SET_RM_ATTRIBUTE, "RM", "seq", "10", "attribute", "med", "value", "4"),
        edit(Kind.SET_RM_ATTRIBUTE, "RM", "seq", "10", "attribute", "metric", "value", "9"));
  }

  @Test
  public void testRebindDefaultObjectType() {
    checkWrites(
        false,
        edit(Kind.REBIND_RM_OBJECT, "RM", "seq", "10", "oldObject", "PL", "newObject", "LEFT"),
        edit(
            Kind.REBIND_RM_OBJECT,
            "RM",
            "seq",
            "10",
            "oldObject",
            "PL",
            "objectType",
            "prefix_list",
            "newObject",
            "RIGHT"));
  }

  @Test
  public void testAclLineDeleteVsMutation() {
    StarLoomEdit delete = edit(Kind.DELETE_ACL_LINE, "ACL", "index", "1");
    checkWrites(false, delete, edit(Kind.ADD_ACL_LINE, "ACL", "index", "1", "action", "PERMIT"));
    checkWrites(false, delete, edit(Kind.FLIP_ACL_LINE, "ACL", "index", "1"));
    checkWrites(true, delete, edit(Kind.FLIP_ACL_LINE, "other", "index", "1"));
  }

  @Test
  public void testAclDeletionShiftsLaterLine() {
    // Both slices saw the same base ACL. Deleting line zero changes the identity of line one.
    checkWrites(
        false,
        edit(Kind.DELETE_ACL_LINE, "ACL", "index", "0"),
        edit(Kind.FLIP_ACL_LINE, "ACL", "index", "1"));
  }

  @Test
  public void testReadWriteHazardsAreCrossOptionOnly() {
    Option one =
        new Option(
            "one",
            ImmutableSet.of(),
            ImmutableSet.of(),
            ImmutableList.of(),
            ImmutableSet.of("private", "shared"),
            ImmutableSet.of("private", "shared"),
            ImmutableList.of());
    Option two =
        new Option(
            "two",
            ImmutableSet.of(),
            ImmutableSet.of(),
            ImmutableList.of(),
            ImmutableSet.of("shared", "unwritten"),
            ImmutableSet.of(),
            ImmutableList.of());
    assertFalse(ReactiveMessenger.mergeOptions(ImmutableList.of(one)).hasReadWriteHazards());
    MergeResult result = ReactiveMessenger.mergeOptions(ImmutableList.of(two, one));
    assertTrue(result.isCompatible());
    assertThat(result.getReadWriteHazards(), contains("shared"));
  }

  private static void checkAssumptions(boolean compatible, SymbolicConstraint... constraints) {
    ImmutableList.Builder<Option> options = ImmutableList.builder();
    for (SymbolicConstraint c : constraints) {
      options.add(
          new Option(
              c.toString(),
              ImmutableSet.of(c),
              ImmutableSet.of(),
              ImmutableList.of(),
              ImmutableSet.of(),
              ImmutableSet.of(),
              ImmutableList.of()));
    }
    MergeResult result = ReactiveMessenger.mergeOptions(options.build());
    assertEquals(Arrays.toString(constraints), compatible, result.isCompatible());
    assertEquals(compatible, result.getAssumptionConflicts().isEmpty());
  }

  @Test
  public void testEqualityAcrossOverlappingTargets() {
    ObservationPoint bundle = bestRoute(A, R1, BOTH, RouteField.PROTOCOL);
    ObservationPoint q = bestRoute(A, R1, Q, RouteField.PROTOCOL);
    ConstraintValue ospf = ConstraintValue.ofProtocol(RoutingProtocol.OSPF);
    ConstraintValue bgp = ConstraintValue.ofProtocol(RoutingProtocol.BGP);
    checkAssumptions(false, eq(bundle, ospf), eq(q, bgp));
    checkAssumptions(false, eq(bundle, ospf), new SymbolicConstraint(q, NE, ospf));
    checkAssumptions(true, eq(bundle, ospf), new SymbolicConstraint(q, NE, bgp));
    checkAssumptions(true, eq(bundle, ospf), eq(bestRoute(B, R1, Q, RouteField.PROTOCOL), bgp));
  }

  @Test
  public void testRequiredAndForbiddenSetMembers() {
    ObservationPoint comm = bestRoute(A, R1, Q, RouteField.COMMUNITIES);
    StandardCommunity red = StandardCommunity.parse("65000:1");
    ConstraintValue redSet = ConstraintValue.ofCommunitySet(ImmutableSet.of(red));
    SymbolicConstraint member =
        new SymbolicConstraint(comm, CONTAINS, ConstraintValue.ofCommunity(red));
    checkAssumptions(false, member, new SymbolicConstraint(comm, NOT_CONTAINS, member.getRhs()));
    checkAssumptions(false, member, new SymbolicConstraint(comm, DISJOINT_FROM, redSet));
    checkAssumptions(
        false,
        new SymbolicConstraint(comm, CONTAINS_ALL, redSet),
        new SymbolicConstraint(comm, DISJOINT_FROM, redSet));
    checkAssumptions(true, member, eq(comm, redSet));
  }

  @Test
  public void testExactSetConstrainsMembership() {
    ObservationPoint hops = forwarding(A, R1, BOTH, RouteField.NEXT_HOPS);
    SymbolicConstraint exact = eq(hops, ConstraintValue.ofStringSet(ImmutableSet.of(R2)));
    checkAssumptions(
        false,
        exact,
        new SymbolicConstraint(
            forwarding(A, R1, Q, RouteField.NEXT_HOPS), CONTAINS, ConstraintValue.ofString(R3)));
  }

  @Test
  public void testAbsenceAndForwardingPredicates() {
    SymbolicConstraint absent = eq(forwarding(A, R1, BOTH, RouteField.PRESENT), ofBool(false));
    checkAssumptions(
        false,
        absent,
        new SymbolicConstraint(forwarding(A, R1, Q, RouteField.NEXT_HOP_COUNT), NE, ofLong(3)));
    for (ObservationPoint point :
        ImmutableList.of(
            forwardingScoped(A, R1, Q, RouteField.WAYPOINT_ALL_PATHS, R2),
            forwardingScoped(A, R1, Q, RouteField.LOAD_BALANCING_MATCH, "2"))) {
      checkAssumptions(true, absent, eq(point, ofBool(false)));
      checkAssumptions(false, absent, eq(point, ofBool(true)));
    }
  }

  @Test
  public void testNegatedBooleanPredicateOnAbsentRoute() {
    checkAssumptions(
        true,
        eq(forwarding(A, R1, P, RouteField.PRESENT), ofBool(false)),
        new SymbolicConstraint(
            forwardingScoped(A, R1, P, RouteField.LOAD_BALANCING_MATCH, "2"), NE, ofBool(true)));
  }

  @Test
  public void testAbsenceCompatibleWithNoPermittedEgress() {
    checkAssumptions(
        true,
        eq(forwarding(A, R1, P, RouteField.PRESENT), ofBool(false)),
        eq(forwardingScoped(A, R1, P, RouteField.DATA_PLANE_PERMITTED, R2), ofBool(false)));
  }

  private static SymbolicConstraint metric(ConstraintOp op, long value) {
    return new SymbolicConstraint(bestRoute(A, R1, P, RouteField.METRIC), op, ofLong(value));
  }

  @Test
  public void testClosedAndOpenIntegerIntervals() {
    checkAssumptions(true, metric(GE, 9), metric(LT, 10));
    checkAssumptions(false, metric(GT, 9), metric(LT, 10));
    checkAssumptions(false, metric(GT, 8), metric(LE, 9), metric(NE, 9));
    checkAssumptions(false, metric(GT, Long.MAX_VALUE), metric(LE, Long.MAX_VALUE));
    checkAssumptions(false, metric(LT, Long.MIN_VALUE), metric(GE, Long.MIN_VALUE));
    checkAssumptions(true, metric(GT, Long.MAX_VALUE - 1), metric(LE, Long.MAX_VALUE));
  }

  @Test
  public void testExcludedValuesCoverWholeInterval() {
    checkAssumptions(true, metric(GE, 9), metric(LE, 11), metric(NE, 9), metric(NE, 10));
    checkAssumptions(false, metric(GE, 9), metric(LE, 10), metric(NE, 9), metric(NE, 10));
  }

  @Test
  public void testImpossibleSingleBound() {
    checkAssumptions(false, metric(GT, Long.MAX_VALUE));
  }

  @Test
  public void testPecSplitAndCanonicalOrdering() {
    Prefix p = P.getRepresentative();
    Prefix q = Q.getRepresentative();
    Prefix r = R.getRepresentative();
    PrefixTarget pec = PrefixTarget.pec("edge", ImmutableList.of(r, p, q));
    PrefixTarget equal = PrefixTarget.pec(" edge ", ImmutableList.of(q, q, r, p));
    PrefixTarget remaining = pec.without(ImmutableSet.of(p));
    assertThat(remaining.getMembers(), contains(q, r));
    assertEquals(Q, remaining.without(ImmutableSet.of(r)));
    assertNull(remaining.without(ImmutableSet.of(q, r)));
    for (PrefixTarget other :
        ImmutableList.of(
            equal,
            BOTH,
            P,
            PrefixTarget.pec("edge", ImmutableSet.of(p, r)),
            PrefixTarget.pec("elsewhere", pec.getMembers()))) {
      assertEquals(pec.equals(other), pec.compareTo(other) == 0);
      assertEquals(pec.equals(other), pec.canonicalKey().equals(other.canonicalKey()));
      assertEquals(-Integer.signum(pec.compareTo(other)), Integer.signum(other.compareTo(pec)));
    }
    assertEquals(equal, pec);
  }

  @Test
  public void testRemovingDisjointMembersPreservesPecIdentity() {
    PrefixTarget pec = PrefixTarget.pec("edge", BOTH.getMembers());
    assertEquals(pec, pec.without(MISSING.getMembers()));
  }

  private static void rejects(Runnable construct) {
    try {
      construct.run();
      fail("Invalid protocol value accepted");
    } catch (IllegalArgumentException expected) {
      assertFalse(expected.getMessage().isEmpty());
    }
  }

  @Test
  public void testInvalidFieldQualifiersAndTypes() {
    for (String bad : ImmutableList.of("0", "-1", "abc", " ", "2147483648")) {
      rejects(() -> forwardingScoped(R1, Q, RouteField.LOAD_BALANCING_MATCH, bad));
    }
    rejects(() -> forwardingScoped(R1, P, RouteField.DATA_PLANE_PERMITTED, " "));
    rejects(() -> bestRoute(R1, P, RouteField.NEXT_HOP_COUNT));
    rejects(() -> eq(bestRoute(R1, P, RouteField.NEXT_HOP_IP), ConstraintValue.ofString("r2")));
    rejects(
        () ->
            new SymbolicConstraint(
                forwarding(R1, P, RouteField.NEXT_HOPS),
                CONTAINS_ALL,
                ConstraintValue.ofString(R2)));
    rejects(() -> ConstraintValue.relativeRef(bestRoute(R1, P, RouteField.PRESENT), 0));
  }

  @Test
  public void testMessageValidation() {
    ReactiveQuery supply = offer("offer", R3, R1, 1);
    rejects(
        () ->
            new ReactiveQuery(
                "id",
                BRANCH,
                R3,
                R1,
                QueryMode.REQUEST,
                supply.getScope(),
                supply.getOfferPayload(),
                supply.getProve(),
                0));
    rejects(
        () ->
            new ReactiveQuery(
                "id",
                BRANCH,
                R3,
                R1,
                QueryMode.OFFER,
                supply.getScope(),
                null,
                supply.getProve(),
                0));
    rejects(() -> request("id", R1, R2, P, -1));
    rejects(() -> ReactiveReply.conditional(supply, ImmutableList.of()));
    rejects(
        () ->
            new ReactiveReply("id", BRANCH, R1, R2, ReplyStatus.UNKNOWN, null, ImmutableList.of()));
    rejects(() -> new MessageScope(A, "ipv4-unicast", ImmutableSet.of()));
  }

  @ClassRule public static final TemporaryFolder CONFIGS = new TemporaryFolder();
  private static SimulationSnapshot _snapshot;
  private static ConstraintEvaluator _eval;

  private static final String VRFS = "ip vrf VRF_A\n rd 65000:1\n!\nip vrf VRF_B\n rd 65000:2\n!\n";
  private static final String MASK = "255.255.255.255";
  private static final String LINK_MASK = "255.255.255.252";

  private static String port(String name, String vrf, String ip, String mask, String extra) {
    return "interface "
        + name
        + "\n"
        + (DEFAULT.equals(vrf) ? "" : " ip vrf forwarding " + vrf + "\n")
        + " ip address "
        + ip
        + " "
        + mask
        + "\n"
        + extra
        + "!\n";
  }

  private static void config(String name, String body) throws IOException {
    String text = "version 15.2\nhostname " + name + "\n!\n" + VRFS + body + "end\n";
    Files.write(CONFIGS.newFile(name + ".cfg").toPath(), text.getBytes(StandardCharsets.UTF_8));
  }

  // Default: P has two paths, Q loses r2 to an outbound ACL, R loses r3 to an inbound ACL.
  // VRF_A learns P via two iBGP sessions. VRF_B learns the same P via OSPF and has a tagged Q.
  @BeforeClass
  public static void simulate() throws IOException {
    StringBuilder routes = new StringBuilder();
    for (int host = 1; host <= 3; host++) {
      for (String hop : ImmutableList.of("10.0.12.2", "10.0.13.2")) {
        routes
            .append("ip route 192.0.2.")
            .append(host)
            .append(" ")
            .append(MASK)
            .append(" ")
            .append(hop)
            .append("\n");
      }
    }
    config(
        R1,
        "ip access-list extended DROP_Q\n deny ip any host 192.0.2.2\n permit ip any any\n!\n"
            + port(
                "GigabitEthernet0/0",
                DEFAULT,
                "10.0.12.1",
                LINK_MASK,
                " ip access-group DROP_Q out\n")
            + port("GigabitEthernet0/1", DEFAULT, "10.0.13.1", LINK_MASK, "")
            + port("GigabitEthernet0/2", A, "10.1.12.1", LINK_MASK, "")
            + port("GigabitEthernet0/3", A, "10.1.13.1", LINK_MASK, "")
            + port("GigabitEthernet0/4", B, "10.2.12.1", LINK_MASK, " ip ospf cost 17\n")
            + port("GigabitEthernet0/5", DEFAULT, "10.3.0.1", "255.255.255.0", "")
            + routes
            + "ip route 203.0.113.7 "
            + MASK
            + " 10.3.0.2\n"
            + "ip route 203.0.113.7 "
            + MASK
            + " 10.3.0.3\n"
            + "ip route 203.0.113.8 "
            + MASK
            + " 10.3.0.3\n"
            + "ip route vrf VRF_B 192.0.2.2 "
            + MASK
            + " 10.2.12.2 5 tag 91\n"
            + "route-map IMPORT permit 10\n set metric 43\n set local-preference 155\n!\n"
            + "route-map DENY_ALL deny 10\n!\n"
            + "router ospf 2 vrf VRF_B\n router-id 1.1.1.1\n network 10.2.12.0 0.0.0.3 area 0\n!\n"
            + "router bgp 65000\n bgp router-id 1.1.1.1\n address-family ipv4 vrf VRF_A\n"
            + "  bgp router-id 1.1.1.1\n  maximum-paths ibgp 2\n"
            + neighbor("10.1.12.2")
            + neighbor("10.1.13.2")
            + "  neighbor 10.1.12.2 route-map IMPORT in\n  neighbor 10.1.13.2 route-map IMPORT in\n"
            + " exit-address-family\n!\n");
    config(R2, provider(2));
    config(R3, provider(3));
    _snapshot = BatfishSimulationAdapter.simulateFromConfigsDir(CONFIGS.getRoot().toPath());
    _eval = new ConstraintEvaluator(_snapshot);
  }

  private static String neighbor(String ip) {
    return "  neighbor " + ip + " remote-as 65000\n  neighbor " + ip + " activate\n";
  }

  private static String provider(int number) {
    boolean second = number == 2;
    String net = second ? "12" : "13";
    String rid = second ? "2.2.2.2" : "3.3.3.3";
    StringBuilder local = new StringBuilder();
    for (int host = 1; host <= 3; host++) {
      local.append(port("Loopback" + host, DEFAULT, "192.0.2." + host, MASK, ""));
    }
    return "ip access-list extended DROP_R\n"
        + " deny ip any host 192.0.2.3\n"
        + " permit ip any any\n"
        + "!\n"
        + "ip access-list extended DROP_SHARED\n"
        + " deny ip any host 203.0.113.7\n"
        + " permit ip any any\n"
        + "!\n"
        + port(
            "GigabitEthernet0/0",
            DEFAULT,
            "10.0." + net + ".2",
            LINK_MASK,
            second ? "" : " ip access-group DROP_R in\n")
        + port("GigabitEthernet0/1", A, "10.1." + net + ".2", LINK_MASK, "")
        + port(
            "GigabitEthernet0/5",
            DEFAULT,
            "10.3.0." + number,
            "255.255.255.0",
            second ? " ip access-group DROP_SHARED in\n" : "")
        + port("Loopback7", DEFAULT, "203.0.113.7", MASK, "")
        + port("Loopback8", DEFAULT, "203.0.113.8", MASK, "")
        + local
        + port("Loopback10", A, "192.0.2.1", MASK, "")
        + (second
            ? port("GigabitEthernet0/2", B, "10.2.12.2", LINK_MASK, "")
                + port("Loopback20", B, "192.0.2.1", MASK, " ip ospf cost 1\n")
                + port("Loopback21", B, "192.0.2.2", MASK, "")
                + "router ospf 2 vrf VRF_B\n router-id 2.2.2.2\n network 10.2.12.0 0.0.0.3 area 0\n"
                + " network 192.0.2.1 0.0.0.0 area 0\n!\n"
            : port("Loopback22", A, "10.2.12.2", MASK, ""))
        + "router bgp 65000\n bgp router-id "
        + rid
        + "\n address-family ipv4 vrf VRF_A\n"
        + "  bgp router-id "
        + rid
        + "\n  network 192.0.2.1 mask "
        + MASK
        + "\n"
        + neighbor("10.1." + net + ".1")
        + " exit-address-family\n!\n";
  }

  private static void checkBest(
      String vrf, PrefixTarget target, RouteField field, ConstraintValue value) {
    SymbolicConstraint constraint = eq(bestRoute(vrf, R1, target, field), value);
    assertTrue(vrf + " " + constraint, _eval.evaluate(constraint));
  }

  @Test
  public void testBestRouteAcrossThreeVrfs() {
    checkBest(DEFAULT, P, RouteField.PROTOCOL, ConstraintValue.ofProtocol(RoutingProtocol.STATIC));
    checkBest(A, P, RouteField.PROTOCOL, ConstraintValue.ofProtocol(RoutingProtocol.IBGP));
    checkBest(B, P, RouteField.PROTOCOL, ConstraintValue.ofProtocol(RoutingProtocol.OSPF));
    checkBest(B, P, RouteField.ADMIN_DISTANCE, ofLong(110));
    checkBest(B, P, RouteField.METRIC, ofLong(18));
    checkBest(B, P, RouteField.ROUTE_SUBTYPE, ConstraintValue.ofString("ospf"));
    checkBest(B, Q, RouteField.TAG, ofLong(91));
    checkBest(B, Q, RouteField.ADMIN_DISTANCE, ofLong(5));
    checkBest(B, Q, RouteField.NEXT_HOP_IP, ConstraintValue.ofIp(Ip.parse("10.2.12.2")));
    assertFalse(
        _eval.evaluate(new SymbolicConstraint(bestRoute(B, P, RouteField.MED), NE, ofLong(43))));
  }

  @Test
  public void testForwardingTargetUsesEgressVrfForDuplicateIp() {
    // r2 owns this next hop on the attached link in B. r3 reuses the IP on a loopback in A.
    checkBest(B, Q, RouteField.NEXT_HOP_IP, ConstraintValue.ofIp(Ip.parse("10.2.12.2")));
    assertThat(
        _snapshot.getForwardingGraphs(B).get(Q.getRepresentative()).getForwardedTargets(R1),
        contains(R2));
  }

  @Test
  public void testNonDefaultBgpTieBreak() {
    // Establish that the deterministic witness is selected from an actual multipath tie.
    assertThat(
        _snapshot.getBgpRoutes(R1, A).stream()
            .filter(route -> P.contains(route.getNetwork()))
            .map(route -> route.getNextHopIp())
            .collect(Collectors.toList()),
        containsInAnyOrder(Ip.parse("10.1.12.2"), Ip.parse("10.1.13.2")));
    checkBest(A, P, RouteField.LEARNED_FROM_IBGP, ofBool(true));
    checkBest(A, P, RouteField.ADMIN_DISTANCE, ofLong(200));
    checkBest(A, P, RouteField.LOCAL_PREF, ofLong(155));
    checkBest(A, P, RouteField.MED, ofLong(43));
    checkBest(A, P, RouteField.ROUTE_SUBTYPE, ConstraintValue.ofString("ibgp"));
    checkBest(A, P, RouteField.NEXT_HOP_IP, ConstraintValue.ofIp(Ip.parse("10.1.12.2")));
  }

  @Test
  public void testMergedPeerPolicyWritesDeclaredVrf() throws IOException {
    // r2 is a peer only in VRF_A. Denying its imports must leave r3 as the sole provider.
    MergeResult merged =
        ReactiveMessenger.mergeOptions(ImmutableList.of(edits(attachPeer(A, "DENY_ALL"))));
    assertTrue(merged.isCompatible());
    SimulationSnapshot after =
        BatfishSimulationAdapter.simulateFromConfigurations(
            BatfishConfigEditor.applyEdits(
                _snapshot.getConfigurations(),
                _snapshot.getLayer3Topology(),
                merged.getMergedEdits()));
    assertThat(
        after.getForwardingGraphs(A).get(P.getRepresentative()).getForwardedTargets(R1),
        contains(R3));
    assertThat(
        after.getForwardingGraphs(DEFAULT).get(P.getRepresentative()).getForwardedTargets(R1),
        containsInAnyOrder(R2, R3));
  }

  private static void checkPolarity(ObservationPoint lhs, boolean positive) {
    assertEquals(lhs.toString(), positive, _eval.evaluate(eq(lhs, ofBool(true))));
    assertEquals(lhs.toString(), !positive, _eval.evaluate(eq(lhs, ofBool(false))));
  }

  @Test
  public void testLoadBalancingAndWaypointPolarity() {
    for (PrefixTarget target : ImmutableList.of(P, Q, MISSING)) {
      checkPolarity(
          forwardingScoped(R1, target, RouteField.LOAD_BALANCING_MATCH, "1"), target.equals(Q));
      checkPolarity(
          forwardingScoped(R1, target, RouteField.LOAD_BALANCING_MATCH, "2"), target.equals(P));
      checkPolarity(
          forwardingScoped(R1, target, RouteField.WAYPOINT_ALL_PATHS, R3), target.equals(Q));
      checkPolarity(forwardingScoped(R1, target, RouteField.WAYPOINT_ALL_PATHS, R1), false);
    }
  }

  private static void permitted(String node, PrefixTarget target, String qualifier, boolean want) {
    checkPolarity(forwardingScoped(node, target, RouteField.DATA_PLANE_PERMITTED, qualifier), want);
  }

  @Test
  public void testEgressPermissionByInterfaceAndPeer() {
    for (PrefixTarget target : ImmutableList.of(Q, R)) {
      boolean viaR2 = target.equals(R);
      permitted(R1, target, R2, viaR2);
      permitted(R1, target, "GigabitEthernet0/0", viaR2);
      permitted(R1, target, R3, !viaR2);
      permitted(R1, target, "GigabitEthernet0/1", !viaR2);
      checkPolarity(forwarding(R1, target, RouteField.DATA_PLANE_PERMITTED), false);
    }
    permitted(R2, Q, "Loopback2", true);
    permitted(R2, Q, "Loopback99", false);
    permitted(R1, MISSING, R2, false);
  }

  @Test
  public void testRemoteAclOnSharedLanUsesSelectedNextHop() {
    PrefixTarget lan = PrefixTarget.of(Prefix.parse("203.0.113.7/32"));
    assertThat(
        _snapshot.getForwardingGraphs().get(lan.getRepresentative()).getForwardedTargets(R1),
        contains(R3));
    permitted(R1, lan, R2, false);
    permitted(R1, lan, R3, true);
  }

  @Test
  public void testPeerQualifierExcludesOtherLanNeighbors() {
    PrefixTarget onlyR3 = PrefixTarget.of(Prefix.parse("203.0.113.8/32"));
    permitted(R1, onlyR3, R3, true);
    permitted(R1, onlyR3, R2, false);
  }

  @Test
  public void testUnknownDeviceCannotWitnessNegativeFact() {
    for (ObservationPoint lhs :
        ImmutableList.of(
            bestRoute("ghost", P, RouteField.PRESENT),
            forwardingScoped("ghost", P, RouteField.LOAD_BALANCING_MATCH, "2"),
            forwardingScoped("ghost", Q, RouteField.DATA_PLANE_PERMITTED, R2))) {
      assertFalse(_eval.evaluate(eq(lhs, ofBool(false))));
    }
  }

  @Test
  public void testRelativeForwardingCountPointwise() {
    ObservationPoint bundle = forwarding(R1, BOTH, RouteField.NEXT_HOP_COUNT);
    ObservationPoint one = forwarding(R1, Q, RouteField.NEXT_HOP_COUNT);
    ObservationPoint two = forwarding(R1, P, RouteField.NEXT_HOP_COUNT);
    assertTrue(_eval.evaluate(eq(bundle, ConstraintValue.relativeRef(bundle, 0))));
    assertTrue(_eval.evaluate(eq(one, ConstraintValue.relativeRef(two, -1))));
    assertTrue(_eval.evaluate(eq(two, ConstraintValue.relativeRef(one, 1))));
    assertFalse(_eval.evaluate(eq(bundle, ConstraintValue.relativeRef(one, 1))));
    assertFalse(
        _eval.evaluate(
            new SymbolicConstraint(
                two,
                NE,
                ConstraintValue.relativeRef(
                    forwarding(R1, MISSING, RouteField.NEXT_HOP_COUNT), 0))));
  }

  @Test
  public void testRelativeOffsetCannotWrap() {
    ObservationPoint lhs = forwarding(R1, Q, RouteField.NEXT_HOP_COUNT);
    // One is smaller than (one + Long.MAX_VALUE) in the mathematical inequality.
    assertTrue(
        _eval.evaluate(
            new SymbolicConstraint(lhs, LT, ConstraintValue.relativeRef(lhs, Long.MAX_VALUE))));
  }

  private static NetworkIntent intent(String id, ObservationPoint lhs, ConstraintValue value) {
    return NetworkIntent.ofConstraints(
        id,
        "audit",
        lhs.getDevice(),
        lhs.getVrf(),
        lhs.getTarget(),
        ImmutableList.of(eq(lhs, value)));
  }

  private static NetworkIntent cornetto(
      String vrf, String device, PrefixTarget prefix, SpecPredicate.SourceLabel label) {
    return NetworkIntent.fromSpecPredicate(
        new SpecPredicate(
            SpecPredicate.Type.LOAD_BALANCING, device, prefix.getRepresentative(), null, 2, label),
        vrf);
  }

  @Test
  public void testMixedIntentsPreserveGuardrailOnRepairPrefix() {
    NetworkIntent intact = intent("reachable", forwarding(R1, Q, RouteField.PRESENT), ofBool(true));
    NetworkIntent lb = cornetto(DEFAULT, R1, Q, SpecPredicate.SourceLabel.BROKEN_REMOVED);
    NetworkIntent tag = intent("tag", bestRoute(B, R1, Q, RouteField.TAG), ofLong(19));
    NetworkIntent bgp = intent("bgp", bestRoute(A, R1, P, RouteField.LOCAL_PREF), ofLong(155));
    LocalizationResult result =
        TriggerLocalizer.localizeIntents(
            _snapshot, new PolicySliceInspector(_snapshot), ImmutableList.of(tag, intact, bgp, lb));
    assertThat(result.getIntactIntents(), containsInAnyOrder(intact, bgp));
    assertThat(result.getViolatedIntents(), containsInAnyOrder(tag, lb));
    assertEquals(2, result.getTriggers().size());
    for (DeviceTrigger t : result.getTriggers()) {
      assertEquals(R1, t.getDevice());
      assertThat(t.getRepairPrefixes(), contains(Q.getRepresentative()));
      assertThat(t.getProtectedPrefixes(), empty());
      if (DEFAULT.equals(t.getVrf())) {
        assertThat(t.getProtectedIntents(), contains(intact));
        assertThat(t.getViolatedSpecs(), contains(lb.getSourcePredicate()));
        assertEquals(lb.getGoalConstraints(), t.getLocalGoals());
        assertEquals(1, t.getAclBlockedRows().size());
        assertEquals(DEFAULT, t.getAclBlockedRows().get(0).getVrf());
        assertEquals("GigabitEthernet0/0", t.getAclBlockedRows().get(0).getNextHopInterface());
      } else {
        assertEquals(B, t.getVrf());
        assertThat(t.getProtectedIntents(), empty());
        assertThat(t.getViolatedIntents(), contains(tag));
        assertThat(t.getAclBlockedRows(), empty());
      }
    }
  }

  @Test
  public void testCustomEvaluatorCanOverrideOneIntent() {
    NetworkIntent delegated =
        intent("present", bestRoute(B, R1, Q, RouteField.PRESENT), ofBool(true));
    NetworkIntent global = intent("global", bestRoute(A, R1, P, RouteField.PRESENT), ofBool(true));
    AtomicInteger calls = new AtomicInteger();
    LocalizationResult result =
        TriggerLocalizer.localizeIntents(
            _snapshot,
            new PolicySliceInspector(_snapshot),
            ImmutableList.of(global, delegated),
            (i, snap, eval) -> {
              calls.incrementAndGet();
              assertEquals(_snapshot, snap);
              return !i.equals(global) && eval.evaluateIntent(i);
            });
    assertEquals(2, calls.get());
    assertThat(result.getIntactIntents(), contains(delegated));
    assertThat(result.getViolatedIntents(), contains(global));
    assertEquals(1, result.getTriggers().size());
    assertEquals(A, result.getTriggers().get(0).getVrf());
  }

  @Test
  public void testUnknownDeviceGuardForAdaptedNegativeIntent() {
    NetworkIntent unknown = cornetto(A, "ghost", P, SpecPredicate.SourceLabel.BROKEN_ADDED);
    assertFalse(_eval.evaluateIntent(unknown));
    LocalizationResult result =
        TriggerLocalizer.localizeIntents(
            _snapshot, new PolicySliceInspector(_snapshot), ImmutableList.of(unknown));
    assertThat(result.getViolatedIntents(), contains(unknown));
  }
}
