package org.batfish.starloom.reactive;

import static org.batfish.starloom.model.SymbolicConstraint.ConstraintOp.CONTAINS;
import static org.batfish.starloom.model.SymbolicConstraint.ConstraintOp.CONTAINS_ALL;
import static org.batfish.starloom.model.SymbolicConstraint.ConstraintOp.DISJOINT_FROM;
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
import static org.batfish.starloom.reactive.MessageFixtures.A;
import static org.batfish.starloom.reactive.MessageFixtures.B;
import static org.batfish.starloom.reactive.MessageFixtures.BOTH;
import static org.batfish.starloom.reactive.MessageFixtures.P;
import static org.batfish.starloom.reactive.MessageFixtures.Q;
import static org.batfish.starloom.reactive.MessageFixtures.R1;
import static org.batfish.starloom.reactive.MessageFixtures.R2;
import static org.batfish.starloom.reactive.MessageFixtures.R3;
import static org.batfish.starloom.reactive.MessageFixtures.attachPeer;
import static org.batfish.starloom.reactive.MessageFixtures.edit;
import static org.batfish.starloom.reactive.MessageFixtures.editOn;
import static org.batfish.starloom.reactive.MessageFixtures.edits;
import static org.batfish.starloom.reactive.MessageFixtures.eq;
import static org.hamcrest.Matchers.contains;
import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertThat;
import static org.junit.Assert.assertTrue;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableSet;
import java.util.Arrays;
import org.batfish.datamodel.RoutingProtocol;
import org.batfish.datamodel.bgp.community.StandardCommunity;
import org.batfish.starloom.model.ReactiveMessage.Option;
import org.batfish.starloom.model.StarLoomEdit;
import org.batfish.starloom.model.StarLoomEdit.Kind;
import org.batfish.starloom.model.SymbolicConstraint;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintOp;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintValue;
import org.batfish.starloom.model.SymbolicConstraint.ObservationPoint;
import org.batfish.starloom.model.SymbolicConstraint.RouteField;
import org.batfish.starloom.reactive.ReactiveMessenger.MergeResult;
import org.junit.Test;

/** Write conflicts and consistency of conjoined assumptions. */
public final class OptionMergeTest {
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
}
