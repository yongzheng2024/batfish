package org.batfish.starloom.reactive;

import static org.batfish.starloom.model.SymbolicConstraint.ConstraintOp.CONTAINS_ALL;
import static org.batfish.starloom.model.SymbolicConstraint.ObservationPoint.bestRoute;
import static org.batfish.starloom.model.SymbolicConstraint.ObservationPoint.forwarding;
import static org.batfish.starloom.model.SymbolicConstraint.ObservationPoint.forwardingScoped;
import static org.batfish.starloom.reactive.MessageFixtures.A;
import static org.batfish.starloom.reactive.MessageFixtures.BOTH;
import static org.batfish.starloom.reactive.MessageFixtures.BRANCH;
import static org.batfish.starloom.reactive.MessageFixtures.MISSING;
import static org.batfish.starloom.reactive.MessageFixtures.P;
import static org.batfish.starloom.reactive.MessageFixtures.Q;
import static org.batfish.starloom.reactive.MessageFixtures.R;
import static org.batfish.starloom.reactive.MessageFixtures.R1;
import static org.batfish.starloom.reactive.MessageFixtures.R2;
import static org.batfish.starloom.reactive.MessageFixtures.R3;
import static org.batfish.starloom.reactive.MessageFixtures.eq;
import static org.batfish.starloom.reactive.MessageFixtures.offer;
import static org.batfish.starloom.reactive.MessageFixtures.request;
import static org.hamcrest.Matchers.contains;
import static org.hamcrest.Matchers.equalTo;
import static org.hamcrest.Matchers.is;
import static org.hamcrest.Matchers.nullValue;
import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertNull;
import static org.junit.Assert.assertThat;
import static org.junit.Assert.fail;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableSet;
import org.batfish.datamodel.Prefix;
import org.batfish.starloom.model.PrefixTarget;
import org.batfish.starloom.model.ReactiveMessage.MessageScope;
import org.batfish.starloom.model.ReactiveMessage.QueryMode;
import org.batfish.starloom.model.ReactiveMessage.ReactiveQuery;
import org.batfish.starloom.model.ReactiveMessage.ReactiveReply;
import org.batfish.starloom.model.ReactiveMessage.ReplyStatus;
import org.batfish.starloom.model.SymbolicConstraint;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintOp;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintValue;
import org.batfish.starloom.model.SymbolicConstraint.ObservationPoint;
import org.batfish.starloom.model.SymbolicConstraint.RouteField;
import org.junit.Test;

/** Prefix targets, constraint types and message validation. */
public final class ReactiveModelTest {
  private static final Prefix P1 = Prefix.parse("192.0.2.0/24");
  private static final Prefix P2 = Prefix.parse("198.51.100.0/24");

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
}
