package org.batfish.starloom.refine;

import static org.batfish.starloom.fixtures.BgpFixtures.ONE;
import static org.batfish.starloom.fixtures.BgpFixtures.P;
import static org.batfish.starloom.fixtures.BgpFixtures.Q;
import static org.batfish.starloom.fixtures.RouteGoals.num;
import static org.batfish.starloom.fixtures.RouteGoals.present;
import static org.batfish.starloom.model.SymbolicConstraint.ConstraintOp.EQ;
import static org.batfish.starloom.model.SymbolicConstraint.ConstraintOp.GE;
import static org.batfish.starloom.model.SymbolicConstraint.ConstraintOp.GT;
import static org.batfish.starloom.model.SymbolicConstraint.ConstraintOp.LE;
import static org.batfish.starloom.model.SymbolicConstraint.ConstraintOp.LT;
import static org.batfish.starloom.model.SymbolicConstraint.ConstraintOp.NE;
import static org.batfish.starloom.model.SymbolicConstraint.ConstraintValue.relativeRef;
import static org.batfish.starloom.model.SymbolicConstraint.ObservationPoint.bestRoute;
import static org.batfish.starloom.model.SymbolicConstraint.RouteField.LOCAL_PREF;
import static org.batfish.starloom.model.SymbolicConstraint.RouteField.METRIC;
import static org.batfish.starloom.refine.ContractFixtures.contract;
import static org.batfish.starloom.refine.ContractFixtures.contracts;
import static org.batfish.starloom.refine.ContractFixtures.discharged;
import static org.batfish.starloom.refine.ContractFixtures.relation;
import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertTrue;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableMap;
import com.google.common.collect.ImmutableSet;
import java.math.BigInteger;
import java.util.List;
import java.util.Map;
import org.batfish.datamodel.bgp.community.StandardCommunity;
import org.batfish.starloom.model.DeviceContract;
import org.batfish.starloom.model.PrefixTarget;
import org.batfish.starloom.model.SymbolicConstraint;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintOp;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintValue;
import org.batfish.starloom.model.SymbolicConstraint.ObservationPoint;
import org.batfish.starloom.model.SymbolicConstraint.RouteField;
import org.batfish.starloom.reactive.ReactiveAnalysisSupport;
import org.junit.Test;

/** Exact integer entailment and dependency slicing in compositional discharge. */
public final class DifferenceLogicProverTest {
  @Test
  public void testStrictBoundsAndLongExtremes() {
    DeviceContract x = contract("x", ImmutableSet.of(), num("x", METRIC, EQ, 9));
    DeviceContract y = contract("y", ImmutableSet.of(), num("y", METRIC, EQ, 6));
    for (long delta : new long[] {Long.MIN_VALUE, -1, 2, 3, 4, Long.MAX_VALUE}) {
      int cmp =
          BigInteger.valueOf(9).compareTo(BigInteger.valueOf(6).add(BigInteger.valueOf(delta)));
      Map<ConstraintOp, Boolean> oracle =
          ImmutableMap.<ConstraintOp, Boolean>builder()
              .put(LE, cmp <= 0)
              .put(LT, cmp < 0)
              .put(EQ, cmp == 0)
              .put(GE, cmp >= 0)
              .put(GT, cmp > 0)
              .put(NE, cmp != 0)
              .build();
      for (Map.Entry<ConstraintOp, Boolean> e : oracle.entrySet()) {
        SymbolicConstraint need = relation("x", METRIC, e.getKey(), "y", delta);
        assertEquals(
            need.toString(),
            e.getValue().booleanValue(),
            discharged(x, y, contract("c", ImmutableSet.of(need))));
      }
    }
  }

  @Test
  public void testStrictTransitiveBoundary() {
    DeviceContract x = contract("x", ImmutableSet.of(), relation("x", METRIC, LT, "y", 3));
    DeviceContract y = contract("y", ImmutableSet.of(), relation("y", METRIC, LE, "z", 2));
    DeviceContract z = contract("z", ImmutableSet.of(), num("z", METRIC, GE, 0));
    // x=4, y=2, z=0 attains the maximum x-z. Test both sides of the boundary.
    assertTrue(
        discharged(x, y, z, contract("c", ImmutableSet.of(relation("x", METRIC, LE, "z", 4)))));
    assertFalse(
        discharged(x, y, z, contract("c", ImmutableSet.of(relation("x", METRIC, LT, "z", 4)))));
  }

  @Test
  public void testDifferenceClosureBeyondSignedLong() {
    DeviceContract a =
        contract("a", ImmutableSet.of(), relation("a", METRIC, EQ, "b", Long.MAX_VALUE));
    DeviceContract b = contract("b", ImmutableSet.of(), relation("b", METRIC, EQ, "c", 1));
    DeviceContract c = contract("c", ImmutableSet.of(), present("c", P));
    // a-c = 2^63. Only the negated difference is representable as a signed long.
    assertTrue(
        discharged(
            a,
            b,
            c,
            contract(
                "d",
                ImmutableSet.of(
                    relation("a", METRIC, GT, "c", Long.MAX_VALUE),
                    relation("c", METRIC, EQ, "a", Long.MIN_VALUE)))));
    assertFalse(
        discharged(
            a,
            b,
            c,
            contract("d", ImmutableSet.of(relation("a", METRIC, LE, "c", Long.MAX_VALUE)))));
  }

  @Test
  public void testDisequalityRejectsForcedEquality() {
    // x - y is forced to 2 by two separate inequalities. No integer solution survives != 2.
    DeviceContract x =
        contract(
            "x",
            ImmutableSet.of(),
            relation("x", METRIC, LE, "y", 2),
            relation("x", METRIC, GE, "y", 2),
            relation("x", METRIC, NE, "y", 2));
    DeviceContract y = contract("y", ImmutableSet.of(), num("y", METRIC, EQ, 10));
    assertFalse("Inconsistent difference guarantees cannot be certified", discharged(x, y));
  }

  @Test
  public void testJointDisequalitiesCoverIntegerDomain() {
    // Each disequality alone is satisfiable. Together they cover [0,1] over the integers.
    List<SymbolicConstraint> domain =
        ImmutableList.of(
            relation("r1", METRIC, GE, "r2", 0), relation("r1", METRIC, LE, "r2", 1),
            relation("r1", METRIC, NE, "r2", 0), relation("r1", METRIC, NE, "r2", 1));
    assertTrue(ReactiveAnalysisSupport.areNumericConstraintsSatisfiable(domain.subList(0, 3)));
    assertFalse(
        "No integer difference in [0,1] survives both exclusions",
        ReactiveAnalysisSupport.areNumericConstraintsSatisfiable(domain));
  }

  @Test
  public void testSiblingCannotProveConsumerAssumption() {
    DeviceContract provider =
        contract("a", ImmutableSet.of(), num("a", LOCAL_PREF, GE, 0), present("a", P));
    DeviceContract consumer = contract("c", ImmutableSet.of(num("a", LOCAL_PREF, GE, 100)));
    assertFalse(discharged(provider, consumer));
    // a=50 is still legal for c's only predecessor. Its other client b is not upstream of c.
    DeviceContract sibling =
        contract(
            "b",
            ImmutableSet.of(present("a", P)),
            relation("b", LOCAL_PREF, EQ, "a", 0),
            num("b", LOCAL_PREF, GE, 100));
    Map<String, DeviceContract> graph = contracts(provider, consumer, sibling);
    assertTrue(DifferenceLogicProver.verifyDependencyGraphAcyclic(graph).isEmpty());
    assertFalse(
        "Pred*(c) is {a}, so adding b cannot rescue the failed proof",
        DifferenceLogicProver.verifyCompositionalDischarge(graph).isEmpty());
  }

  @Test
  public void testOppositeDirectionsOnIndependentPrefixes() {
    DeviceContract a = contract("a", ImmutableSet.of(present("b", Q)), num("a", METRIC, LE, 5));
    DeviceContract b = contract("b", ImmutableSet.of(num("a", METRIC, LT, 6)), present("b", Q));
    Map<String, DeviceContract> graph = contracts(a, b);
    assertTrue(DifferenceLogicProver.verifyDependencyGraphAcyclic(graph).isEmpty());
    List<String> errors = DifferenceLogicProver.verifyCompositionalDischarge(graph);
    assertTrue("a.P <= 5 entails a.P < 6 independently of b.Q: " + errors, errors.isEmpty());
  }

  @Test
  public void testBundleDependencyIsPointwise() {
    PrefixTarget pq = PrefixTarget.bundle(ImmutableList.of(P, Q));
    SymbolicConstraint pairs =
        new SymbolicConstraint(
            bestRoute("b", pq, METRIC), EQ, relativeRef(bestRoute("a", pq, METRIC), 1));
    SymbolicConstraint cross =
        new SymbolicConstraint(
            bestRoute("a", ONE, METRIC),
            EQ,
            relativeRef(bestRoute("b", PrefixTarget.of(Q), METRIC), 1));
    // a.Q -> b.Q -> a.P -> b.P. A Cartesian product would invent a.P -> b.Q.
    Map<String, DeviceContract> graph =
        contracts(contract("a", ImmutableSet.of(), cross), contract("b", ImmutableSet.of(), pairs));
    List<String> errors = DifferenceLogicProver.verifyDependencyGraphAcyclic(graph);
    assertTrue(errors.toString(), errors.isEmpty());
  }

  @Test
  public void testRealCrossPrefixCycleRejected() {
    SymbolicConstraint ab =
        new SymbolicConstraint(
            bestRoute("b", PrefixTarget.of(Q), METRIC),
            EQ,
            relativeRef(bestRoute("a", ONE, METRIC), 0));
    SymbolicConstraint ba =
        new SymbolicConstraint(
            bestRoute("a", ONE, METRIC),
            EQ,
            relativeRef(bestRoute("b", PrefixTarget.of(Q), METRIC), 0));
    Map<String, DeviceContract> graph =
        contracts(contract("a", ImmutableSet.of(), ba), contract("b", ImmutableSet.of(), ab));
    assertFalse(DifferenceLogicProver.verifyDependencyGraphAcyclic(graph).isEmpty());
  }

  @Test
  public void testConjoinedCommunityMembershipEntailsSet() {
    StandardCommunity red = StandardCommunity.of(101, 1);
    StandardCommunity blue = StandardCommunity.of(101, 2);
    ObservationPoint pt = bestRoute("a", ONE, RouteField.COMMUNITIES);
    DeviceContract provider =
        contract(
            "a",
            ImmutableSet.of(),
            new SymbolicConstraint(pt, ConstraintOp.CONTAINS, ConstraintValue.ofCommunity(red)),
            new SymbolicConstraint(pt, ConstraintOp.CONTAINS, ConstraintValue.ofCommunity(blue)));
    SymbolicConstraint need =
        new SymbolicConstraint(
            pt,
            ConstraintOp.CONTAINS_ALL,
            ConstraintValue.ofCommunitySet(ImmutableSet.of(red, blue)));
    assertTrue(
        "The two membership facts jointly entail CONTAINS_ALL",
        discharged(provider, contract("c", ImmutableSet.of(need))));
  }
}
