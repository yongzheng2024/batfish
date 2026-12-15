package org.batfish.starloom.refine;

import static org.batfish.starloom.fixtures.BgpFixtures.P;
import static org.batfish.starloom.fixtures.BgpFixtures.network;
import static org.batfish.starloom.fixtures.IosFixtures.link;
import static org.batfish.starloom.fixtures.RouteGoals.key;
import static org.batfish.starloom.fixtures.RouteGoals.node;
import static org.batfish.starloom.fixtures.RouteGoals.num;
import static org.batfish.starloom.model.SymbolicConstraint.ConstraintOp.EQ;
import static org.batfish.starloom.model.SymbolicConstraint.ConstraintOp.GE;
import static org.batfish.starloom.model.SymbolicConstraint.ConstraintOp.GT;
import static org.batfish.starloom.model.SymbolicConstraint.ConstraintOp.LE;
import static org.batfish.starloom.model.SymbolicConstraint.ConstraintOp.LT;
import static org.batfish.starloom.model.SymbolicConstraint.ConstraintOp.NE;
import static org.batfish.starloom.model.SymbolicConstraint.RouteField.AS_PATH_LEN;
import static org.batfish.starloom.model.SymbolicConstraint.RouteField.METRIC;
import static org.batfish.starloom.model.SymbolicConstraint.RouteField.PRESENT;
import static org.batfish.starloom.refine.ContractFixtures.contract;
import static org.batfish.starloom.refine.ContractFixtures.discharged;
import static org.batfish.starloom.refine.ContractFixtures.relation;
import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertNotNull;
import static org.junit.Assert.assertTrue;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableMap;
import com.google.common.collect.ImmutableSet;
import com.google.common.collect.ImmutableSortedSet;
import java.io.IOException;
import java.math.BigInteger;
import java.util.ArrayList;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.SortedSet;
import org.batfish.datamodel.RoutingProtocol;
import org.batfish.starloom.model.DeviceContract;
import org.batfish.starloom.model.SymbolicConstraint;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintOp;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintValue;
import org.batfish.starloom.reactive.ConstraintEvaluator;
import org.batfish.starloom.refine.BidirectionalContractRefiner.ContractSeeds;
import org.batfish.starloom.refine.BidirectionalContractRefiner.RefinementResult;
import org.batfish.starloom.refine.BidirectionalContractRefiner.SymbolicSimulationTrace;
import org.batfish.starloom.sim.BatfishSimulationAdapter.SimulationSnapshot;
import org.batfish.starloom.sim.PolicySliceInspector;
import org.batfish.starloom.sym.SymInt;
import org.batfish.starloom.sym.SymbolicRepairPlan;
import org.batfish.starloom.sym.SymbolicRouteState;
import org.junit.BeforeClass;
import org.junit.Test;

/** Realizable numeric transfers over mixed concrete and symbolic paths. */
public final class BidirectionalContractRefinerTest {
  private static SimulationSnapshot _refinementBase;

  @BeforeClass
  public static void prepareUnderlay() throws IOException {
    _refinementBase =
        network(
            link(0, "10.0.12.1", ""),
            link(0, "10.0.12.2", "") + link(1, "10.0.23.1", ""),
            link(0, "10.0.23.2", "") + link(1, "10.0.34.1", ""),
            link(0, "10.0.34.2", ""));
  }

  // Interval transfer, independent roots, and exhaustive small-domain checks.
  private static SymbolicRouteState path(SymInt len) {
    return SymbolicRouteState.builder(P, RoutingProtocol.BGP)
        .setAsPathLen(len)
        .setSymbolic(!len.isConcrete())
        .build();
  }

  // Supply the public Pillar 2/3 boundary directly. No local interface originates P.
  private static RefinementResult refine(
      Map<String, SymbolicRouteState> routes,
      Map<String, SortedSet<String>> parents,
      Map<String, Set<SymbolicConstraint>> guarantees,
      SymbolicConstraint... needs) {
    SimulationSnapshot base = _refinementBase;
    ContractSeeds seeds =
        new ContractSeeds(
            ImmutableMap.of(), guarantees, ImmutableMap.of(key("r1"), ImmutableSet.copyOf(needs)));
    SymbolicSimulationTrace trace =
        new SymbolicSimulationTrace(
            base,
            new PolicySliceInspector(base),
            SymbolicRepairPlan.builder().addTargetPrefix(P).build(),
            ImmutableList.of(),
            ImmutableList.of(),
            ImmutableSet.of(),
            ImmutableSet.of(P),
            routes,
            parents,
            ImmutableMap.of(),
            ImmutableMap.of(),
            ImmutableMap.of(),
            ImmutableMap.of(),
            ImmutableMap.of(),
            ImmutableSet.of(),
            ImmutableSet.of(),
            ImmutableSet.of(),
            ImmutableMap.of(),
            ImmutableMap.of(),
            ImmutableSet.of(),
            new ConstraintEvaluator(base),
            seeds);
    return BidirectionalContractRefiner.refine(trace);
  }

  @Test
  public void testMixedAsPathChainRetainsBothBounds() {
    SymInt rootLength = SymInt.concrete(10);
    SymInt variableHop = rootLength.add(SymInt.symbolicVar("prepend", 2, 4));
    Map<String, SymbolicRouteState> routes =
        ImmutableMap.of(
            node("r4"),
            path(rootLength),
            node("r3"),
            path(variableHop),
            node("r2"),
            path(variableHop.addConstant(1)));
    Map<String, SortedSet<String>> parents =
        ImmutableMap.of(
            node("r2"), ImmutableSortedSet.of("r3"), node("r3"), ImmutableSortedSet.of("r4"));
    RefinementResult result =
        refine(
            routes,
            parents,
            ImmutableMap.of(),
            relation("r2", AS_PATH_LEN, LT, "r4", 6),
            relation("r2", AS_PATH_LEN, GE, "r4", 3));
    assertTrue(result.conflicts.toString(), result.conflicts.isEmpty());
    assertTrue(result.acyclic);
    DeviceContract two = result.contracts.get(key("r2"));
    DeviceContract three = result.contracts.get(key("r3"));
    DeviceContract four = result.contracts.get(key("r4"));
    // Both endpoints are feasible. A proof of either stronger statement is spurious.
    assertFalse(
        discharged(
            two,
            three,
            four,
            contract("r1", ImmutableSet.of(relation("r2", AS_PATH_LEN, LT, "r4", 5)))));
    assertFalse(
        discharged(
            two,
            three,
            four,
            contract("r1", ImmutableSet.of(relation("r2", AS_PATH_LEN, GT, "r4", 3)))));
  }

  @Test
  public void testVariableOspfCostHasNoZeroDelta() {
    SymInt parent = SymInt.concrete(10);
    SymInt child = parent.add(SymInt.symbolicVar("cost", 2, 4));
    Map<String, SymbolicRouteState> routes =
        ImmutableMap.of(
            node("r3"),
                SymbolicRouteState.builder(P, RoutingProtocol.OSPF).setIgpMetric(parent).build(),
            node("r2"),
                SymbolicRouteState.builder(P, RoutingProtocol.OSPF)
                    .setIgpMetric(child)
                    .setSymbolic(true)
                    .build());
    RefinementResult result =
        refine(
            routes,
            ImmutableMap.of(node("r2"), ImmutableSortedSet.of("r3")),
            ImmutableMap.of(key("r2"), ImmutableSet.of(num("r2", METRIC, LE, 14))),
            relation("r2", METRIC, LE, "r3", 4));
    Set<SymbolicConstraint> facts = result.contracts.get(key("r2")).getGuarantees();
    assertTrue(
        "All three costs meet both bounds. Got " + facts + " " + result.conflicts,
        result.conflicts.isEmpty());
    assertFalse(facts.contains(relation("r2", METRIC, EQ, "r3", 0)));
  }

  private static List<SymbolicConstraint> allFacts(RefinementResult result) {
    List<SymbolicConstraint> facts = new ArrayList<>();
    for (DeviceContract part : result.contracts.values()) {
      facts.addAll(part.getGuarantees());
      facts.addAll(part.getAssumptions());
    }
    return facts;
  }

  // Evaluate finite assignments directly, independently of both production numeric provers.
  private static boolean acceptsLengths(
      List<SymbolicConstraint> facts, Map<String, Long> assignment) {
    for (SymbolicConstraint fact : facts) {
      if (fact.getLhs().getField() == PRESENT) {
        assertEquals(EQ, fact.getOp());
        assertNotNull(fact.getRhs().getBoolValue());
        assertTrue(fact.getRhs().getBoolValue());
        continue;
      }
      assertEquals(AS_PATH_LEN, fact.getLhs().getField());
      BigInteger lhs = BigInteger.valueOf(assignment.get(fact.getLhs().getDevice()));
      ConstraintValue rhs = fact.getRhs();
      BigInteger bound;
      if (rhs.getRefPoint() == null) {
        bound = BigInteger.valueOf(rhs.getLongValue());
      } else {
        assertEquals(AS_PATH_LEN, rhs.getRefPoint().getField());
        bound =
            BigInteger.valueOf(assignment.get(rhs.getRefPoint().getDevice()))
                .add(BigInteger.valueOf(rhs.getOffset()));
      }
      int cmp = lhs.compareTo(bound);
      ConstraintOp op = fact.getOp();
      if (!(op == EQ && cmp == 0
          || op == NE && cmp != 0
          || op == LE && cmp <= 0
          || op == GE && cmp >= 0
          || op == LT && cmp < 0
          || op == GT && cmp > 0)) {
        return false;
      }
    }
    return true;
  }

  private static boolean hasRootWitness(RefinementResult result, long min, long max) {
    List<SymbolicConstraint> facts = allFacts(result);
    for (long n = min; n <= max; n++) {
      if (acceptsLengths(facts, ImmutableMap.of("r2", n, "r3", n))) {
        return true;
      }
    }
    return false;
  }

  @Test
  public void testPhaseCEqualityKeepsRealizableRoot() {
    Map<String, SymbolicRouteState> routes =
        ImmutableMap.of(
            node("r2"), path(SymInt.symbolicVar("x", 5, 10)),
            node("r3"), path(SymInt.symbolicVar("y", 5, 10)));
    RefinementResult result =
        refine(
            routes, ImmutableMap.of(), ImmutableMap.of(), relation("r2", AS_PATH_LEN, EQ, "r3", 0));
    assertTrue("Six feasible equal pairs exist: " + result.conflicts, result.conflicts.isEmpty());
    assertTrue(
        "Certified roots admit no legal pair in [5,10]. r2 guarantees "
            + result.contracts.get(key("r2")).getGuarantees(),
        hasRootWitness(result, 5, 10));
  }

  @Test
  public void testPhaseCRejectsDisjointEqualRoots() {
    Map<String, SymbolicRouteState> routes =
        ImmutableMap.of(
            node("r2"), path(SymInt.symbolicVar("x", 5, 10)),
            node("r3"), path(SymInt.symbolicVar("y", 11, 15)));
    RefinementResult result =
        refine(
            routes, ImmutableMap.of(), ImmutableMap.of(), relation("r2", AS_PATH_LEN, EQ, "r3", 0));
    assertFalse(
        "Certified equality of disjoint intervals [5,10] and [11,15]: "
            + result.contracts.get(key("r2")).getGuarantees()
            + ", "
            + result.contracts.get(key("r3")).getGuarantees(),
        result.conflicts.isEmpty());
  }

  private static RefinementResult strictShiftedRoots(long competingMin) {
    SymInt first = SymInt.symbolicVar("x", 5, 10);
    SymInt second = SymInt.symbolicVar("y", competingMin, competingMin + 1);
    return refine(
        ImmutableMap.of(
            node("r2"),
            path(first.add(SymInt.symbolicVar("prepend", 2, 4))),
            node("r3"),
            path(first),
            node("r4"),
            path(second)),
        ImmutableMap.of(node("r2"), ImmutableSortedSet.of("r3")),
        ImmutableMap.of(),
        relation("r2", AS_PATH_LEN, LT, "r4", 0));
  }

  // Enumerate the exact finite model. Check the guarantees independently of the comparison.
  private static int countStrictWitnesses(RefinementResult result, int lower) {
    assertTrue(result.conflicts.toString(), result.conflicts.isEmpty());
    List<SymbolicConstraint> guarantees = new ArrayList<>();
    for (DeviceContract provider : result.contracts.values()) {
      guarantees.addAll(provider.getGuarantees());
    }
    int allowed = 0;
    for (int x = 5; x <= 10; x++) {
      for (int y = lower; y <= lower + 1; y++) {
        for (int shift = 2; shift <= 4; shift++) {
          Map<String, Long> values =
              ImmutableMap.of("r2", (long) x + shift, "r3", (long) x, "r4", (long) y);
          if (acceptsLengths(guarantees, values)) {
            assertTrue("Allowed " + x + " + " + shift + " >= " + y, x + shift < y);
            allowed++;
          }
        }
      }
    }
    return allowed;
  }

  @Test
  public void testPhaseCSeparatedBoundsPreserveAllWitnesses() {
    // Worst case 10+4 < 15. Each of the 6*2*3 assignments is valid.
    assertEquals(36, countStrictWitnesses(strictShiftedRoots(15), 15));
  }

  @Test
  public void testPhaseCOverlappingBoundsPreserveSomeWitness() {
    // For example, x<=8 always works since 8+4 < 13.
    RefinementResult result = strictShiftedRoots(13);
    assertTrue(
        "Phase C cut out every feasible value: " + result.contracts.get(key("r3")).getGuarantees(),
        countStrictWitnesses(result, 13) > 0);
  }

  @Test
  public void testPhaseCDoesNotRetightenDischargedPair() {
    Map<String, SymbolicRouteState> routes =
        ImmutableMap.of(
            node("r2"),
            path(SymInt.symbolicVar("x", 5, 10)),
            node("r3"),
            path(SymInt.symbolicVar("y", 5, 10)),
            node("r4"),
            path(SymInt.concrete(17)));
    Map<String, Set<SymbolicConstraint>> pins =
        ImmutableMap.of(
            key("r2"), ImmutableSet.of(num("r2", AS_PATH_LEN, EQ, 6)),
            key("r3"), ImmutableSet.of(num("r3", AS_PATH_LEN, EQ, 6)));
    SymbolicConstraint proved = relation("r2", AS_PATH_LEN, EQ, "r3", 0);
    SymbolicConstraint pending = relation("r2", AS_PATH_LEN, LT, "r4", 0);
    assertTrue(refine(routes, ImmutableMap.of(), pins, proved).conflicts.isEmpty());
    assertTrue(refine(routes, ImmutableMap.of(), pins, pending).conflicts.isEmpty());
    RefinementResult result = refine(routes, ImmutableMap.of(), pins, proved, pending);
    assertTrue("6 = 6 < 17 must remain feasible: " + allFacts(result), result.conflicts.isEmpty());
  }

  @Test
  public void testPhaseCLargeOffsetCannotEraseDomain() {
    Map<String, SymbolicRouteState> routes =
        ImmutableMap.of(
            node("r2"), path(SymInt.symbolicVar("x", 5, 10)),
            node("r3"), path(SymInt.symbolicVar("y", 5, 10)));
    // Every pair satisfies the strict inequality, including when y + offset exceeds Long.MAX.
    for (long offset : new long[] {Long.MAX_VALUE - 10, Long.MAX_VALUE}) {
      RefinementResult result =
          refine(
              routes,
              ImmutableMap.of(),
              ImmutableMap.of(),
              relation("r2", AS_PATH_LEN, LT, "r3", offset));
      assertTrue(result.conflicts.toString(), result.conflicts.isEmpty());
      List<SymbolicConstraint> facts = allFacts(result);
      for (long x = 5; x <= 10; x++) {
        for (long y = 5; y <= 10; y++) {
          assertTrue(
              x + " < " + y + " + " + offset + " must survive " + facts,
              acceptsLengths(facts, ImmutableMap.of("r2", x, "r3", y)));
        }
      }
    }
  }
}
