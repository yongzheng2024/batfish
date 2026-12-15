package org.batfish.starloom.reactive;

import static org.batfish.starloom.model.SymbolicConstraint.ConstraintOp.EQ;
import static org.batfish.starloom.model.SymbolicConstraint.ConstraintOp.LE;
import static org.batfish.starloom.model.SymbolicConstraint.ConstraintOp.LT;
import static org.batfish.starloom.model.SymbolicConstraint.ConstraintOp.NE;
import static org.batfish.starloom.model.SymbolicConstraint.ConstraintValue.ofLong;
import static org.batfish.starloom.model.SymbolicConstraint.ObservationPoint.bestRoute;
import static org.batfish.starloom.reactive.ContributorFixtures.BOTH;
import static org.batfish.starloom.reactive.ContributorFixtures.ONE;
import static org.batfish.starloom.reactive.ContributorFixtures.P;
import static org.batfish.starloom.reactive.ContributorFixtures.Q;
import static org.batfish.starloom.reactive.ContributorFixtures.TWO;
import static org.batfish.starloom.reactive.ContributorFixtures.compare;
import static org.batfish.starloom.reactive.ReactiveAnalysisSupport.checkSharedObjectEditability;
import static org.batfish.starloom.reactive.ReactiveAnalysisSupport.solveNumericPreferences;
import static org.hamcrest.Matchers.contains;
import static org.hamcrest.Matchers.containsInAnyOrder;
import static org.hamcrest.Matchers.empty;
import static org.hamcrest.Matchers.equalTo;
import static org.hamcrest.Matchers.hasSize;
import static org.hamcrest.Matchers.is;
import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertThat;
import static org.junit.Assert.assertTrue;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableMap;
import com.google.common.collect.ImmutableSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.stream.Collectors;
import org.batfish.datamodel.Prefix;
import org.batfish.starloom.model.PrefixTarget;
import org.batfish.starloom.model.SymbolicConstraint;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintOp;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintValue;
import org.batfish.starloom.model.SymbolicConstraint.ObservationPoint;
import org.batfish.starloom.model.SymbolicConstraint.RouteField;
import org.batfish.starloom.reactive.ReactiveAnalysisSupport.BindingRequirement;
import org.batfish.starloom.reactive.ReactiveAnalysisSupport.NumericGoalKind;
import org.batfish.starloom.reactive.ReactiveAnalysisSupport.NumericSolution;
import org.batfish.starloom.reactive.ReactiveAnalysisSupport.PathCandidate;
import org.batfish.starloom.reactive.ReactiveAnalysisSupport.SharedObjectVerdict;
import org.junit.Test;

/** Binding conflicts, numeric preference families and integer feasibility. */
public final class ReactiveAnalysisSupportTest {
  private static final Prefix P1 = Prefix.parse("192.0.2.0/24");
  private static final Prefix P2 = Prefix.parse("198.51.100.0/24");

  private static SymbolicConstraint distance(String node, PrefixTarget target, long value) {
    return new SymbolicConstraint(bestRoute(node, target, RouteField.METRIC), EQ, ofLong(value));
  }

  private static PathCandidate path(
      String id, long length, long lp, long cost, long downstream, boolean tunable) {
    return new PathCandidate(id, length, 0, lp, 0, cost, downstream, tunable, tunable, tunable);
  }

  @Test
  public void testBindingConflictsArePerPrefix() {
    assertTrue(checkSharedObjectEditability(ImmutableList.of()).isEditableInPlace());
    List<BindingRequirement> compatible =
        ImmutableList.of(
            new BindingRequirement("in", P, true),
            new BindingRequirement("out", Q, false),
            new BindingRequirement("transit", P, true));
    assertTrue(checkSharedObjectEditability(compatible).isEditableInPlace());
    assertThat(
        checkSharedObjectEditability(
                ImmutableList.<BindingRequirement>builder()
                    .addAll(compatible)
                    .add(new BindingRequirement("deny", P, false))
                    .build())
            .getConflictingPrefixes(),
        contains(P));
  }

  @Test
  public void testEcmpMustDeprioritizeThirdPeer() {
    PathCandidate a = path("a", 3, 100, 1, 0, false);
    PathCandidate b = path("b", 2, 100, 1, 0, true);
    Set<String> selected = ImmutableSet.of("a", "b");
    List<NumericSolution> solutions =
        solveNumericPreferences(
            ImmutableList.of(a, b, path("c", 2, 100, 1, 0, true)),
            NumericGoalKind.EQUALIZE_BGP_AS_PATH,
            selected,
            null);
    assertThat(solutions, hasSize(1));
    assertThat(solutions.get(0).getPrependCounts(), equalTo(ImmutableMap.of("b", 1, "c", 2)));
    assertThat(
        solveNumericPreferences(
            ImmutableList.of(a, b, path("c", 2, 100, 1, 0, false)),
            NumericGoalKind.EQUALIZE_BGP_AS_PATH,
            selected,
            null),
        empty());
  }

  @Test
  public void testLocalPreferenceFamilies() {
    List<NumericSolution> options =
        solveNumericPreferences(
            ImmutableList.of(path("a", 1, 100, 1, 0, true), path("b", 1, 120, 1, 0, true)),
            NumericGoalKind.PREFER_BGP_LOCAL_PREF,
            ImmutableSet.of("a"),
            null);
    assertThat(
        options.stream().map(s -> s.getLocalPrefs().keySet()).collect(Collectors.toList()),
        containsInAnyOrder(ImmutableSet.of("a"), ImmutableSet.of("b")));
    for (NumericSolution option : options) {
      Map<String, Long> lp = option.getLocalPrefs();
      assertTrue(lp.getOrDefault("a", 100L) > lp.getOrDefault("b", 120L));
    }
  }

  @Test
  public void testExactPathLengthRespectsPrependBudget() {
    for (long impossible : new long[] {1, 9, 2L + (1L << 32)}) {
      assertThat(
          "required AS-path length " + impossible,
          solveNumericPreferences(
              ImmutableList.of(path("p", 2, 100, 1, 0, true)),
              NumericGoalKind.EXACT_BGP_AS_PATH,
              ImmutableSet.of("p"),
              impossible),
          empty());
    }
  }

  @Test
  public void testIgpUsesDownstreamDistance() {
    List<PathCandidate> paths =
        ImmutableList.of(path("a", 0, 100, 20, 7, true), path("b", 0, 100, 8, 4, false));
    for (NumericGoalKind kind :
        ImmutableList.of(NumericGoalKind.EQUALIZE_IGP_COST, NumericGoalKind.PREFER_IGP_COST)) {
      boolean tie = kind == NumericGoalKind.EQUALIZE_IGP_COST;
      List<NumericSolution> options =
          solveNumericPreferences(
              paths, kind, tie ? ImmutableSet.of("a", "b") : ImmutableSet.of("a"), null);
      assertThat(options, hasSize(1));
      assertThat(options.get(0).getIgpLocalCosts(), equalTo(ImmutableMap.of("a", tie ? 5L : 4L)));
    }
  }

  @Test
  public void testWeightedCyclesAndPointwiseRelativeBundle() {
    ObservationPoint a = distance("a", BOTH, 0).getLhs();
    ObservationPoint b = distance("b", BOTH, 0).getLhs();
    ObservationPoint c = distance("c", BOTH, 0).getLhs();
    for (long last : new long[] {3, 5}) {
      assertThat(
          ReactiveAnalysisSupport.areNumericConstraintsSatisfiable(
              ImmutableList.of(
                  compare(a, LE, b, -6), compare(b, LE, c, 2), compare(c, LE, a, last))),
          equalTo(last == 5));
    }
    SymbolicConstraint relation = compare(a, EQ, b, 2);
    assertFalse(
        ReactiveAnalysisSupport.areNumericConstraintsSatisfiable(
            ImmutableList.of(relation, distance("a", TWO, 17), distance("b", TWO, 14))));
    assertTrue(
        ReactiveAnalysisSupport.areNumericConstraintsSatisfiable(
            ImmutableList.of(relation, distance("a", ONE, 17), distance("b", TWO, 14))));
  }

  @Test
  public void testExcludedPinnedInteger() {
    SymbolicConstraint five = distance("r1", ONE, 5);
    SymbolicConstraint exceptFive = new SymbolicConstraint(five.getLhs(), NE, ofLong(5));
    assertTrue(
        ReactiveAnalysisSupport.areNumericConstraintsSatisfiable(
            ImmutableList.of(distance("r1", ONE, 4), exceptFive)));
    assertFalse(
        ReactiveAnalysisSupport.areNumericConstraintsSatisfiable(
            ImmutableList.of(five, exceptFive)));
  }

  @Test
  public void testNegativeCycleSurvivesDistanceOverflow() {
    ObservationPoint a = distance("a", ONE, 0).getLhs();
    ObservationPoint b = distance("b", ONE, 0).getLhs();
    // The two inequalities sum to 0 <= -1, independent of the variable domain.
    assertFalse(
        ReactiveAnalysisSupport.areNumericConstraintsSatisfiable(
            ImmutableList.of(
                compare(a, LE, b, Long.MIN_VALUE), compare(b, LE, a, Long.MAX_VALUE))));
  }

  @Test
  public void testRelativeStrictBoundAtLongMax() {
    ObservationPoint a = distance("a", ONE, 0).getLhs();
    // Even a small metric satisfies a < a + MAX_VALUE under unbounded integer semantics.
    assertTrue(
        ReactiveAnalysisSupport.areNumericConstraintsSatisfiable(
            ImmutableList.of(
                new SymbolicConstraint(a, EQ, ofLong(3)), compare(a, LT, a, Long.MAX_VALUE))));
  }

  @Test
  public void testPureJavaReactiveAnalysisSupport() {
    // 1. Shared-object conflict detection.
    SharedObjectVerdict ok =
        ReactiveAnalysisSupport.checkSharedObjectEditability(
            ImmutableList.of(
                new BindingRequirement("b1", P1, true), new BindingRequirement("b2", P2, true)));
    assertThat(ok.isEditableInPlace(), is(true));
    assertThat(ok.getConflictingPrefixes(), empty());

    SharedObjectVerdict conflict =
        ReactiveAnalysisSupport.checkSharedObjectEditability(
            ImmutableList.of(
                new BindingRequirement("b1", P2, true), new BindingRequirement("b2", P2, false)));
    assertThat(conflict.hasSharedObjectConflict(), is(true));
    assertThat(conflict.getConflictingPrefixes(), contains(P2));

    // 2. BGP AS-path equalization enumerates BOTH 1-edit families (r1 2->0 AND r2 1->3).
    List<PathCandidate> cands =
        ImmutableList.of(
            new PathCandidate("r1", 5L, 2, 100L, 0L, 1L, 0L, true, false, false),
            new PathCandidate("r2", 3L, 1, 100L, 0L, 1L, 0L, true, false, false));
    List<NumericSolution> sols =
        ReactiveAnalysisSupport.solveNumericPreferences(
            cands, NumericGoalKind.EQUALIZE_BGP_AS_PATH, ImmutableSet.of("r1", "r2"), null);
    assertThat(sols.size(), equalTo(2));
    boolean sawR1Zero = false;
    boolean sawR2Three = false;
    for (NumericSolution s : sols) {
      assertThat(s.getChangedKnobs(), equalTo(1));
      if (Integer.valueOf(0).equals(s.getPrependCounts().get("r1"))) {
        sawR1Zero = true;
      }
      if (Integer.valueOf(3).equals(s.getPrependCounts().get("r2"))) {
        sawR2Three = true;
      }
    }
    assertThat(sawR1Zero && sawR2Three, is(true));

    // 3. Bellman-Ford transitive RelativeFieldRef difference-constraint satisfiability.
    ObservationPoint a =
        ObservationPoint.bestRoute("r1", PrefixTarget.of(P1), RouteField.AS_PATH_LEN);
    ObservationPoint b =
        ObservationPoint.bestRoute("r2", PrefixTarget.of(P1), RouteField.AS_PATH_LEN);
    ObservationPoint c =
        ObservationPoint.bestRoute("r3", PrefixTarget.of(P1), RouteField.AS_PATH_LEN);
    assertThat(
        ReactiveAnalysisSupport.areNumericConstraintsSatisfiable(
            ImmutableList.of(
                new SymbolicConstraint(a, ConstraintOp.LE, ConstraintValue.relativeRef(b, -1L)),
                new SymbolicConstraint(b, ConstraintOp.LE, ConstraintValue.relativeRef(c, 0L)),
                new SymbolicConstraint(c, ConstraintOp.LE, ConstraintValue.relativeRef(a, 0L)))),
        is(false));
    assertThat(
        ReactiveAnalysisSupport.areNumericConstraintsSatisfiable(
            ImmutableList.of(
                new SymbolicConstraint(a, ConstraintOp.LE, ConstraintValue.relativeRef(b, -1L)),
                new SymbolicConstraint(b, ConstraintOp.LE, ConstraintValue.relativeRef(c, 0L)),
                new SymbolicConstraint(c, ConstraintOp.GE, ConstraintValue.relativeRef(a, 1L)))),
        is(true));
  }
}
