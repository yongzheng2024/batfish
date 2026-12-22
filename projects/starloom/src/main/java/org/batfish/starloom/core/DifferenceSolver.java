package org.batfish.starloom.core;

import static java.util.Objects.requireNonNull;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableSortedMap;
import java.math.BigInteger;
import java.util.ArrayList;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.SortedMap;
import java.util.TreeMap;
import javax.annotation.Nonnull;
import javax.annotation.Nullable;
import org.batfish.starloom.core.SymbolicExpr.AffineConstraint;
import org.batfish.starloom.core.SymbolicExpr.Value;

/**
 * Pure-Java, zero-SMT, exact-{@link BigInteger} Bellman-Ford difference-logic solver over full
 * {@link ObservationRef} keys.
 *
 * <p>All internal arithmetic uses arbitrary-precision {@link BigInteger} so {@code long} overflow
 * (e.g., {@code Long.MIN_VALUE}, {@code -Long.MIN_VALUE}, or multi-hop sums) can NEVER cause false
 * {@link SolveStatus#SAT_WITNESSED} results. Every returned witness is explicitly re-verified
 * against ALL inequality edges and ALL {@code NE} disequalities before certification.
 */
public final class DifferenceSolver {

  private static final String ZERO_NODE = "__ZERO__";
  private static final BigInteger LONG_MIN = BigInteger.valueOf(Long.MIN_VALUE);
  private static final BigInteger LONG_MAX = BigInteger.valueOf(Long.MAX_VALUE);

  /** Outcome status of {@link #solveWitness()}. */
  public enum SolveStatus {
    /** Constructive concrete integer assignment verified against ALL constraints (incl. NE). */
    SAT_WITNESSED,
    /** Negative cycle or exact contradiction detected — provably unsatisfiable. */
    PROVEN_UNSAT,
    /** Difference inequalities have no negative cycle, but NE constraints lack a verified witness. */
    UNKNOWN_DISEQUALITY,
    /** Exact BigInteger witness exists but falls outside signed 64-bit {@code long} range. */
    UNKNOWN_OVERFLOW
  }

  /** Result of attempting to solve a difference constraint system for a concrete witness. */
  public static final class SolveResult {
    @Nonnull private final SolveStatus _status;
    @Nonnull private final ImmutableSortedMap<String, Long> _witness;
    @Nullable private final String _diagnostic;

    SolveResult(
        @Nonnull SolveStatus status,
        @Nonnull Map<String, Long> witness,
        @Nullable String diagnostic) {
      _status = requireNonNull(status, "status");
      _witness = ImmutableSortedMap.copyOf(witness);
      _diagnostic = diagnostic;
    }

    @Nonnull
    public SolveStatus getStatus() {
      return _status;
    }

    public boolean isSatWitnessed() {
      return _status == SolveStatus.SAT_WITNESSED;
    }

    @Nonnull
    public SortedMap<String, Long> getWitness() {
      return _witness;
    }

    @Nullable
    public String getDiagnostic() {
      return _diagnostic;
    }
  }

  private static final class Edge {
    final String from;
    final String to;
    final BigInteger weight;

    Edge(String from, String to, BigInteger weight) {
      this.from = from;
      this.to = to;
      this.weight = weight;
    }
  }

  private static final class Disequality {
    final String lhs;
    final String rhs;
    final BigInteger offset; // requires lhs != rhs + offset

    Disequality(String lhs, String rhs, BigInteger offset) {
      this.lhs = lhs;
      this.rhs = rhs;
      this.offset = offset;
    }
  }

  private final Set<String> _nodes = new LinkedHashSet<>();
  private final List<Edge> _edges = new ArrayList<>();
  private final List<Disequality> _disequalities = new ArrayList<>();

  public DifferenceSolver() {
    _nodes.add(ZERO_NODE);
  }

  /** Adds {@code x - y <= bound} (directed edge {@code y -> x} with weight {@code bound}). */
  public void addDiffLe(@Nonnull String x, @Nonnull String y, long bound) {
    addDiffLe(x, y, BigInteger.valueOf(bound));
  }

  /** Exact {@link BigInteger} overload of {@link #addDiffLe(String, String, long)}. */
  public void addDiffLe(@Nonnull String x, @Nonnull String y, @Nonnull BigInteger bound) {
    requireNonNull(x, "x");
    requireNonNull(y, "y");
    requireNonNull(bound, "bound");
    _nodes.add(x);
    _nodes.add(y);
    _edges.add(new Edge(y, x, bound));
  }

  /** Adds {@code x - y == offset}. */
  public void addDiffEq(@Nonnull String x, @Nonnull String y, long offset) {
    addDiffEq(x, y, BigInteger.valueOf(offset));
  }

  /** Exact {@link BigInteger} overload of {@link #addDiffEq(String, String, long)}. */
  public void addDiffEq(@Nonnull String x, @Nonnull String y, @Nonnull BigInteger offset) {
    addDiffLe(x, y, offset);
    addDiffLe(y, x, offset.negate());
  }

  /** Adds {@code x <= bound}. */
  public void addUpperBound(@Nonnull String x, long bound) {
    addDiffLe(x, ZERO_NODE, BigInteger.valueOf(bound));
  }

  /** Adds {@code x >= bound}. */
  public void addLowerBound(@Nonnull String x, long bound) {
    addDiffLe(ZERO_NODE, x, BigInteger.valueOf(bound).negate());
  }

  /** Adds {@code lo <= x <= hi}. */
  public void addDomain(@Nonnull String x, long lo, long hi) {
    addLowerBound(x, lo);
    addUpperBound(x, hi);
  }

  /** Adds {@code x != y + offset}. */
  public void addDiffNe(@Nonnull String x, @Nonnull String y, long offset) {
    addDiffNe(x, y, BigInteger.valueOf(offset));
  }

  /** Exact {@link BigInteger} overload of {@link #addDiffNe(String, String, long)}. */
  public void addDiffNe(@Nonnull String x, @Nonnull String y, @Nonnull BigInteger offset) {
    requireNonNull(x, "x");
    requireNonNull(y, "y");
    requireNonNull(offset, "offset");
    _nodes.add(x);
    _nodes.add(y);
    _disequalities.add(new Disequality(x, y, offset));
  }

  /** Ingests a numeric {@link AffineConstraint} keyed by full {@link ObservationRef#canonicalKey()}. */
  public void addConstraint(@Nonnull AffineConstraint c) {
    requireNonNull(c, "c");
    if (c.getLhs().getField().getValueType() != ObservationRef.ValueType.LONG) {
      return;
    }
    String x = c.getLhs().canonicalKey();
    Value rhs = c.getRhs();
    String y;
    BigInteger k;
    if (rhs.getKind() == Value.Kind.LONG && rhs.getLongValue() != null) {
      y = ZERO_NODE;
      k = BigInteger.valueOf(rhs.getLongValue());
    } else if (rhs.getKind() == Value.Kind.RELATIVE_REF && rhs.getRefObs() != null) {
      y = rhs.getRefObs().canonicalKey();
      k = BigInteger.valueOf(rhs.getOffset());
    } else {
      return;
    }
    switch (c.getOp()) {
      case EQ:
        addDiffEq(x, y, k);
        break;
      case LE:
        addDiffLe(x, y, k);
        break;
      case LT:
        addDiffLe(x, y, k.subtract(BigInteger.ONE));
        break;
      case GE:
        addDiffLe(y, x, k.negate());
        break;
      case GT:
        addDiffLe(y, x, k.negate().subtract(BigInteger.ONE));
        break;
      case NE:
        addDiffNe(x, y, k);
        break;
      default:
        break;
    }
  }

  /**
   * Solves the system via exact {@link BigInteger} Bellman-Ford. Every returned witness is
   * explicitly verified against ALL edges, ALL {@code NE} disequalities, and {@code long} bounds.
   */
  @Nonnull
  public SolveResult solveWitness() {
    List<String> nodeList = new ArrayList<>(_nodes);
    Map<String, BigInteger> dist = new LinkedHashMap<>();
    for (String n : nodeList) {
      dist.put(n, BigInteger.ZERO);
    }
    int n = nodeList.size();
    for (int iter = 0; iter < n - 1; iter++) {
      boolean changed = false;
      for (Edge e : _edges) {
        BigInteger cand = dist.get(e.from).add(e.weight);
        if (cand.compareTo(dist.get(e.to)) < 0) {
          dist.put(e.to, cand);
          changed = true;
        }
      }
      if (!changed) {
        break;
      }
    }
    // Check for negative cycle -> PROVEN_UNSAT (exact, zero overflow).
    for (Edge e : _edges) {
      BigInteger cand = dist.get(e.from).add(e.weight);
      if (cand.compareTo(dist.get(e.to)) < 0) {
        return new SolveResult(
            SolveStatus.PROVEN_UNSAT,
            ImmutableSortedMap.of(),
            "Negative cycle detected involving edge " + e.from + " -> " + e.to + " (w=" + e.weight + ")");
      }
    }

    // Shift relative to ZERO_NODE so ZERO_NODE == 0.
    BigInteger zeroShift = dist.get(ZERO_NODE);
    Map<String, BigInteger> exactWitness = new TreeMap<>();
    for (Map.Entry<String, BigInteger> entry : dist.entrySet()) {
      if (!ZERO_NODE.equals(entry.getKey())) {
        exactWitness.put(entry.getKey(), entry.getValue().subtract(zeroShift));
      }
    }

    if (satisfiesAllEdges(exactWitness) && satisfiesAllDisequalities(exactWitness)) {
      return toVerifiedLongResult(exactWitness);
    }

    // Check if any disequality is directly forced equal by shortest-path closure.
    Map<String, Map<String, BigInteger>> sp = allPairsShortestPaths();
    for (Disequality ne : _disequalities) {
      BigInteger ub = getDist(sp, ne.rhs, ne.lhs); // lhs - rhs <= ub
      BigInteger lbNeg = getDist(sp, ne.lhs, ne.rhs); // rhs - lhs <= lbNeg => lhs - rhs >= -lbNeg
      if (ub != null
          && lbNeg != null
          && ub.equals(ne.offset)
          && lbNeg.negate().equals(ne.offset)) {
        return new SolveResult(
            SolveStatus.PROVEN_UNSAT,
            ImmutableSortedMap.of(),
            "Disequality " + ne.lhs + " != " + ne.rhs + "+" + ne.offset + " contradicted by equality");
      }
    }

    // Exact bounded search for small finite domains (catches pigeonhole UNSAT like 0<=x,y,z<=1, pairwise !=).
    List<String> vars = new ArrayList<>();
    for (String v : nodeList) {
      if (!ZERO_NODE.equals(v)) {
        vars.add(v);
      }
    }
    BigInteger[] loBounds = new BigInteger[vars.size()];
    BigInteger[] hiBounds = new BigInteger[vars.size()];
    boolean allSmallFinite = !vars.isEmpty() && vars.size() <= 8;
    BigInteger totalStates = BigInteger.ONE;
    BigInteger maxSpan = BigInteger.valueOf(16L);
    BigInteger maxStates = BigInteger.valueOf(4096L);
    if (allSmallFinite) {
      for (int i = 0; i < vars.size(); i++) {
        String v = vars.get(i);
        BigInteger ub = getDist(sp, ZERO_NODE, v);
        BigInteger lbNeg = getDist(sp, v, ZERO_NODE);
        if (ub == null || lbNeg == null) {
          allSmallFinite = false;
          break;
        }
        BigInteger lo = lbNeg.negate();
        BigInteger hi = ub;
        if (hi.compareTo(lo) < 0) {
          return new SolveResult(
              SolveStatus.PROVEN_UNSAT,
              ImmutableSortedMap.of(),
              "Empty domain [" + lo + ", " + hi + "] for " + v);
        }
        BigInteger span = hi.subtract(lo).add(BigInteger.ONE);
        if (span.compareTo(maxSpan) > 0 || totalStates.multiply(span).compareTo(maxStates) > 0) {
          allSmallFinite = false;
          break;
        }
        loBounds[i] = lo;
        hiBounds[i] = hi;
        totalStates = totalStates.multiply(span);
      }
    }
    if (allSmallFinite) {
      Map<String, BigInteger> assignment = new TreeMap<>();
      if (backtrackSmallDomain(vars, 0, loBounds, hiBounds, assignment)) {
        return toVerifiedLongResult(assignment);
      }
      return new SolveResult(
          SolveStatus.PROVEN_UNSAT,
          ImmutableSortedMap.of(),
          "Exhaustive finite-domain check proved disequality constraints unsatisfiable");
    }

    // Conservative soundness: NEVER falsely claim SAT when NE constraints lack a verified witness!
    return new SolveResult(
        SolveStatus.UNKNOWN_DISEQUALITY,
        ImmutableSortedMap.of(),
        "Could not construct concrete witness satisfying all NE disequalities");
  }

  /**
   * Sound positive-only entailment check: returns {@code true} iff the loaded difference
   * inequalities are consistent AND positively entail {@code target} (with zero false positives).
   */
  public boolean positivelyEntails(@Nonnull AffineConstraint target) {
    requireNonNull(target, "target");
    if (target.getLhs().getField().getValueType() != ObservationRef.ValueType.LONG) {
      return false;
    }
    String x = target.getLhs().canonicalKey();
    Value rhs = target.getRhs();
    String y;
    BigInteger k;
    if (rhs.getKind() == Value.Kind.LONG && rhs.getLongValue() != null) {
      y = ZERO_NODE;
      k = BigInteger.valueOf(rhs.getLongValue());
    } else if (rhs.getKind() == Value.Kind.RELATIVE_REF && rhs.getRefObs() != null) {
      y = rhs.getRefObs().canonicalKey();
      k = BigInteger.valueOf(rhs.getOffset());
    } else {
      return false;
    }
    if (!_nodes.contains(x) || !_nodes.contains(y)) {
      return false;
    }
    // First ensure premises themselves are consistent (no vacuous discharge!).
    SolveResult premiseSat = solveWitness();
    if (!premiseSat.isSatWitnessed()) {
      return false;
    }
    Map<String, Map<String, BigInteger>> sp = allPairsShortestPaths();
    BigInteger ub = getDist(sp, y, x); // x - y <= ub
    BigInteger lbNeg = getDist(sp, x, y); // y - x <= lbNeg => x - y >= -lbNeg
    switch (target.getOp()) {
      case LE:
        return ub != null && ub.compareTo(k) <= 0;
      case LT:
        return ub != null && ub.compareTo(k) < 0;
      case GE:
        return lbNeg != null && lbNeg.negate().compareTo(k) >= 0;
      case GT:
        return lbNeg != null && lbNeg.negate().compareTo(k) > 0;
      case EQ:
        return ub != null && lbNeg != null && ub.equals(k) && lbNeg.negate().equals(k);
      case NE:
        return (ub != null && ub.compareTo(k) < 0)
            || (lbNeg != null && lbNeg.negate().compareTo(k) > 0);
      default:
        return false;
    }
  }

  /**
   * Checks whether an OSPF E2 route pair can be tied by internal IGP cost tuning alone. Per RFC
   * 2328 §16.4, OSPF E2 compares external metric FIRST; internal distance is only a tie-breaker
   * when external metrics are equal.
   */
  public static boolean canOspfE2BeTiedByInternalCost(long externalMetricA, long externalMetricB) {
    return externalMetricA == externalMetricB;
  }

  private SolveResult toVerifiedLongResult(Map<String, BigInteger> exactWitness) {
    if (!satisfiesAllEdges(exactWitness) || !satisfiesAllDisequalities(exactWitness)) {
      return new SolveResult(
          SolveStatus.UNKNOWN_DISEQUALITY,
          ImmutableSortedMap.of(),
          "Internal verification rejected candidate witness");
    }
    Map<String, Long> longWitness = new TreeMap<>();
    for (Map.Entry<String, BigInteger> entry : exactWitness.entrySet()) {
      BigInteger v = entry.getValue();
      if (v.compareTo(LONG_MIN) < 0 || v.compareTo(LONG_MAX) > 0) {
        return new SolveResult(
            SolveStatus.UNKNOWN_OVERFLOW,
            ImmutableSortedMap.of(),
            "Witness value for " + entry.getKey() + " exceeds signed 64-bit long range: " + v);
      }
      longWitness.put(entry.getKey(), v.longValueExact());
    }
    return new SolveResult(SolveStatus.SAT_WITNESSED, longWitness, null);
  }

  private boolean backtrackSmallDomain(
      List<String> vars,
      int idx,
      BigInteger[] loBounds,
      BigInteger[] hiBounds,
      Map<String, BigInteger> cur) {
    if (idx == vars.size()) {
      return satisfiesAllEdges(cur) && satisfiesAllDisequalities(cur);
    }
    String v = vars.get(idx);
    for (BigInteger val = loBounds[idx];
        val.compareTo(hiBounds[idx]) <= 0;
        val = val.add(BigInteger.ONE)) {
      cur.put(v, val);
      if (backtrackSmallDomain(vars, idx + 1, loBounds, hiBounds, cur)) {
        return true;
      }
    }
    cur.remove(v);
    return false;
  }

  private boolean satisfiesAllEdges(Map<String, BigInteger> values) {
    for (Edge e : _edges) {
      BigInteger fromVal =
          ZERO_NODE.equals(e.from) ? BigInteger.ZERO : values.getOrDefault(e.from, BigInteger.ZERO);
      BigInteger toVal =
          ZERO_NODE.equals(e.to) ? BigInteger.ZERO : values.getOrDefault(e.to, BigInteger.ZERO);
      if (toVal.subtract(fromVal).compareTo(e.weight) > 0) {
        return false;
      }
    }
    return true;
  }

  private boolean satisfiesAllDisequalities(Map<String, BigInteger> values) {
    for (Disequality ne : _disequalities) {
      BigInteger lhsVal =
          ZERO_NODE.equals(ne.lhs) ? BigInteger.ZERO : values.getOrDefault(ne.lhs, BigInteger.ZERO);
      BigInteger rhsVal =
          ZERO_NODE.equals(ne.rhs) ? BigInteger.ZERO : values.getOrDefault(ne.rhs, BigInteger.ZERO);
      if (lhsVal.equals(rhsVal.add(ne.offset))) {
        return false;
      }
    }
    return true;
  }

  private Map<String, Map<String, BigInteger>> allPairsShortestPaths() {
    List<String> nodeList = ImmutableList.copyOf(_nodes);
    Map<String, Map<String, BigInteger>> dist = new LinkedHashMap<>();
    for (String u : nodeList) {
      Map<String, BigInteger> row = new LinkedHashMap<>();
      row.put(u, BigInteger.ZERO);
      dist.put(u, row);
    }
    for (Edge e : _edges) {
      Map<String, BigInteger> row = dist.get(e.from);
      BigInteger prev = row.get(e.to);
      if (prev == null || e.weight.compareTo(prev) < 0) {
        row.put(e.to, e.weight);
      }
    }
    for (String k : nodeList) {
      Map<String, BigInteger> rowK = dist.get(k);
      for (String i : nodeList) {
        Map<String, BigInteger> rowI = dist.get(i);
        BigInteger dik = rowI.get(k);
        if (dik == null) {
          continue;
        }
        for (Map.Entry<String, BigInteger> e : rowK.entrySet()) {
          String j = e.getKey();
          BigInteger cand = dik.add(e.getValue());
          BigInteger prev = rowI.get(j);
          if (prev == null || cand.compareTo(prev) < 0) {
            rowI.put(j, cand);
          }
        }
      }
    }
    return dist;
  }

  @Nullable
  private static BigInteger getDist(
      Map<String, Map<String, BigInteger>> sp, String from, String to) {
    Map<String, BigInteger> row = sp.get(from);
    return row == null ? null : row.get(to);
  }
}
