package org.batfish.starloom.sym;

import static com.google.common.base.Preconditions.checkArgument;
import static java.util.Objects.requireNonNull;

import com.google.common.collect.ImmutableSortedMap;
import java.math.BigInteger;
import java.util.Collections;
import java.util.HashSet;
import java.util.Map;
import java.util.Objects;
import java.util.Set;
import java.util.SortedMap;
import java.util.TreeMap;
import javax.annotation.Nonnull;

/**
 * Pure-Java symbolic integer expression representing either a concrete Batfish route metric or a
 * linear combination of symbolic repair deltas ({@code constant + sum(coeff_i * var_i)}) with sound
 * lower/upper domain bounds {@code [minValue, maxValue]} and exact per-variable bounds for affine
 * cancellation and GCD divisibility checks.
 *
 * <p>Used during selective symbolic simulation to propagate exact protocol arithmetic (e.g., eBGP
 * {@code AS_PATH_LEN + 1}, OSPF/IS-IS additive costs, bounded {@code LOCAL_PREF} / {@code MED}
 * knobs) without requiring an SMT solver during the simulation phase.
 */
public final class SymInt {

  /** Outcome of comparing two {@link SymInt} expressions over their valid domains. */
  public enum Order {
    DEFINITELY_LESS,
    DEFINITELY_EQUAL,
    DEFINITELY_GREATER,
    MAY_BE_LESS_OR_EQUAL,
    MAY_BE_GREATER_OR_EQUAL,
    AMBIGUOUS
  }

  private static final class VarBounds {
    final long min;
    final long max;

    VarBounds(long min, long max) {
      this.min = Math.min(min, max);
      this.max = Math.max(min, max);
    }

    VarBounds intersect(VarBounds other) {
      long lo = Math.max(this.min, other.min);
      long hi = Math.min(this.max, other.max);
      return lo <= hi ? new VarBounds(lo, hi) : this;
    }

    @Override
    public boolean equals(Object o) {
      if (this == o) {
        return true;
      }
      if (!(o instanceof VarBounds)) {
        return false;
      }
      VarBounds other = (VarBounds) o;
      return min == other.min && max == other.max;
    }

    @Override
    public int hashCode() {
      return Objects.hash(min, max);
    }
  }

  private static final BigInteger BIG_LONG_MIN = BigInteger.valueOf(Long.MIN_VALUE);
  private static final BigInteger BIG_LONG_MAX = BigInteger.valueOf(Long.MAX_VALUE);

  private final long _constant;
  @Nonnull private final ImmutableSortedMap<String, Long> _terms;
  @Nonnull private final ImmutableSortedMap<String, VarBounds> _varBounds;
  private final long _minValue;
  private final long _maxValue;

  private SymInt(
      long constant,
      Map<String, Long> terms,
      Map<String, VarBounds> varBounds,
      long minValue,
      long maxValue) {
    long lo = Math.min(minValue, maxValue);
    long hi = Math.max(minValue, maxValue);
    if (lo == hi) {
      _constant = lo;
      _terms = ImmutableSortedMap.of();
      _varBounds = ImmutableSortedMap.of();
      _minValue = lo;
      _maxValue = hi;
      return;
    }
    Map<String, Long> cleaned = new TreeMap<>();
    Map<String, VarBounds> cleanedBounds = new TreeMap<>();
    for (Map.Entry<String, Long> e : terms.entrySet()) {
      if (e.getValue() != null && e.getValue() != 0L) {
        String key = requireNonNull(e.getKey(), "varName");
        cleaned.put(key, e.getValue());
        VarBounds vb = varBounds.get(key);
        if (vb != null) {
          cleanedBounds.put(key, vb);
        }
      }
    }
    _constant = constant;
    _terms = ImmutableSortedMap.copyOf(cleaned);
    _varBounds = ImmutableSortedMap.copyOf(cleanedBounds);
    _minValue = lo;
    _maxValue = hi;
  }

  /** Creates a concrete constant integer. */
  @Nonnull
  public static SymInt concrete(long value) {
    return new SymInt(value, Collections.emptyMap(), Collections.emptyMap(), value, value);
  }

  /** Creates a bounded symbolic variable with domain {@code [minValue, maxValue]}. */
  @Nonnull
  public static SymInt symbolicVar(String varName, long minValue, long maxValue) {
    long lo = Math.min(minValue, maxValue);
    long hi = Math.max(minValue, maxValue);
    return new SymInt(
        0L,
        Collections.singletonMap(varName, 1L),
        Collections.singletonMap(varName, new VarBounds(lo, hi)),
        lo,
        hi);
  }

  /** Creates a symbolic expression {@code base + varName} where {@code varName in [dMin, dMax]}. */
  @Nonnull
  public static SymInt withSymbolicDelta(long base, String varName, long deltaMin, long deltaMax) {
    long dLo = Math.min(deltaMin, deltaMax);
    long dHi = Math.max(deltaMin, deltaMax);
    long lo = saturatingAdd(base, dLo);
    long hi = saturatingAdd(base, dHi);
    return new SymInt(
        base,
        Collections.singletonMap(varName, 1L),
        Collections.singletonMap(varName, new VarBounds(dLo, dHi)),
        lo,
        hi);
  }

  public boolean isConcrete() {
    return _terms.isEmpty();
  }

  public long getConstant() {
    return _constant;
  }

  @Nonnull
  public SortedMap<String, Long> getTerms() {
    return _terms;
  }

  public long getMinValue() {
    return _minValue;
  }

  public long getMaxValue() {
    return _maxValue;
  }

  /** Returns {@code this + delta}. */
  @Nonnull
  public SymInt addConstant(long delta) {
    if (delta == 0L) {
      return this;
    }
    return new SymInt(
        saturatingAdd(_constant, delta),
        _terms,
        _varBounds,
        saturatingAdd(_minValue, delta),
        saturatingAdd(_maxValue, delta));
  }

  /** Returns {@code this + other}. */
  @Nonnull
  public SymInt add(SymInt other) {
    requireNonNull(other, "other");
    Map<String, Long> merged = new TreeMap<>(_terms);
    for (Map.Entry<String, Long> e : other._terms.entrySet()) {
      merged.merge(e.getKey(), e.getValue(), SymInt::saturatingAdd);
    }
    Map<String, VarBounds> bounds = mergeVarBounds(_varBounds, other._varBounds);
    BigInteger c = BigInteger.valueOf(_constant).add(BigInteger.valueOf(other._constant));
    BigInteger[] affineRange = computeAffineRange(c, merged, bounds);
    BigInteger sumLo = BigInteger.valueOf(_minValue).add(BigInteger.valueOf(other._minValue));
    BigInteger sumHi = BigInteger.valueOf(_maxValue).add(BigInteger.valueOf(other._maxValue));
    BigInteger lo = affineRange != null ? affineRange[0].max(sumLo) : sumLo;
    BigInteger hi = affineRange != null ? affineRange[1].min(sumHi) : sumHi;
    if (lo.compareTo(hi) > 0) {
      lo = sumLo;
      hi = sumHi;
    }
    return new SymInt(saturate(c), merged, bounds, saturate(lo), saturate(hi));
  }

  /** Returns a copy whose domain is tightened to {@code [max(min, lo), min(max, hi)]}. */
  @Nonnull
  public SymInt clampBounds(long lo, long hi) {
    long cLo = Math.min(lo, hi);
    long cHi = Math.max(lo, hi);
    long newLo = Math.max(_minValue, cLo);
    long newHi = Math.min(_maxValue, cHi);
    checkArgument(
        newLo <= newHi,
        "Empty domain intersection clamping [%s, %s] with [%s, %s]",
        _minValue,
        _maxValue,
        cLo,
        cHi);
    if (newLo == newHi) {
      return concrete(newLo);
    }
    return new SymInt(_constant, _terms, _varBounds, newLo, newHi);
  }

  /**
   * Compares {@code this} against {@code other} using exact affine cancellation, per-variable
   * bounds, and integer GCD divisibility checks.
   */
  @Nonnull
  public Order compareDomain(SymInt other) {
    requireNonNull(other, "other");
    boolean lt = canBeLessThan(other);
    boolean eq = canEqual(other);
    boolean gt = canBeGreaterThan(other);
    if (!lt && !gt && eq) {
      return Order.DEFINITELY_EQUAL;
    }
    if (lt && !eq && !gt) {
      return Order.DEFINITELY_LESS;
    }
    if (!lt && !eq && gt) {
      return Order.DEFINITELY_GREATER;
    }
    if (lt && eq && !gt) {
      return Order.MAY_BE_LESS_OR_EQUAL;
    }
    if (!lt && eq && gt) {
      return Order.MAY_BE_GREATER_OR_EQUAL;
    }
    return Order.AMBIGUOUS;
  }

  /** Returns {@code true} if {@code this < other} is satisfiable over their integer domains. */
  public boolean canBeLessThan(SymInt other) {
    requireNonNull(other, "other");
    DiffAnalysis d = analyzeDiff(other);
    BigInteger hi = d.max.min(BigInteger.valueOf(-1L));
    if (!hasIntegerWitnessInRange(d.constant, d.gcd, d.min, hi)) {
      return false;
    }
    return hasExactBoundedWitnessInRange(d, d.min, hi);
  }

  /** Returns {@code true} if {@code this > other} is satisfiable over their integer domains. */
  public boolean canBeGreaterThan(SymInt other) {
    requireNonNull(other, "other");
    DiffAnalysis d = analyzeDiff(other);
    BigInteger lo = d.min.max(BigInteger.ONE);
    if (!hasIntegerWitnessInRange(d.constant, d.gcd, lo, d.max)) {
      return false;
    }
    return hasExactBoundedWitnessInRange(d, lo, d.max);
  }

  /** Returns {@code true} if {@code this == other} is satisfiable over their integer domains. */
  public boolean canEqual(SymInt other) {
    requireNonNull(other, "other");
    DiffAnalysis d = analyzeDiff(other);
    if (!hasIntegerWitnessInRange(d.constant, d.gcd, BigInteger.ZERO, BigInteger.ZERO)
        || d.min.compareTo(BigInteger.ZERO) > 0
        || d.max.compareTo(BigInteger.ZERO) < 0) {
      return false;
    }
    return hasExactBoundedWitnessInRange(d, BigInteger.ZERO, BigInteger.ZERO);
  }

  /**
   * Returns the exact affine-cancelled {@code [min, max]} range of {@code this - other} over their
   * integer domains.
   */
  @Nonnull
  public long[] diffRange(SymInt other) {
    requireNonNull(other, "other");
    DiffAnalysis d = analyzeDiff(other);
    return new long[] {saturate(d.min), saturate(d.max)};
  }

  private static final int MAX_EXACT_DP_STATES = 4096;

  private static final class DiffAnalysis {
    final BigInteger constant;
    final BigInteger gcd;
    final BigInteger min;
    final BigInteger max;
    final Map<String, BigInteger> terms;
    final Map<String, VarBounds> bounds;
    final boolean allBounded;

    DiffAnalysis(
        BigInteger constant,
        BigInteger gcd,
        BigInteger min,
        BigInteger max,
        Map<String, BigInteger> terms,
        Map<String, VarBounds> bounds,
        boolean allBounded) {
      this.constant = constant;
      this.gcd = gcd;
      this.min = min;
      this.max = max;
      this.terms = terms;
      this.bounds = bounds;
      this.allBounded = allBounded;
    }
  }

  private DiffAnalysis analyzeDiff(SymInt other) {
    BigInteger diffConst =
        BigInteger.valueOf(_constant).subtract(BigInteger.valueOf(other._constant));
    Map<String, BigInteger> diffTerms = new TreeMap<>();
    for (Map.Entry<String, Long> e : _terms.entrySet()) {
      diffTerms.put(e.getKey(), BigInteger.valueOf(e.getValue()));
    }
    for (Map.Entry<String, Long> e : other._terms.entrySet()) {
      BigInteger cur = diffTerms.getOrDefault(e.getKey(), BigInteger.ZERO);
      BigInteger next = cur.subtract(BigInteger.valueOf(e.getValue()));
      if (next.signum() == 0) {
        diffTerms.remove(e.getKey());
      } else {
        diffTerms.put(e.getKey(), next);
      }
    }
    BigInteger gcd = BigInteger.ZERO;
    for (BigInteger coeff : diffTerms.values()) {
      gcd = gcd.gcd(coeff.abs());
    }
    if (diffTerms.isEmpty()) {
      return new DiffAnalysis(
          diffConst,
          BigInteger.ZERO,
          diffConst,
          diffConst,
          Collections.emptyMap(),
          Collections.emptyMap(),
          true);
    }
    Map<String, VarBounds> bounds = mergeVarBounds(_varBounds, other._varBounds);
    BigInteger intervalMin =
        BigInteger.valueOf(_minValue).subtract(BigInteger.valueOf(other._maxValue));
    BigInteger intervalMax =
        BigInteger.valueOf(_maxValue).subtract(BigInteger.valueOf(other._minValue));

    boolean allBounded = true;
    BigInteger termMin = diffConst;
    BigInteger termMax = diffConst;
    for (Map.Entry<String, BigInteger> e : diffTerms.entrySet()) {
      VarBounds vb = bounds.get(e.getKey());
      if (vb == null) {
        allBounded = false;
        break;
      }
      BigInteger c = e.getValue();
      BigInteger p1 = c.multiply(BigInteger.valueOf(vb.min));
      BigInteger p2 = c.multiply(BigInteger.valueOf(vb.max));
      termMin = termMin.add(p1.min(p2));
      termMax = termMax.add(p1.max(p2));
    }
    BigInteger lo = allBounded ? termMin.max(intervalMin) : intervalMin;
    BigInteger hi = allBounded ? termMax.min(intervalMax) : intervalMax;
    return new DiffAnalysis(diffConst, gcd, lo, hi, diffTerms, bounds, allBounded);
  }

  /**
   * Performs exact bounded integer reachability DP for multi-variable bounded affine expressions
   * (e.g., {@code 2x + 3y = 1} with {@code x, y in {0, 1}}) when the reachable state space stays
   * within {@link #MAX_EXACT_DP_STATES}.
   */
  private static boolean hasExactBoundedWitnessInRange(
      DiffAnalysis d, BigInteger lo, BigInteger hi) {
    if (lo.compareTo(hi) > 0) {
      return false;
    }
    if (!d.allBounded || d.terms.size() <= 1) {
      return true;
    }
    Set<BigInteger> reachable = new HashSet<>();
    reachable.add(d.constant);
    for (Map.Entry<String, BigInteger> e : d.terms.entrySet()) {
      VarBounds vb = d.bounds.get(e.getKey());
      if (vb == null) {
        return true;
      }
      long span = vb.max - vb.min;
      if (span < 0L || span > MAX_EXACT_DP_STATES) {
        return true;
      }
      BigInteger coeff = e.getValue();
      Set<BigInteger> next = new HashSet<>();
      for (BigInteger cur : reachable) {
        for (long v = vb.min; v <= vb.max; v++) {
          next.add(cur.add(coeff.multiply(BigInteger.valueOf(v))));
          if (next.size() > MAX_EXACT_DP_STATES) {
            return true;
          }
          if (v == vb.max) {
            break;
          }
        }
      }
      reachable = next;
    }
    for (BigInteger val : reachable) {
      if (val.compareTo(lo) >= 0 && val.compareTo(hi) <= 0) {
        return true;
      }
    }
    return false;
  }

  private static boolean hasIntegerWitnessInRange(
      BigInteger constant, BigInteger gcd, BigInteger lo, BigInteger hi) {
    if (lo.compareTo(hi) > 0) {
      return false;
    }
    if (gcd.signum() == 0) {
      return constant.compareTo(lo) >= 0 && constant.compareTo(hi) <= 0;
    }
    // Need integer k such that lo <= constant + k * gcd <= hi.
    BigInteger kMin = ceilDiv(lo.subtract(constant), gcd);
    BigInteger kMax = floorDiv(hi.subtract(constant), gcd);
    return kMin.compareTo(kMax) <= 0;
  }

  private static BigInteger floorDiv(BigInteger a, BigInteger b) {
    BigInteger[] qr = a.divideAndRemainder(b);
    if (qr[1].signum() != 0 && (a.signum() < 0) != (b.signum() < 0)) {
      return qr[0].subtract(BigInteger.ONE);
    }
    return qr[0];
  }

  private static BigInteger ceilDiv(BigInteger a, BigInteger b) {
    BigInteger[] qr = a.divideAndRemainder(b);
    if (qr[1].signum() != 0 && (a.signum() > 0) == (b.signum() > 0)) {
      return qr[0].add(BigInteger.ONE);
    }
    return qr[0];
  }

  private static Map<String, VarBounds> mergeVarBounds(
      Map<String, VarBounds> a, Map<String, VarBounds> b) {
    Map<String, VarBounds> out = new TreeMap<>(a);
    for (Map.Entry<String, VarBounds> e : b.entrySet()) {
      out.merge(e.getKey(), e.getValue(), VarBounds::intersect);
    }
    return out;
  }

  private static BigInteger[] computeAffineRange(
      BigInteger constant, Map<String, Long> terms, Map<String, VarBounds> bounds) {
    BigInteger lo = constant;
    BigInteger hi = constant;
    for (Map.Entry<String, Long> e : terms.entrySet()) {
      long c = e.getValue();
      if (c == 0L) {
        continue;
      }
      VarBounds vb = bounds.get(e.getKey());
      if (vb == null) {
        return null;
      }
      BigInteger bc = BigInteger.valueOf(c);
      BigInteger p1 = bc.multiply(BigInteger.valueOf(vb.min));
      BigInteger p2 = bc.multiply(BigInteger.valueOf(vb.max));
      lo = lo.add(p1.min(p2));
      hi = hi.add(p1.max(p2));
    }
    return new BigInteger[] {lo, hi};
  }

  private static long saturatingAdd(long a, long b) {
    return saturate(BigInteger.valueOf(a).add(BigInteger.valueOf(b)));
  }

  private static long saturate(BigInteger v) {
    if (v.compareTo(BIG_LONG_MAX) >= 0) {
      return Long.MAX_VALUE;
    }
    if (v.compareTo(BIG_LONG_MIN) <= 0) {
      return Long.MIN_VALUE;
    }
    return v.longValue();
  }

  @Override
  public boolean equals(Object o) {
    if (this == o) {
      return true;
    }
    if (!(o instanceof SymInt)) {
      return false;
    }
    SymInt other = (SymInt) o;
    return _constant == other._constant
        && _minValue == other._minValue
        && _maxValue == other._maxValue
        && _terms.equals(other._terms)
        && _varBounds.equals(other._varBounds);
  }

  @Override
  public int hashCode() {
    return Objects.hash(_constant, _terms, _varBounds, _minValue, _maxValue);
  }

  @Override
  public String toString() {
    if (_terms.isEmpty()) {
      return Long.toString(_constant);
    }
    StringBuilder sb = new StringBuilder();
    if (_constant != 0L) {
      sb.append(_constant);
    }
    for (Map.Entry<String, Long> e : _terms.entrySet()) {
      long c = e.getValue();
      if (sb.length() > 0) {
        sb.append(c >= 0 ? " + " : " - ");
      } else if (c < 0) {
        sb.append('-');
      }
      long abs = Math.abs(c);
      if (abs != 1L) {
        sb.append(abs).append('*');
      }
      sb.append(e.getKey());
    }
    sb.append("[").append(_minValue).append("..").append(_maxValue).append("]");
    return sb.toString();
  }
}
