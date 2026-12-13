package org.batfish.starloom.sym;

import static java.util.Objects.requireNonNull;

import com.google.common.collect.ImmutableSortedMap;
import java.util.Collections;
import java.util.Map;
import java.util.Objects;
import java.util.SortedMap;
import java.util.TreeMap;
import javax.annotation.Nonnull;

/**
 * Pure-Java symbolic integer expression representing either a concrete Batfish route metric or a
 * linear combination of symbolic repair deltas ({@code constant + sum(coeff_i * var_i)}) with sound
 * lower/upper domain bounds {@code [minValue, maxValue]}.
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

  private final long _constant;
  @Nonnull private final ImmutableSortedMap<String, Long> _terms;
  private final long _minValue;
  private final long _maxValue;

  private SymInt(long constant, Map<String, Long> terms, long minValue, long maxValue) {
    _constant = constant;
    Map<String, Long> cleaned = new TreeMap<>();
    for (Map.Entry<String, Long> e : terms.entrySet()) {
      if (e.getValue() != null && e.getValue() != 0L) {
        cleaned.put(requireNonNull(e.getKey(), "varName"), e.getValue());
      }
    }
    _terms = ImmutableSortedMap.copyOf(cleaned);
    _minValue = Math.min(minValue, maxValue);
    _maxValue = Math.max(minValue, maxValue);
  }

  /** Creates a concrete constant integer. */
  @Nonnull
  public static SymInt concrete(long value) {
    return new SymInt(value, Collections.emptyMap(), value, value);
  }

  /** Creates a bounded symbolic variable with domain {@code [minValue, maxValue]}. */
  @Nonnull
  public static SymInt symbolicVar(String varName, long minValue, long maxValue) {
    return new SymInt(0L, Collections.singletonMap(varName, 1L), minValue, maxValue);
  }

  /** Creates a symbolic expression {@code base + varName} where {@code varName in [dMin, dMax]}. */
  @Nonnull
  public static SymInt withSymbolicDelta(long base, String varName, long deltaMin, long deltaMax) {
    long lo = saturatingAdd(base, deltaMin);
    long hi = saturatingAdd(base, deltaMax);
    return new SymInt(base, Collections.singletonMap(varName, 1L), lo, hi);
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
    return new SymInt(
        saturatingAdd(_constant, other._constant),
        merged,
        saturatingAdd(_minValue, other._minValue),
        saturatingAdd(_maxValue, other._maxValue));
  }

  /** Returns a copy whose domain is tightened to {@code [max(min, lo), min(max, hi)]}. */
  @Nonnull
  public SymInt clampBounds(long lo, long hi) {
    long newLo = Math.max(_minValue, lo);
    long newHi = Math.min(_maxValue, hi);
    if (newLo > newHi) {
      return this;
    }
    if (newLo == newHi && _terms.isEmpty()) {
      return concrete(newLo);
    }
    return new SymInt(_constant, _terms, newLo, newHi);
  }

  /** Compares {@code this} against {@code other} using exact cancellation when terms match. */
  @Nonnull
  public Order compareDomain(SymInt other) {
    requireNonNull(other, "other");
    if (_terms.equals(other._terms)) {
      if (_constant < other._constant) {
        return Order.DEFINITELY_LESS;
      }
      if (_constant > other._constant) {
        return Order.DEFINITELY_GREATER;
      }
      return Order.DEFINITELY_EQUAL;
    }
    if (_maxValue < other._minValue) {
      return Order.DEFINITELY_LESS;
    }
    if (_minValue > other._maxValue) {
      return Order.DEFINITELY_GREATER;
    }
    if (_maxValue <= other._minValue) {
      return Order.MAY_BE_LESS_OR_EQUAL;
    }
    if (_minValue >= other._maxValue) {
      return Order.MAY_BE_GREATER_OR_EQUAL;
    }
    return Order.AMBIGUOUS;
  }

  /** Returns {@code true} if {@code this < other} is satisfiable over their domains. */
  public boolean canBeLessThan(SymInt other) {
    requireNonNull(other, "other");
    if (_terms.equals(other._terms)) {
      return _constant < other._constant;
    }
    return _minValue < other._maxValue;
  }

  /** Returns {@code true} if {@code this > other} is satisfiable over their domains. */
  public boolean canBeGreaterThan(SymInt other) {
    requireNonNull(other, "other");
    if (_terms.equals(other._terms)) {
      return _constant > other._constant;
    }
    return _maxValue > other._minValue;
  }

  /** Returns {@code true} if {@code this == other} is satisfiable over their domains. */
  public boolean canEqual(SymInt other) {
    Order ord = compareDomain(other);
    return ord != Order.DEFINITELY_LESS && ord != Order.DEFINITELY_GREATER;
  }

  private static long saturatingAdd(long a, long b) {
    long r = a + b;
    if (((a ^ r) & (b ^ r)) < 0) {
      return a >= 0 ? Long.MAX_VALUE / 4 : Long.MIN_VALUE / 4;
    }
    return r;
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
        && _terms.equals(other._terms);
  }

  @Override
  public int hashCode() {
    return Objects.hash(_constant, _terms, _minValue, _maxValue);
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
