package org.batfish.starloom.core;

import static com.google.common.base.Preconditions.checkArgument;
import static java.util.Objects.requireNonNull;

import com.google.common.collect.ImmutableSortedSet;
import java.util.Collection;
import java.util.Objects;
import java.util.SortedSet;
import javax.annotation.Nonnull;
import javax.annotation.Nullable;
import org.batfish.datamodel.Ip;
import org.batfish.datamodel.OriginType;
import org.batfish.datamodel.RoutingProtocol;
import org.batfish.datamodel.bgp.community.StandardCommunity;
import org.batfish.starloom.core.ObservationRef.Field;
import org.batfish.starloom.core.ObservationRef.ValueType;

/**
 * Pure-Java symbolic constraint and affine provenance algebra for zero-solver StarLoom.
 *
 * <p>Unifies three distinct roles without requiring an external SMT/BDD solver:
 *
 * <ol>
 *   <li>{@link AffineConstraint}: cross-input interface assumptions {@code A_R} ({@code x op y +
 *       c}) and single-device input-to-output transfer guarantees {@code G_S} ({@code out == in +
 *       c} or overwritten constants {@code out == C});
 *   <li>{@link DeltaRequirement}: encapsulated attribute-level {@code REQUEST} payloads relative to
 *       baseline ({@code delta.field op d}) or explicit constants/community requirements;
 *   <li>{@link AffineProvenance}: lightweight {@code (rootId, constOffset, concreteWitness)}
 *       tracked during pure simulation so concrete local witnesses automatically lift back to free
 *       symbolic upstream root variables {@code k}.
 * </ol>
 */
public final class SymbolicExpr {

  private SymbolicExpr() {}

  /** Comparison and set-membership operators. */
  public enum Op {
    EQ,
    NE,
    LT,
    LE,
    GT,
    GE,
    CONTAINS,
    NOT_CONTAINS,
    CONTAINS_ALL,
    DISJOINT_FROM
  }

  /** Provenance label explaining why a constant appears in a constraint or requirement. */
  public enum ConstantSource {
    /** Explicit user-specified policy requirement (e.g., MED <= 20). */
    USER_SPEC,
    /** Fixed protocol semantics (e.g., eBGP Pre-Export Reset LP=100, MED=0). */
    PROTOCOL_SEMANTICS,
    /** Derived from a fixed local repair parameter witness theta*. */
    REPAIR_WITNESS
  }

  /** Typed right-hand side of an {@link AffineConstraint}. */
  public static final class Value implements Comparable<Value> {

    public enum Kind {
      BOOLEAN,
      LONG,
      PROTOCOL,
      IP,
      ORIGIN,
      COMMUNITY,
      COMMUNITY_SET,
      STRING_SET,
      LONG_SET,
      RELATIVE_REF
    }

    @Nonnull private final Kind _kind;
    @Nullable private final Boolean _boolValue;
    @Nullable private final Long _longValue;
    @Nullable private final RoutingProtocol _protocolValue;
    @Nullable private final Ip _ipValue;
    @Nullable private final OriginType _originValue;
    @Nullable private final StandardCommunity _communityValue;
    @Nonnull private final ImmutableSortedSet<StandardCommunity> _communitySet;
    @Nonnull private final ImmutableSortedSet<String> _stringSet;
    @Nonnull private final ImmutableSortedSet<Long> _longSet;
    @Nullable private final ObservationRef _refObs;
    private final long _offset;
    @Nullable private final ConstantSource _source;

    private Value(
        @Nonnull Kind kind,
        @Nullable Boolean boolValue,
        @Nullable Long longValue,
        @Nullable RoutingProtocol protocolValue,
        @Nullable Ip ipValue,
        @Nullable OriginType originValue,
        @Nullable StandardCommunity communityValue,
        @Nonnull Collection<StandardCommunity> communitySet,
        @Nonnull Collection<String> stringSet,
        @Nonnull Collection<Long> longSet,
        @Nullable ObservationRef refObs,
        long offset,
        @Nullable ConstantSource source) {
      _kind = requireNonNull(kind, "kind");
      _boolValue = boolValue;
      _longValue = longValue;
      _protocolValue = protocolValue;
      _ipValue = ipValue;
      _originValue = originValue;
      _communityValue = communityValue;
      _communitySet = ImmutableSortedSet.copyOf(communitySet);
      _stringSet = ImmutableSortedSet.copyOf(stringSet);
      _longSet = ImmutableSortedSet.copyOf(longSet);
      _refObs = refObs;
      _offset = offset;
      _source = source;
    }

    public static Value ofBool(boolean value) {
      return new Value(
          Kind.BOOLEAN,
          value,
          null,
          null,
          null,
          null,
          null,
          ImmutableSortedSet.of(),
          ImmutableSortedSet.of(),
          ImmutableSortedSet.of(),
          null,
          0L,
          null);
    }

    public static Value ofLong(long value, @Nonnull ConstantSource source) {
      return new Value(
          Kind.LONG,
          null,
          value,
          null,
          null,
          null,
          null,
          ImmutableSortedSet.of(),
          ImmutableSortedSet.of(),
          ImmutableSortedSet.of(),
          null,
          0L,
          requireNonNull(source, "source"));
    }

    public static Value ofProtocol(@Nonnull RoutingProtocol protocol) {
      return new Value(
          Kind.PROTOCOL,
          null,
          null,
          requireNonNull(protocol, "protocol"),
          null,
          null,
          null,
          ImmutableSortedSet.of(),
          ImmutableSortedSet.of(),
          ImmutableSortedSet.of(),
          null,
          0L,
          null);
    }

    public static Value ofIp(@Nonnull Ip ip) {
      return new Value(
          Kind.IP,
          null,
          null,
          null,
          requireNonNull(ip, "ip"),
          null,
          null,
          ImmutableSortedSet.of(),
          ImmutableSortedSet.of(),
          ImmutableSortedSet.of(),
          null,
          0L,
          null);
    }

    public static Value ofOrigin(@Nonnull OriginType origin) {
      return new Value(
          Kind.ORIGIN,
          null,
          null,
          null,
          null,
          requireNonNull(origin, "origin"),
          null,
          ImmutableSortedSet.of(),
          ImmutableSortedSet.of(),
          ImmutableSortedSet.of(),
          null,
          0L,
          null);
    }

    public static Value ofCommunity(@Nonnull StandardCommunity community) {
      return new Value(
          Kind.COMMUNITY,
          null,
          null,
          null,
          null,
          null,
          requireNonNull(community, "community"),
          ImmutableSortedSet.of(),
          ImmutableSortedSet.of(),
          ImmutableSortedSet.of(),
          null,
          0L,
          null);
    }

    public static Value ofCommunitySet(@Nonnull Collection<StandardCommunity> set) {
      return new Value(
          Kind.COMMUNITY_SET,
          null,
          null,
          null,
          null,
          null,
          null,
          requireNonNull(set, "set"),
          ImmutableSortedSet.of(),
          ImmutableSortedSet.of(),
          null,
          0L,
          null);
    }

    public static Value ofStringSet(@Nonnull Collection<String> set) {
      return new Value(
          Kind.STRING_SET,
          null,
          null,
          null,
          null,
          null,
          null,
          ImmutableSortedSet.of(),
          requireNonNull(set, "set"),
          ImmutableSortedSet.of(),
          null,
          0L,
          null);
    }

    public static Value ofLongSet(@Nonnull Collection<Long> set) {
      return new Value(
          Kind.LONG_SET,
          null,
          null,
          null,
          null,
          null,
          null,
          ImmutableSortedSet.of(),
          ImmutableSortedSet.of(),
          requireNonNull(set, "set"),
          null,
          0L,
          null);
    }

    /** Constant-offset relative reference {@code refObs + offset} (e.g., {@code r2.len + 1}). */
    public static Value relativeRef(@Nonnull ObservationRef refObs, long offset) {
      requireNonNull(refObs, "refObs");
      checkArgument(
          refObs.getField().getValueType() == ValueType.LONG,
          "RELATIVE_REF requires a LONG field, got %s",
          refObs.getField());
      return new Value(
          Kind.RELATIVE_REF,
          null,
          null,
          null,
          null,
          null,
          null,
          ImmutableSortedSet.of(),
          ImmutableSortedSet.of(),
          ImmutableSortedSet.of(),
          refObs,
          offset,
          null);
    }

    @Nonnull
    public Kind getKind() {
      return _kind;
    }

    @Nullable
    public Boolean getBoolValue() {
      return _boolValue;
    }

    @Nullable
    public Long getLongValue() {
      return _longValue;
    }

    @Nullable
    public RoutingProtocol getProtocolValue() {
      return _protocolValue;
    }

    @Nullable
    public Ip getIpValue() {
      return _ipValue;
    }

    @Nullable
    public OriginType getOriginValue() {
      return _originValue;
    }

    @Nullable
    public StandardCommunity getCommunityValue() {
      return _communityValue;
    }

    @Nonnull
    public SortedSet<StandardCommunity> getCommunitySet() {
      return _communitySet;
    }

    @Nonnull
    public SortedSet<String> getStringSet() {
      return _stringSet;
    }

    @Nonnull
    public SortedSet<Long> getLongSet() {
      return _longSet;
    }

    @Nullable
    public ObservationRef getRefObs() {
      return _refObs;
    }

    public long getOffset() {
      return _offset;
    }

    @Nullable
    public ConstantSource getSource() {
      return _source;
    }

    @Nonnull
    public String canonicalKey() {
      switch (_kind) {
        case BOOLEAN:
          return "BOOL:" + _boolValue;
        case LONG:
          return "LONG:" + _longValue;
        case PROTOCOL:
          return "PROTO:" + _protocolValue.name();
        case IP:
          return "IP:" + _ipValue;
        case ORIGIN:
          return "ORIGIN:" + _originValue.name();
        case COMMUNITY:
          return "COMM:" + _communityValue;
        case COMMUNITY_SET:
          return "COMM_SET:" + _communitySet;
        case STRING_SET:
          return "STR_SET:" + _stringSet;
        case LONG_SET:
          return "LONG_SET:" + _longSet;
        case RELATIVE_REF:
          return "REF:" + _refObs.canonicalKey() + "+" + _offset;
        default:
          throw new IllegalStateException("Unexpected value kind: " + _kind);
      }
    }

    @Override
    public int compareTo(@Nonnull Value other) {
      return canonicalKey().compareTo(other.canonicalKey());
    }

    @Override
    public boolean equals(Object o) {
      if (this == o) {
        return true;
      }
      if (!(o instanceof Value)) {
        return false;
      }
      Value that = (Value) o;
      return _offset == that._offset
          && _kind == that._kind
          && Objects.equals(_boolValue, that._boolValue)
          && Objects.equals(_longValue, that._longValue)
          && _protocolValue == that._protocolValue
          && Objects.equals(_ipValue, that._ipValue)
          && _originValue == that._originValue
          && Objects.equals(_communityValue, that._communityValue)
          && _communitySet.equals(that._communitySet)
          && _stringSet.equals(that._stringSet)
          && _longSet.equals(that._longSet)
          && Objects.equals(_refObs, that._refObs);
    }

    @Override
    public int hashCode() {
      return Objects.hash(
          _kind,
          _boolValue,
          _longValue,
          _protocolValue,
          _ipValue,
          _originValue,
          _communityValue,
          _communitySet,
          _stringSet,
          _longSet,
          _refObs,
          _offset);
    }

    @Override
    public String toString() {
      if (_kind == Kind.RELATIVE_REF && _refObs != null) {
        if (_offset == 0L) {
          return _refObs.toString();
        }
        return _refObs + (_offset > 0 ? "+" : "") + _offset;
      }
      return canonicalKey();
    }
  }

  /** Strongly typed symbolic constraint {@code lhs op rhs} over {@link ObservationRef}. */
  public static final class AffineConstraint implements Comparable<AffineConstraint> {
    @Nonnull private final ObservationRef _lhs;
    @Nonnull private final Op _op;
    @Nonnull private final Value _rhs;

    public AffineConstraint(@Nonnull ObservationRef lhs, @Nonnull Op op, @Nonnull Value rhs) {
      _lhs = requireNonNull(lhs, "lhs");
      _op = requireNonNull(op, "op");
      _rhs = requireNonNull(rhs, "rhs");
      validate(_lhs.getField(), _op, _rhs);
    }

    private static void validate(Field field, Op op, Value rhs) {
      ValueType vt = field.getValueType();
      switch (vt) {
        case BOOLEAN:
          checkArgument(op == Op.EQ || op == Op.NE, "Boolean field only supports EQ/NE");
          checkArgument(rhs.getKind() == Value.Kind.BOOLEAN, "Boolean field requires BOOLEAN rhs");
          break;
        case LONG:
          checkArgument(
              op == Op.EQ || op == Op.NE || op == Op.LT || op == Op.LE || op == Op.GT || op == Op.GE,
              "Numeric field does not support %s",
              op);
          checkArgument(
              rhs.getKind() == Value.Kind.LONG || rhs.getKind() == Value.Kind.RELATIVE_REF,
              "Numeric field requires LONG or RELATIVE_REF rhs");
          break;
        case PROTOCOL:
          checkArgument(op == Op.EQ || op == Op.NE, "Protocol field only supports EQ/NE");
          checkArgument(rhs.getKind() == Value.Kind.PROTOCOL, "Protocol field requires PROTOCOL");
          break;
        case IP:
          checkArgument(op == Op.EQ || op == Op.NE, "IP field only supports EQ/NE");
          checkArgument(rhs.getKind() == Value.Kind.IP, "IP field requires IP");
          break;
        case ORIGIN:
          checkArgument(op == Op.EQ || op == Op.NE, "Origin field only supports EQ/NE");
          checkArgument(rhs.getKind() == Value.Kind.ORIGIN, "Origin field requires ORIGIN");
          break;
        case COMMUNITY_SET:
          validateSet(op, rhs, Value.Kind.COMMUNITY, Value.Kind.COMMUNITY_SET);
          break;
        case STRING_SET:
          checkArgument(
              op == Op.EQ || op == Op.NE || op == Op.CONTAINS_ALL || op == Op.DISJOINT_FROM,
              "STRING_SET does not support %s",
              op);
          checkArgument(rhs.getKind() == Value.Kind.STRING_SET, "STRING_SET requires STRING_SET");
          break;
        case LONG_SET:
          checkArgument(
              op == Op.EQ || op == Op.NE || op == Op.CONTAINS_ALL || op == Op.DISJOINT_FROM,
              "LONG_SET does not support %s",
              op);
          checkArgument(rhs.getKind() == Value.Kind.LONG_SET, "LONG_SET requires LONG_SET");
          break;
        default:
          throw new IllegalStateException("Unexpected value type: " + vt);
      }
    }

    private static void validateSet(
        Op op, Value rhs, Value.Kind elemKind, Value.Kind setKind) {
      if (op == Op.CONTAINS || op == Op.NOT_CONTAINS) {
        checkArgument(rhs.getKind() == elemKind, "Operator %s requires %s", op, elemKind);
      } else if (op == Op.EQ || op == Op.NE || op == Op.CONTAINS_ALL || op == Op.DISJOINT_FROM) {
        checkArgument(rhs.getKind() == setKind, "Operator %s requires %s", op, setKind);
      } else {
        throw new IllegalArgumentException("Set field does not support operator " + op);
      }
    }

    @Nonnull
    public ObservationRef getLhs() {
      return _lhs;
    }

    @Nonnull
    public Op getOp() {
      return _op;
    }

    @Nonnull
    public Value getRhs() {
      return _rhs;
    }

    @Nonnull
    public String canonicalKey() {
      return _lhs.canonicalKey() + "|" + _op.name() + "|" + _rhs.canonicalKey();
    }

    @Override
    public int compareTo(@Nonnull AffineConstraint other) {
      return canonicalKey().compareTo(other.canonicalKey());
    }

    @Override
    public boolean equals(Object o) {
      if (this == o) {
        return true;
      }
      if (!(o instanceof AffineConstraint)) {
        return false;
      }
      AffineConstraint that = (AffineConstraint) o;
      return _lhs.equals(that._lhs) && _op == that._op && _rhs.equals(that._rhs);
    }

    @Override
    public int hashCode() {
      return Objects.hash(_lhs, _op, _rhs);
    }

    @Override
    public String toString() {
      return _lhs + " " + _op.name().toLowerCase() + " " + _rhs;
    }
  }

  /**
   * Encapsulated attribute-level {@code REQUEST} requirement sent from consumer to a single
   * provider without leaking third-party device references.
   *
   * <p>Supports relative delta demands ({@code delta.AS_PATH_LEN == +1}, {@code delta.AS_PATH_LEN
   * == -2}), explicit constant requirements, and community membership demands.
   */
  public static final class DeltaRequirement implements Comparable<DeltaRequirement> {

    public enum Mode {
      /** Relative shift compared to the current baseline value on {@code target}. */
      DELTA_FROM_BASELINE,
      /** Explicit target value (user spec or protocol constant). */
      EXPLICIT_VALUE
    }

    @Nonnull private final ObservationRef _target;
    @Nonnull private final Mode _mode;
    @Nonnull private final Op _op;
    @Nonnull private final Value _value;

    private DeltaRequirement(
        @Nonnull ObservationRef target,
        @Nonnull Mode mode,
        @Nonnull Op op,
        @Nonnull Value value) {
      _target = requireNonNull(target, "target");
      _mode = requireNonNull(mode, "mode");
      _op = requireNonNull(op, "op");
      _value = requireNonNull(value, "value");
      if (_mode == Mode.DELTA_FROM_BASELINE) {
        checkArgument(
            _target.getField().getValueType() == ValueType.LONG,
            "DELTA_FROM_BASELINE requires a numeric LONG field, got %s",
            _target.getField());
        checkArgument(
            _value.getKind() == Value.Kind.LONG,
            "DELTA_FROM_BASELINE requires a LONG delta value");
        checkArgument(
            _op == Op.EQ || _op == Op.LE || _op == Op.GE || _op == Op.LT || _op == Op.GT,
            "DELTA_FROM_BASELINE does not support operator %s",
            _op);
      } else {
        // Validate explicit value against target field type using AffineConstraint rules.
        checkArgument(
            _value.getKind() != Value.Kind.RELATIVE_REF,
            "EXPLICIT_VALUE DeltaRequirement must not leak cross-device RELATIVE_REF");
        new AffineConstraint(_target, _op, _value);
      }
    }

    /** Creates a relative baseline delta demand (e.g., {@code delta.as_path_len == +1}). */
    @Nonnull
    public static DeltaRequirement deltaFromBaseline(
        @Nonnull ObservationRef target, @Nonnull Op op, long delta) {
      return new DeltaRequirement(
          target, Mode.DELTA_FROM_BASELINE, op, Value.ofLong(delta, ConstantSource.REPAIR_WITNESS));
    }

    /** Creates an explicit target value demand (e.g., {@code PRESENT == false}, {@code MED <= 20}). */
    @Nonnull
    public static DeltaRequirement explicitValue(
        @Nonnull ObservationRef target, @Nonnull Op op, @Nonnull Value value) {
      return new DeltaRequirement(target, Mode.EXPLICIT_VALUE, op, value);
    }

    @Nonnull
    public ObservationRef getTarget() {
      return _target;
    }

    @Nonnull
    public Mode getMode() {
      return _mode;
    }

    @Nonnull
    public Op getOp() {
      return _op;
    }

    @Nonnull
    public Value getValue() {
      return _value;
    }

    @Nonnull
    public String canonicalKey() {
      return _mode.name()
          + "|"
          + _target.canonicalKey()
          + "|"
          + _op.name()
          + "|"
          + _value.canonicalKey();
    }

    @Override
    public int compareTo(@Nonnull DeltaRequirement other) {
      return canonicalKey().compareTo(other.canonicalKey());
    }

    @Override
    public boolean equals(Object o) {
      if (this == o) {
        return true;
      }
      if (!(o instanceof DeltaRequirement)) {
        return false;
      }
      DeltaRequirement that = (DeltaRequirement) o;
      return _target.equals(that._target)
          && _mode == that._mode
          && _op == that._op
          && _value.equals(that._value);
    }

    @Override
    public int hashCode() {
      return Objects.hash(_target, _mode, _op, _value);
    }

    @Override
    public String toString() {
      if (_mode == Mode.DELTA_FROM_BASELINE) {
        return "delta(" + _target + ") " + _op.name().toLowerCase() + " " + _value.getLongValue();
      }
      return _target + " " + _op.name().toLowerCase() + " " + _value;
    }
  }

  /**
   * Affine symbolic provenance {@code root + offset} (or pure constant when {@code root == null})
   * paired with its concrete simulation witness value.
   *
   * <p>Propagated through pure forward simulation so that concrete local repair witnesses
   * automatically lift back into universal symbolic relations ({@code k + c1 == k + c2} for all
   * free root values {@code k}) without invoking an SMT solver.
   */
  public static final class AffineProvenance {
    @Nullable private final ObservationRef _root;
    private final long _offset;
    private final long _concreteWitness;

    private AffineProvenance(
        @Nullable ObservationRef root, long offset, long concreteWitness) {
      _root = root;
      _offset = offset;
      _concreteWitness = concreteWitness;
    }

    /** Creates a free symbolic root variable anchored at its baseline concrete witness. */
    @Nonnull
    public static AffineProvenance freeRoot(@Nonnull ObservationRef root, long concreteWitness) {
      return new AffineProvenance(requireNonNull(root, "root"), 0L, concreteWitness);
    }

    /** Creates an overwritten constant (severs upstream root dependency, e.g. eBGP MED=0). */
    @Nonnull
    public static AffineProvenance constant(long value) {
      return new AffineProvenance(null, value, value);
    }

    /** Shifts this provenance by a known constant delta (e.g. eBGP hop +1, prepend +d, IGP +c). */
    @Nonnull
    public AffineProvenance shift(long delta) {
      if (_root == null) {
        return constant(Math.addExact(_concreteWitness, delta));
      }
      return new AffineProvenance(
          _root, Math.addExact(_offset, delta), Math.addExact(_concreteWitness, delta));
    }

    public boolean isConstant() {
      return _root == null;
    }

    @Nullable
    public ObservationRef getRoot() {
      return _root;
    }

    public long getOffset() {
      return _offset;
    }

    public long getConcreteWitness() {
      return _concreteWitness;
    }

    /**
     * Returns {@code true} iff {@code this} and {@code other} are algebraically equal for ALL
     * valuations of any free symbolic root variable (not merely equal on the concrete witness).
     */
    public boolean isSymbolicallyEqual(@Nonnull AffineProvenance other) {
      requireNonNull(other, "other");
      if (_root == null && other._root == null) {
        return _concreteWitness == other._concreteWitness;
      }
      return Objects.equals(_root, other._root) && _offset == other._offset;
    }

    /**
     * If {@code this} and {@code other} share the same free root (or are both constants), returns
     * their exact symbolic difference {@code this - other}; otherwise {@code null}.
     */
    @Nullable
    public Long exactSymbolicDifference(@Nonnull AffineProvenance other) {
      requireNonNull(other, "other");
      if (_root == null && other._root == null) {
        return _concreteWitness - other._concreteWitness;
      }
      if (Objects.equals(_root, other._root)) {
        return _offset - other._offset;
      }
      return null;
    }

    /**
     * Emits the symbolic transfer guarantee for {@code outputRef}: either {@code outputRef ==
     * root + offset} (symbolic) or {@code outputRef == const} (overwritten constant).
     */
    @Nonnull
    public AffineConstraint toTransferGuarantee(
        @Nonnull ObservationRef outputRef, @Nonnull ConstantSource constSource) {
      if (_root == null) {
        return new AffineConstraint(outputRef, Op.EQ, Value.ofLong(_concreteWitness, constSource));
      }
      return new AffineConstraint(outputRef, Op.EQ, Value.relativeRef(_root, _offset));
    }

    @Override
    public boolean equals(Object o) {
      if (this == o) {
        return true;
      }
      if (!(o instanceof AffineProvenance)) {
        return false;
      }
      AffineProvenance that = (AffineProvenance) o;
      return _offset == that._offset
          && _concreteWitness == that._concreteWitness
          && Objects.equals(_root, that._root);
    }

    @Override
    public int hashCode() {
      return Objects.hash(_root, _offset, _concreteWitness);
    }

    @Override
    public String toString() {
      if (_root == null) {
        return Long.toString(_concreteWitness);
      }
      return _root + (_offset >= 0 ? "+" : "") + _offset + " (witness=" + _concreteWitness + ")";
    }
  }
}
