package org.batfish.starloom.model;

import static com.google.common.base.Preconditions.checkArgument;
import static java.util.Objects.requireNonNull;

import com.google.common.collect.ImmutableSortedSet;
import java.util.Collection;
import java.util.Objects;
import java.util.SortedSet;
import javax.annotation.Nonnull;
import javax.annotation.Nullable;
import org.batfish.datamodel.Configuration;
import org.batfish.datamodel.Ip;
import org.batfish.datamodel.RoutingProtocol;
import org.batfish.datamodel.bgp.community.StandardCommunity;

/**
 * Strongly typed symbolic route or forwarding constraint aligned with router-level assume-guarantee
 * interfaces ({@code A_R => G_R}).
 *
 * <p>Observations are restricted strictly to two cross-device stages: {@link
 * ObservationStage#BEST_ROUTE} (overall best route) and {@link ObservationStage#FORWARDING}
 * (control-forwarding decisions). Absent routes evaluate every attribute constraint other than
 * {@code PRESENT == false} to {@code false}.
 */
public final class SymbolicConstraint implements Comparable<SymbolicConstraint> {

  /** Cross-device interface observation stage. */
  public enum ObservationStage {
    BEST_ROUTE,
    FORWARDING
  }

  /** Value type domain of a constrained route or forwarding field. */
  public enum ValueType {
    BOOLEAN,
    LONG,
    STRING,
    PROTOCOL,
    IP,
    COMMUNITY_SET,
    STRING_SET
  }

  /**
   * Typed fields observable at {@link ObservationStage#BEST_ROUTE} or {@link
   * ObservationStage#FORWARDING}.
   */
  public enum RouteField {
    PRESENT(null, ValueType.BOOLEAN),
    PROTOCOL(ObservationStage.BEST_ROUTE, ValueType.PROTOCOL),
    AS_PATH_LEN(ObservationStage.BEST_ROUTE, ValueType.LONG),
    LOCAL_PREF(ObservationStage.BEST_ROUTE, ValueType.LONG),
    MED(ObservationStage.BEST_ROUTE, ValueType.LONG),
    METRIC(ObservationStage.BEST_ROUTE, ValueType.LONG),
    ADMIN_DISTANCE(ObservationStage.BEST_ROUTE, ValueType.LONG),
    TAG(ObservationStage.BEST_ROUTE, ValueType.LONG),
    COMMUNITIES(ObservationStage.BEST_ROUTE, ValueType.COMMUNITY_SET),
    NEXT_HOP_IP(ObservationStage.BEST_ROUTE, ValueType.IP),
    LEARNED_FROM_IBGP(ObservationStage.BEST_ROUTE, ValueType.BOOLEAN),
    ROUTE_SUBTYPE(ObservationStage.BEST_ROUTE, ValueType.STRING),
    NEXT_HOPS(ObservationStage.FORWARDING, ValueType.STRING_SET),
    NEXT_HOP_COUNT(ObservationStage.FORWARDING, ValueType.LONG),
    WAYPOINT_ALL_PATHS(ObservationStage.FORWARDING, ValueType.BOOLEAN),
    LOAD_BALANCING_MATCH(ObservationStage.FORWARDING, ValueType.BOOLEAN),
    DATA_PLANE_PERMITTED(ObservationStage.FORWARDING, ValueType.BOOLEAN);

    @Nullable private final ObservationStage _requiredStage;
    @Nonnull private final ValueType _valueType;

    RouteField(@Nullable ObservationStage requiredStage, @Nonnull ValueType valueType) {
      _requiredStage = requiredStage;
      _valueType = valueType;
    }

    public boolean supportsStage(@Nonnull ObservationStage stage) {
      return _requiredStage == null || _requiredStage == stage;
    }

    @Nonnull
    public ValueType getValueType() {
      return _valueType;
    }
  }

  /** Comparison and set-membership operators. */
  public enum ConstraintOp {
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

  /**
   * Fully qualified observation coordinate on a device.
   *
   * <p>{@code qualifier} carries required context for scoped forwarding fields: the waypoint device
   * name for {@link RouteField#WAYPOINT_ALL_PATHS}, or the optional egress interface/peer name for
   * {@link RouteField#DATA_PLANE_PERMITTED}.
   */
  public static final class ObservationPoint implements Comparable<ObservationPoint> {
    @Nonnull private final String _vrf;
    @Nonnull private final String _device;
    @Nonnull private final ObservationStage _stage;
    @Nonnull private final PrefixTarget _target;
    @Nonnull private final RouteField _field;
    @Nullable private final String _qualifier;

    public ObservationPoint(
        @Nonnull String vrf,
        @Nonnull String device,
        @Nonnull ObservationStage stage,
        @Nonnull PrefixTarget target,
        @Nonnull RouteField field,
        @Nullable String qualifier) {
      _vrf = requireNonNull(vrf, "vrf");
      _device = requireNonNull(device, "device");
      _stage = requireNonNull(stage, "stage");
      _target = requireNonNull(target, "target");
      _field = requireNonNull(field, "field");
      _qualifier = qualifier;
      checkArgument(!_vrf.trim().isEmpty(), "vrf must not be blank");
      checkArgument(!_device.trim().isEmpty(), "device must not be blank");
      checkArgument(
          _field.supportsStage(_stage), "Field %s is not valid at stage %s", _field, _stage);
      if (_field == RouteField.WAYPOINT_ALL_PATHS) {
        checkArgument(
            _qualifier != null && !_qualifier.trim().isEmpty(),
            "WAYPOINT_ALL_PATHS requires waypoint device qualifier");
      } else if (_field == RouteField.LOAD_BALANCING_MATCH) {
        checkArgument(
            _qualifier != null && !_qualifier.trim().isEmpty(),
            "LOAD_BALANCING_MATCH requires positive integer k qualifier");
        int k;
        try {
          k = Integer.parseInt(_qualifier.trim());
        } catch (NumberFormatException e) {
          throw new IllegalArgumentException(
              "LOAD_BALANCING_MATCH qualifier must be an integer, got: " + _qualifier, e);
        }
        checkArgument(k > 0, "LOAD_BALANCING_MATCH qualifier k must be > 0, got %s", k);
      } else if (_qualifier != null) {
        checkArgument(!_qualifier.trim().isEmpty(), "qualifier must not be blank when non-null");
      }
    }

    public static ObservationPoint bestRoute(
        @Nonnull String device, @Nonnull PrefixTarget target, @Nonnull RouteField field) {
      return bestRoute(Configuration.DEFAULT_VRF_NAME, device, target, field);
    }

    public static ObservationPoint bestRoute(
        @Nonnull String vrf,
        @Nonnull String device,
        @Nonnull PrefixTarget target,
        @Nonnull RouteField field) {
      return new ObservationPoint(vrf, device, ObservationStage.BEST_ROUTE, target, field, null);
    }

    public static ObservationPoint forwarding(
        @Nonnull String device, @Nonnull PrefixTarget target, @Nonnull RouteField field) {
      return forwarding(Configuration.DEFAULT_VRF_NAME, device, target, field);
    }

    public static ObservationPoint forwarding(
        @Nonnull String vrf,
        @Nonnull String device,
        @Nonnull PrefixTarget target,
        @Nonnull RouteField field) {
      return new ObservationPoint(vrf, device, ObservationStage.FORWARDING, target, field, null);
    }

    public static ObservationPoint forwardingScoped(
        @Nonnull String device,
        @Nonnull PrefixTarget target,
        @Nonnull RouteField field,
        @Nonnull String qualifier) {
      return forwardingScoped(Configuration.DEFAULT_VRF_NAME, device, target, field, qualifier);
    }

    public static ObservationPoint forwardingScoped(
        @Nonnull String vrf,
        @Nonnull String device,
        @Nonnull PrefixTarget target,
        @Nonnull RouteField field,
        @Nonnull String qualifier) {
      return new ObservationPoint(
          vrf, device, ObservationStage.FORWARDING, target, field, qualifier);
    }

    @Nonnull
    public String getVrf() {
      return _vrf;
    }

    @Nonnull
    public String getDevice() {
      return _device;
    }

    @Nonnull
    public ObservationStage getStage() {
      return _stage;
    }

    @Nonnull
    public PrefixTarget getTarget() {
      return _target;
    }

    @Nonnull
    public RouteField getField() {
      return _field;
    }

    @Nullable
    public String getQualifier() {
      return _qualifier;
    }

    @Nonnull
    public String canonicalKey() {
      return _vrf
          + "|"
          + _device
          + "|"
          + _stage.name()
          + "|"
          + _target.canonicalKey()
          + "|"
          + _field.name()
          + "|"
          + (_qualifier == null ? "" : _qualifier);
    }

    @Override
    public int compareTo(@Nonnull ObservationPoint other) {
      return canonicalKey().compareTo(other.canonicalKey());
    }

    @Override
    public String toString() {
      String base =
          _device
              + "."
              + (_stage == ObservationStage.BEST_ROUTE ? "best" : "fib")
              + "["
              + _target
              + "]."
              + _field.name().toLowerCase();
      return _qualifier == null ? base : base + "(" + _qualifier + ")";
    }

    @Override
    public boolean equals(Object o) {
      if (this == o) {
        return true;
      }
      if (!(o instanceof ObservationPoint)) {
        return false;
      }
      ObservationPoint that = (ObservationPoint) o;
      return _vrf.equals(that._vrf)
          && _device.equals(that._device)
          && _stage == that._stage
          && _target.equals(that._target)
          && _field == that._field
          && Objects.equals(_qualifier, that._qualifier);
    }

    @Override
    public int hashCode() {
      return Objects.hash(_vrf, _device, _stage, _target, _field, _qualifier);
    }
  }

  /** Typed right-hand side of a {@link SymbolicConstraint}. */
  public static final class ConstraintValue implements Comparable<ConstraintValue> {

    public enum Kind {
      BOOLEAN,
      LONG,
      STRING,
      PROTOCOL,
      IP,
      COMMUNITY,
      COMMUNITY_SET,
      STRING_SET,
      RELATIVE_REF
    }

    @Nonnull private final Kind _kind;
    @Nullable private final Boolean _boolValue;
    @Nullable private final Long _longValue;
    @Nullable private final String _stringValue;
    @Nullable private final RoutingProtocol _protocolValue;
    @Nullable private final Ip _ipValue;
    @Nullable private final StandardCommunity _communityValue;
    @Nonnull private final ImmutableSortedSet<StandardCommunity> _communitySet;
    @Nonnull private final ImmutableSortedSet<String> _stringSet;
    @Nullable private final ObservationPoint _refPoint;
    private final long _offset;

    private ConstraintValue(
        @Nonnull Kind kind,
        @Nullable Boolean boolValue,
        @Nullable Long longValue,
        @Nullable String stringValue,
        @Nullable RoutingProtocol protocolValue,
        @Nullable Ip ipValue,
        @Nullable StandardCommunity communityValue,
        @Nonnull Collection<StandardCommunity> communitySet,
        @Nonnull Collection<String> stringSet,
        @Nullable ObservationPoint refPoint,
        long offset) {
      _kind = requireNonNull(kind, "kind");
      _boolValue = boolValue;
      _longValue = longValue;
      _stringValue = stringValue;
      _protocolValue = protocolValue;
      _ipValue = ipValue;
      _communityValue = communityValue;
      _communitySet = ImmutableSortedSet.copyOf(communitySet);
      _stringSet = ImmutableSortedSet.copyOf(stringSet);
      _refPoint = refPoint;
      _offset = offset;
    }

    public static ConstraintValue ofBool(boolean value) {
      return new ConstraintValue(
          Kind.BOOLEAN,
          value,
          null,
          null,
          null,
          null,
          null,
          ImmutableSortedSet.of(),
          ImmutableSortedSet.of(),
          null,
          0L);
    }

    public static ConstraintValue ofLong(long value) {
      return new ConstraintValue(
          Kind.LONG,
          null,
          value,
          null,
          null,
          null,
          null,
          ImmutableSortedSet.of(),
          ImmutableSortedSet.of(),
          null,
          0L);
    }

    public static ConstraintValue ofString(@Nonnull String value) {
      return new ConstraintValue(
          Kind.STRING,
          null,
          null,
          requireNonNull(value, "value"),
          null,
          null,
          null,
          ImmutableSortedSet.of(),
          ImmutableSortedSet.of(),
          null,
          0L);
    }

    public static ConstraintValue ofProtocol(@Nonnull RoutingProtocol protocol) {
      return new ConstraintValue(
          Kind.PROTOCOL,
          null,
          null,
          null,
          requireNonNull(protocol, "protocol"),
          null,
          null,
          ImmutableSortedSet.of(),
          ImmutableSortedSet.of(),
          null,
          0L);
    }

    public static ConstraintValue ofIp(@Nonnull Ip ip) {
      return new ConstraintValue(
          Kind.IP,
          null,
          null,
          null,
          null,
          requireNonNull(ip, "ip"),
          null,
          ImmutableSortedSet.of(),
          ImmutableSortedSet.of(),
          null,
          0L);
    }

    public static ConstraintValue ofCommunity(@Nonnull StandardCommunity community) {
      return new ConstraintValue(
          Kind.COMMUNITY,
          null,
          null,
          null,
          null,
          null,
          requireNonNull(community, "community"),
          ImmutableSortedSet.of(),
          ImmutableSortedSet.of(),
          null,
          0L);
    }

    public static ConstraintValue ofCommunitySet(@Nonnull Collection<StandardCommunity> set) {
      return new ConstraintValue(
          Kind.COMMUNITY_SET,
          null,
          null,
          null,
          null,
          null,
          null,
          requireNonNull(set, "set"),
          ImmutableSortedSet.of(),
          null,
          0L);
    }

    public static ConstraintValue ofStringSet(@Nonnull Collection<String> set) {
      return new ConstraintValue(
          Kind.STRING_SET,
          null,
          null,
          null,
          null,
          null,
          null,
          ImmutableSortedSet.of(),
          requireNonNull(set, "set"),
          null,
          0L);
    }

    public static ConstraintValue relativeRef(@Nonnull ObservationPoint refPoint, long offset) {
      requireNonNull(refPoint, "refPoint");
      checkArgument(
          refPoint.getField().getValueType() == ValueType.LONG,
          "RelativeFieldRef requires a numeric LONG field, got %s",
          refPoint.getField());
      return new ConstraintValue(
          Kind.RELATIVE_REF,
          null,
          null,
          null,
          null,
          null,
          null,
          ImmutableSortedSet.of(),
          ImmutableSortedSet.of(),
          refPoint,
          offset);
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
    public String getStringValue() {
      return _stringValue;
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

    @Nullable
    public ObservationPoint getRefPoint() {
      return _refPoint;
    }

    public long getOffset() {
      return _offset;
    }

    @Nonnull
    public String canonicalKey() {
      switch (_kind) {
        case BOOLEAN:
          return "BOOL:" + _boolValue;
        case LONG:
          return "LONG:" + _longValue;
        case STRING:
          return "STR:" + _stringValue;
        case PROTOCOL:
          return "PROTO:" + _protocolValue.name();
        case IP:
          return "IP:" + _ipValue;
        case COMMUNITY:
          return "COMM:" + _communityValue;
        case COMMUNITY_SET:
          return "COMM_SET:" + _communitySet;
        case STRING_SET:
          return "STR_SET:" + _stringSet;
        case RELATIVE_REF:
          return "REF:" + _refPoint.canonicalKey() + "+" + _offset;
        default:
          throw new IllegalStateException("Unexpected value kind: " + _kind);
      }
    }

    @Override
    public int compareTo(@Nonnull ConstraintValue other) {
      return canonicalKey().compareTo(other.canonicalKey());
    }

    @Override
    public String toString() {
      if (_kind == Kind.RELATIVE_REF) {
        if (_offset == 0L) {
          return _refPoint.toString();
        }
        return _refPoint + (_offset > 0 ? "+" : "") + _offset;
      }
      return canonicalKey();
    }

    @Override
    public boolean equals(Object o) {
      if (this == o) {
        return true;
      }
      if (!(o instanceof ConstraintValue)) {
        return false;
      }
      ConstraintValue that = (ConstraintValue) o;
      return _offset == that._offset
          && _kind == that._kind
          && Objects.equals(_boolValue, that._boolValue)
          && Objects.equals(_longValue, that._longValue)
          && Objects.equals(_stringValue, that._stringValue)
          && _protocolValue == that._protocolValue
          && Objects.equals(_ipValue, that._ipValue)
          && Objects.equals(_communityValue, that._communityValue)
          && _communitySet.equals(that._communitySet)
          && _stringSet.equals(that._stringSet)
          && Objects.equals(_refPoint, that._refPoint);
    }

    @Override
    public int hashCode() {
      return Objects.hash(
          _kind,
          _boolValue,
          _longValue,
          _stringValue,
          _protocolValue,
          _ipValue,
          _communityValue,
          _communitySet,
          _stringSet,
          _refPoint,
          _offset);
    }
  }

  @Nonnull private final ObservationPoint _lhs;
  @Nonnull private final ConstraintOp _op;
  @Nonnull private final ConstraintValue _rhs;

  public SymbolicConstraint(
      @Nonnull ObservationPoint lhs, @Nonnull ConstraintOp op, @Nonnull ConstraintValue rhs) {
    _lhs = requireNonNull(lhs, "lhs");
    _op = requireNonNull(op, "op");
    _rhs = requireNonNull(rhs, "rhs");
    validateTypeCompatibility(_lhs.getField(), _op, _rhs);
  }

  private static void validateTypeCompatibility(
      RouteField field, ConstraintOp op, ConstraintValue rhs) {
    ValueType fieldType = field.getValueType();
    switch (fieldType) {
      case BOOLEAN:
        checkArgument(
            op == ConstraintOp.EQ || op == ConstraintOp.NE,
            "Boolean field %s only supports EQ/NE, got %s",
            field,
            op);
        checkArgument(
            rhs.getKind() == ConstraintValue.Kind.BOOLEAN,
            "Boolean field %s requires BOOLEAN value, got %s",
            field,
            rhs.getKind());
        break;
      case LONG:
        checkArgument(
            op == ConstraintOp.EQ
                || op == ConstraintOp.NE
                || op == ConstraintOp.LT
                || op == ConstraintOp.LE
                || op == ConstraintOp.GT
                || op == ConstraintOp.GE,
            "Numeric field %s does not support operator %s",
            field,
            op);
        checkArgument(
            rhs.getKind() == ConstraintValue.Kind.LONG
                || rhs.getKind() == ConstraintValue.Kind.RELATIVE_REF,
            "Numeric field %s requires LONG or RELATIVE_REF value, got %s",
            field,
            rhs.getKind());
        break;
      case STRING:
        checkArgument(
            op == ConstraintOp.EQ || op == ConstraintOp.NE,
            "String field %s only supports EQ/NE, got %s",
            field,
            op);
        checkArgument(
            rhs.getKind() == ConstraintValue.Kind.STRING,
            "String field %s requires STRING value, got %s",
            field,
            rhs.getKind());
        break;
      case PROTOCOL:
        checkArgument(
            op == ConstraintOp.EQ || op == ConstraintOp.NE,
            "Protocol field %s only supports EQ/NE, got %s",
            field,
            op);
        checkArgument(
            rhs.getKind() == ConstraintValue.Kind.PROTOCOL,
            "Protocol field %s requires PROTOCOL value, got %s",
            field,
            rhs.getKind());
        break;
      case IP:
        checkArgument(
            op == ConstraintOp.EQ || op == ConstraintOp.NE,
            "IP field %s only supports EQ/NE, got %s",
            field,
            op);
        checkArgument(
            rhs.getKind() == ConstraintValue.Kind.IP,
            "IP field %s requires IP value, got %s",
            field,
            rhs.getKind());
        break;
      case COMMUNITY_SET:
        validateSetField(
            field, op, rhs, ConstraintValue.Kind.COMMUNITY, ConstraintValue.Kind.COMMUNITY_SET);
        break;
      case STRING_SET:
        validateSetField(
            field, op, rhs, ConstraintValue.Kind.STRING, ConstraintValue.Kind.STRING_SET);
        break;
      default:
        throw new IllegalStateException("Unexpected field type: " + fieldType);
    }
  }

  private static void validateSetField(
      RouteField field,
      ConstraintOp op,
      ConstraintValue rhs,
      ConstraintValue.Kind elementKind,
      ConstraintValue.Kind setKind) {
    if (op == ConstraintOp.CONTAINS || op == ConstraintOp.NOT_CONTAINS) {
      checkArgument(
          rhs.getKind() == elementKind,
          "Operator %s on %s requires %s, got %s",
          op,
          field,
          elementKind,
          rhs.getKind());
    } else if (op == ConstraintOp.EQ
        || op == ConstraintOp.NE
        || op == ConstraintOp.CONTAINS_ALL
        || op == ConstraintOp.DISJOINT_FROM) {
      checkArgument(
          rhs.getKind() == setKind,
          "Operator %s on %s requires %s, got %s",
          op,
          field,
          setKind,
          rhs.getKind());
    } else {
      throw new IllegalArgumentException("Set field " + field + " does not support operator " + op);
    }
  }

  @Nonnull
  public ObservationPoint getLhs() {
    return _lhs;
  }

  @Nonnull
  public ConstraintOp getOp() {
    return _op;
  }

  @Nonnull
  public ConstraintValue getRhs() {
    return _rhs;
  }

  @Nonnull
  public String canonicalKey() {
    return _lhs.canonicalKey() + "|" + _op.name() + "|" + _rhs.canonicalKey();
  }

  @Override
  public int compareTo(@Nonnull SymbolicConstraint other) {
    return canonicalKey().compareTo(other.canonicalKey());
  }

  @Override
  public String toString() {
    return _lhs + " " + _op.name().toLowerCase() + " " + _rhs;
  }

  @Override
  public boolean equals(Object o) {
    if (this == o) {
      return true;
    }
    if (!(o instanceof SymbolicConstraint)) {
      return false;
    }
    SymbolicConstraint that = (SymbolicConstraint) o;
    return _lhs.equals(that._lhs) && _op == that._op && _rhs.equals(that._rhs);
  }

  @Override
  public int hashCode() {
    return Objects.hash(_lhs, _op, _rhs);
  }
}
