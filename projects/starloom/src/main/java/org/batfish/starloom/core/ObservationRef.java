package org.batfish.starloom.core;

import static com.google.common.base.Preconditions.checkArgument;
import static java.util.Objects.requireNonNull;

import java.util.Objects;
import javax.annotation.Nonnull;
import javax.annotation.Nullable;
import org.batfish.datamodel.Prefix;

/**
 * Fully qualified symbolic observation reference across routing protocol boundaries (default VRF).
 *
 * <p>Unambiguously identifies the owner device, observation {@link Stage}, optional protocol {@link
 * Channel} (distinguishing eBGP, iBGP, OSPF, and IS-IS boundaries), {@link RouteKey} (supporting
 * optional BGP Add-Path path identifiers), and typed {@link Field}. Enforces RFC 4271 wire rules at
 * construction time (e.g., {@code LOCAL_PREF} is illegal on an eBGP {@link Stage#ADVERTISEMENT}).
 */
public final class ObservationRef implements Comparable<ObservationRef> {

  /** Cross-device routing interface stage (routing protocols only, default VRF). */
  public enum Stage {
    /** Elected best route in the owner's Main RIB. */
    BEST_ROUTE,
    /** Elected best route in the owner's BGP Loc-RIB (distinct from Main RIB when AD differs). */
    BGP_BEST,
    /**
     * Route advertised across a BGP protocol boundary from {@code owner} to {@code
     * channel.remotePeer}. Owned strictly by the sender ({@code owner}).
     */
    ADVERTISEMENT,
    /**
     * LSDB/SPF-derived logical distance summary for a link-state IGP (OSPF/IS-IS) via {@code
     * channel}, distinct from a distance-vector wire advertisement (RFC 2328 §16.1).
     */
    IGP_LOGICAL_DISTANCE,
    /** Local FIB forwarding decision (pure controlForwarding, orthogonal to future ACL dataForwarding). */
    FORWARDING
  }

  /** Protocol classification for a cross-device {@link Channel}. */
  public enum ChannelKind {
    EBGP,
    IBGP,
    OSPF,
    ISIS
  }

  /** Directed control-plane channel from {@code owner} to {@code remotePeer} (with optional link/session id). */
  public static final class Channel implements Comparable<Channel> {
    @Nonnull private final ChannelKind _kind;
    @Nonnull private final String _remotePeer;
    @Nullable private final String _linkOrSessionId;

    public Channel(@Nonnull ChannelKind kind, @Nonnull String remotePeer) {
      this(kind, remotePeer, null);
    }

    public Channel(
        @Nonnull ChannelKind kind,
        @Nonnull String remotePeer,
        @Nullable String linkOrSessionId) {
      _kind = requireNonNull(kind, "kind");
      _remotePeer = requireNonNull(remotePeer, "remotePeer").trim();
      checkArgument(!_remotePeer.isEmpty(), "remotePeer must not be blank");
      _linkOrSessionId =
          linkOrSessionId == null || linkOrSessionId.trim().isEmpty()
              ? null
              : linkOrSessionId.trim();
    }

    @Nonnull
    public ChannelKind getKind() {
      return _kind;
    }

    @Nonnull
    public String getRemotePeer() {
      return _remotePeer;
    }

    @Nullable
    public String getLinkOrSessionId() {
      return _linkOrSessionId;
    }

    @Nonnull
    public String canonicalKey() {
      String base = _kind.name() + "->" + _remotePeer;
      return _linkOrSessionId == null ? base : base + "@" + _linkOrSessionId;
    }

    @Override
    public int compareTo(@Nonnull Channel other) {
      return canonicalKey().compareTo(other.canonicalKey());
    }

    @Override
    public boolean equals(Object o) {
      if (this == o) {
        return true;
      }
      if (!(o instanceof Channel)) {
        return false;
      }
      Channel that = (Channel) o;
      return _kind == that._kind
          && _remotePeer.equals(that._remotePeer)
          && Objects.equals(_linkOrSessionId, that._linkOrSessionId);
    }

    @Override
    public int hashCode() {
      return Objects.hash(_kind, _remotePeer, _linkOrSessionId);
    }

    @Override
    public String toString() {
      return canonicalKey();
    }
  }

  /**
   * Route identity key combining target {@link Prefix} with an optional BGP Add-Path identifier so
   * multi-path advertisements are never silently collapsed into a single tuple.
   */
  public static final class RouteKey implements Comparable<RouteKey> {
    @Nonnull private final Prefix _prefix;
    @Nullable private final Integer _pathId;

    public RouteKey(@Nonnull Prefix prefix, @Nullable Integer pathId) {
      _prefix = requireNonNull(prefix, "prefix");
      _pathId = pathId;
    }

    @Nonnull
    public static RouteKey of(@Nonnull Prefix prefix) {
      return new RouteKey(prefix, null);
    }

    @Nonnull
    public static RouteKey withPathId(@Nonnull Prefix prefix, int pathId) {
      return new RouteKey(prefix, pathId);
    }

    @Nonnull
    public Prefix getPrefix() {
      return _prefix;
    }

    @Nullable
    public Integer getPathId() {
      return _pathId;
    }

    @Nonnull
    public String canonicalKey() {
      return _pathId == null ? _prefix.toString() : _prefix + "#path:" + _pathId;
    }

    @Override
    public int compareTo(@Nonnull RouteKey other) {
      int c = _prefix.compareTo(other._prefix);
      if (c != 0) {
        return c;
      }
      if (_pathId == null && other._pathId == null) {
        return 0;
      }
      if (_pathId == null) {
        return -1;
      }
      if (other._pathId == null) {
        return 1;
      }
      return Integer.compare(_pathId, other._pathId);
    }

    @Override
    public boolean equals(Object o) {
      if (this == o) {
        return true;
      }
      if (!(o instanceof RouteKey)) {
        return false;
      }
      RouteKey that = (RouteKey) o;
      return _prefix.equals(that._prefix) && Objects.equals(_pathId, that._pathId);
    }

    @Override
    public int hashCode() {
      return Objects.hash(_prefix, _pathId);
    }

    @Override
    public String toString() {
      return canonicalKey();
    }
  }

  /** Value type domain of an observable {@link Field}. */
  public enum ValueType {
    BOOLEAN,
    LONG,
    PROTOCOL,
    IP,
    ORIGIN,
    COMMUNITY_SET,
    STRING_SET,
    LONG_SET
  }

  /** Typed routing and forwarding fields. */
  public enum Field {
    PRESENT(ValueType.BOOLEAN, true, true, true),
    PROTOCOL(ValueType.PROTOCOL, true, true, false),
    ADMIN_DISTANCE(ValueType.LONG, true, false, false),
    LOCAL_PREF(ValueType.LONG, true, true, false),
    AS_PATH_LEN(ValueType.LONG, true, true, false),
    MED(ValueType.LONG, true, true, false),
    METRIC(ValueType.LONG, true, true, false),
    OSPF_EXTERNAL_METRIC(ValueType.LONG, true, true, false),
    COMMUNITIES(ValueType.COMMUNITY_SET, true, true, false),
    NEXT_HOP_IP(ValueType.IP, true, true, false),
    ORIGIN_TYPE(ValueType.ORIGIN, true, true, false),
    RR_ORIGINATOR_ID(ValueType.IP, true, true, false),
    RR_CLUSTER_LIST(ValueType.LONG_SET, true, true, false),
    NEXT_HOPS(ValueType.STRING_SET, false, false, true),
    NEXT_HOP_COUNT(ValueType.LONG, false, false, true),
    LOCALLY_ACCEPTED(ValueType.BOOLEAN, false, false, true),
    WAYPOINT_ALL_PATHS(ValueType.BOOLEAN, false, false, true);

    @Nonnull private final ValueType _valueType;
    private final boolean _allowBestRoute;
    private final boolean _allowAdvertisement;
    private final boolean _allowForwarding;

    Field(
        @Nonnull ValueType valueType,
        boolean allowBestRoute,
        boolean allowAdvertisement,
        boolean allowForwarding) {
      _valueType = valueType;
      _allowBestRoute = allowBestRoute;
      _allowAdvertisement = allowAdvertisement;
      _allowForwarding = allowForwarding;
    }

    @Nonnull
    public ValueType getValueType() {
      return _valueType;
    }

    public boolean supportsStage(@Nonnull Stage stage) {
      switch (stage) {
        case BEST_ROUTE:
        case BGP_BEST:
          return _allowBestRoute;
        case ADVERTISEMENT:
          return _allowAdvertisement;
        case IGP_LOGICAL_DISTANCE:
          return this == PRESENT
              || this == PROTOCOL
              || this == METRIC
              || this == OSPF_EXTERNAL_METRIC;
        case FORWARDING:
          return _allowForwarding;
        default:
          return false;
      }
    }
  }

  @Nonnull private final String _owner;
  @Nonnull private final Stage _stage;
  @Nullable private final Channel _channel;
  @Nonnull private final RouteKey _routeKey;
  @Nonnull private final Field _field;
  @Nullable private final String _qualifier;

  public ObservationRef(
      @Nonnull String owner,
      @Nonnull Stage stage,
      @Nullable Channel channel,
      @Nonnull RouteKey routeKey,
      @Nonnull Field field,
      @Nullable String qualifier) {
    _owner = requireNonNull(owner, "owner").trim();
    _stage = requireNonNull(stage, "stage");
    _channel = channel;
    _routeKey = requireNonNull(routeKey, "routeKey");
    _field = requireNonNull(field, "field");
    _qualifier = qualifier;

    checkArgument(!_owner.isEmpty(), "owner must not be blank");
    checkArgument(_field.supportsStage(_stage), "Field %s is not valid at stage %s", _field, _stage);

    if (_stage == Stage.ADVERTISEMENT) {
      checkArgument(_channel != null, "ADVERTISEMENT stage requires a non-null Channel");
      // RFC 4271 §5.1.5: LOCAL_PREF is non-transitive and MUST NOT appear on an eBGP wire.
      checkArgument(
          !(_channel.getKind() == ChannelKind.EBGP && _field == Field.LOCAL_PREF),
          "LOCAL_PREF is illegal on an eBGP ADVERTISEMENT channel (%s -> %s)",
          _owner,
          _channel.getRemotePeer());
      // RR attributes exist only on iBGP sessions (RFC 4456).
      checkArgument(
          !(_channel.getKind() != ChannelKind.IBGP
              && (_field == Field.RR_ORIGINATOR_ID || _field == Field.RR_CLUSTER_LIST)),
          "Route-reflector field %s is only valid on IBGP channels, got %s",
          _field,
          _channel.getKind());
    } else if (_stage == Stage.IGP_LOGICAL_DISTANCE) {
      checkArgument(_channel != null, "IGP_LOGICAL_DISTANCE stage requires a non-null Channel");
      checkArgument(
          _channel.getKind() == ChannelKind.OSPF || _channel.getKind() == ChannelKind.ISIS,
          "IGP_LOGICAL_DISTANCE requires OSPF or ISIS channel, got %s",
          _channel.getKind());
    } else {
      checkArgument(_channel == null, "Stage %s must not specify a Channel", _stage);
    }

    if (_field == Field.WAYPOINT_ALL_PATHS) {
      checkArgument(
          _qualifier != null && !_qualifier.trim().isEmpty(),
          "WAYPOINT_ALL_PATHS requires a non-blank waypoint device qualifier");
    } else if (_qualifier != null) {
      checkArgument(!_qualifier.trim().isEmpty(), "qualifier must not be blank when non-null");
    }
  }

  @Nonnull
  public static ObservationRef bestRoute(
      @Nonnull String owner, @Nonnull Prefix prefix, @Nonnull Field field) {
    return new ObservationRef(owner, Stage.BEST_ROUTE, null, RouteKey.of(prefix), field, null);
  }

  @Nonnull
  public static ObservationRef bgpBest(
      @Nonnull String owner, @Nonnull Prefix prefix, @Nonnull Field field) {
    return new ObservationRef(owner, Stage.BGP_BEST, null, RouteKey.of(prefix), field, null);
  }

  @Nonnull
  public static ObservationRef igpLogicalDistance(
      @Nonnull String owner,
      @Nonnull ChannelKind igpKind,
      @Nonnull String remotePeer,
      @Nullable String interfaceName,
      @Nonnull Prefix prefix,
      @Nonnull Field field) {
    return new ObservationRef(
        owner,
        Stage.IGP_LOGICAL_DISTANCE,
        new Channel(igpKind, remotePeer, interfaceName),
        RouteKey.of(prefix),
        field,
        null);
  }

  @Nonnull
  public static ObservationRef advertisement(
      @Nonnull String owner,
      @Nonnull ChannelKind channelKind,
      @Nonnull String remotePeer,
      @Nonnull Prefix prefix,
      @Nonnull Field field) {
    return new ObservationRef(
        owner,
        Stage.ADVERTISEMENT,
        new Channel(channelKind, remotePeer),
        RouteKey.of(prefix),
        field,
        null);
  }

  @Nonnull
  public static ObservationRef advertisement(
      @Nonnull String owner,
      @Nonnull ChannelKind channelKind,
      @Nonnull String remotePeer,
      @Nonnull RouteKey routeKey,
      @Nonnull Field field) {
    return new ObservationRef(
        owner, Stage.ADVERTISEMENT, new Channel(channelKind, remotePeer), routeKey, field, null);
  }

  @Nonnull
  public static ObservationRef forwarding(
      @Nonnull String owner, @Nonnull Prefix prefix, @Nonnull Field field) {
    return new ObservationRef(owner, Stage.FORWARDING, null, RouteKey.of(prefix), field, null);
  }

  @Nonnull
  public static ObservationRef waypoint(
      @Nonnull String owner, @Nonnull Prefix prefix, @Nonnull String waypointDevice) {
    return new ObservationRef(
        owner,
        Stage.FORWARDING,
        null,
        RouteKey.of(prefix),
        Field.WAYPOINT_ALL_PATHS,
        waypointDevice);
  }

  @Nonnull
  public String getOwner() {
    return _owner;
  }

  @Nonnull
  public Stage getStage() {
    return _stage;
  }

  @Nullable
  public Channel getChannel() {
    return _channel;
  }

  @Nonnull
  public RouteKey getRouteKey() {
    return _routeKey;
  }

  @Nonnull
  public Prefix getPrefix() {
    return _routeKey.getPrefix();
  }

  @Nonnull
  public Field getField() {
    return _field;
  }

  @Nullable
  public String getQualifier() {
    return _qualifier;
  }

  /** Returns a globally unique, canonical variable key including stage, channel, and routeKey. */
  @Nonnull
  public String canonicalKey() {
    return _owner
        + "|"
        + _stage.name()
        + "|"
        + (_channel == null ? "" : _channel.canonicalKey())
        + "|"
        + _routeKey.canonicalKey()
        + "|"
        + _field.name()
        + "|"
        + (_qualifier == null ? "" : _qualifier);
  }

  /** Returns the route-coordinate key excluding the specific field (for presence/attr checks). */
  @Nonnull
  public String routeCoordinateKey() {
    return _owner
        + "|"
        + _stage.name()
        + "|"
        + (_channel == null ? "" : _channel.canonicalKey())
        + "|"
        + _routeKey.canonicalKey();
  }

  @Override
  public int compareTo(@Nonnull ObservationRef other) {
    return canonicalKey().compareTo(other.canonicalKey());
  }

  @Override
  public boolean equals(Object o) {
    if (this == o) {
      return true;
    }
    if (!(o instanceof ObservationRef)) {
      return false;
    }
    ObservationRef that = (ObservationRef) o;
    return _owner.equals(that._owner)
        && _stage == that._stage
        && Objects.equals(_channel, that._channel)
        && _routeKey.equals(that._routeKey)
        && _field == that._field
        && Objects.equals(_qualifier, that._qualifier);
  }

  @Override
  public int hashCode() {
    return Objects.hash(_owner, _stage, _channel, _routeKey, _field, _qualifier);
  }

  @Override
  public String toString() {
    String scope;
    if (_stage == Stage.ADVERTISEMENT && _channel != null) {
      scope = "adv[" + _channel.canonicalKey() + "," + _routeKey + "]";
    } else if (_stage == Stage.IGP_LOGICAL_DISTANCE && _channel != null) {
      scope = "igp_dist[" + _channel.canonicalKey() + "," + _routeKey + "]";
    } else if (_stage == Stage.BGP_BEST) {
      scope = "bgp_best[" + _routeKey + "]";
    } else {
      scope = (_stage == Stage.BEST_ROUTE ? "best" : "fib") + "[" + _routeKey + "]";
    }
    String base = _owner + "." + scope + "." + _field.name().toLowerCase();
    return _qualifier == null ? base : base + "(" + _qualifier + ")";
  }
}
