package org.batfish.starloom.core;

import static com.google.common.base.Preconditions.checkArgument;
import static java.util.Objects.requireNonNull;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableSortedSet;
import java.util.ArrayList;
import java.util.Collection;
import java.util.Collections;
import java.util.List;
import java.util.Map;
import java.util.Objects;
import java.util.Set;
import java.util.SortedSet;
import java.util.TreeMap;
import java.util.TreeSet;
import javax.annotation.Nonnull;
import javax.annotation.Nullable;
import org.batfish.datamodel.Ip;
import org.batfish.datamodel.Prefix;
import org.batfish.datamodel.bgp.community.StandardCommunity;
import org.batfish.starloom.core.ObservationRef.ChannelKind;

/**
 * Pure-symbolic transfer intervention model replacing concrete CLI {@code StarLoomEdit}s.
 *
 * <p>Models every protocol-level repair as a guarded functional override {@code T'(x; theta*) =
 * guard(x) ? M(x; theta*) : T_0(x)} over an explicit {@link RepairObject}, enforcing:
 *
 * <ul>
 *   <li>Protocol capability invariants (e.g., {@code prependCount >= 0} on policy INPUT, no {@code
 *       SET_LOCAL_PREF} on eBGP export, interface-wide scalar {@code SET_IGP_COST});
 *   <li>Function-level frame conditions ({@link LogicalPolicy} preserves baseline transfer outside
 *       the override guard, preventing implicit-deny wipeout on {@code CREATE});
 *   <li>Normalized {@link SupportKey} billing {@code (objectId, guardId, operationSlot)} with
 *       monotonic lower-bound {@link CostTuple}.
 * </ul>
 */
public final class TransferRouteDiff implements Comparable<TransferRouteDiff> {

  /** Protocol-level repair object family (default VRF, routing protocols only). */
  public enum ObjectKind {
    ROUTE_MAP,
    PEER_POLICY_BINDING,
    BGP_ORIGINATION,
    BGP_SESSION_ENDPOINT,
    IGP_INTERFACE,
    STATIC_ROUTE
  }

  /** Lifecycle of a localized policy or configuration object handed off to SpecLoom. */
  public enum CreationMode {
    /** Mutates an existing configuration object in place. */
    EXISTING,
    /** Creates a brand-new logical policy attached to a previously unattached binding. */
    CREATE,
    /** Clones/splits a shared policy into a dedicated per-peer binding. */
    CLONE
  }

  /** Baseline transfer behavior preserved outside the override guard (frame condition). */
  public enum BaselineBehavior {
    /** Preserves the existing configured policy's exact transfer function {@code T_0(x)}. */
    EXISTING_POLICY_TRANSFER,
    /** Preserves an unattached peer binding's default permit-all identity transfer. */
    PERMIT_ALL_IDENTITY,
    /** Preserves an existing IGP/Static/BGP baseline state. */
    BASELINE_PROTOCOL_STATE
  }

  /** Atomic symbolic transfer operation kinds. */
  public enum OperationKind {
    ALLOW_ROUTE(1, "permit_deny"),
    BLOCK_ROUTE(1, "permit_deny"),
    SET_AS_PATH_PREPEND(1, "as_path_prepend"),
    SET_LOCAL_PREF(1, "local_pref"),
    SET_MED(1, "med"),
    MODIFY_COMMUNITIES(1, "communities"),
    ATTACH_OR_SPLIT_POLICY(1, "policy_binding"),
    ORIGINATE_BGP_PREFIX(2, "bgp_origination"),
    WITHDRAW_BGP_ORIGINATION(2, "bgp_origination"),
    ADD_BGP_SESSION_ENDPOINT(2, "bgp_session"),
    SET_IGP_COST(1, "igp_cost"),
    CLEAR_IGP_PASSIVE(2, "igp_passive"),
    ADD_STATIC_ROUTE(2, "static_entry"),
    REMOVE_STATIC_ROUTE(1, "static_entry");

    private final int _weight;
    @Nonnull private final String _operationSlot;

    OperationKind(int weight, @Nonnull String operationSlot) {
      _weight = weight;
      _operationSlot = operationSlot;
    }

    public int getWeight() {
      return _weight;
    }

    @Nonnull
    public String getOperationSlot() {
      return _operationSlot;
    }
  }

  /**
   * Logical policy descriptor with explicit baseline and frame condition so newly created or cloned
   * policies never silently trigger vendor implicit-deny on unrelated prefixes.
   */
  public static final class LogicalPolicy {
    @Nonnull private final String _owner;
    @Nonnull private final String _bindingId;
    @Nonnull private final CreationMode _creationMode;
    @Nonnull private final BaselineBehavior _baselineBehavior;
    @Nonnull private final String _policyId;
    @Nullable private final String _clonedFromPolicyId;
    @Nonnull private final ImmutableSortedSet<String> _boundPeers;

    public LogicalPolicy(
        @Nonnull String owner,
        @Nonnull String bindingId,
        @Nonnull CreationMode creationMode,
        @Nonnull BaselineBehavior baselineBehavior,
        @Nonnull String policyId,
        @Nullable String clonedFromPolicyId,
        @Nonnull Collection<String> boundPeers) {
      _owner = requireNonNull(owner, "owner");
      _bindingId = requireNonNull(bindingId, "bindingId");
      _creationMode = requireNonNull(creationMode, "creationMode");
      _baselineBehavior = requireNonNull(baselineBehavior, "baselineBehavior");
      _policyId = requireNonNull(policyId, "policyId");
      _clonedFromPolicyId = clonedFromPolicyId;
      _boundPeers = ImmutableSortedSet.copyOf(boundPeers);
      if (_creationMode == CreationMode.CREATE) {
        checkArgument(
            _baselineBehavior == BaselineBehavior.PERMIT_ALL_IDENTITY,
            "CREATE policy must preserve PERMIT_ALL_IDENTITY baseline outside override guard");
      }
      if (_creationMode == CreationMode.CLONE) {
        checkArgument(
            _clonedFromPolicyId != null && !_clonedFromPolicyId.isEmpty(),
            "CLONE policy must specify clonedFromPolicyId");
      }
    }

    @Nonnull
    public String getOwner() {
      return _owner;
    }

    @Nonnull
    public String getBindingId() {
      return _bindingId;
    }

    @Nonnull
    public CreationMode getCreationMode() {
      return _creationMode;
    }

    @Nonnull
    public BaselineBehavior getBaselineBehavior() {
      return _baselineBehavior;
    }

    @Nonnull
    public String getPolicyId() {
      return _policyId;
    }

    @Nullable
    public String getClonedFromPolicyId() {
      return _clonedFromPolicyId;
    }

    @Nonnull
    public SortedSet<String> getBoundPeers() {
      return _boundPeers;
    }

    /**
     * Frame condition helper: returns {@code true} iff an input {@code prefix} outside the override
     * guard MUST preserve the baseline transfer ({@code T'(x) == T_0(x)}).
     */
    public boolean preservesUnmatchedPrefix(@Nonnull Prefix prefix, @Nullable Prefix overrideGuard) {
      return overrideGuard == null || !overrideGuard.equals(prefix);
    }

    @Override
    public boolean equals(Object o) {
      if (this == o) {
        return true;
      }
      if (!(o instanceof LogicalPolicy)) {
        return false;
      }
      LogicalPolicy that = (LogicalPolicy) o;
      return _owner.equals(that._owner)
          && _bindingId.equals(that._bindingId)
          && _creationMode == that._creationMode
          && _baselineBehavior == that._baselineBehavior
          && _policyId.equals(that._policyId)
          && Objects.equals(_clonedFromPolicyId, that._clonedFromPolicyId)
          && _boundPeers.equals(that._boundPeers);
    }

    @Override
    public int hashCode() {
      return Objects.hash(
          _owner,
          _bindingId,
          _creationMode,
          _baselineBehavior,
          _policyId,
          _clonedFromPolicyId,
          _boundPeers);
    }
  }

  /**
   * Localized repair object identity owned by a single router. Even cross-device BGP sessions are
   * represented as two single-owner {@link ObjectKind#BGP_SESSION_ENDPOINT} objects sharing a
   * {@code channelId}.
   */
  public static final class RepairObject implements Comparable<RepairObject> {
    @Nonnull private final String _owner;
    @Nonnull private final ObjectKind _kind;
    @Nonnull private final String _objectName;
    @Nonnull private final CreationMode _creationMode;
    @Nonnull private final BaselineBehavior _baselineBehavior;
    @Nullable private final ChannelKind _channelKind;
    @Nullable private final String _direction;

    public RepairObject(
        @Nonnull String owner,
        @Nonnull ObjectKind kind,
        @Nonnull String objectName,
        @Nonnull CreationMode creationMode,
        @Nonnull BaselineBehavior baselineBehavior,
        @Nullable ChannelKind channelKind,
        @Nullable String direction) {
      _owner = requireNonNull(owner, "owner").trim();
      _kind = requireNonNull(kind, "kind");
      _objectName = requireNonNull(objectName, "objectName").trim();
      _creationMode = requireNonNull(creationMode, "creationMode");
      _baselineBehavior = requireNonNull(baselineBehavior, "baselineBehavior");
      _channelKind = channelKind;
      _direction = direction;
      checkArgument(!_owner.isEmpty() && !_objectName.isEmpty(), "owner/objectName must not be blank");
    }

    @Nonnull
    public static RepairObject existingRouteMap(
        @Nonnull String owner,
        @Nonnull String rmName,
        @Nonnull ChannelKind channelKind,
        @Nonnull String direction) {
      return new RepairObject(
          owner,
          ObjectKind.ROUTE_MAP,
          rmName,
          CreationMode.EXISTING,
          BaselineBehavior.EXISTING_POLICY_TRANSFER,
          channelKind,
          direction);
    }

    @Nonnull
    public static RepairObject newPeerPolicy(
        @Nonnull String owner,
        @Nonnull String peer,
        @Nonnull ChannelKind channelKind,
        @Nonnull String direction) {
      return new RepairObject(
          owner,
          ObjectKind.PEER_POLICY_BINDING,
          peer + ":" + direction,
          CreationMode.CREATE,
          BaselineBehavior.PERMIT_ALL_IDENTITY,
          channelKind,
          direction);
    }

    @Nonnull
    public static RepairObject clonedPeerPolicy(
        @Nonnull String owner,
        @Nonnull String peer,
        @Nonnull ChannelKind channelKind,
        @Nonnull String direction) {
      return new RepairObject(
          owner,
          ObjectKind.PEER_POLICY_BINDING,
          peer + ":" + direction,
          CreationMode.CLONE,
          BaselineBehavior.EXISTING_POLICY_TRANSFER,
          channelKind,
          direction);
    }

    @Nonnull
    public static RepairObject igpInterface(
        @Nonnull String owner, @Nonnull String ifaceName, @Nonnull ChannelKind igpProto) {
      checkArgument(
          igpProto == ChannelKind.OSPF || igpProto == ChannelKind.ISIS,
          "igpInterface requires OSPF or ISIS");
      return new RepairObject(
          owner,
          ObjectKind.IGP_INTERFACE,
          ifaceName,
          CreationMode.EXISTING,
          BaselineBehavior.BASELINE_PROTOCOL_STATE,
          igpProto,
          null);
    }

    @Nonnull
    public static RepairObject staticRouteEntry(
        @Nonnull String owner,
        @Nonnull Prefix prefix,
        @Nullable Ip nextHopIp,
        @Nullable String nextHopInterface) {
      String id =
          prefix
              + "@"
              + (nextHopIp != null ? nextHopIp.toString() : "")
              + (nextHopInterface != null ? ":" + nextHopInterface : "");
      return new RepairObject(
          owner,
          ObjectKind.STATIC_ROUTE,
          id,
          CreationMode.EXISTING,
          BaselineBehavior.BASELINE_PROTOCOL_STATE,
          null,
          null);
    }

    @Nonnull
    public static RepairObject bgpOrigination(@Nonnull String owner, @Nonnull Prefix prefix) {
      return new RepairObject(
          owner,
          ObjectKind.BGP_ORIGINATION,
          prefix.toString(),
          CreationMode.EXISTING,
          BaselineBehavior.BASELINE_PROTOCOL_STATE,
          null,
          null);
    }

    @Nonnull
    public static RepairObject bgpSessionEndpoint(
        @Nonnull String owner, @Nonnull String channelId, @Nonnull ChannelKind bgpKind) {
      checkArgument(
          bgpKind == ChannelKind.EBGP || bgpKind == ChannelKind.IBGP,
          "bgpSessionEndpoint requires EBGP or IBGP");
      return new RepairObject(
          owner,
          ObjectKind.BGP_SESSION_ENDPOINT,
          channelId,
          CreationMode.CREATE,
          BaselineBehavior.BASELINE_PROTOCOL_STATE,
          bgpKind,
          null);
    }

    @Nonnull
    public String getOwner() {
      return _owner;
    }

    @Nonnull
    public ObjectKind getKind() {
      return _kind;
    }

    @Nonnull
    public String getObjectName() {
      return _objectName;
    }

    @Nonnull
    public CreationMode getCreationMode() {
      return _creationMode;
    }

    @Nonnull
    public BaselineBehavior getBaselineBehavior() {
      return _baselineBehavior;
    }

    @Nullable
    public ChannelKind getChannelKind() {
      return _channelKind;
    }

    @Nullable
    public String getDirection() {
      return _direction;
    }

    /** Canonical object identifier shared across bindings of the same physical object. */
    @Nonnull
    public String objectId() {
      if (_kind == ObjectKind.IGP_INTERFACE && _channelKind != null) {
        return _owner + "|" + _kind.name() + "|" + _channelKind.name() + "|" + _objectName;
      }
      return _owner + "|" + _kind.name() + "|" + _objectName;
    }

    /** Complete canonical identity matching {@link #equals(Object)} and {@link #compareTo}. */
    @Nonnull
    public String fullKey() {
      return objectId()
          + "|"
          + _creationMode.name()
          + "|"
          + _baselineBehavior.name()
          + "|"
          + (_channelKind == null ? "" : _channelKind.name())
          + "|"
          + (_direction == null ? "" : _direction);
    }

    @Override
    public int compareTo(@Nonnull RepairObject other) {
      return fullKey().compareTo(other.fullKey());
    }

    @Override
    public boolean equals(Object o) {
      if (this == o) {
        return true;
      }
      if (!(o instanceof RepairObject)) {
        return false;
      }
      RepairObject that = (RepairObject) o;
      return _owner.equals(that._owner)
          && _kind == that._kind
          && _objectName.equals(that._objectName)
          && _creationMode == that._creationMode
          && _baselineBehavior == that._baselineBehavior
          && _channelKind == that._channelKind
          && Objects.equals(_direction, that._direction);
    }

    @Override
    public int hashCode() {
      return Objects.hash(
          _owner, _kind, _objectName, _creationMode, _baselineBehavior, _channelKind, _direction);
    }

    @Override
    public String toString() {
      return objectId();
    }
  }

  /**
   * Canonical modification support key {@code (objectId, guardId, operationSlot)} used for
   * deduplication, conflict detection, and monotonic cost accounting.
   */
  public static final class SupportKey implements Comparable<SupportKey> {
    @Nonnull private final String _objectId;
    @Nonnull private final String _guardId;
    @Nonnull private final String _operationSlot;

    public SupportKey(
        @Nonnull String objectId, @Nonnull String guardId, @Nonnull String operationSlot) {
      _objectId = requireNonNull(objectId, "objectId");
      _guardId = requireNonNull(guardId, "guardId");
      _operationSlot = requireNonNull(operationSlot, "operationSlot");
    }

    @Nonnull
    public String getObjectId() {
      return _objectId;
    }

    @Nonnull
    public String getGuardId() {
      return _guardId;
    }

    @Nonnull
    public String getOperationSlot() {
      return _operationSlot;
    }

    @Nonnull
    public String canonicalKey() {
      return _objectId + "|" + _guardId + "|" + _operationSlot;
    }

    @Override
    public int compareTo(@Nonnull SupportKey other) {
      return canonicalKey().compareTo(other.canonicalKey());
    }

    @Override
    public boolean equals(Object o) {
      if (this == o) {
        return true;
      }
      if (!(o instanceof SupportKey)) {
        return false;
      }
      SupportKey that = (SupportKey) o;
      return _objectId.equals(that._objectId)
          && _guardId.equals(that._guardId)
          && _operationSlot.equals(that._operationSlot);
    }

    @Override
    public int hashCode() {
      return Objects.hash(_objectId, _guardId, _operationSlot);
    }

    @Override
    public String toString() {
      return canonicalKey();
    }
  }

  /** Monotonic lower-bound semantic cost tuple {@code (supportWeight, devices, objects)}. */
  public static final class CostTuple implements Comparable<CostTuple> {
    public static final CostTuple ZERO = new CostTuple(0, 0, 0);

    private final int _supportWeight;
    private final int _modifiedDevices;
    private final int _modifiedObjects;

    public CostTuple(int supportWeight, int modifiedDevices, int modifiedObjects) {
      checkArgument(supportWeight >= 0 && modifiedDevices >= 0 && modifiedObjects >= 0);
      _supportWeight = supportWeight;
      _modifiedDevices = modifiedDevices;
      _modifiedObjects = modifiedObjects;
    }

    public int getSupportWeight() {
      return _supportWeight;
    }

    public int getModifiedDevices() {
      return _modifiedDevices;
    }

    public int getModifiedObjects() {
      return _modifiedObjects;
    }

    @Override
    public int compareTo(@Nonnull CostTuple other) {
      int c = Integer.compare(_supportWeight, other._supportWeight);
      if (c != 0) {
        return c;
      }
      c = Integer.compare(_modifiedDevices, other._modifiedDevices);
      if (c != 0) {
        return c;
      }
      return Integer.compare(_modifiedObjects, other._modifiedObjects);
    }

    @Override
    public boolean equals(Object o) {
      if (this == o) {
        return true;
      }
      if (!(o instanceof CostTuple)) {
        return false;
      }
      CostTuple that = (CostTuple) o;
      return _supportWeight == that._supportWeight
          && _modifiedDevices == that._modifiedDevices
          && _modifiedObjects == that._modifiedObjects;
    }

    @Override
    public int hashCode() {
      return Objects.hash(_supportWeight, _modifiedDevices, _modifiedObjects);
    }

    @Override
    public String toString() {
      return "(" + _supportWeight + ", " + _modifiedDevices + ", " + _modifiedObjects + ")";
    }
  }

  public static final String INTERFACE_WIDE_GUARD = "ALL_PREFIXES_ON_INTERFACE";

  @Nonnull private final RepairObject _target;
  @Nonnull private final OperationKind _operation;
  @Nonnull private final String _guardId;
  @Nullable private final Prefix _guardPrefix;
  @Nullable private final Long _witnessParam;
  @Nullable private final Long _paramMin;
  @Nullable private final Long _paramMax;
  @Nonnull private final ImmutableSortedSet<StandardCommunity> _addedCommunities;
  @Nonnull private final ImmutableSortedSet<StandardCommunity> _removedCommunities;
  @Nullable private final LogicalPolicy _logicalPolicy;

  public TransferRouteDiff(
      @Nonnull RepairObject target,
      @Nonnull OperationKind operation,
      @Nonnull String guardId,
      @Nullable Prefix guardPrefix,
      @Nullable Long witnessParam,
      @Nullable Long paramMin,
      @Nullable Long paramMax,
      @Nonnull Collection<StandardCommunity> addedCommunities,
      @Nonnull Collection<StandardCommunity> removedCommunities,
      @Nullable LogicalPolicy logicalPolicy) {
    _target = requireNonNull(target, "target");
    _operation = requireNonNull(operation, "operation");
    _guardId = requireNonNull(guardId, "guardId").trim();
    _guardPrefix = guardPrefix;
    _witnessParam = witnessParam;
    _paramMin = paramMin;
    _paramMax = paramMax;
    _addedCommunities = ImmutableSortedSet.copyOf(addedCommunities);
    _removedCommunities = ImmutableSortedSet.copyOf(removedCommunities);
    _logicalPolicy = logicalPolicy;
    validateCapabilityInvariants();
  }

  private void validateCapabilityInvariants() {
    checkArgument(!_guardId.isEmpty(), "guardId must not be blank");
    if (_paramMin != null && _paramMax != null) {
      checkArgument(_paramMin <= _paramMax, "Invalid parameter range [%s, %s]", _paramMin, _paramMax);
    }
    if (_witnessParam != null && _paramMin != null && _paramMax != null) {
      checkArgument(
          _witnessParam >= _paramMin && _witnessParam <= _paramMax,
          "Witness %s outside parameter range [%s, %s]",
          _witnessParam,
          _paramMin,
          _paramMax);
    }

    // 1. AS-Path prepend is modeled on POLICY INPUT (out = in + prependCount, prependCount >= 0),
    // NOT as delta >= 0 relative to old output (which would wrongly forbid reducing prepend 3->1).
    if (_operation == OperationKind.SET_AS_PATH_PREPEND) {
      checkArgument(
          _witnessParam != null && _witnessParam >= 0L,
          "SET_AS_PATH_PREPEND requires non-negative prependCount on policy input, got %s",
          _witnessParam);
      if (_paramMin != null) {
        checkArgument(_paramMin >= 0L, "prependCount lower bound must be >= 0");
      }
    }

    // 2. RFC 4271 §5.1.5: SET_LOCAL_PREF on eBGP export has no effect across eBGP wire.
    if (_operation == OperationKind.SET_LOCAL_PREF) {
      checkArgument(
          !(_target.getChannelKind() == ChannelKind.EBGP
              && "out".equalsIgnoreCase(_target.getDirection())),
          "SET_LOCAL_PREF is illegal on eBGP export object %s",
          _target.objectId());
    }

    // 3. IGP interface cost is strictly an interface-wide scalar across ALL prefixes on the link.
    if (_operation == OperationKind.SET_IGP_COST || _operation == OperationKind.CLEAR_IGP_PASSIVE) {
      checkArgument(
          _target.getKind() == ObjectKind.IGP_INTERFACE,
          "%s requires IGP_INTERFACE target, got %s",
          _operation,
          _target.getKind());
      checkArgument(
          INTERFACE_WIDE_GUARD.equals(_guardId) && _guardPrefix == null,
          "IGP interface operations affect all prefixes and must use INTERFACE_WIDE_GUARD");
      if (_operation == OperationKind.SET_IGP_COST) {
        long maxMetric = _target.getChannelKind() == ChannelKind.ISIS ? 16_777_214L : 65_535L;
        checkArgument(
            _witnessParam != null && _witnessParam >= 1L && _witnessParam <= maxMetric,
            "IGP cost witness %s outside valid protocol range [1, %s]",
            _witnessParam,
            maxMetric);
      }
    }
  }

  /** Convenience factory for prefix-guarded BGP policy ALLOW/BLOCK. */
  @Nonnull
  public static TransferRouteDiff bgpFilter(
      @Nonnull RepairObject target,
      @Nonnull Prefix prefix,
      boolean allow,
      @Nullable LogicalPolicy logicalPolicy) {
    return new TransferRouteDiff(
        target,
        allow ? OperationKind.ALLOW_ROUTE : OperationKind.BLOCK_ROUTE,
        "prefix:" + prefix,
        prefix,
        null,
        null,
        null,
        Collections.emptyList(),
        Collections.emptyList(),
        logicalPolicy);
  }

  /** Convenience factory for prefix-guarded BGP AS-Path prepend count on policy input. */
  @Nonnull
  public static TransferRouteDiff bgpPrepend(
      @Nonnull RepairObject target,
      @Nonnull Prefix prefix,
      long prependCount,
      long minCount,
      long maxCount,
      @Nullable LogicalPolicy logicalPolicy) {
    return new TransferRouteDiff(
        target,
        OperationKind.SET_AS_PATH_PREPEND,
        "prefix:" + prefix,
        prefix,
        prependCount,
        minCount,
        maxCount,
        Collections.emptyList(),
        Collections.emptyList(),
        logicalPolicy);
  }

  /** Convenience factory for prefix-guarded BGP LOCAL_PREF or MED assignment. */
  @Nonnull
  public static TransferRouteDiff bgpSetAttr(
      @Nonnull RepairObject target,
      @Nonnull OperationKind op,
      @Nonnull Prefix prefix,
      long witnessVal,
      long minVal,
      long maxVal,
      @Nullable LogicalPolicy logicalPolicy) {
    checkArgument(op == OperationKind.SET_LOCAL_PREF || op == OperationKind.SET_MED);
    return new TransferRouteDiff(
        target,
        op,
        "prefix:" + prefix,
        prefix,
        witnessVal,
        minVal,
        maxVal,
        Collections.emptyList(),
        Collections.emptyList(),
        logicalPolicy);
  }

  /** Convenience factory for interface-wide OSPF / IS-IS metric override. */
  @Nonnull
  public static TransferRouteDiff igpCost(
      @Nonnull RepairObject igpIfaceTarget, long costWitness, long minCost, long maxCost) {
    return new TransferRouteDiff(
        igpIfaceTarget,
        OperationKind.SET_IGP_COST,
        INTERFACE_WIDE_GUARD,
        null,
        costWitness,
        minCost,
        maxCost,
        Collections.emptyList(),
        Collections.emptyList(),
        null);
  }

  /** Convenience factory for BGP origination or withdrawal. */
  @Nonnull
  public static TransferRouteDiff bgpOrigination(
      @Nonnull String owner, @Nonnull Prefix prefix, boolean originate) {
    return new TransferRouteDiff(
        RepairObject.bgpOrigination(owner, prefix),
        originate ? OperationKind.ORIGINATE_BGP_PREFIX : OperationKind.WITHDRAW_BGP_ORIGINATION,
        "prefix:" + prefix,
        prefix,
        null,
        null,
        null,
        Collections.emptyList(),
        Collections.emptyList(),
        null);
  }

  /** Convenience factory for static route add/remove. */
  @Nonnull
  public static TransferRouteDiff staticRoute(
      @Nonnull String owner,
      @Nonnull Prefix prefix,
      @Nullable Ip nextHopIp,
      @Nullable String nextHopInterface,
      boolean add) {
    return new TransferRouteDiff(
        RepairObject.staticRouteEntry(owner, prefix, nextHopIp, nextHopInterface),
        add ? OperationKind.ADD_STATIC_ROUTE : OperationKind.REMOVE_STATIC_ROUTE,
        "prefix:" + prefix,
        prefix,
        null,
        null,
        null,
        Collections.emptyList(),
        Collections.emptyList(),
        null);
  }

  @Nonnull
  public RepairObject getTarget() {
    return _target;
  }

  @Nonnull
  public OperationKind getOperation() {
    return _operation;
  }

  @Nonnull
  public String getGuardId() {
    return _guardId;
  }

  @Nullable
  public Prefix getGuardPrefix() {
    return _guardPrefix;
  }

  @Nullable
  public Long getWitnessParam() {
    return _witnessParam;
  }

  @Nullable
  public Long getParamMin() {
    return _paramMin;
  }

  @Nullable
  public Long getParamMax() {
    return _paramMax;
  }

  @Nonnull
  public SortedSet<StandardCommunity> getAddedCommunities() {
    return _addedCommunities;
  }

  @Nonnull
  public SortedSet<StandardCommunity> getRemovedCommunities() {
    return _removedCommunities;
  }

  @Nullable
  public LogicalPolicy getLogicalPolicy() {
    return _logicalPolicy;
  }

  @Nonnull
  public SupportKey supportKey() {
    return new SupportKey(_target.objectId(), _guardId, _operation.getOperationSlot());
  }

  /** Computes the monotonic lower-bound cost tuple over a collection of diffs (deduped by support). */
  @Nonnull
  public static CostTuple computeCost(@Nonnull Collection<TransferRouteDiff> diffs) {
    Map<SupportKey, Integer> weightBySupport = new TreeMap<>();
    Set<String> devices = new TreeSet<>();
    Set<String> objects = new TreeSet<>();
    for (TransferRouteDiff d : diffs) {
      SupportKey sk = d.supportKey();
      int w = d.getOperation().getWeight();
      if (d.getTarget().getCreationMode() == CreationMode.CREATE
          || d.getTarget().getCreationMode() == CreationMode.CLONE) {
        if (d.getTarget().getKind() == ObjectKind.PEER_POLICY_BINDING) {
          w += 1;
        }
      }
      weightBySupport.merge(sk, w, Math::max);
      devices.add(d.getTarget().getOwner());
      objects.add(d.getTarget().objectId());
    }
    int totalWeight = 0;
    for (int w : weightBySupport.values()) {
      totalWeight += w;
    }
    return new CostTuple(totalWeight, devices.size(), objects.size());
  }

  /** Result of merging and normalizing a collection of {@link TransferRouteDiff}s by support. */
  public static final class MergeResult {
    @Nonnull private final ImmutableList<TransferRouteDiff> _normalizedDiffs;
    @Nonnull private final ImmutableList<String> _conflicts;

    MergeResult(List<TransferRouteDiff> normalizedDiffs, List<String> conflicts) {
      _normalizedDiffs = ImmutableList.copyOf(normalizedDiffs);
      _conflicts = ImmutableList.copyOf(conflicts);
    }

    public boolean isCompatible() {
      return _conflicts.isEmpty();
    }

    @Nonnull
    public List<TransferRouteDiff> getNormalizedDiffs() {
      return _normalizedDiffs;
    }

    @Nonnull
    public List<String> getConflicts() {
      return _conflicts;
    }
  }

  /**
   * Merges a collection of {@link TransferRouteDiff}s by {@link SupportKey}, validating full
   * compatibility (operations, creation modes, logical policies, all pairwise community conflicts,
   * and numeric domain intersections) and producing ONE canonical normalized diff per support with
   * a verified common witness parameter inside the intersected domain.
   */
  @Nonnull
  public static MergeResult mergeAndNormalize(@Nonnull Collection<TransferRouteDiff> diffs) {
    Map<SupportKey, List<TransferRouteDiff>> bySupport = new TreeMap<>();
    for (TransferRouteDiff d : diffs) {
      bySupport.computeIfAbsent(d.supportKey(), k -> new ArrayList<>()).add(d);
    }
    List<String> conflicts = new ArrayList<>();
    List<TransferRouteDiff> normalized = new ArrayList<>();
    for (Map.Entry<SupportKey, List<TransferRouteDiff>> e : bySupport.entrySet()) {
      List<TransferRouteDiff> group = e.getValue();
      if (group.size() == 1) {
        normalized.add(group.get(0));
        continue;
      }
      SupportKey sk = e.getKey();
      TransferRouteDiff first = group.get(0);
      OperationKind firstOp = first.getOperation();
      RepairObject firstTarget = first.getTarget();
      LogicalPolicy mergedPolicy = first.getLogicalPolicy();
      long commonLo = Long.MIN_VALUE;
      long commonHi = Long.MAX_VALUE;
      boolean hasBounds = false;
      Long fixedWitness = null;
      boolean hasConflict = false;
      Set<StandardCommunity> allAdded = new TreeSet<>();
      Set<StandardCommunity> allRemoved = new TreeSet<>();

      for (TransferRouteDiff d : group) {
        if (d.getOperation() != firstOp) {
          conflicts.add(
              "Conflicting operations on "
                  + sk.canonicalKey()
                  + ": "
                  + firstOp
                  + " vs "
                  + d.getOperation());
          hasConflict = true;
        }
        if (d.getTarget().getCreationMode() != firstTarget.getCreationMode()
            || d.getTarget().getBaselineBehavior() != firstTarget.getBaselineBehavior()) {
          conflicts.add(
              "Conflicting target creation/baseline semantics on "
                  + sk.canonicalKey()
                  + ": "
                  + firstTarget.fullKey()
                  + " vs "
                  + d.getTarget().fullKey());
          hasConflict = true;
        }
        if (d.getLogicalPolicy() != null) {
          if (mergedPolicy == null) {
            mergedPolicy = d.getLogicalPolicy();
          } else if (!mergedPolicy.equals(d.getLogicalPolicy())) {
            conflicts.add("Conflicting LogicalPolicy frame on " + sk.canonicalKey());
            hasConflict = true;
          }
        }
        if (d.getParamMin() != null && d.getParamMax() != null) {
          hasBounds = true;
          commonLo = Math.max(commonLo, d.getParamMin());
          commonHi = Math.min(commonHi, d.getParamMax());
        } else if (d.getWitnessParam() != null) {
          if (fixedWitness == null) {
            fixedWitness = d.getWitnessParam();
          } else if (!fixedWitness.equals(d.getWitnessParam())) {
            conflicts.add(
                "Conflicting fixed witness parameter on "
                    + sk.canonicalKey()
                    + ": "
                    + fixedWitness
                    + " vs "
                    + d.getWitnessParam());
            hasConflict = true;
          }
        }
        if (d.getOperation() == OperationKind.MODIFY_COMMUNITIES) {
          allAdded.addAll(d.getAddedCommunities());
          allRemoved.addAll(d.getRemovedCommunities());
        }
      }

      if (firstOp == OperationKind.MODIFY_COMMUNITIES
          && !Collections.disjoint(allAdded, allRemoved)) {
        conflicts.add("Conflicting community add/remove on " + sk.canonicalKey());
        hasConflict = true;
      }
      if (fixedWitness != null && hasBounds) {
        commonLo = Math.max(commonLo, fixedWitness);
        commonHi = Math.min(commonHi, fixedWitness);
      }
      if (hasBounds && commonLo > commonHi) {
        conflicts.add(
            "Empty shared parameter intersection on "
                + sk.canonicalKey()
                + " (lo="
                + commonLo
                + " > hi="
                + commonHi
                + ")");
        hasConflict = true;
      }

      if (!hasConflict) {
        Long chosenWitness = fixedWitness;
        if (hasBounds) {
          // Prefer an existing witness already within [commonLo, commonHi]; otherwise commonLo.
          chosenWitness = null;
          for (TransferRouteDiff d : group) {
            Long w = d.getWitnessParam();
            if (w != null && w >= commonLo && w <= commonHi) {
              chosenWitness = w;
              break;
            }
          }
          if (chosenWitness == null) {
            chosenWitness = commonLo;
          }
        }
        normalized.add(
            new TransferRouteDiff(
                firstTarget,
                firstOp,
                first.getGuardId(),
                first.getGuardPrefix(),
                chosenWitness,
                hasBounds ? commonLo : null,
                hasBounds ? commonHi : null,
                allAdded,
                allRemoved,
                mergedPolicy));
      }
    }
    return new MergeResult(normalized, conflicts);
  }

  /**
   * Validates that a merged collection of {@link TransferRouteDiff}s has zero capability or shared
   * parameter conflicts. Delegates directly to {@link #mergeAndNormalize(Collection)}.
   *
   * @return list of human-readable conflict diagnostics; empty iff compatible.
   */
  @Nonnull
  public static List<String> checkCompatibility(@Nonnull Collection<TransferRouteDiff> diffs) {
    return mergeAndNormalize(diffs).getConflicts();
  }

  @Nonnull
  public String canonicalKey() {
    String lpKey =
        _logicalPolicy == null
            ? ""
            : _logicalPolicy.getOwner()
                + ":"
                + _logicalPolicy.getBindingId()
                + ":"
                + _logicalPolicy.getPolicyId()
                + ":"
                + _logicalPolicy.getCreationMode()
                + ":"
                + _logicalPolicy.getClonedFromPolicyId()
                + ":"
                + _logicalPolicy.getBaselineBehavior()
                + ":"
                + _logicalPolicy.getBoundPeers();
    return _target.fullKey()
        + "|"
        + _guardId
        + "|"
        + (_guardPrefix == null ? "" : _guardPrefix.toString())
        + "|"
        + _operation.name()
        + "|"
        + _witnessParam
        + "|["
        + _paramMin
        + ","
        + _paramMax
        + "]|+"
        + _addedCommunities
        + "|-"
        + _removedCommunities
        + "|"
        + lpKey;
  }

  @Override
  public int compareTo(@Nonnull TransferRouteDiff other) {
    return canonicalKey().compareTo(other.canonicalKey());
  }

  @Override
  public boolean equals(Object o) {
    if (this == o) {
      return true;
    }
    if (!(o instanceof TransferRouteDiff)) {
      return false;
    }
    TransferRouteDiff that = (TransferRouteDiff) o;
    return _target.equals(that._target)
        && _operation == that._operation
        && _guardId.equals(that._guardId)
        && Objects.equals(_guardPrefix, that._guardPrefix)
        && Objects.equals(_witnessParam, that._witnessParam)
        && Objects.equals(_paramMin, that._paramMin)
        && Objects.equals(_paramMax, that._paramMax)
        && _addedCommunities.equals(that._addedCommunities)
        && _removedCommunities.equals(that._removedCommunities)
        && Objects.equals(_logicalPolicy, that._logicalPolicy);
  }

  @Override
  public int hashCode() {
    return Objects.hash(
        _target,
        _operation,
        _guardId,
        _guardPrefix,
        _witnessParam,
        _paramMin,
        _paramMax,
        _addedCommunities,
        _removedCommunities,
        _logicalPolicy);
  }

  @Override
  public String toString() {
    return canonicalKey();
  }
}
