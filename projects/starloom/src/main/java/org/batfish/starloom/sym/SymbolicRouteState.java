package org.batfish.starloom.sym;

import static java.util.Objects.requireNonNull;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableSortedSet;
import java.util.ArrayList;
import java.util.Collection;
import java.util.List;
import java.util.Objects;
import java.util.SortedSet;
import java.util.TreeSet;
import javax.annotation.Nonnull;
import javax.annotation.Nullable;
import org.batfish.datamodel.AbstractRoute;
import org.batfish.datamodel.AsPath;
import org.batfish.datamodel.AsSet;
import org.batfish.datamodel.Bgpv4Route;
import org.batfish.datamodel.Ip;
import org.batfish.datamodel.OriginType;
import org.batfish.datamodel.OspfExternalRoute;
import org.batfish.datamodel.Prefix;
import org.batfish.datamodel.RoutingProtocol;
import org.batfish.datamodel.bgp.community.StandardCommunity;

/**
 * General multi-protocol route state used by {@link SelectiveSymbolicSimulator}.
 *
 * <p>Seamlessly unifies untouched concrete Batfish {@link AbstractRoute}s (wrapped with concrete
 * attributes) and selective symbolic routes propagated across localized fault boundaries (eBGP,
 * iBGP, OSPF, IS-IS, Static, and Connected).
 */
public final class SymbolicRouteState {

  /** Route presence status on a node or edge. */
  public enum Presence {
    /** Route is definitely present (concrete or guaranteed by symbolic repair). */
    PRESENT,
    /** Route is definitely absent / filtered. */
    ABSENT,
    /** Route presence is controlled by a localized symbolic policy or session object. */
    SYMBOLIC
  }

  @Nonnull private final Prefix _prefix;
  @Nonnull private final Presence _presence;
  @Nonnull private final RoutingProtocol _protocol;
  @Nonnull private final SymInt _adminDistance;
  @Nonnull private final SymInt _localPref;
  @Nonnull private final SymInt _asPathLen;
  @Nonnull private final OriginType _originType;
  @Nonnull private final SymInt _med;
  @Nonnull private final SymInt _igpMetric;
  @Nonnull private final SymInt _ospfExternalMetric;
  @Nonnull private final ImmutableSortedSet<Long> _asPathAsns;
  @Nonnull private final ImmutableList<Long> _asPathSequence;
  @Nonnull private final ImmutableList<AsSet> _asPathSegments;
  @Nullable private final String _nextHopPeer;
  @Nullable private final Ip _nextHopIp;
  @Nullable private final Ip _receivedFromIp;
  @Nullable private final String _originatorDevice;
  @Nullable private final Ip _originatorId;
  @Nullable private final Ip _peerRouterId;
  @Nonnull private final ImmutableSortedSet<Long> _clusterList;
  private final boolean _receivedFromRrClient;
  @Nonnull private final ImmutableSortedSet<StandardCommunity> _concreteCommunities;
  @Nonnull private final ImmutableSortedSet<StandardCommunity> _requiredCommunities;
  @Nonnull private final ImmutableSortedSet<StandardCommunity> _forbiddenCommunities;
  private final boolean _communitiesSymbolic;
  private final boolean _symbolic;
  @Nonnull private final ImmutableSortedSet<String> _provenanceTargets;
  @Nullable private final AbstractRoute _backingConcreteRoute;

  private SymbolicRouteState(Builder b) {
    _prefix = requireNonNull(b._prefix, "prefix");
    _presence = requireNonNull(b._presence, "presence");
    _protocol = requireNonNull(b._protocol, "protocol");
    _adminDistance = requireNonNull(b._adminDistance, "adminDistance");
    _localPref = requireNonNull(b._localPref, "localPref");
    _asPathLen = requireNonNull(b._asPathLen, "asPathLen");
    _originType = requireNonNull(b._originType, "originType");
    _med = requireNonNull(b._med, "med");
    _igpMetric = requireNonNull(b._igpMetric, "igpMetric");
    _ospfExternalMetric = requireNonNull(b._ospfExternalMetric, "ospfExternalMetric");
    _asPathAsns = ImmutableSortedSet.copyOf(b._asPathAsns);
    _asPathSequence = ImmutableList.copyOf(b._asPathSequence);
    _asPathSegments = ImmutableList.copyOf(b._asPathSegments);
    _nextHopPeer = b._nextHopPeer;
    _nextHopIp = b._nextHopIp;
    _receivedFromIp = b._receivedFromIp;
    _originatorDevice = b._originatorDevice;
    _originatorId = b._originatorId;
    _peerRouterId = b._peerRouterId;
    _clusterList = ImmutableSortedSet.copyOf(b._clusterList);
    _receivedFromRrClient = b._receivedFromRrClient;
    _concreteCommunities = ImmutableSortedSet.copyOf(b._concreteCommunities);
    _requiredCommunities = ImmutableSortedSet.copyOf(b._requiredCommunities);
    _forbiddenCommunities = ImmutableSortedSet.copyOf(b._forbiddenCommunities);
    _communitiesSymbolic = b._communitiesSymbolic;
    _symbolic = b._symbolic;
    _provenanceTargets = ImmutableSortedSet.copyOf(b._provenanceTargets);
    _backingConcreteRoute = b._backingConcreteRoute;
  }

  /** Wraps an untouched concrete Batfish {@link AbstractRoute} as a concrete route state. */
  @Nonnull
  public static SymbolicRouteState fromConcreteRoute(
      AbstractRoute route, @Nullable String nextHopPeer, @Nullable String originatorDevice) {
    requireNonNull(route, "route");
    Builder b =
        builder(route.getNetwork(), route.getProtocol())
            .setPresence(Presence.PRESENT)
            .setAdminDistance(SymInt.concrete(route.getAdministrativeCost()))
            .setIgpMetric(SymInt.concrete(route.getMetric()))
            .setNextHopPeer(nextHopPeer)
            .setNextHopIp(route.getNextHopIp())
            .setOriginatorDevice(originatorDevice)
            .setSymbolic(false)
            .setBackingConcreteRoute(route);
    if (route instanceof Bgpv4Route) {
      Bgpv4Route bgp = (Bgpv4Route) route;
      b.setLocalPref(SymInt.concrete(bgp.getLocalPreference()))
          .setAsPathLen(SymInt.concrete(bgp.getAsPath().length()))
          .setOriginType(bgp.getOriginType())
          .setMed(SymInt.concrete(bgp.getMetric()))
          .setConcreteCommunities(bgp.getStandardCommunities())
          .setReceivedFromIp(bgp.getReceivedFromIp())
          .setClusterList(bgp.getClusterList())
          .setAsPathSegments(bgp.getAsPath().getAsSets());
      // RFC 4456 ORIGINATOR_ID is an iBGP-only reflection attribute; eBGP routes must not carry
      // an external router's originator IP into AS-internal first reflection.
      if (bgp.getProtocol() == RoutingProtocol.IBGP || !bgp.getClusterList().isEmpty()) {
        b.setOriginatorId(bgp.getOriginatorIp());
      }
    } else if (route instanceof OspfExternalRoute) {
      OspfExternalRoute ext = (OspfExternalRoute) route;
      long effectiveIgp =
          ext.getProtocol() == RoutingProtocol.OSPF_E1
              ? ext.getMetric()
              : ext.getCostToAdvertiser();
      b.setLocalPref(SymInt.concrete(100L))
          .setAsPathLen(SymInt.concrete(0L))
          .setMed(SymInt.concrete(0L))
          .setIgpMetric(SymInt.concrete(effectiveIgp))
          .setOspfExternalMetric(SymInt.concrete(ext.getLsaMetric()));
    } else {
      b.setLocalPref(SymInt.concrete(100L))
          .setAsPathLen(SymInt.concrete(0L))
          .setMed(SymInt.concrete(0L));
    }
    return b.build();
  }

  /** Creates a definitely-absent route marker for {@code prefix}. */
  @Nonnull
  public static SymbolicRouteState absent(Prefix prefix) {
    return builder(prefix, RoutingProtocol.BGP).setPresence(Presence.ABSENT).build();
  }

  @Nonnull
  public static Builder builder(Prefix prefix, RoutingProtocol protocol) {
    return new Builder(prefix, protocol);
  }

  @Nonnull
  public Builder toBuilder() {
    return new Builder(this);
  }

  @Nonnull
  public Prefix getPrefix() {
    return _prefix;
  }

  @Nonnull
  public Presence getPresence() {
    return _presence;
  }

  public boolean isReachableCandidate() {
    return _presence != Presence.ABSENT;
  }

  @Nonnull
  public RoutingProtocol getProtocol() {
    return _protocol;
  }

  public boolean isBgpProtocol() {
    return _protocol == RoutingProtocol.BGP || _protocol == RoutingProtocol.IBGP;
  }

  @Nonnull
  public SymInt getAdminDistance() {
    return _adminDistance;
  }

  @Nonnull
  public SymInt getLocalPref() {
    return _localPref;
  }

  @Nonnull
  public SymInt getAsPathLen() {
    return _asPathLen;
  }

  @Nonnull
  public OriginType getOriginType() {
    return _originType;
  }

  @Nonnull
  public SymInt getMed() {
    return _med;
  }

  @Nonnull
  public SymInt getIgpMetric() {
    return _igpMetric;
  }

  @Nonnull
  public SymInt getOspfExternalMetric() {
    return _ospfExternalMetric;
  }

  @Nonnull
  public SortedSet<Long> getAsPathAsns() {
    return _asPathAsns;
  }

  @Nonnull
  public List<Long> getAsPathSequence() {
    return _asPathSequence;
  }

  @Nonnull
  public List<AsSet> getAsPathSegments() {
    return _asPathSegments;
  }

  /** Converts the AS path segments into a Batfish {@link AsPath} preserving multi-ASN sets. */
  @Nonnull
  public AsPath toBatfishAsPath() {
    if (!_asPathSegments.isEmpty()) {
      return AsPath.of(_asPathSegments);
    }
    if (_asPathSequence.isEmpty()) {
      return AsPath.empty();
    }
    List<AsSet> sets = new ArrayList<>(_asPathSequence.size());
    for (Long asn : _asPathSequence) {
      sets.add(AsSet.of(asn));
    }
    return AsPath.of(sets);
  }

  public boolean containsAsn(long asn) {
    return _asPathAsns.contains(asn);
  }

  @Nullable
  public String getNextHopPeer() {
    return _nextHopPeer;
  }

  @Nullable
  public Ip getNextHopIp() {
    return _nextHopIp;
  }

  @Nullable
  public Ip getReceivedFromIp() {
    return _receivedFromIp;
  }

  @Nullable
  public String getOriginatorDevice() {
    return _originatorDevice;
  }

  @Nullable
  public Ip getOriginatorId() {
    return _originatorId;
  }

  @Nullable
  public Ip getPeerRouterId() {
    return _peerRouterId;
  }

  @Nonnull
  public SortedSet<Long> getClusterList() {
    return _clusterList;
  }

  public boolean isReceivedFromRrClient() {
    return _receivedFromRrClient;
  }

  public boolean isOspfProtocol() {
    return _protocol == RoutingProtocol.OSPF
        || _protocol == RoutingProtocol.OSPF_IA
        || _protocol == RoutingProtocol.OSPF_E1
        || _protocol == RoutingProtocol.OSPF_E2;
  }

  @Nonnull
  public SortedSet<StandardCommunity> getConcreteCommunities() {
    return _concreteCommunities;
  }

  @Nonnull
  public SortedSet<StandardCommunity> getRequiredCommunities() {
    return _requiredCommunities;
  }

  @Nonnull
  public SortedSet<StandardCommunity> getForbiddenCommunities() {
    return _forbiddenCommunities;
  }

  public boolean isCommunitiesSymbolic() {
    return _communitiesSymbolic;
  }

  public boolean isSymbolic() {
    return _symbolic;
  }

  @Nonnull
  public SortedSet<String> getProvenanceTargets() {
    return _provenanceTargets;
  }

  @Nullable
  public AbstractRoute getBackingConcreteRoute() {
    return _backingConcreteRoute;
  }

  /** Returns default Cisco/Batfish administrative distance for {@code proto}. */
  public static long defaultAdminDistance(RoutingProtocol proto) {
    switch (proto) {
      case CONNECTED:
      case LOCAL:
        return 0L;
      case STATIC:
        return 1L;
      case BGP:
        return 20L;
      case OSPF:
      case OSPF_IA:
      case OSPF_E1:
      case OSPF_E2:
        return 110L;
      case ISIS_L1:
      case ISIS_L2:
      case ISIS_EL1:
      case ISIS_EL2:
        return 115L;
      case IBGP:
        return 200L;
      default:
        return 255L;
    }
  }

  /**
   * Compares two present candidate routes according to multi-protocol AD and RFC 4271/4456 BGP /
   * RFC 2328 OSPF / IGP best-path precedence assuming multipath ECMP is enabled.
   */
  public static int comparePreferenceDeterministic(SymbolicRouteState a, SymbolicRouteState b) {
    return comparePreferenceDeterministic(a, b, true, true);
  }

  /**
   * Compares two present candidate routes according to multi-protocol AD, RFC 4271/4456 BGP
   * (including IGP next-hop metric, CLUSTER_LIST length, and ORIGINATOR_ID / Router-ID tie-breaks
   * when multipath is disabled), and RFC 2328 OSPF intra/inter/E1/E2 precedence.
   */
  public static int comparePreferenceDeterministic(
      SymbolicRouteState a, SymbolicRouteState b, boolean multipathEbgp, boolean multipathIbgp) {
    // 1. BGP vs BGP (RFC 4271 §9.1.2.2 + RFC 4456 §9): never compare eBGP AD=20 vs iBGP AD=200
    // before LocalPref, AS_PATH, OriginType, and same-neighbor-AS MED.
    if (a.isBgpProtocol() && b.isBgpProtocol()) {
      SymInt.Order lpOrd = a._localPref.compareDomain(b._localPref);
      if (lpOrd == SymInt.Order.DEFINITELY_GREATER) {
        return -1;
      }
      if (lpOrd == SymInt.Order.DEFINITELY_LESS) {
        return 1;
      }
      if (lpOrd != SymInt.Order.DEFINITELY_EQUAL) {
        return 0;
      }

      SymInt.Order asOrd = a._asPathLen.compareDomain(b._asPathLen);
      if (asOrd == SymInt.Order.DEFINITELY_LESS) {
        return -1;
      }
      if (asOrd == SymInt.Order.DEFINITELY_GREATER) {
        return 1;
      }
      if (asOrd != SymInt.Order.DEFINITELY_EQUAL) {
        return 0;
      }

      // Origin type: IGP (2) > EGP (1) > INCOMPLETE (0).
      int originCmp = Integer.compare(b._originType.getPreference(), a._originType.getPreference());
      if (originCmp != 0) {
        return originCmp;
      }

      // RFC 4271 §9.1.2.2(c): MED is only compared between paths from the same neighboring AS.
      if (sameNeighborAs(a, b)) {
        SymInt.Order medOrd = a._med.compareDomain(b._med);
        if (medOrd == SymInt.Order.DEFINITELY_LESS) {
          return -1;
        }
        if (medOrd == SymInt.Order.DEFINITELY_GREATER) {
          return 1;
        }
        if (medOrd != SymInt.Order.DEFINITELY_EQUAL) {
          return 0;
        }
      }

      if (a._protocol == RoutingProtocol.BGP && b._protocol == RoutingProtocol.IBGP) {
        return -1;
      }
      if (a._protocol == RoutingProtocol.IBGP && b._protocol == RoutingProtocol.BGP) {
        return 1;
      }

      SymInt.Order nhIgpOrd = a._igpMetric.compareDomain(b._igpMetric);
      if (nhIgpOrd == SymInt.Order.DEFINITELY_LESS) {
        return -1;
      }
      if (nhIgpOrd == SymInt.Order.DEFINITELY_GREATER) {
        return 1;
      }
      if (nhIgpOrd != SymInt.Order.DEFINITELY_EQUAL) {
        return 0;
      }

      boolean allowMultipath =
          (a._protocol == RoutingProtocol.BGP && multipathEbgp)
              || (a._protocol == RoutingProtocol.IBGP && multipathIbgp);
      if (allowMultipath) {
        return 0;
      }

      // Single-path RFC 4456 §9 / RFC 4271 tie-breakers:
      // 1) Lower effective BGP identifier (ORIGINATOR_ID if present, else peer Router-ID),
      // 2) Shorter CLUSTER_LIST length,
      // 3) Lower peer neighbor IP address (receivedFromIp, falling back to nextHopIp).
      Ip idA = a._originatorId != null ? a._originatorId : a._peerRouterId;
      Ip idB = b._originatorId != null ? b._originatorId : b._peerRouterId;
      if (idA != null && idB != null) {
        int idCmp = idA.compareTo(idB);
        if (idCmp != 0) {
          return idCmp;
        }
      }
      int clCmp = Integer.compare(a._clusterList.size(), b._clusterList.size());
      if (clCmp != 0) {
        return clCmp;
      }
      Ip peerAddrA = a._receivedFromIp != null ? a._receivedFromIp : a._nextHopIp;
      Ip peerAddrB = b._receivedFromIp != null ? b._receivedFromIp : b._nextHopIp;
      if (peerAddrA != null && peerAddrB != null) {
        int ipCmp = peerAddrA.compareTo(peerAddrB);
        if (ipCmp != 0) {
          return ipCmp;
        }
      }
      return 0;
    }

    // 2. Lower administrative distance wins across distinct protocols.
    SymInt.Order adOrd = a._adminDistance.compareDomain(b._adminDistance);
    if (adOrd == SymInt.Order.DEFINITELY_LESS) {
      return -1;
    }
    if (adOrd == SymInt.Order.DEFINITELY_GREATER) {
      return 1;
    }
    if (adOrd != SymInt.Order.DEFINITELY_EQUAL) {
      return 0;
    }

    // 3. OSPF vs OSPF (RFC 2328): Intra > Inter > E1 > E2; E2 compares external LSA metric first.
    if (a.isOspfProtocol() && b.isOspfProtocol()) {
      int rankCmp = Integer.compare(ospfTypeRank(a._protocol), ospfTypeRank(b._protocol));
      if (rankCmp != 0) {
        return rankCmp;
      }
      if (a._protocol == RoutingProtocol.OSPF_E2) {
        SymInt.Order extOrd = a._ospfExternalMetric.compareDomain(b._ospfExternalMetric);
        if (extOrd == SymInt.Order.DEFINITELY_LESS) {
          return -1;
        }
        if (extOrd == SymInt.Order.DEFINITELY_GREATER) {
          return 1;
        }
        if (extOrd != SymInt.Order.DEFINITELY_EQUAL) {
          return 0;
        }
      }
    }

    // 4. IGP / Static: lower metric wins.
    SymInt.Order igpOrd = a._igpMetric.compareDomain(b._igpMetric);
    if (igpOrd == SymInt.Order.DEFINITELY_LESS) {
      return -1;
    }
    if (igpOrd == SymInt.Order.DEFINITELY_GREATER) {
      return 1;
    }
    return 0;
  }

  /** Returns true when two BGP routes share the same leftmost neighbor AS (or both empty). */
  public static boolean sameNeighborAs(SymbolicRouteState a, SymbolicRouteState b) {
    Long firstA = leftmostAs(a);
    Long firstB = leftmostAs(b);
    return Objects.equals(firstA, firstB);
  }

  @Nullable
  private static Long leftmostAs(SymbolicRouteState r) {
    if (!r._asPathSegments.isEmpty()) {
      AsSet first = r._asPathSegments.get(0);
      if (first.getAsns().size() == 1) {
        return first.getAsns().first();
      }
      return null;
    }
    if (!r._asPathSequence.isEmpty()) {
      return r._asPathSequence.get(0);
    }
    return null;
  }

  private static int ospfTypeRank(RoutingProtocol proto) {
    switch (proto) {
      case OSPF:
        return 0;
      case OSPF_IA:
        return 1;
      case OSPF_E1:
        return 2;
      case OSPF_E2:
        return 3;
      default:
        return 4;
    }
  }

  /**
   * Returns {@code true} if {@code candidate} can beat (or tie for ECMP with, when {@code allowTie}
   * is true) {@code competitor} over their symbolic attribute domains.
   */
  public static boolean canWinOrTie(
      SymbolicRouteState candidate, SymbolicRouteState competitor, boolean allowTie) {
    if (!candidate.isReachableCandidate()) {
      return false;
    }
    if (!competitor.isReachableCandidate()) {
      return true;
    }
    int det = comparePreferenceDeterministic(candidate, competitor);
    if (det < 0) {
      return true;
    }
    if (det > 0) {
      return false;
    }
    if (allowTie) {
      return true;
    }
    // Check if strictly beating is possible over symbolic domains (or tie-break by peer).
    if (candidate.isBgpProtocol() && competitor.isBgpProtocol()) {
      if (candidate._localPref.canBeGreaterThan(competitor._localPref)) {
        return true;
      }
      if (candidate._localPref.canEqual(competitor._localPref)
          && candidate._asPathLen.canBeLessThan(competitor._asPathLen)) {
        return true;
      }
      if (candidate._localPref.canEqual(competitor._localPref)
          && candidate._asPathLen.canEqual(competitor._asPathLen)) {
        int originCmp =
            Integer.compare(
                competitor._originType.getPreference(), candidate._originType.getPreference());
        if (originCmp < 0) {
          return true;
        }
        if (originCmp > 0) {
          return false;
        }
        if (sameNeighborAs(candidate, competitor)) {
          if (candidate._med.canBeLessThan(competitor._med)) {
            return true;
          }
          return candidate._med.canEqual(competitor._med);
        }
        return true;
      }
      return false;
    }
    if (candidate._adminDistance.canBeLessThan(competitor._adminDistance)) {
      return true;
    }
    return candidate._igpMetric.canBeLessThan(competitor._igpMetric)
        || candidate._igpMetric.canEqual(competitor._igpMetric);
  }

  @Override
  public boolean equals(Object o) {
    if (this == o) {
      return true;
    }
    if (!(o instanceof SymbolicRouteState)) {
      return false;
    }
    SymbolicRouteState other = (SymbolicRouteState) o;
    return _communitiesSymbolic == other._communitiesSymbolic
        && _symbolic == other._symbolic
        && _receivedFromRrClient == other._receivedFromRrClient
        && _prefix.equals(other._prefix)
        && _presence == other._presence
        && _protocol == other._protocol
        && _adminDistance.equals(other._adminDistance)
        && _localPref.equals(other._localPref)
        && _asPathLen.equals(other._asPathLen)
        && _originType == other._originType
        && _med.equals(other._med)
        && _igpMetric.equals(other._igpMetric)
        && _ospfExternalMetric.equals(other._ospfExternalMetric)
        && _asPathAsns.equals(other._asPathAsns)
        && _asPathSequence.equals(other._asPathSequence)
        && _asPathSegments.equals(other._asPathSegments)
        && Objects.equals(_nextHopPeer, other._nextHopPeer)
        && Objects.equals(_nextHopIp, other._nextHopIp)
        && Objects.equals(_receivedFromIp, other._receivedFromIp)
        && Objects.equals(_originatorDevice, other._originatorDevice)
        && Objects.equals(_originatorId, other._originatorId)
        && Objects.equals(_peerRouterId, other._peerRouterId)
        && _clusterList.equals(other._clusterList)
        && _concreteCommunities.equals(other._concreteCommunities)
        && _requiredCommunities.equals(other._requiredCommunities)
        && _forbiddenCommunities.equals(other._forbiddenCommunities)
        && _provenanceTargets.equals(other._provenanceTargets);
  }

  @Override
  public int hashCode() {
    return Objects.hash(
        _prefix,
        _presence,
        _protocol,
        _adminDistance,
        _localPref,
        _asPathLen,
        _originType,
        _med,
        _igpMetric,
        _ospfExternalMetric,
        _asPathAsns,
        _asPathSequence,
        _asPathSegments,
        _nextHopPeer,
        _nextHopIp,
        _receivedFromIp,
        _originatorDevice,
        _originatorId,
        _peerRouterId,
        _clusterList,
        _receivedFromRrClient,
        _concreteCommunities,
        _requiredCommunities,
        _forbiddenCommunities,
        _communitiesSymbolic,
        _symbolic,
        _provenanceTargets);
  }

  @Override
  public String toString() {
    return "SymRoute{"
        + _prefix
        + ", "
        + _presence
        + ", proto="
        + _protocol
        + ", ad="
        + _adminDistance
        + ", lp="
        + _localPref
        + ", as="
        + _asPathLen
        + ", med="
        + _med
        + ", igp="
        + _igpMetric
        + ", nh="
        + _nextHopPeer
        + ", sym="
        + _symbolic
        + '}';
  }

  /** Mutable builder for {@link SymbolicRouteState}. */
  public static final class Builder {
    private final Prefix _prefix;
    private RoutingProtocol _protocol;
    private Presence _presence = Presence.PRESENT;
    private SymInt _adminDistance;
    private SymInt _localPref = SymInt.concrete(100L);
    private SymInt _asPathLen = SymInt.concrete(0L);
    private OriginType _originType = OriginType.IGP;
    private SymInt _med = SymInt.concrete(0L);
    private SymInt _igpMetric = SymInt.concrete(0L);
    private SymInt _ospfExternalMetric = SymInt.concrete(0L);
    private final SortedSet<Long> _asPathAsns = new TreeSet<>();
    private final List<Long> _asPathSequence = new ArrayList<>();
    private final List<AsSet> _asPathSegments = new ArrayList<>();
    @Nullable private String _nextHopPeer;
    @Nullable private Ip _nextHopIp;
    @Nullable private Ip _receivedFromIp;
    @Nullable private String _originatorDevice;
    @Nullable private Ip _originatorId;
    @Nullable private Ip _peerRouterId;
    private final SortedSet<Long> _clusterList = new TreeSet<>();
    private boolean _receivedFromRrClient;
    private final SortedSet<StandardCommunity> _concreteCommunities = new TreeSet<>();
    private final SortedSet<StandardCommunity> _requiredCommunities = new TreeSet<>();
    private final SortedSet<StandardCommunity> _forbiddenCommunities = new TreeSet<>();
    private boolean _communitiesSymbolic;
    private boolean _symbolic;
    private final SortedSet<String> _provenanceTargets = new TreeSet<>();
    @Nullable private AbstractRoute _backingConcreteRoute;

    private Builder(Prefix prefix, RoutingProtocol protocol) {
      _prefix = requireNonNull(prefix, "prefix");
      _protocol = requireNonNull(protocol, "protocol");
      _adminDistance = SymInt.concrete(defaultAdminDistance(protocol));
    }

    private Builder(SymbolicRouteState src) {
      _prefix = src._prefix;
      _protocol = src._protocol;
      _presence = src._presence;
      _adminDistance = src._adminDistance;
      _localPref = src._localPref;
      _asPathLen = src._asPathLen;
      _originType = src._originType;
      _med = src._med;
      _igpMetric = src._igpMetric;
      _ospfExternalMetric = src._ospfExternalMetric;
      _asPathAsns.addAll(src._asPathAsns);
      _asPathSequence.addAll(src._asPathSequence);
      _asPathSegments.addAll(src._asPathSegments);
      _nextHopPeer = src._nextHopPeer;
      _nextHopIp = src._nextHopIp;
      _receivedFromIp = src._receivedFromIp;
      _originatorDevice = src._originatorDevice;
      _originatorId = src._originatorId;
      _peerRouterId = src._peerRouterId;
      _clusterList.addAll(src._clusterList);
      _receivedFromRrClient = src._receivedFromRrClient;
      _concreteCommunities.addAll(src._concreteCommunities);
      _requiredCommunities.addAll(src._requiredCommunities);
      _forbiddenCommunities.addAll(src._forbiddenCommunities);
      _communitiesSymbolic = src._communitiesSymbolic;
      _symbolic = src._symbolic;
      _provenanceTargets.addAll(src._provenanceTargets);
      _backingConcreteRoute = src._backingConcreteRoute;
    }

    public Builder setProtocol(RoutingProtocol protocol) {
      _protocol = requireNonNull(protocol, "protocol");
      return this;
    }

    public Builder setPresence(Presence presence) {
      _presence = requireNonNull(presence, "presence");
      return this;
    }

    public Builder setAdminDistance(SymInt adminDistance) {
      _adminDistance = requireNonNull(adminDistance, "adminDistance");
      return this;
    }

    public Builder setLocalPref(SymInt localPref) {
      _localPref = requireNonNull(localPref, "localPref");
      return this;
    }

    public Builder setAsPathLen(SymInt asPathLen) {
      _asPathLen = requireNonNull(asPathLen, "asPathLen");
      return this;
    }

    public Builder setOriginType(OriginType originType) {
      _originType = requireNonNull(originType, "originType");
      return this;
    }

    public Builder setMed(SymInt med) {
      _med = requireNonNull(med, "med");
      return this;
    }

    public Builder setIgpMetric(SymInt igpMetric) {
      _igpMetric = requireNonNull(igpMetric, "igpMetric");
      return this;
    }

    public Builder setOspfExternalMetric(SymInt ospfExternalMetric) {
      _ospfExternalMetric = requireNonNull(ospfExternalMetric, "ospfExternalMetric");
      return this;
    }

    public Builder setAsPathAsns(Collection<Long> asns) {
      _asPathAsns.clear();
      _asPathAsns.addAll(asns);
      return this;
    }

    public Builder setAsPathSequence(Collection<Long> seq) {
      _asPathSequence.clear();
      _asPathSequence.addAll(seq);
      _asPathSegments.clear();
      for (Long asn : seq) {
        _asPathSegments.add(AsSet.of(asn));
      }
      return this;
    }

    public Builder setAsPathSegments(Collection<AsSet> segments) {
      _asPathSegments.clear();
      _asPathSegments.addAll(segments);
      _asPathAsns.clear();
      _asPathSequence.clear();
      for (AsSet set : segments) {
        _asPathAsns.addAll(set.getAsns());
        _asPathSequence.addAll(set.getAsns());
      }
      return this;
    }

    public Builder prependAsPathAsn(long asn) {
      _asPathAsns.add(asn);
      _asPathSequence.add(0, asn);
      _asPathSegments.add(0, AsSet.of(asn));
      return this;
    }

    public Builder addAsPathAsn(long asn) {
      return prependAsPathAsn(asn);
    }

    public Builder setNextHopPeer(@Nullable String nextHopPeer) {
      _nextHopPeer = nextHopPeer;
      return this;
    }

    public Builder setNextHopIp(@Nullable Ip nextHopIp) {
      _nextHopIp = nextHopIp;
      return this;
    }

    public Builder setReceivedFromIp(@Nullable Ip receivedFromIp) {
      _receivedFromIp = receivedFromIp;
      return this;
    }

    public Builder setOriginatorDevice(@Nullable String originatorDevice) {
      _originatorDevice = originatorDevice;
      return this;
    }

    public Builder setOriginatorId(@Nullable Ip originatorId) {
      _originatorId = originatorId;
      return this;
    }

    public Builder setPeerRouterId(@Nullable Ip peerRouterId) {
      _peerRouterId = peerRouterId;
      return this;
    }

    public Builder setClusterList(Collection<Long> clusterIds) {
      _clusterList.clear();
      _clusterList.addAll(clusterIds);
      return this;
    }

    public Builder addClusterId(long clusterId) {
      _clusterList.add(clusterId);
      return this;
    }

    public Builder setReceivedFromRrClient(boolean receivedFromRrClient) {
      _receivedFromRrClient = receivedFromRrClient;
      return this;
    }

    public Builder setConcreteCommunities(Collection<StandardCommunity> comms) {
      _concreteCommunities.clear();
      _concreteCommunities.addAll(comms);
      return this;
    }

    public Builder addConcreteCommunity(StandardCommunity comm) {
      _concreteCommunities.add(comm);
      return this;
    }

    public Builder addRequiredCommunity(StandardCommunity comm) {
      _requiredCommunities.add(comm);
      return this;
    }

    public Builder addForbiddenCommunity(StandardCommunity comm) {
      _forbiddenCommunities.add(comm);
      return this;
    }

    public Builder setCommunitiesSymbolic(boolean symbolic) {
      _communitiesSymbolic = symbolic;
      return this;
    }

    public Builder setSymbolic(boolean symbolic) {
      _symbolic = symbolic;
      return this;
    }

    public Builder addProvenanceTarget(String target) {
      _provenanceTargets.add(requireNonNull(target, "target"));
      return this;
    }

    public Builder addProvenanceTargets(Collection<String> targets) {
      _provenanceTargets.addAll(targets);
      return this;
    }

    public Builder setBackingConcreteRoute(@Nullable AbstractRoute route) {
      _backingConcreteRoute = route;
      return this;
    }

    @Nonnull
    public SymbolicRouteState build() {
      return new SymbolicRouteState(this);
    }
  }
}
