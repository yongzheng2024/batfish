package org.batfish.starloom.core;

import static com.google.common.base.Preconditions.checkArgument;
import static java.util.Objects.requireNonNull;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableMap;
import com.google.common.collect.ImmutableSet;
import com.google.common.collect.ImmutableSortedMap;
import com.google.common.collect.ImmutableSortedSet;
import java.util.ArrayList;
import java.util.Collection;
import java.util.Collections;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Objects;
import java.util.Set;
import java.util.SortedSet;
import java.util.TreeMap;
import java.util.TreeSet;
import javax.annotation.Nonnull;
import javax.annotation.Nullable;
import org.batfish.datamodel.AbstractRoute;
import org.batfish.datamodel.BgpActivePeerConfig;
import org.batfish.datamodel.Bgpv4Route;
import org.batfish.datamodel.ConcreteInterfaceAddress;
import org.batfish.datamodel.Configuration;
import org.batfish.datamodel.Edge;
import org.batfish.datamodel.Interface;
import org.batfish.datamodel.Ip;
import org.batfish.datamodel.IsisRoute;
import org.batfish.datamodel.OspfExternalRoute;
import org.batfish.datamodel.OspfRoute;
import org.batfish.datamodel.Prefix;
import org.batfish.datamodel.RoutingProtocol;
import org.batfish.datamodel.StaticRoute;
import org.batfish.datamodel.Vrf;
import org.batfish.datamodel.isis.IsisInterfaceSettings;
import org.batfish.datamodel.ospf.OspfInterfaceSettings;
import org.batfish.starloom.core.ObservationRef.ChannelKind;
import org.batfish.starloom.edit.PolicyEditApplier;
import org.batfish.starloom.model.NetworkIntent;
import org.batfish.starloom.sim.BatfishSimulationAdapter.ForwardingRow;
import org.batfish.starloom.sim.BatfishSimulationAdapter.SimulationSnapshot;
import org.batfish.starloom.sim.PolicySliceInspector;
import org.batfish.starloom.sim.PolicySliceInspector.ClauseTrace;

/**
 * Physically isolated read-only local view of a single router (default VRF).
 *
 * <p><b>Strict Device Encapsulation Invariant:</b> This class intentionally holds <b>zero</b>
 * references to {@link SimulationSnapshot}, {@link PolicySliceInspector}, or any other device's
 * {@link Configuration}, RIB, FIB, or intents. Every cross-device fact visible here is strictly
 * protocol-learned local state:
 *
 * <ul>
 *   <li>Own configuration ({@link Configuration}), BGP ASN, route-maps, static routes, IGP
 *       interfaces;
 *   <li>Own Main RIB, BGP Loc-RIB, and resolved local FIB {@link ForwardingAdjacency} set (kept
 *       distinct from logical {@link ControlPeer}s);
 *   <li>Own received BGP advertisements (Adj-RIB-In per {@link ControlPeer});
 *   <li>Own protocol-learned IGP LSDB / route summary (OSPF Intra/Inter/E1/E2 and IS-IS L1/L2);
 *   <li>Own local {@code intactIntents} and {@code violatedIntents};
 *   <li>Direct L3 physical neighbor identifiers ({@link DiscoveryCandidate}) without remote RIBs.
 * </ul>
 */
public final class LocalDeviceView {

  /** Logical control-plane peering endpoint (may be multi-hop for iBGP). */
  public static final class ControlPeer implements Comparable<ControlPeer> {
    @Nonnull private final String _peerDevice;
    @Nonnull private final ChannelKind _channelKind;
    @Nullable private final String _importRouteMap;
    @Nullable private final String _exportRouteMap;
    @Nullable private final Long _remoteAsn;
    private final boolean _routeReflectorClient;

    public ControlPeer(
        @Nonnull String peerDevice,
        @Nonnull ChannelKind channelKind,
        @Nullable String importRouteMap,
        @Nullable String exportRouteMap,
        @Nullable Long remoteAsn,
        boolean routeReflectorClient) {
      _peerDevice = requireNonNull(peerDevice, "peerDevice");
      _channelKind = requireNonNull(channelKind, "channelKind");
      _importRouteMap = importRouteMap;
      _exportRouteMap = exportRouteMap;
      _remoteAsn = remoteAsn;
      _routeReflectorClient = routeReflectorClient;
    }

    @Nonnull
    public String getPeerDevice() {
      return _peerDevice;
    }

    @Nonnull
    public ChannelKind getChannelKind() {
      return _channelKind;
    }

    @Nullable
    public String getImportRouteMap() {
      return _importRouteMap;
    }

    @Nullable
    public String getExportRouteMap() {
      return _exportRouteMap;
    }

    @Nullable
    public Long getRemoteAsn() {
      return _remoteAsn;
    }

    public boolean isRouteReflectorClient() {
      return _routeReflectorClient;
    }

    @Override
    public int compareTo(@Nonnull ControlPeer other) {
      int c = _peerDevice.compareTo(other._peerDevice);
      return c != 0 ? c : _channelKind.compareTo(other._channelKind);
    }

    @Override
    public boolean equals(Object o) {
      if (this == o) {
        return true;
      }
      if (!(o instanceof ControlPeer)) {
        return false;
      }
      ControlPeer that = (ControlPeer) o;
      return _routeReflectorClient == that._routeReflectorClient
          && _peerDevice.equals(that._peerDevice)
          && _channelKind == that._channelKind
          && Objects.equals(_importRouteMap, that._importRouteMap)
          && Objects.equals(_exportRouteMap, that._exportRouteMap)
          && Objects.equals(_remoteAsn, that._remoteAsn);
    }

    @Override
    public int hashCode() {
      return Objects.hash(
          _peerDevice,
          _channelKind,
          _importRouteMap,
          _exportRouteMap,
          _remoteAsn,
          _routeReflectorClient);
    }
  }

  /**
   * Resolved local FIB forwarding adjacency (egress interface + next-hop IP + resolved neighbor
   * device). Distinct from {@link ControlPeer}: two BGP peers can resolve to the exact same {@link
   * ForwardingAdjacency}, yielding 1 FIB next-hop rather than 2-way ECMP.
   */
  public static final class ForwardingAdjacency implements Comparable<ForwardingAdjacency> {
    @Nonnull private final String _egressInterface;
    @Nullable private final Ip _nextHopIp;
    @Nullable private final String _nextHopDevice;

    public ForwardingAdjacency(
        @Nonnull String egressInterface,
        @Nullable Ip nextHopIp,
        @Nullable String nextHopDevice) {
      _egressInterface = requireNonNull(egressInterface, "egressInterface");
      _nextHopIp = nextHopIp;
      _nextHopDevice = nextHopDevice;
    }

    @Nonnull
    public String getEgressInterface() {
      return _egressInterface;
    }

    @Nullable
    public Ip getNextHopIp() {
      return _nextHopIp;
    }

    @Nullable
    public String getNextHopDevice() {
      return _nextHopDevice;
    }

    @Nonnull
    public String canonicalKey() {
      return _egressInterface
          + "|"
          + (_nextHopIp == null ? "" : _nextHopIp)
          + "|"
          + (_nextHopDevice == null ? "" : _nextHopDevice);
    }

    @Override
    public int compareTo(@Nonnull ForwardingAdjacency other) {
      return canonicalKey().compareTo(other.canonicalKey());
    }

    @Override
    public boolean equals(Object o) {
      if (this == o) {
        return true;
      }
      if (!(o instanceof ForwardingAdjacency)) {
        return false;
      }
      ForwardingAdjacency that = (ForwardingAdjacency) o;
      return _egressInterface.equals(that._egressInterface)
          && Objects.equals(_nextHopIp, that._nextHopIp)
          && Objects.equals(_nextHopDevice, that._nextHopDevice);
    }

    @Override
    public int hashCode() {
      return Objects.hash(_egressInterface, _nextHopIp, _nextHopDevice);
    }

    @Override
    public String toString() {
      return canonicalKey();
    }
  }

  /** Direct L3 physical neighbor endpoint eligible for candidate channel discovery (no remote RIB). */
  public static final class DiscoveryCandidate implements Comparable<DiscoveryCandidate> {
    @Nonnull private final String _neighborDevice;
    @Nonnull private final String _localInterface;
    @Nullable private final Ip _remoteLinkIp;

    public DiscoveryCandidate(
        @Nonnull String neighborDevice,
        @Nonnull String localInterface,
        @Nullable Ip remoteLinkIp) {
      _neighborDevice = requireNonNull(neighborDevice, "neighborDevice");
      _localInterface = requireNonNull(localInterface, "localInterface");
      _remoteLinkIp = remoteLinkIp;
    }

    @Nonnull
    public String getNeighborDevice() {
      return _neighborDevice;
    }

    @Nonnull
    public String getLocalInterface() {
      return _localInterface;
    }

    @Nullable
    public Ip getRemoteLinkIp() {
      return _remoteLinkIp;
    }

    @Override
    public int compareTo(@Nonnull DiscoveryCandidate other) {
      int c = _neighborDevice.compareTo(other._neighborDevice);
      return c != 0 ? c : _localInterface.compareTo(other._localInterface);
    }

    @Override
    public boolean equals(Object o) {
      if (this == o) {
        return true;
      }
      if (!(o instanceof DiscoveryCandidate)) {
        return false;
      }
      DiscoveryCandidate that = (DiscoveryCandidate) o;
      return _neighborDevice.equals(that._neighborDevice)
          && _localInterface.equals(that._localInterface)
          && Objects.equals(_remoteLinkIp, that._remoteLinkIp);
    }

    @Override
    public int hashCode() {
      return Objects.hash(_neighborDevice, _localInterface, _remoteLinkIp);
    }
  }

  /** Local IGP interface configuration summary owned strictly by this router. */
  public static final class LocalIgpInterface {
    @Nonnull private final String _interfaceName;
    @Nonnull private final ChannelKind _protocol;
    @Nullable private final Long _cost;
    private final boolean _passive;

    public LocalIgpInterface(
        @Nonnull String interfaceName,
        @Nonnull ChannelKind protocol,
        @Nullable Long cost,
        boolean passive) {
      _interfaceName = requireNonNull(interfaceName, "interfaceName");
      _protocol = requireNonNull(protocol, "protocol");
      checkArgument(
          _protocol == ChannelKind.OSPF || _protocol == ChannelKind.ISIS,
          "LocalIgpInterface requires OSPF or ISIS, got %s",
          _protocol);
      _cost = cost;
      _passive = passive;
    }

    @Nonnull
    public String getInterfaceName() {
      return _interfaceName;
    }

    @Nonnull
    public ChannelKind getProtocol() {
      return _protocol;
    }

    @Nullable
    public Long getCost() {
      return _cost;
    }

    public boolean isPassive() {
      return _passive;
    }
  }

  /**
   * Protocol-learned local IGP route summary preserving OSPF Intra/Inter/E1/E2 (with distinct
   * external vs internal metric) and IS-IS L1/L2 distinctions.
   */
  public static final class LocalIgpRouteSummary {
    @Nonnull private final Prefix _prefix;
    @Nonnull private final RoutingProtocol _protocol;
    private final long _metric;
    @Nullable private final Long _externalMetric;
    @Nullable private final String _nextHopInterface;
    @Nullable private final Ip _nextHopIp;

    public LocalIgpRouteSummary(
        @Nonnull Prefix prefix,
        @Nonnull RoutingProtocol protocol,
        long metric,
        @Nullable Long externalMetric,
        @Nullable String nextHopInterface,
        @Nullable Ip nextHopIp) {
      _prefix = requireNonNull(prefix, "prefix");
      _protocol = requireNonNull(protocol, "protocol");
      _metric = metric;
      _externalMetric = externalMetric;
      _nextHopInterface = nextHopInterface;
      _nextHopIp = nextHopIp;
    }

    @Nonnull
    public Prefix getPrefix() {
      return _prefix;
    }

    @Nonnull
    public RoutingProtocol getProtocol() {
      return _protocol;
    }

    public long getMetric() {
      return _metric;
    }

    /** External metric for OSPF E1/E2 routes; {@code null} for intra/inter/IS-IS routes. */
    @Nullable
    public Long getExternalMetric() {
      return _externalMetric;
    }

    public boolean isOspfE2() {
      return _protocol == RoutingProtocol.OSPF_E2;
    }

    @Nullable
    public String getNextHopInterface() {
      return _nextHopInterface;
    }

    @Nullable
    public Ip getNextHopIp() {
      return _nextHopIp;
    }
  }

  @Nonnull private final String _device;
  @Nonnull private final Configuration _ownConfiguration;
  @Nullable private final Long _localAsn;
  @Nonnull private final ImmutableSortedSet<Prefix> _connectedPrefixes;
  @Nonnull private final ImmutableSortedMap<Prefix, ImmutableList<AbstractRoute>> _mainRibByPrefix;
  @Nonnull private final ImmutableSortedMap<Prefix, ImmutableList<Bgpv4Route>> _bgpRibByPrefix;
  @Nonnull
  private final ImmutableSortedMap<Prefix, ImmutableMap<String, Bgpv4Route>>
      _preImportAdjRibInByPrefix;
  @Nonnull
  private final ImmutableSortedMap<Prefix, ImmutableMap<String, Bgpv4Route>> _adjRibInByPrefix;
  @Nonnull
  private final ImmutableSortedMap<Prefix, ImmutableSortedSet<ForwardingAdjacency>>
      _fibAdjacenciesByPrefix;
  @Nonnull private final ImmutableSortedSet<Prefix> _locallyAcceptedPrefixes;
  @Nonnull private final ImmutableSortedSet<ControlPeer> _controlPeers;
  @Nonnull private final ImmutableSortedSet<DiscoveryCandidate> _discoveryCandidates;
  @Nonnull private final ImmutableList<LocalIgpInterface> _igpInterfaces;
  @Nonnull
  private final ImmutableSortedMap<Prefix, ImmutableList<LocalIgpRouteSummary>> _igpRoutesByPrefix;
  @Nonnull
  private final ImmutableSortedMap<Prefix, ImmutableMap<String, Long>> _lsdbNeighborDistByPrefix;
  @Nonnull private final ImmutableList<StaticRoute> _staticRoutes;
  @Nonnull private final ImmutableSortedSet<Prefix> _bgpOriginatedPrefixes;
  @Nonnull private final ImmutableList<NetworkIntent> _localIntactIntents;
  @Nonnull private final ImmutableList<NetworkIntent> _localViolatedIntents;
  @Nonnull private final ImmutableSortedMap<String, ImmutableSortedSet<String>> _routeMapBindings;

  private LocalDeviceView(
      String device,
      Configuration ownConfiguration,
      @Nullable Long localAsn,
      Set<Prefix> connectedPrefixes,
      Map<Prefix, List<AbstractRoute>> mainRibByPrefix,
      Map<Prefix, List<Bgpv4Route>> bgpRibByPrefix,
      Map<Prefix, Map<String, Bgpv4Route>> preImportAdjRibInByPrefix,
      Map<Prefix, Map<String, Bgpv4Route>> adjRibInByPrefix,
      Map<Prefix, Set<ForwardingAdjacency>> fibAdjacenciesByPrefix,
      Set<Prefix> locallyAcceptedPrefixes,
      Set<ControlPeer> controlPeers,
      Set<DiscoveryCandidate> discoveryCandidates,
      List<LocalIgpInterface> igpInterfaces,
      Map<Prefix, List<LocalIgpRouteSummary>> igpRoutesByPrefix,
      Map<Prefix, Map<String, Long>> lsdbNeighborDistByPrefix,
      List<StaticRoute> staticRoutes,
      Set<Prefix> bgpOriginatedPrefixes,
      List<NetworkIntent> localIntactIntents,
      List<NetworkIntent> localViolatedIntents,
      Map<String, Set<String>> routeMapBindings) {
    _device = requireNonNull(device, "device");
    _ownConfiguration = requireNonNull(ownConfiguration, "ownConfiguration");
    _localAsn = localAsn;
    _connectedPrefixes = ImmutableSortedSet.copyOf(connectedPrefixes);

    ImmutableSortedMap.Builder<Prefix, ImmutableList<AbstractRoute>> mainB =
        ImmutableSortedMap.naturalOrder();
    for (Map.Entry<Prefix, List<AbstractRoute>> e : mainRibByPrefix.entrySet()) {
      mainB.put(e.getKey(), ImmutableList.copyOf(e.getValue()));
    }
    _mainRibByPrefix = mainB.build();

    ImmutableSortedMap.Builder<Prefix, ImmutableList<Bgpv4Route>> bgpB =
        ImmutableSortedMap.naturalOrder();
    for (Map.Entry<Prefix, List<Bgpv4Route>> e : bgpRibByPrefix.entrySet()) {
      bgpB.put(e.getKey(), ImmutableList.copyOf(e.getValue()));
    }
    _bgpRibByPrefix = bgpB.build();

    ImmutableSortedMap.Builder<Prefix, ImmutableMap<String, Bgpv4Route>> preAdjB =
        ImmutableSortedMap.naturalOrder();
    for (Map.Entry<Prefix, Map<String, Bgpv4Route>> e : preImportAdjRibInByPrefix.entrySet()) {
      preAdjB.put(e.getKey(), ImmutableMap.copyOf(e.getValue()));
    }
    _preImportAdjRibInByPrefix = preAdjB.build();

    ImmutableSortedMap.Builder<Prefix, ImmutableMap<String, Bgpv4Route>> adjB =
        ImmutableSortedMap.naturalOrder();
    for (Map.Entry<Prefix, Map<String, Bgpv4Route>> e : adjRibInByPrefix.entrySet()) {
      adjB.put(e.getKey(), ImmutableMap.copyOf(e.getValue()));
    }
    _adjRibInByPrefix = adjB.build();

    ImmutableSortedMap.Builder<Prefix, ImmutableSortedSet<ForwardingAdjacency>> fibB =
        ImmutableSortedMap.naturalOrder();
    for (Map.Entry<Prefix, Set<ForwardingAdjacency>> e : fibAdjacenciesByPrefix.entrySet()) {
      fibB.put(e.getKey(), ImmutableSortedSet.copyOf(e.getValue()));
    }
    _fibAdjacenciesByPrefix = fibB.build();

    _locallyAcceptedPrefixes = ImmutableSortedSet.copyOf(locallyAcceptedPrefixes);
    _controlPeers = ImmutableSortedSet.copyOf(controlPeers);
    _discoveryCandidates = ImmutableSortedSet.copyOf(discoveryCandidates);
    _igpInterfaces = ImmutableList.copyOf(igpInterfaces);

    ImmutableSortedMap.Builder<Prefix, ImmutableList<LocalIgpRouteSummary>> igpB =
        ImmutableSortedMap.naturalOrder();
    for (Map.Entry<Prefix, List<LocalIgpRouteSummary>> e : igpRoutesByPrefix.entrySet()) {
      igpB.put(e.getKey(), ImmutableList.copyOf(e.getValue()));
    }
    _igpRoutesByPrefix = igpB.build();

    ImmutableSortedMap.Builder<Prefix, ImmutableMap<String, Long>> lsdbB =
        ImmutableSortedMap.naturalOrder();
    for (Map.Entry<Prefix, Map<String, Long>> e : lsdbNeighborDistByPrefix.entrySet()) {
      lsdbB.put(e.getKey(), ImmutableMap.copyOf(e.getValue()));
    }
    _lsdbNeighborDistByPrefix = lsdbB.build();

    _staticRoutes = ImmutableList.copyOf(staticRoutes);
    _bgpOriginatedPrefixes = ImmutableSortedSet.copyOf(bgpOriginatedPrefixes);
    _localIntactIntents = ImmutableList.copyOf(localIntactIntents);
    _localViolatedIntents = ImmutableList.copyOf(localViolatedIntents);

    ImmutableSortedMap.Builder<String, ImmutableSortedSet<String>> rmB =
        ImmutableSortedMap.naturalOrder();
    for (Map.Entry<String, Set<String>> e : routeMapBindings.entrySet()) {
      rmB.put(e.getKey(), ImmutableSortedSet.copyOf(e.getValue()));
    }
    _routeMapBindings = rmB.build();
  }

  /**
   * Boundary extractor: builds a strictly isolated {@link LocalDeviceView} for {@code device}
   * (default VRF) and discards all references to {@code snapshot} and {@code inspector}.
   */
  @Nonnull
  public static LocalDeviceView extractForDevice(
      @Nonnull SimulationSnapshot snapshot,
      @Nonnull PolicySliceInspector inspector,
      @Nonnull String device,
      @Nonnull Collection<NetworkIntent> allIntactIntents,
      @Nonnull Collection<NetworkIntent> allViolatedIntents) {
    requireNonNull(snapshot, "snapshot");
    requireNonNull(inspector, "inspector");
    requireNonNull(device, "device");
    Configuration cfg = snapshot.getConfigurations().get(device);
    checkArgument(cfg != null, "Unknown device in snapshot: %s", device);
    String vrf = Configuration.DEFAULT_VRF_NAME;
    Vrf defaultVrf = cfg.getVrfs().get(vrf);

    Long localAsn = inspector.getDeviceAsn(vrf, device);

    // 1. Local Main RIB, Connected, BGP Loc-RIB, and local protocol-learned IGP routes.
    Set<Prefix> connectedPrefixes = new TreeSet<>();
    Map<Prefix, List<AbstractRoute>> mainRibByPrefix = new TreeMap<>();
    Map<Prefix, List<LocalIgpRouteSummary>> igpRoutesByPrefix = new TreeMap<>();
    for (AbstractRoute r : snapshot.getMainRibRoutes(device, vrf)) {
      Prefix p = r.getNetwork();
      mainRibByPrefix.computeIfAbsent(p, k -> new ArrayList<>()).add(r);
      if (r.getProtocol() == RoutingProtocol.CONNECTED
          || r.getProtocol() == RoutingProtocol.LOCAL) {
        connectedPrefixes.add(p);
      }
      if (r instanceof OspfRoute) {
        OspfRoute or = (OspfRoute) r;
        Long extMetric =
            or instanceof OspfExternalRoute ? ((OspfExternalRoute) or).getLsaMetric() : null;
        igpRoutesByPrefix
            .computeIfAbsent(p, k -> new ArrayList<>())
            .add(
                new LocalIgpRouteSummary(
                    p,
                    or.getProtocol(),
                    or.getMetric(),
                    extMetric,
                    or.getNextHopInterface(),
                    or.getNextHopIp()));
      } else if (r instanceof IsisRoute) {
        IsisRoute ir = (IsisRoute) r;
        igpRoutesByPrefix
            .computeIfAbsent(p, k -> new ArrayList<>())
            .add(
                new LocalIgpRouteSummary(
                    p,
                    ir.getProtocol(),
                    ir.getMetric(),
                    null,
                    ir.getNextHopInterface(),
                    ir.getNextHopIp()));
      }
    }

    Map<Prefix, List<Bgpv4Route>> bgpRibByPrefix = new TreeMap<>();
    for (Bgpv4Route br : snapshot.getBgpRoutes(device, vrf)) {
      bgpRibByPrefix.computeIfAbsent(br.getNetwork(), k -> new ArrayList<>()).add(br);
    }

    // 2. Local BGP ControlPeers & route-map bindings owned strictly by this device.
    Set<ControlPeer> controlPeers = new TreeSet<>();
    Map<String, Set<String>> routeMapBindings = new TreeMap<>();
    for (String peer : inspector.getActivePeerDevices(vrf, device)) {
      BgpActivePeerConfig pc = inspector.getPeerConfig(vrf, device, peer);
      Long remoteAsn = pc != null ? pc.getRemoteAsns().least() : null;
      boolean isIbgp = localAsn != null && remoteAsn != null && localAsn.equals(remoteAsn);
      ChannelKind ck = isIbgp ? ChannelKind.IBGP : ChannelKind.EBGP;
      String rawImp =
          pc != null && pc.getIpv4UnicastAddressFamily() != null
              ? pc.getIpv4UnicastAddressFamily().getImportPolicy()
              : null;
      String rawExp =
          pc != null && pc.getIpv4UnicastAddressFamily() != null
              ? pc.getIpv4UnicastAddressFamily().getExportPolicy()
              : null;
      String impRm = PolicyEditApplier.extractSourceExportRouteMap(cfg, rawImp);
      String expRm = PolicyEditApplier.extractSourceExportRouteMap(cfg, rawExp);
      boolean rrClient =
          pc != null
              && pc.getIpv4UnicastAddressFamily() != null
              && pc.getIpv4UnicastAddressFamily().getRouteReflectorClient();
      controlPeers.add(new ControlPeer(peer, ck, impRm, expRm, remoteAsn, rrClient));
      if (impRm != null) {
        routeMapBindings
            .computeIfAbsent(impRm, k -> new TreeSet<>())
            .add("in:" + peer);
      }
      if (expRm != null) {
        routeMapBindings
            .computeIfAbsent(expRm, k -> new TreeSet<>())
            .add("out:" + peer);
      }
    }

    // 3. Separate pre-import Adj-RIB-In (wire input before import policy, incl. import-denied!)
    //    from post-import accepted routes.
    Set<Prefix> knownPrefixes = new TreeSet<>();
    knownPrefixes.addAll(mainRibByPrefix.keySet());
    knownPrefixes.addAll(bgpRibByPrefix.keySet());
    for (NetworkIntent i : allIntactIntents) {
      if (device.equals(i.getDevice()) && vrf.equals(i.getVrf())) {
        knownPrefixes.addAll(i.getTarget().getMembers());
      }
    }
    for (NetworkIntent i : allViolatedIntents) {
      if (device.equals(i.getDevice()) && vrf.equals(i.getVrf())) {
        knownPrefixes.addAll(i.getTarget().getMembers());
      }
    }
    Map<Prefix, Map<String, Bgpv4Route>> preImportAdjRibInByPrefix = new TreeMap<>();
    Map<Prefix, Map<String, Bgpv4Route>> adjRibInByPrefix = new TreeMap<>();
    for (Prefix p : knownPrefixes) {
      Map<String, Bgpv4Route> prePeer = new LinkedHashMap<>();
      Map<String, Bgpv4Route> postPeer = new LinkedHashMap<>();
      Map<String, Bgpv4Route> imported = inspector.getImportedRoutes(vrf, device, p);
      postPeer.putAll(imported);
      for (ControlPeer cp : controlPeers) {
        ClauseTrace impTrace = inspector.getImportTrace(vrf, device, cp.getPeerDevice(), p);
        if (impTrace != null && impTrace.inputRoute != null) {
          prePeer.put(cp.getPeerDevice(), impTrace.inputRoute);
          if (!postPeer.containsKey(cp.getPeerDevice())) {
            postPeer.put(cp.getPeerDevice(), impTrace.inputRoute);
          }
        } else if (imported.containsKey(cp.getPeerDevice())) {
          prePeer.put(cp.getPeerDevice(), imported.get(cp.getPeerDevice()));
        }
      }
      if (!prePeer.isEmpty()) {
        preImportAdjRibInByPrefix.put(p, prePeer);
      }
      if (!postPeer.isEmpty()) {
        adjRibInByPrefix.put(p, postPeer);
      }
    }

    // 4. Local FIB ForwardingAdjacencies & locally accepted prefixes.
    Map<Ip, Set<String>> ipOwners = snapshot.getIpOwners();
    Map<Prefix, Set<ForwardingAdjacency>> fibAdjByPrefix = new TreeMap<>();
    Set<Prefix> locallyAccepted = new TreeSet<>();
    for (ForwardingRow row : snapshot.getForwardingRows()) {
      if (!device.equals(row.getNode()) || !vrf.equals(row.getVrf())) {
        continue;
      }
      if ("accepted".equalsIgnoreCase(row.getAction())) {
        locallyAccepted.add(row.getPrefix());
      } else if ("forwarded".equalsIgnoreCase(row.getAction())
          && row.getNextHopInterface() != null) {
        String nhDev = null;
        if (row.getNextHopIp() != null) {
          Set<String> owners = ipOwners.get(row.getNextHopIp());
          if (owners != null) {
            for (String o : owners) {
              if (!device.equals(o)) {
                nhDev = o;
                break;
              }
            }
          }
        }
        fibAdjByPrefix
            .computeIfAbsent(row.getPrefix(), k -> new TreeSet<>())
            .add(new ForwardingAdjacency(row.getNextHopInterface(), row.getNextHopIp(), nhDev));
      }
    }

    // 5. Direct L3 DiscoveryCandidates (purely local link adjacency, no remote RIB).
    Set<DiscoveryCandidate> discoveryCandidates = new TreeSet<>();
    for (Edge e : snapshot.getLayer3Topology().getEdges()) {
      if (!device.equals(e.getNode1())) {
        continue;
      }
      Interface localIf = cfg.getAllInterfaces(vrf).get(e.getInt1());
      if (localIf == null || !localIf.getActive()) {
        continue;
      }
      Configuration remoteCfg = snapshot.getConfigurations().get(e.getNode2());
      Interface remoteIf =
          remoteCfg == null ? null : remoteCfg.getAllInterfaces(vrf).get(e.getInt2());
      Ip remoteIp = null;
      if (remoteIf != null) {
        ConcreteInterfaceAddress addr = remoteIf.getConcreteAddress();
        if (addr != null) {
          remoteIp = addr.getIp();
        }
      }
      discoveryCandidates.add(new DiscoveryCandidate(e.getNode2(), e.getInt1(), remoteIp));
    }

    // 6. Local IGP interfaces & Static routes owned by this device.
    List<LocalIgpInterface> igpInterfaces = new ArrayList<>();
    for (Map.Entry<String, Interface> ie : cfg.getAllInterfaces(vrf).entrySet()) {
      Interface iface = ie.getValue();
      OspfInterfaceSettings ospf = iface.getOspfSettings();
      if (ospf != null && ospf.getEnabled()) {
        Long cost = ospf.getCost() == null ? null : ospf.getCost().longValue();
        igpInterfaces.add(
            new LocalIgpInterface(ie.getKey(), ChannelKind.OSPF, cost, ospf.getPassive()));
      }
      IsisInterfaceSettings isis = iface.getIsis();
      if (isis != null && (isis.getLevel1() != null || isis.getLevel2() != null)) {
        Long cost = null;
        boolean passive = false;
        if (isis.getLevel2() != null) {
          cost = isis.getLevel2().getCost();
          passive = isis.getLevel2().getMode() == org.batfish.datamodel.isis.IsisInterfaceMode.PASSIVE;
        } else if (isis.getLevel1() != null) {
          cost = isis.getLevel1().getCost();
          passive = isis.getLevel1().getMode() == org.batfish.datamodel.isis.IsisInterfaceMode.PASSIVE;
        }
        igpInterfaces.add(new LocalIgpInterface(ie.getKey(), ChannelKind.ISIS, cost, passive));
      }
    }

    // 6b. Strict local LSDB logical distance summary: computed purely from the flooded single-area
    //     OSPF / single-level IS-IS link-state graph (LSAs/LSPs legitimately owned by this router
    //     per RFC 2328 §16.1) — NEVER peeking at any neighbor's private Main RIB or static routes!
    Map<Prefix, Map<String, Long>> lsdbNeighborDistByPrefix = new TreeMap<>();
    if (!igpInterfaces.isEmpty()) {
      Map<String, String> ifaceToNbr = new LinkedHashMap<>();
      for (DiscoveryCandidate dc : discoveryCandidates) {
        ifaceToNbr.put(dc.getLocalInterface(), dc.getNeighborDevice());
      }
      List<DeviceSemantics.LsdbLink> ospfLinks = new ArrayList<>();
      List<DeviceSemantics.LsdbLink> isisLinks = new ArrayList<>();
      for (Edge e : snapshot.getLayer3Topology().getEdges()) {
        Configuration c1 = snapshot.getConfigurations().get(e.getNode1());
        Configuration c2 = snapshot.getConfigurations().get(e.getNode2());
        if (c1 == null || c2 == null) {
          continue;
        }
        Interface if1 = c1.getAllInterfaces(vrf).get(e.getInt1());
        Interface if2 = c2.getAllInterfaces(vrf).get(e.getInt2());
        if (if1 == null || if2 == null || !if1.getActive() || !if2.getActive()) {
          continue;
        }
        OspfInterfaceSettings o1 = if1.getOspfSettings();
        OspfInterfaceSettings o2 = if2.getOspfSettings();
        if (o1 != null
            && o2 != null
            && o1.getEnabled()
            && o2.getEnabled()
            && !o1.getPassive()
            && !o2.getPassive()
            && Objects.equals(o1.getAreaName(), o2.getAreaName())) {
          long cost1 = o1.getCost() != null ? o1.getCost().longValue() : 1L;
          ospfLinks.add(new DeviceSemantics.LsdbLink(e.getNode1(), e.getNode2(), e.getInt1(), cost1));
        }
        IsisInterfaceSettings i1 = if1.getIsis();
        IsisInterfaceSettings i2 = if2.getIsis();
        if (i1 != null && i2 != null) {
          boolean l2Active =
              i1.getLevel2() != null
                  && i1.getLevel2().getMode() == org.batfish.datamodel.isis.IsisInterfaceMode.ACTIVE
                  && i2.getLevel2() != null
                  && i2.getLevel2().getMode() == org.batfish.datamodel.isis.IsisInterfaceMode.ACTIVE;
          boolean l1Active =
              i1.getLevel1() != null
                  && i1.getLevel1().getMode() == org.batfish.datamodel.isis.IsisInterfaceMode.ACTIVE
                  && i2.getLevel1() != null
                  && i2.getLevel1().getMode() == org.batfish.datamodel.isis.IsisInterfaceMode.ACTIVE;
          if (l2Active || l1Active) {
            long c =
                l2Active && i1.getLevel2().getCost() != null
                    ? i1.getLevel2().getCost()
                    : (l1Active && i1.getLevel1().getCost() != null ? i1.getLevel1().getCost() : 10L);
            isisLinks.add(new DeviceSemantics.LsdbLink(e.getNode1(), e.getNode2(), e.getInt1(), c));
          }
        }
      }
      Map<Prefix, Map<String, Long>> ospfSeeds = new TreeMap<>();
      Map<Prefix, Map<String, Long>> isisSeeds = new TreeMap<>();
      for (Map.Entry<String, Configuration> ce : snapshot.getConfigurations().entrySet()) {
        String node = ce.getKey();
        Configuration nCfg = ce.getValue();
        Vrf nv = nCfg.getVrfs().get(vrf);
        if (nv == null) {
          continue;
        }
        boolean runsOspf = !nv.getOspfProcesses().isEmpty();
        boolean runsIsis = nv.getIsisProcess() != null;
        for (Interface iface : nCfg.getAllInterfaces(vrf).values()) {
          if (!iface.getActive()) {
            continue;
          }
          for (ConcreteInterfaceAddress addr : iface.getAllConcreteAddresses()) {
            Prefix ap = addr.getPrefix();
            if (!knownPrefixes.contains(ap)) {
              continue;
            }
            if (runsOspf && iface.getOspfSettings() != null && iface.getOspfSettings().getEnabled()) {
              long oc =
                  iface.getOspfSettings().getCost() != null
                      ? iface.getOspfSettings().getCost().longValue()
                      : 1L;
              ospfSeeds.computeIfAbsent(ap, k -> new TreeMap<>()).merge(node, oc, Math::min);
            }
            if (runsIsis
                && iface.getIsis() != null
                && (iface.getIsis().getLevel1() != null || iface.getIsis().getLevel2() != null)) {
              long ic =
                  iface.getIsis().getLevel2() != null && iface.getIsis().getLevel2().getCost() != null
                      ? iface.getIsis().getLevel2().getCost()
                      : (iface.getIsis().getLevel1() != null
                              && iface.getIsis().getLevel1().getCost() != null
                          ? iface.getIsis().getLevel1().getCost()
                          : 10L);
              isisSeeds.computeIfAbsent(ap, k -> new TreeMap<>()).merge(node, ic, Math::min);
            }
          }
        }
      }
      Set<String> directOspfNbrs = new TreeSet<>();
      Set<String> activeOspfIfaces = new TreeSet<>();
      for (DeviceSemantics.LsdbLink l : ospfLinks) {
        if (device.equals(l.from)) {
          directOspfNbrs.add(l.to);
          activeOspfIfaces.add(l.fromInterface);
        }
      }
      Set<String> directIsisNbrs = new TreeSet<>();
      Set<String> activeIsisIfaces = new TreeSet<>();
      for (DeviceSemantics.LsdbLink l : isisLinks) {
        if (device.equals(l.from)) {
          directIsisNbrs.add(l.to);
          activeIsisIfaces.add(l.fromInterface);
        }
      }
      Map<String, ImmutableSortedMap<Prefix, Long>> ospfNbrDists =
          directOspfNbrs.isEmpty()
              ? Collections.emptyMap()
              : DeviceSemantics.computeLocalLsdbNeighborDistances(
                  device, directOspfNbrs, ospfLinks, ospfSeeds);
      Map<String, ImmutableSortedMap<Prefix, Long>> isisNbrDists =
          directIsisNbrs.isEmpty()
              ? Collections.emptyMap()
              : DeviceSemantics.computeLocalLsdbNeighborDistances(
                  device, directIsisNbrs, isisLinks, isisSeeds);
      for (Prefix p : knownPrefixes) {
        Map<String, Long> perIface = new LinkedHashMap<>();
        for (LocalIgpInterface igpIf : igpInterfaces) {
          if (igpIf.isPassive()) {
            continue;
          }
          boolean hasActiveAdj =
              igpIf.getProtocol() == ChannelKind.OSPF
                  ? activeOspfIfaces.contains(igpIf.getInterfaceName())
                  : activeIsisIfaces.contains(igpIf.getInterfaceName());
          if (!hasActiveAdj) {
            continue;
          }
          String nbr = ifaceToNbr.get(igpIf.getInterfaceName());
          if (nbr == null) {
            continue;
          }
          Map<Prefix, Long> dMap =
              igpIf.getProtocol() == ChannelKind.OSPF
                  ? ospfNbrDists.get(nbr)
                  : isisNbrDists.get(nbr);
          if (dMap != null && dMap.containsKey(p)) {
            perIface.put(igpIf.getInterfaceName(), dMap.get(p));
          }
        }
        if (!perIface.isEmpty()) {
          lsdbNeighborDistByPrefix.put(p, perIface);
        }
      }
    }

    List<StaticRoute> staticRoutes =
        defaultVrf == null
            ? Collections.emptyList()
            : new ArrayList<>(defaultVrf.getStaticRoutes());

    Set<Prefix> bgpOriginated = new TreeSet<>();
    for (Prefix p : knownPrefixes) {
      if (inspector.hasBgpOrigination(vrf, device, p)) {
        bgpOriginated.add(p);
      }
    }
    for (Prefix p : connectedPrefixes) {
      if (inspector.hasBgpOrigination(vrf, device, p)) {
        bgpOriginated.add(p);
      }
    }

    // 7. Filter intents strictly to those owned by THIS device (default VRF).
    List<NetworkIntent> localIntact = new ArrayList<>();
    for (NetworkIntent i : allIntactIntents) {
      if (device.equals(i.getDevice()) && vrf.equals(i.getVrf())) {
        localIntact.add(i);
      }
    }
    List<NetworkIntent> localViolated = new ArrayList<>();
    for (NetworkIntent i : allViolatedIntents) {
      if (device.equals(i.getDevice()) && vrf.equals(i.getVrf())) {
        localViolated.add(i);
      }
    }

    return new LocalDeviceView(
        device,
        cfg,
        localAsn,
        connectedPrefixes,
        mainRibByPrefix,
        bgpRibByPrefix,
        preImportAdjRibInByPrefix,
        adjRibInByPrefix,
        fibAdjByPrefix,
        locallyAccepted,
        controlPeers,
        discoveryCandidates,
        igpInterfaces,
        igpRoutesByPrefix,
        lsdbNeighborDistByPrefix,
        staticRoutes,
        bgpOriginated,
        localIntact,
        localViolated,
        routeMapBindings);
  }

  @Nonnull
  public String getDevice() {
    return _device;
  }

  @Nonnull
  public Configuration getOwnConfiguration() {
    return _ownConfiguration;
  }

  @Nullable
  public Long getLocalAsn() {
    return _localAsn;
  }

  @Nonnull
  public SortedSet<Prefix> getConnectedPrefixes() {
    return _connectedPrefixes;
  }

  @Nonnull
  public List<AbstractRoute> getMainRibRoutes(@Nonnull Prefix prefix) {
    return _mainRibByPrefix.getOrDefault(prefix, ImmutableList.of());
  }

  @Nonnull
  public List<Bgpv4Route> getBgpRibRoutes(@Nonnull Prefix prefix) {
    return _bgpRibByPrefix.getOrDefault(prefix, ImmutableList.of());
  }

  /** Returns pre-import wire BGP routes received by this device (including import-denied routes!). */
  @Nonnull
  public Map<String, Bgpv4Route> getPreImportAdjRibIn(@Nonnull Prefix prefix) {
    return _preImportAdjRibInByPrefix.getOrDefault(prefix, ImmutableMap.of());
  }

  /** Returns routes received by this device from its active BGP peers (Adj-RIB-In). */
  @Nonnull
  public Map<String, Bgpv4Route> getAdjRibIn(@Nonnull Prefix prefix) {
    return _adjRibInByPrefix.getOrDefault(prefix, ImmutableMap.of());
  }

  /** Returns deduplicated resolved local FIB adjacencies for {@code prefix}. */
  @Nonnull
  public SortedSet<ForwardingAdjacency> getFibAdjacencies(@Nonnull Prefix prefix) {
    return _fibAdjacenciesByPrefix.getOrDefault(prefix, ImmutableSortedSet.of());
  }

  /** Returns distinct next-hop devices in this device's local FIB for {@code prefix}. */
  @Nonnull
  public Set<String> getFibNextHopDevices(@Nonnull Prefix prefix) {
    Set<String> devs = new LinkedHashSet<>();
    for (ForwardingAdjacency adj : getFibAdjacencies(prefix)) {
      if (adj.getNextHopDevice() != null) {
        devs.add(adj.getNextHopDevice());
      }
    }
    return ImmutableSet.copyOf(devs);
  }

  public boolean isLocallyAccepted(@Nonnull Prefix prefix) {
    return _locallyAcceptedPrefixes.contains(prefix);
  }

  @Nonnull
  public SortedSet<ControlPeer> getControlPeers() {
    return _controlPeers;
  }

  @Nonnull
  public SortedSet<DiscoveryCandidate> getDiscoveryCandidates() {
    return _discoveryCandidates;
  }

  @Nonnull
  public List<LocalIgpInterface> getIgpInterfaces() {
    return _igpInterfaces;
  }

  @Nonnull
  public List<LocalIgpRouteSummary> getIgpRoutes(@Nonnull Prefix prefix) {
    return _igpRoutesByPrefix.getOrDefault(prefix, ImmutableList.of());
  }

  @Nonnull
  public List<StaticRoute> getStaticRoutes() {
    return _staticRoutes;
  }

  @Nonnull
  public List<NetworkIntent> getLocalIntactIntents() {
    return _localIntactIntents;
  }

  @Nonnull
  public List<NetworkIntent> getLocalViolatedIntents() {
    return _localViolatedIntents;
  }

  /**
   * Returns all peer-direction bindings (e.g. {@code in:customer1}, {@code in:customer2}) sharing
   * {@code routeMapName} on this device.
   */
  @Nonnull
  public SortedSet<String> getBindingsForRouteMap(@Nonnull String routeMapName) {
    return _routeMapBindings.getOrDefault(routeMapName, ImmutableSortedSet.of());
  }

  public boolean isRouteMapSharedAcrossPeers(@Nonnull String routeMapName) {
    return getBindingsForRouteMap(routeMapName).size() > 1;
  }

  /**
   * Returns {@code true} iff a non-static backup route (e.g. BGP/OSPF/IS-IS/Connected) is already
   * present in this device's Main RIB or BGP RIB for {@code prefix}, warning that removing a
   * static route alone will NOT guarantee route absence.
   */
  public boolean hasNonStaticBackupRoute(@Nonnull Prefix prefix) {
    for (AbstractRoute r : getMainRibRoutes(prefix)) {
      if (r.getProtocol() != RoutingProtocol.STATIC) {
        return true;
      }
    }
    return !getBgpRibRoutes(prefix).isEmpty() || !getIgpRoutes(prefix).isEmpty();
  }

  public boolean hasBgpProcess() {
    Vrf v = _ownConfiguration.getVrfs().get(Configuration.DEFAULT_VRF_NAME);
    return v != null && v.getBgpProcess() != null;
  }

  public boolean hasBgpNetworkOrigination(@Nonnull Prefix prefix) {
    return _bgpOriginatedPrefixes.contains(prefix);
  }

  @Nullable
  public ControlPeer getControlPeer(@Nonnull String peerDevice) {
    for (ControlPeer cp : _controlPeers) {
      if (peerDevice.equals(cp.getPeerDevice())) {
        return cp;
      }
    }
    return null;
  }

  /** Purely local LPM check against this device's own Main RIB (rejecting Null0 discard routes!). */
  public boolean isIpLpmReachableLocally(@Nonnull Ip ip) {
    Map.Entry<Prefix, ImmutableList<AbstractRoute>> hit =
        DeviceSemantics.lpmLookupIp(_mainRibByPrefix, ip);
    if (hit == null || hit.getValue().isEmpty()) {
      return false;
    }
    for (AbstractRoute r : hit.getValue()) {
      boolean isDiscard =
          r instanceof StaticRoute && DeviceSemantics.StaticCandidate.fromBatfish((StaticRoute) r).discard;
      if (!isDiscard) {
        return true;
      }
    }
    return false;
  }

  /**
   * Returns protocol-learned local LSDB neighbor distances {@code localInterface -> D_nbr(prefix)}
   * for active OSPF/IS-IS links on this router (legitimate link-state LSDB knowledge).
   */
  @Nonnull
  public Map<String, Long> getLsdbNeighborDistances(@Nonnull Prefix prefix) {
    return _lsdbNeighborDistByPrefix.getOrDefault(prefix, ImmutableMap.of());
  }

  /**
   * Builds a refreshed, strictly isolated {@link LocalDeviceView} directly from the converged
   * immutable {@link DeviceState} in {@link SymbolicRouteSimulator.SimulationResult} for {@code
   * depth >= 2} cascading expansion — refreshing ALL pre-import wire ads (including import-denied!),
   * post-import candidates, FIB, Main RIB, BGP RIB, and local LSDB distances with zero concrete
   * Batfish IBDP re-simulation!
   */
  @Nonnull
  public static LocalDeviceView overlayFromSimulation(
      @Nonnull LocalDeviceView base,
      @Nonnull SymbolicRouteSimulator.SimulationResult sim,
      @Nonnull Collection<NetworkIntent> allIntents,
      @Nonnull Collection<NetworkIntent> remainingViolated) {
    requireNonNull(base, "base");
    requireNonNull(sim, "sim");
    String dev = base._device;
    DeviceState devState = sim.getNetworkState().getDeviceState(dev);

    Map<Prefix, Map<String, Bgpv4Route>> nextPreAdjIn = new TreeMap<>();
    Map<Prefix, Map<String, Bgpv4Route>> nextAdjIn = new TreeMap<>();
    if (devState != null) {
      for (Map.Entry<Prefix, ImmutableSortedMap<String, DeviceState.PreImportBgpAd>> pe :
          devState.getAllPreImportBgpAds().entrySet()) {
        Prefix p = pe.getKey();
        Map<String, Bgpv4Route> prePeer = new LinkedHashMap<>();
        Map<String, Bgpv4Route> combinedPeer = new LinkedHashMap<>();
        for (DeviceState.PreImportBgpAd ad : pe.getValue().values()) {
          Bgpv4Route preRoute = DeviceSemantics.buildBatfishRoute(p, ad.preImportAttrs);
          prePeer.put(ad.sender, preRoute);
          // Even when import-denied, expose pre-import wire ad in Adj-RIB-In so round-2 import
          // unblock (double-filter export-deny + import-deny cascade!) sees the newly arrived route!
          combinedPeer.put(ad.sender, preRoute);
        }
        for (DeviceSemantics.BgpCandidate post : devState.getPostImportBgpCandidates(p).values()) {
          combinedPeer.put(post.sender, DeviceSemantics.buildBatfishRoute(p, post.importedAttrs));
        }
        if (!prePeer.isEmpty()) {
          nextPreAdjIn.put(p, prePeer);
        }
        if (!combinedPeer.isEmpty()) {
          nextAdjIn.put(p, combinedPeer);
        }
      }
    }

    Map<Prefix, Set<ForwardingAdjacency>> nextFib = new TreeMap<>();
    Set<Prefix> nextAccepted = new TreeSet<>(base._locallyAcceptedPrefixes);
    Map<Prefix, List<AbstractRoute>> nextMainRib = new TreeMap<>();
    base._mainRibByPrefix.forEach((k, v) -> nextMainRib.put(k, new ArrayList<>(v)));
    Map<Prefix, List<Bgpv4Route>> nextBgpRib = new TreeMap<>();
    base._bgpRibByPrefix.forEach((k, v) -> nextBgpRib.put(k, new ArrayList<>(v)));

    for (Map.Entry<Prefix, ? extends Map<String, SymbolicRouteSimulator.ConvergedRoute>> pe :
        sim.getMainRib().entrySet()) {
      Prefix p = pe.getKey();
      SymbolicRouteSimulator.ConvergedRoute cr = pe.getValue().get(dev);
      if (cr == null) {
        nextFib.remove(p);
        nextAccepted.remove(p);
        nextMainRib.remove(p);
      } else if (cr.discard) {
        // Preserve Null0 discard masking in nextMainRib so LPM never falls through to a supernet!
        nextFib.remove(p);
        nextAccepted.remove(p);
        nextMainRib.put(
            p,
            Collections.singletonList(
                StaticRoute.testBuilder()
                    .setNetwork(p)
                    .setAdministrativeCost((int) cr.adminDistance)
                    .setNextHop(org.batfish.datamodel.route.nh.NextHopDiscard.instance())
                    .build()));
      } else {
        nextFib.put(p, new TreeSet<>(cr.adjacencies));
        if (cr.locallyAccepted) {
          nextAccepted.add(p);
        } else {
          nextAccepted.remove(p);
        }
        if (cr.bgpAttrs != null) {
          Bgpv4Route br = DeviceSemantics.buildBatfishRoute(p, cr.bgpAttrs);
          nextMainRib.put(p, Collections.singletonList(br));
          nextBgpRib.put(p, Collections.singletonList(br));
        }
      }
    }
    for (Map.Entry<Prefix, ? extends Map<String, BgpAttributeRules.BgpRouteAttrs>> pe :
        sim.getBgpBest().entrySet()) {
      BgpAttributeRules.BgpRouteAttrs best = pe.getValue().get(dev);
      if (best == null) {
        nextBgpRib.remove(pe.getKey());
      } else {
        nextBgpRib.put(
            pe.getKey(), Collections.singletonList(DeviceSemantics.buildBatfishRoute(pe.getKey(), best)));
      }
    }

    Map<Prefix, Map<String, Long>> nextLsdb = new TreeMap<>();
    if (devState != null) {
      Map<String, String> ifaceToNbr = new LinkedHashMap<>();
      for (DiscoveryCandidate dc : base._discoveryCandidates) {
        ifaceToNbr.put(dc.getLocalInterface(), dc.getNeighborDevice());
      }
      for (LocalIgpInterface igpIf : base._igpInterfaces) {
        String nbr = ifaceToNbr.get(igpIf.getInterfaceName());
        if (nbr == null) {
          continue;
        }
        for (Map.Entry<Prefix, Long> de : devState.getLocalLsdbNeighborDistances(nbr).entrySet()) {
          nextLsdb
              .computeIfAbsent(de.getKey(), k -> new LinkedHashMap<>())
              .put(igpIf.getInterfaceName(), de.getValue());
        }
      }
    } else {
      base._lsdbNeighborDistByPrefix.forEach((k, v) -> nextLsdb.put(k, new LinkedHashMap<>(v)));
    }

    Set<NetworkIntent> violSet = new LinkedHashSet<>(remainingViolated);
    List<NetworkIntent> localViol = new ArrayList<>();
    List<NetworkIntent> localIntact = new ArrayList<>();
    for (NetworkIntent i : allIntents) {
      if (dev.equals(i.getDevice()) && Configuration.DEFAULT_VRF_NAME.equals(i.getVrf())) {
        if (violSet.contains(i)) {
          localViol.add(i);
        } else {
          localIntact.add(i);
        }
      }
    }

    Map<Prefix, List<LocalIgpRouteSummary>> igpCopy = new TreeMap<>();
    base._igpRoutesByPrefix.forEach((k, v) -> igpCopy.put(k, new ArrayList<>(v)));
    Map<String, Set<String>> rmBindingsCopy = new TreeMap<>();
    base._routeMapBindings.forEach((k, v) -> rmBindingsCopy.put(k, new TreeSet<>(v)));

    return new LocalDeviceView(
        dev,
        base._ownConfiguration,
        base._localAsn,
        base._connectedPrefixes,
        nextMainRib,
        nextBgpRib,
        nextPreAdjIn,
        nextAdjIn,
        nextFib,
        nextAccepted,
        base._controlPeers,
        base._discoveryCandidates,
        base._igpInterfaces,
        igpCopy,
        nextLsdb,
        base._staticRoutes,
        base._bgpOriginatedPrefixes,
        localIntact,
        localViol,
        rmBindingsCopy);
  }

  /** Returns all prefixes currently present in this device's local Main RIB or BGP RIB. */
  @Nonnull
  public SortedSet<Prefix> getAllLocalKnownPrefixes() {
    Set<Prefix> all = new TreeSet<>(_mainRibByPrefix.keySet());
    all.addAll(_bgpRibByPrefix.keySet());
    return ImmutableSortedSet.copyOf(all);
  }
}
