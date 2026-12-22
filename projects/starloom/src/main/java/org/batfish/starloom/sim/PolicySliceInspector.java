package org.batfish.starloom.sim;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableSortedSet;
import com.google.common.graph.EndpointPair;
import java.util.ArrayList;
import java.util.Collections;
import java.util.Comparator;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Locale;
import java.util.Map;
import java.util.Objects;
import java.util.Set;
import java.util.SortedSet;
import java.util.TreeSet;
import javax.annotation.Nonnull;
import javax.annotation.Nullable;
import org.batfish.datamodel.AsPath;
import org.batfish.datamodel.AsSet;
import org.batfish.datamodel.BgpActivePeerConfig;
import org.batfish.datamodel.BgpPeerConfigId;
import org.batfish.datamodel.BgpProcess;
import org.batfish.datamodel.Bgpv4Route;
import org.batfish.datamodel.CommunityList;
import org.batfish.datamodel.ConcreteInterfaceAddress;
import org.batfish.datamodel.Configuration;
import org.batfish.datamodel.Edge;
import org.batfish.datamodel.GeneratedRoute;
import org.batfish.datamodel.Interface;
import org.batfish.datamodel.Ip;
import org.batfish.datamodel.LineAction;
import org.batfish.datamodel.OriginType;
import org.batfish.datamodel.Prefix;
import org.batfish.datamodel.Route;
import org.batfish.datamodel.RouteFilterLine;
import org.batfish.datamodel.RouteFilterList;
import org.batfish.datamodel.RoutingProtocol;
import org.batfish.datamodel.SubRange;
import org.batfish.datamodel.Vrf;
import org.batfish.datamodel.bgp.community.Community;
import org.batfish.datamodel.collections.NodeInterfacePair;
import org.batfish.datamodel.routing_policy.Environment;
import org.batfish.datamodel.routing_policy.RoutingPolicy;
import org.batfish.datamodel.routing_policy.expr.BooleanExpr;
import org.batfish.datamodel.routing_policy.expr.Conjunction;
import org.batfish.datamodel.routing_policy.expr.Disjunction;
import org.batfish.datamodel.routing_policy.expr.MatchCommunitySet;
import org.batfish.datamodel.routing_policy.expr.NamedCommunitySet;
import org.batfish.datamodel.routing_policy.expr.Not;
import org.batfish.datamodel.routing_policy.expr.SelfNextHop;
import org.batfish.datamodel.routing_policy.expr.WithEnvironmentExpr;
import org.batfish.datamodel.routing_policy.statement.If;
import org.batfish.datamodel.routing_policy.statement.SetNextHop;
import org.batfish.datamodel.routing_policy.statement.Statement;
import org.batfish.starloom.edit.PolicyEditApplier;

/**
 * Inspects a Batfish {@link BatfishSimulationAdapter.SimulationSnapshot} at the device-slice level:
 * active peers, physical L3 candidate peers, backing Loopback/connected routes, per-prefix export
 * and import clause-level policy traces, and dynamic {@code config <-> prefixes} indices.
 */
public final class PolicySliceInspector {

  public static final class ClauseTrace {
    @Nonnull public final String ownerDevice;
    @Nonnull public final String peerDevice;
    @Nonnull public final String direction; // "export" or "import"
    @Nullable public final String policyName; // Unwrapped source route-map name
    @Nonnull public final Prefix prefix;
    @Nonnull public final Bgpv4Route inputRoute;
    public final boolean accepted;
    @Nullable public final Bgpv4Route outputRoute;
    @Nullable public final Integer matchedSeq;
    @Nonnull public final String matchedAction; // permit, deny, implicit_deny, implicit_permit
    @Nonnull public final List<CheckedPrefixList> checkedPrefixLists;
    @Nonnull public final List<CheckedCommunityList> checkedCommunityLists;

    ClauseTrace(
        String ownerDevice,
        String peerDevice,
        String direction,
        @Nullable String policyName,
        Prefix prefix,
        Bgpv4Route inputRoute,
        boolean accepted,
        @Nullable Bgpv4Route outputRoute,
        @Nullable Integer matchedSeq,
        String matchedAction,
        List<CheckedPrefixList> checkedPrefixLists,
        List<CheckedCommunityList> checkedCommunityLists) {
      this.ownerDevice = ownerDevice;
      this.peerDevice = peerDevice;
      this.direction = direction;
      this.policyName = policyName;
      this.prefix = prefix;
      this.inputRoute = inputRoute;
      this.accepted = accepted;
      this.outputRoute = outputRoute;
      this.matchedSeq = matchedSeq;
      this.matchedAction = matchedAction;
      this.checkedPrefixLists = ImmutableList.copyOf(checkedPrefixLists);
      this.checkedCommunityLists = ImmutableList.copyOf(checkedCommunityLists);
    }
  }

  public static final class CheckedPrefixList {
    public final int seq;
    @Nonnull public final String name;
    public final boolean matched;

    CheckedPrefixList(int seq, String name, boolean matched) {
      this.seq = seq;
      this.name = name;
      this.matched = matched;
    }
  }

  public static final class CheckedCommunityList {
    public final int seq;
    @Nonnull public final String name;
    public final boolean matched;

    CheckedCommunityList(int seq, String name, boolean matched) {
      this.seq = seq;
      this.name = name;
      this.matched = matched;
    }
  }

  /**
   * Directional usage record linking a physical configuration object on {@code ownerDevice} to a
   * specific {@code (vrf, peerDevice, direction, prefix)} traversal.
   *
   * <p>Under the 2-stage {@code BEST_ROUTE + FORWARDING} slice boundary, an {@code "export"} usage
   * on {@code ownerDevice -> peerDevice} belongs to {@code peerDevice}'s slice, whereas an {@code
   * "import"} or data-plane ACL usage belongs to the enforcing/forwarding device's slice.
   */
  public static final class ConfigUsage implements Comparable<ConfigUsage> {
    @Nonnull public final String ownerDevice;
    @Nonnull public final String vrf;
    @Nonnull public final String peerDevice;
    @Nonnull public final String direction; // "export", "import", "acl_out", "acl_in"
    @Nonnull public final Prefix prefix;

    ConfigUsage(
        String ownerDevice, String vrf, String peerDevice, String direction, Prefix prefix) {
      this.ownerDevice = ownerDevice;
      this.vrf = vrf;
      this.peerDevice = peerDevice;
      this.direction = direction;
      this.prefix = prefix;
    }

    /** Returns the device whose 2-stage SpecLens slice consumes this configuration usage. */
    @Nonnull
    public String getConsumerDevice() {
      if ("export".equals(direction) || "acl_in".equals(direction)) {
        return peerDevice;
      }
      return ownerDevice;
    }

    @Override
    public int compareTo(@Nonnull ConfigUsage other) {
      return toString().compareTo(other.toString());
    }

    @Override
    public boolean equals(Object o) {
      if (this == o) {
        return true;
      }
      if (!(o instanceof ConfigUsage)) {
        return false;
      }
      ConfigUsage that = (ConfigUsage) o;
      return ownerDevice.equals(that.ownerDevice)
          && vrf.equals(that.vrf)
          && peerDevice.equals(that.peerDevice)
          && direction.equals(that.direction)
          && prefix.equals(that.prefix);
    }

    @Override
    public int hashCode() {
      return Objects.hash(ownerDevice, vrf, peerDevice, direction, prefix);
    }

    @Override
    public String toString() {
      return ownerDevice + "|" + vrf + "|" + peerDevice + "|" + direction + "|" + prefix;
    }
  }

  /** Edge key: (sender, receiver, prefix) for export; (receiver, sender, prefix) for import. */
  public static String traceKey(String a, String b, Prefix prefix) {
    return traceKey(Configuration.DEFAULT_VRF_NAME, a, b, prefix);
  }

  public static String traceKey(String vrf, String a, String b, Prefix prefix) {
    return vrf + "|" + a + "|" + b + "|" + prefix;
  }

  private static String vrfDevKey(String vrf, String device) {
    return vrf + "|" + device;
  }

  public static String configKey(String device, String kind, String name) {
    return device + "|" + kind + "|" + name;
  }

  @Nonnull private final BatfishSimulationAdapter.SimulationSnapshot _snap;
  @Nonnull private final Map<String, Map<String, BgpActivePeerConfig>> _peerConfigByDev;
  @Nonnull private final Map<String, Set<String>> _establishedPeersByDev;
  @Nonnull private final Map<String, Map<String, BgpActivePeerConfig>> _peerConfigByVrfDev;
  @Nonnull private final Map<String, Set<String>> _establishedPeersByVrfDev;
  @Nonnull private final Map<String, Map<Prefix, Bgpv4Route>> _bgpBestByDev;
  @Nonnull private final Map<String, Map<Prefix, Bgpv4Route>> _bgpBestByVrfDev;
  @Nonnull private final Map<String, Map<Prefix, Map<String, Bgpv4Route>>> _importedByDev;
  @Nonnull private final Map<String, Map<Prefix, Map<String, Bgpv4Route>>> _importedByVrfDev;
  @Nonnull private final Map<String, ClauseTrace> _exportTraces;
  @Nonnull private final Map<String, ClauseTrace> _importTraces;
  @Nonnull private final Map<String, Set<Prefix>> _configToPrefixes;
  @Nonnull private final Map<Prefix, Set<String>> _prefixToConfigs;
  @Nonnull private final Map<String, Set<ConfigUsage>> _configToUsages;
  @Nonnull private final Map<String, Set<String>> _configToConsumerSlices;
  @Nonnull private final Map<String, Set<String>> _configToBindings;

  public PolicySliceInspector(BatfishSimulationAdapter.SimulationSnapshot snap) {
    _snap = snap;
    _peerConfigByDev = new LinkedHashMap<>();
    _establishedPeersByDev = new LinkedHashMap<>();
    _peerConfigByVrfDev = new LinkedHashMap<>();
    _establishedPeersByVrfDev = new LinkedHashMap<>();
    _bgpBestByDev = new LinkedHashMap<>();
    _bgpBestByVrfDev = new LinkedHashMap<>();
    _importedByDev = new LinkedHashMap<>();
    _importedByVrfDev = new LinkedHashMap<>();
    _exportTraces = new LinkedHashMap<>();
    _importTraces = new LinkedHashMap<>();
    _configToPrefixes = new LinkedHashMap<>();
    _prefixToConfigs = new LinkedHashMap<>();
    _configToUsages = new LinkedHashMap<>();
    _configToConsumerSlices = new LinkedHashMap<>();
    _configToBindings = new LinkedHashMap<>();

    indexPeers();
    indexBgpBestRoutes();
    traceAllEdges();
    indexAcls();
  }

  private void indexPeers() {
    Map<Ip, Set<String>> owners = _snap.getIpOwners();
    for (Configuration cfg : _snap.getConfigurations().values()) {
      String host = cfg.getHostname();
      _peerConfigByDev.put(host, new LinkedHashMap<>());
      _establishedPeersByDev.put(host, new LinkedHashSet<>());
      for (Vrf vrf : cfg.getVrfs().values()) {
        String vrfName = vrf.getName();
        String vk = vrfDevKey(vrfName, host);
        Map<String, BgpActivePeerConfig> map = new LinkedHashMap<>();
        _peerConfigByVrfDev.put(vk, map);
        _establishedPeersByVrfDev.put(vk, new LinkedHashSet<>());
        BgpProcess proc = vrf.getBgpProcess();
        if (proc == null) {
          continue;
        }
        for (BgpActivePeerConfig nb : proc.getActiveNeighbors().values()) {
          if (nb.getPeerAddress() == null) {
            continue;
          }
          Set<String> peerHosts = owners.getOrDefault(nb.getPeerAddress(), Collections.emptySet());
          for (String ph : peerHosts) {
            if (!ph.equals(host)) {
              map.put(ph, nb);
              if (Configuration.DEFAULT_VRF_NAME.equals(vrfName)) {
                _peerConfigByDev.get(host).put(ph, nb);
              }
            }
          }
        }
      }
    }
    for (EndpointPair<BgpPeerConfigId> edge : _snap.getBgpTopology().getGraph().edges()) {
      String u = edge.source().getHostname();
      String v = edge.target().getHostname();
      String uVrf = edge.source().getVrfName();
      String vVrf = edge.target().getVrfName();
      if (!u.equals(v) && uVrf.equals(vVrf)) {
        _establishedPeersByVrfDev
            .computeIfAbsent(vrfDevKey(uVrf, u), k -> new LinkedHashSet<>())
            .add(v);
        if (Configuration.DEFAULT_VRF_NAME.equals(uVrf)) {
          _establishedPeersByDev.computeIfAbsent(u, k -> new LinkedHashSet<>()).add(v);
        }
        // Ensure exact VRF-scoped peer config lookup from BGP topology endpoints.
        Configuration uCfg = _snap.getConfigurations().get(u);
        if (uCfg != null && uCfg.getVrfs().containsKey(uVrf)) {
          BgpProcess proc = uCfg.getVrfs().get(uVrf).getBgpProcess();
          if (proc != null && edge.source().getRemotePeerPrefix() != null) {
            BgpActivePeerConfig nb =
                proc.getActiveNeighbors().get(edge.source().getRemotePeerPrefix());
            if (nb != null) {
              _peerConfigByVrfDev
                  .computeIfAbsent(vrfDevKey(uVrf, u), k -> new LinkedHashMap<>())
                  .put(v, nb);
            }
          }
        }
      }
    }
  }

  private void indexBgpBestRoutes() {
    for (Configuration cfg : _snap.getConfigurations().values()) {
      String host = cfg.getHostname();
      for (Vrf vrf : cfg.getVrfs().values()) {
        String vrfName = vrf.getName();
        Map<Prefix, Bgpv4Route> bestMap = new LinkedHashMap<>();
        _bgpBestByVrfDev.put(vrfDevKey(vrfName, host), bestMap);
        if (Configuration.DEFAULT_VRF_NAME.equals(vrfName)) {
          _bgpBestByDev.put(host, bestMap);
        }

        Set<Bgpv4Route> routes = _snap.getBgpRoutes(host, vrfName);
        Map<Prefix, List<Bgpv4Route>> byPrefix = new LinkedHashMap<>();
        for (Bgpv4Route r : routes) {
          byPrefix.computeIfAbsent(r.getNetwork(), k -> new ArrayList<>()).add(r);
        }
        for (Map.Entry<Prefix, List<Bgpv4Route>> e : byPrefix.entrySet()) {
          // Deterministic BGP best-path tie-break: LP, AS path, MED, originator Router ID, peer IP.
          List<Bgpv4Route> list = e.getValue();
          list.sort(
              Comparator.comparingLong(Bgpv4Route::getLocalPreference)
                  .reversed()
                  .thenComparingInt(r -> r.getAsPath().length())
                  .thenComparingLong(Bgpv4Route::getMetric)
                  .thenComparing(
                      Bgpv4Route::getOriginatorIp, Comparator.nullsFirst(Comparator.naturalOrder()))
                  .thenComparing(
                      r -> r.getReceivedFromIp() == null ? Ip.ZERO : r.getReceivedFromIp()));
          bestMap.put(e.getKey(), list.get(0));
        }
      }
    }
  }

  private void traceAllEdges() {
    for (String sender : _snap.getConfigurations().keySet()) {
      Configuration sCfg = _snap.getConfigurations().get(sender);
      for (Vrf sVrf : sCfg.getVrfs().values()) {
        String vrfName = sVrf.getName();
        Map<String, BgpActivePeerConfig> sPeers =
            _peerConfigByVrfDev.get(vrfDevKey(vrfName, sender));
        if (sPeers == null || sPeers.isEmpty()) {
          continue;
        }
        Map<Prefix, Bgpv4Route> senderBest =
            _bgpBestByVrfDev.getOrDefault(vrfDevKey(vrfName, sender), Collections.emptyMap());
        for (Map.Entry<String, BgpActivePeerConfig> pe : sPeers.entrySet()) {
          String receiver = pe.getKey();
          BgpActivePeerConfig nbSender = pe.getValue();
          Map<String, BgpActivePeerConfig> rPeers =
              _peerConfigByVrfDev.get(vrfDevKey(vrfName, receiver));
          if (rPeers == null
              || !rPeers.containsKey(sender)
              || !isEstablishedPeer(vrfName, sender, receiver)) {
            continue;
          }
          BgpActivePeerConfig nbReceiver = rPeers.get(sender);
          Configuration rCfg = _snap.getConfigurations().get(receiver);

          if (nbSender.getLocalAs() == null
              || nbReceiver.getLocalAs() == null
              || nbSender.getIpv4UnicastAddressFamily() == null
              || nbReceiver.getIpv4UnicastAddressFamily() == null) {
            continue;
          }
          long senderAsn = nbSender.getLocalAs();
          long receiverAsn = nbReceiver.getLocalAs();
          boolean isEbgp = senderAsn != receiverAsn;
          String rawExportPolicy = nbSender.getIpv4UnicastAddressFamily().getExportPolicy();
          boolean nextHopSelf = !isEbgp && hasNextHopSelf(sCfg, rawExportPolicy);
          String exportRm = PolicyEditApplier.extractSourceExportRouteMap(sCfg, rawExportPolicy);
          String importRm =
              PolicyEditApplier.extractSourceExportRouteMap(
                  rCfg, nbReceiver.getIpv4UnicastAddressFamily().getImportPolicy());
          // Index structural attachment of export/import policies (and their referenced prefix/
          // community lists) to consumer slices and policy bindings even if no route currently
          // traverses the edge.
          recordStructuralPolicyConsumer(
              sCfg, sender, exportRm, receiver, receiver, "export", vrfName);
          recordStructuralPolicyConsumer(
              rCfg, receiver, importRm, receiver, sender, "import", vrfName);

          for (Map.Entry<Prefix, Bgpv4Route> re : senderBest.entrySet()) {
            Prefix pfx = re.getKey();
            Bgpv4Route best = re.getValue();

            Bgpv4Route.Builder prepBuilder =
                best.toBuilder()
                    .setProtocol(isEbgp ? RoutingProtocol.BGP : RoutingProtocol.IBGP)
                    .setReceivedFromIp(nbSender.getLocalIp());
            if (isEbgp) {
              // Prepare eBGP outgoing route before export policy (reset LP=100, update next-hop).
              prepBuilder.setLocalPreference(100L).setNextHopIp(nbSender.getLocalIp());
            } else if (nextHopSelf) {
              prepBuilder.setNextHopIp(nbSender.getLocalIp());
            }
            Bgpv4Route prep = prepBuilder.build();

            ClauseTrace expTrace =
                traceRouteMap(sCfg, exportRm, prep, receiver, "export", Environment.Direction.OUT);
            _exportTraces.put(traceKey(vrfName, sender, receiver, pfx), expTrace);
            recordIndices(vrfName, expTrace);

            if (!expTrace.accepted || expTrace.outputRoute == null) {
              continue;
            }
            Bgpv4Route transmitted =
                expTrace.outputRoute.toBuilder()
                    .setProtocol(isEbgp ? RoutingProtocol.BGP : RoutingProtocol.IBGP)
                    .build();
            if (isEbgp) {
              // RFC 4271 / Batfish IBDP: prepend sender local AS AFTER export policy prepend.
              List<AsSet> wireAsSets = new ArrayList<>();
              wireAsSets.add(AsSet.of(senderAsn));
              wireAsSets.addAll(transmitted.getAsPath().getAsSets());
              transmitted = transmitted.toBuilder().setAsPath(AsPath.of(wireAsSets)).build();
            }
            // Apply receiver AS-path loop prevention (applies to both eBGP and iBGP).
            if (containsAsn(transmitted.getAsPath(), receiverAsn)) {
              continue;
            }

            ClauseTrace impTrace =
                traceRouteMap(
                    rCfg, importRm, transmitted, sender, "import", Environment.Direction.IN);
            _importTraces.put(traceKey(vrfName, receiver, sender, pfx), impTrace);
            recordIndices(vrfName, impTrace);

            if (impTrace.accepted && impTrace.outputRoute != null) {
              _importedByVrfDev
                  .computeIfAbsent(vrfDevKey(vrfName, receiver), k -> new LinkedHashMap<>())
                  .computeIfAbsent(pfx, k -> new LinkedHashMap<>())
                  .put(sender, impTrace.outputRoute);
              if (Configuration.DEFAULT_VRF_NAME.equals(vrfName)) {
                _importedByDev
                    .computeIfAbsent(receiver, k -> new LinkedHashMap<>())
                    .computeIfAbsent(pfx, k -> new LinkedHashMap<>())
                    .put(sender, impTrace.outputRoute);
              }
            }
          }

          // Trace peer-specific generated routes (e.g. default-originate 0.0.0.0/0).
          BgpProcess sBgp = sVrf.getBgpProcess();
          Ip routerId = sBgp != null ? sBgp.getRouterId() : nbSender.getLocalIp();
          for (GeneratedRoute gen : nbSender.getGeneratedRoutes()) {
            Prefix pfx = gen.getNetwork();
            String impKey = traceKey(vrfName, receiver, sender, pfx);
            if (_importTraces.containsKey(impKey)) {
              continue;
            }
            Bgpv4Route generatedAdv =
                Bgpv4Route.builder()
                    .setNetwork(pfx)
                    .setProtocol(isEbgp ? RoutingProtocol.BGP : RoutingProtocol.IBGP)
                    .setOriginType(OriginType.IGP)
                    .setOriginatorIp(routerId)
                    .setReceivedFromIp(nbSender.getLocalIp())
                    .setNextHopIp(nbSender.getLocalIp())
                    .setAsPath(isEbgp ? AsPath.ofSingletonAsSets(senderAsn) : AsPath.empty())
                    .setLocalPreference(100L)
                    .build();
            ClauseTrace impTrace =
                traceRouteMap(
                    rCfg, importRm, generatedAdv, sender, "import", Environment.Direction.IN);
            _importTraces.put(impKey, impTrace);
            recordIndices(vrfName, impTrace);
            if (impTrace.accepted && impTrace.outputRoute != null) {
              _importedByVrfDev
                  .computeIfAbsent(vrfDevKey(vrfName, receiver), k -> new LinkedHashMap<>())
                  .computeIfAbsent(pfx, k -> new LinkedHashMap<>())
                  .put(sender, impTrace.outputRoute);
              if (Configuration.DEFAULT_VRF_NAME.equals(vrfName)) {
                _importedByDev
                    .computeIfAbsent(receiver, k -> new LinkedHashMap<>())
                    .computeIfAbsent(pfx, k -> new LinkedHashMap<>())
                    .put(sender, impTrace.outputRoute);
              }
            }
          }
        }
      }
    }
  }

  /**
   * Indexes data-plane ACL coupling both structurally (all active interfaces across all
   * configurations) and dynamically (all forwarding rows) so prefixes and consumer slices sharing
   * the same outgoing or remote incoming interface ACL are linked accurately even when traffic is
   * currently blocked or absent.
   */
  private void indexAcls() {
    // 1. Structural interface ACL attachment indexing across all active interfaces.
    for (Configuration cfg : _snap.getConfigurations().values()) {
      String host = cfg.getHostname();
      for (Interface iface : cfg.getAllInterfaces().values()) {
        if (!iface.getActive()) {
          continue;
        }
        String ifaceVrf =
            iface.getVrfName() == null ? Configuration.DEFAULT_VRF_NAME : iface.getVrfName();
        if (iface.getOutgoingFilter() != null) {
          String aclKey = configKey(host, "acl", iface.getOutgoingFilter().getName());
          String ifaceKey = configKey(host, "iface_acl", iface.getName());
          String sliceKey = host + "|" + ifaceVrf;
          String bindingKey = host + "|" + ifaceVrf + "|" + iface.getName() + "|acl_out";
          _configToConsumerSlices.computeIfAbsent(aclKey, x -> new TreeSet<>()).add(sliceKey);
          _configToConsumerSlices.computeIfAbsent(ifaceKey, x -> new TreeSet<>()).add(sliceKey);
          _configToBindings.computeIfAbsent(aclKey, x -> new TreeSet<>()).add(bindingKey);
          _configToBindings.computeIfAbsent(ifaceKey, x -> new TreeSet<>()).add(bindingKey);
        }
        if (iface.getIncomingFilter() != null) {
          String aclKey = configKey(host, "acl", iface.getIncomingFilter().getName());
          String ifaceKey = configKey(host, "iface_acl", iface.getName());
          String bindingKey = host + "|" + ifaceVrf + "|" + iface.getName() + "|acl_in";
          _configToBindings.computeIfAbsent(aclKey, x -> new TreeSet<>()).add(bindingKey);
          _configToBindings.computeIfAbsent(ifaceKey, x -> new TreeSet<>()).add(bindingKey);
          Set<NodeInterfacePair> nbrs =
              _snap.getLayer3Topology().getNeighbors(NodeInterfacePair.of(host, iface.getName()));
          if (nbrs.isEmpty()) {
            String sliceKey = host + "|" + ifaceVrf;
            _configToConsumerSlices.computeIfAbsent(aclKey, x -> new TreeSet<>()).add(sliceKey);
            _configToConsumerSlices.computeIfAbsent(ifaceKey, x -> new TreeSet<>()).add(sliceKey);
          } else {
            for (NodeInterfacePair nbr : nbrs) {
              Configuration nbrCfg = _snap.getConfigurations().get(nbr.getHostname());
              String nbrVrf = Configuration.DEFAULT_VRF_NAME;
              if (nbrCfg != null) {
                Interface nbrIface = nbrCfg.getAllInterfaces().get(nbr.getInterface());
                if (nbrIface != null && nbrIface.getVrfName() != null) {
                  nbrVrf = nbrIface.getVrfName();
                }
              }
              String sliceKey = nbr.getHostname() + "|" + nbrVrf;
              _configToConsumerSlices.computeIfAbsent(aclKey, x -> new TreeSet<>()).add(sliceKey);
              _configToConsumerSlices.computeIfAbsent(ifaceKey, x -> new TreeSet<>()).add(sliceKey);
            }
          }
        }
      }
    }

    // 2. Dynamic forwarding-row ACL usage indexing.
    for (BatfishSimulationAdapter.ForwardingRow row : _snap.getForwardingRows()) {
      String egressIface = row.getNextHopInterface();
      if (egressIface == null || egressIface.isEmpty()) {
        continue;
      }
      Configuration cfg = _snap.getConfigurations().get(row.getNode());
      if (cfg == null) {
        continue;
      }
      Interface iface = cfg.getAllInterfaces().get(egressIface);
      if (iface == null) {
        continue;
      }
      Prefix pfx = row.getPrefix();
      String rowVrf = row.getVrf();
      if (iface.getOutgoingFilter() != null) {
        String aclKey = configKey(row.getNode(), "acl", iface.getOutgoingFilter().getName());
        String ifaceKey = configKey(row.getNode(), "iface_acl", egressIface);
        ConfigUsage usage = new ConfigUsage(row.getNode(), rowVrf, row.getNode(), "acl_out", pfx);
        recordConfigUsage(aclKey, usage);
        recordConfigUsage(ifaceKey, usage);
      }
      for (NodeInterfacePair nbr :
          _snap
              .getLayer3Topology()
              .getNeighbors(NodeInterfacePair.of(row.getNode(), egressIface))) {
        Configuration nbrCfg = _snap.getConfigurations().get(nbr.getHostname());
        if (nbrCfg == null) {
          continue;
        }
        Interface nbrIface = nbrCfg.getAllInterfaces().get(nbr.getInterface());
        if (nbrIface != null && nbrIface.getIncomingFilter() != null) {
          String aclKey =
              configKey(nbr.getHostname(), "acl", nbrIface.getIncomingFilter().getName());
          String ifaceKey = configKey(nbr.getHostname(), "iface_acl", nbr.getInterface());
          // Incoming ACL on nbr faces row.getNode(), affecting row.getNode()'s forwarding slice.
          ConfigUsage usage =
              new ConfigUsage(nbr.getHostname(), rowVrf, row.getNode(), "acl_in", pfx);
          recordConfigUsage(aclKey, usage);
          recordConfigUsage(ifaceKey, usage);
        }
      }
    }
  }

  private void recordStructuralPolicyConsumer(
      Configuration ownerCfg,
      String ownerDevice,
      @Nullable String rmName,
      String consumerDevice,
      String peerDevice,
      String direction,
      String vrfName) {
    if (rmName == null) {
      return;
    }
    String sliceKey = consumerDevice + "|" + vrfName;
    String bindingKey = ownerDevice + "|" + vrfName + "|" + peerDevice + "|" + direction;
    String rmKey = configKey(ownerDevice, "route_map", rmName);
    _configToConsumerSlices.computeIfAbsent(rmKey, x -> new TreeSet<>()).add(sliceKey);
    _configToBindings.computeIfAbsent(rmKey, x -> new TreeSet<>()).add(bindingKey);
    RoutingPolicy pol = ownerCfg.getRoutingPolicies().get(rmName);
    if (pol == null) {
      return;
    }
    for (PolicyEditApplier.ClauseView cv : PolicyEditApplier.extractClauses(pol)) {
      for (String pl : cv.prefixLists) {
        String plKey = configKey(ownerDevice, "prefix_list", pl);
        _configToConsumerSlices.computeIfAbsent(plKey, x -> new TreeSet<>()).add(sliceKey);
        _configToBindings.computeIfAbsent(plKey, x -> new TreeSet<>()).add(bindingKey);
      }
      for (String cl : cv.communityLists) {
        String clKey = configKey(ownerDevice, "community_list", cl);
        _configToConsumerSlices.computeIfAbsent(clKey, x -> new TreeSet<>()).add(sliceKey);
        _configToBindings.computeIfAbsent(clKey, x -> new TreeSet<>()).add(bindingKey);
      }
      for (String dcl : cv.deleteCommunityLists) {
        String clKey = configKey(ownerDevice, "community_list", dcl);
        _configToConsumerSlices.computeIfAbsent(clKey, x -> new TreeSet<>()).add(sliceKey);
        _configToBindings.computeIfAbsent(clKey, x -> new TreeSet<>()).add(bindingKey);
      }
    }
  }

  private void recordConfigUsage(String key, ConfigUsage usage) {
    _configToPrefixes.computeIfAbsent(key, x -> new LinkedHashSet<>()).add(usage.prefix);
    _prefixToConfigs.computeIfAbsent(usage.prefix, x -> new LinkedHashSet<>()).add(key);
    _configToUsages.computeIfAbsent(key, x -> new TreeSet<>()).add(usage);
    _configToConsumerSlices
        .computeIfAbsent(key, x -> new TreeSet<>())
        .add(usage.getConsumerDevice() + "|" + usage.vrf);
  }

  private void recordIndices(String vrfName, ClauseTrace tr) {
    ConfigUsage usage =
        new ConfigUsage(tr.ownerDevice, vrfName, tr.peerDevice, tr.direction, tr.prefix);
    if (tr.policyName != null) {
      recordConfigUsage(configKey(tr.ownerDevice, "route_map", tr.policyName), usage);
    }
    for (CheckedPrefixList pl : tr.checkedPrefixLists) {
      recordConfigUsage(configKey(tr.ownerDevice, "prefix_list", pl.name), usage);
    }
    for (CheckedCommunityList cl : tr.checkedCommunityLists) {
      recordConfigUsage(configKey(tr.ownerDevice, "community_list", cl.name), usage);
    }
  }

  /** Clause-by-clause trace of a Batfish {@link RoutingPolicy} using Batfish's own matchers. */
  public static ClauseTrace traceRouteMap(
      Configuration owner,
      @Nullable String rmName,
      Bgpv4Route inputRoute,
      String peerDevice,
      String direction,
      Environment.Direction envDir) {
    if (rmName == null) {
      return new ClauseTrace(
          owner.getHostname(),
          peerDevice,
          direction,
          null,
          inputRoute.getNetwork(),
          inputRoute,
          true,
          inputRoute,
          null,
          "implicit_permit",
          Collections.emptyList(),
          Collections.emptyList());
    }
    RoutingPolicy policy = owner.getRoutingPolicies().get(rmName);
    if (policy == null) {
      return new ClauseTrace(
          owner.getHostname(),
          peerDevice,
          direction,
          rmName,
          inputRoute.getNetwork(),
          inputRoute,
          false,
          null,
          null,
          "implicit_deny",
          Collections.emptyList(),
          Collections.emptyList());
    }

    List<CheckedPrefixList> checkedPls = new ArrayList<>();
    List<CheckedCommunityList> checkedCls = new ArrayList<>();
    List<PolicyEditApplier.ClauseView> clauses = PolicyEditApplier.extractClauses(policy);

    for (PolicyEditApplier.ClauseView cv : clauses) {
      Environment guardEnv = guardEnvironment(owner, inputRoute, envDir).build();
      for (String plName : cv.prefixLists) {
        RouteFilterList rfl = owner.getRouteFilterLists().get(plName);
        boolean ok = rfl != null && rfl.permits(inputRoute.getNetwork());
        checkedPls.add(new CheckedPrefixList(cv.seq, plName, ok));
      }
      Set<Community> inputCommunities = inputRoute.getCommunities().getCommunities();
      for (String clName : cv.communityLists) {
        CommunityList cl = owner.getCommunityLists().get(clName);
        boolean ok = cl != null && cl.matchCommunities(guardEnv, inputCommunities);
        checkedCls.add(new CheckedCommunityList(cv.seq, clName, ok));
      }
      boolean matched =
          evalGuardWithFullCommunitySets(cv.ifStmt.getGuard(), guardEnv, owner, inputCommunities);

      if (matched) {
        if (cv.action == LineAction.DENY) {
          return new ClauseTrace(
              owner.getHostname(),
              peerDevice,
              direction,
              rmName,
              inputRoute.getNetwork(),
              inputRoute,
              false,
              null,
              cv.seq,
              "deny",
              checkedPls,
              checkedCls);
        }

        // Execute Batfish RoutingPolicy.process(...) to obtain exact output route attributes.
        Bgpv4Route.Builder outBuilder = inputRoute.toBuilder();
        Ip savedNextHop = inputRoute.getNextHopIp();
        if (envDir == Environment.Direction.OUT) {
          outBuilder.setNextHopIp(Route.UNSET_ROUTE_NEXT_HOP_IP);
        }
        boolean accepted = policy.process(inputRoute, outBuilder, envDir);
        if (accepted
            && envDir == Environment.Direction.OUT
            && Route.UNSET_ROUTE_NEXT_HOP_IP.equals(outBuilder.getNextHopIp())) {
          outBuilder.setNextHopIp(savedNextHop);
        }
        Bgpv4Route outRoute = accepted ? outBuilder.build() : null;
        return new ClauseTrace(
            owner.getHostname(),
            peerDevice,
            direction,
            rmName,
            inputRoute.getNetwork(),
            inputRoute,
            accepted,
            outRoute,
            cv.seq,
            accepted ? "permit" : "deny",
            checkedPls,
            checkedCls);
      }
    }

    return new ClauseTrace(
        owner.getHostname(),
        peerDevice,
        direction,
        rmName,
        inputRoute.getNetwork(),
        inputRoute,
        false,
        null,
        null,
        "implicit_deny",
        checkedPls,
        checkedCls);
  }

  private static Environment.Builder guardEnvironment(
      Configuration owner, Bgpv4Route input, Environment.Direction direction) {
    Bgpv4Route.Builder output = input.toBuilder();
    if (direction == Environment.Direction.OUT) {
      output.setNextHopIp(Route.UNSET_ROUTE_NEXT_HOP_IP);
    }
    return Environment.builder(owner)
        .setOriginalRoute(input)
        .setOutputRoute(output)
        .setDirection(direction);
  }

  /** Recheck the entire guard with an exact permit appended, without mutating the snapshot. */
  public static boolean matchesAfterPrefixListAppend(
      Configuration owner, ClauseTrace trace, PolicyEditApplier.ClauseView clause, String name) {
    RouteFilterList original = owner.getRouteFilterLists().get(name);
    if (original == null) {
      return false;
    }
    List<RouteFilterLine> lines = new ArrayList<>(original.getLines());
    lines.add(
        new RouteFilterLine(
            LineAction.PERMIT, trace.prefix, SubRange.singleton(trace.prefix.getPrefixLength())));
    Map<String, RouteFilterList> lists = new LinkedHashMap<>(owner.getRouteFilterLists());
    lists.put(name, new RouteFilterList(name, lines));
    Environment.Direction direction =
        "export".equals(trace.direction) ? Environment.Direction.OUT : Environment.Direction.IN;
    Environment env =
        guardEnvironment(owner, trace.inputRoute, direction).setRouteFilterLists(lists).build();
    return evalGuardWithFullCommunitySets(
        clause.ifStmt.getGuard(), env, owner, trace.inputRoute.getCommunities().getCommunities());
  }

  private static boolean evalGuardWithFullCommunitySets(
      BooleanExpr expr,
      Environment guardEnv,
      Configuration owner,
      Set<Community> inputCommunities) {
    if (expr instanceof Conjunction) {
      for (BooleanExpr c : ((Conjunction) expr).getConjuncts()) {
        if (!evalGuardWithFullCommunitySets(c, guardEnv, owner, inputCommunities)) {
          return false;
        }
      }
      return true;
    }
    if (expr instanceof Disjunction) {
      for (BooleanExpr d : ((Disjunction) expr).getDisjuncts()) {
        if (evalGuardWithFullCommunitySets(d, guardEnv, owner, inputCommunities)) {
          return true;
        }
      }
      return false;
    }
    if (expr instanceof Not) {
      return !evalGuardWithFullCommunitySets(
          ((Not) expr).getExpr(), guardEnv, owner, inputCommunities);
    }
    if (expr instanceof WithEnvironmentExpr) {
      return evalGuardWithFullCommunitySets(
          ((WithEnvironmentExpr) expr).getExpr(), guardEnv, owner, inputCommunities);
    }
    if (expr instanceof MatchCommunitySet) {
      MatchCommunitySet mcs = (MatchCommunitySet) expr;
      if (mcs.getExpr() instanceof NamedCommunitySet) {
        String name = ((NamedCommunitySet) mcs.getExpr()).getName();
        CommunityList cl = owner.getCommunityLists().get(name);
        return cl != null && cl.matchCommunities(guardEnv, inputCommunities);
      }
      return mcs.getExpr().matchCommunities(guardEnv, inputCommunities);
    }
    return expr.evaluate(guardEnv).getBooleanValue();
  }

  public static boolean containsAsn(AsPath asPath, long asn) {
    for (AsSet set : asPath.getAsSets()) {
      if (set.containsAs(asn)) {
        return true;
      }
    }
    return false;
  }

  public BatfishSimulationAdapter.SimulationSnapshot getSnapshot() {
    return _snap;
  }

  private boolean isEstablishedPeer(String vrf, String a, String b) {
    Set<String> forward = _establishedPeersByVrfDev.get(vrfDevKey(vrf, a));
    Set<String> reverse = _establishedPeersByVrfDev.get(vrfDevKey(vrf, b));
    return forward != null && forward.contains(b) && reverse != null && reverse.contains(a);
  }

  private boolean isEstablishedPeer(String a, String b) {
    return isEstablishedPeer(Configuration.DEFAULT_VRF_NAME, a, b);
  }

  private static boolean hasNextHopSelf(Configuration cfg, @Nullable String exportPolicyName) {
    if (exportPolicyName == null) {
      return false;
    }
    RoutingPolicy policy = cfg.getRoutingPolicies().get(exportPolicyName);
    return policy != null && containsSetNextHopSelf(policy.getStatements());
  }

  private static boolean containsSetNextHopSelf(List<Statement> stmts) {
    for (Statement s : stmts) {
      if (s instanceof SetNextHop && ((SetNextHop) s).getExpr() instanceof SelfNextHop) {
        return true;
      }
      if (s instanceof If && containsSetNextHopSelf(((If) s).getTrueStatements())) {
        return true;
      }
    }
    return false;
  }

  public List<String> getActivePeerDevices(String device) {
    Set<String> established = _establishedPeersByDev.get(device);
    if (established == null || established.isEmpty()) {
      return Collections.emptyList();
    }
    List<String> out = new ArrayList<>();
    for (String p : established) {
      if (isEstablishedPeer(device, p)) {
        out.add(p);
      }
    }
    Collections.sort(out);
    return out;
  }

  @Nullable
  public BgpActivePeerConfig getPeerConfig(String device, String peerDevice) {
    return getPeerConfig(Configuration.DEFAULT_VRF_NAME, device, peerDevice);
  }

  @Nullable
  public BgpActivePeerConfig getPeerConfig(String vrf, String device, String peerDevice) {
    Map<String, BgpActivePeerConfig> peers = _peerConfigByVrfDev.get(vrfDevKey(vrf, device));
    return peers == null ? null : peers.get(peerDevice);
  }

  public List<String> getPhysicalL3Neighbors(String device) {
    Set<String> nbrs = new LinkedHashSet<>();
    for (Edge e : _snap.getLayer3Topology().getEdges()) {
      if (e.getNode1().equals(device) && !e.getNode2().equals(device)) {
        nbrs.add(e.getNode2());
      }
    }
    List<String> sorted = new ArrayList<>(nbrs);
    Collections.sort(sorted);
    return sorted;
  }

  /** Returns the local BGP ASN of {@code device} in default VRF, or {@code null} if none. */
  @Nullable
  public Long getDeviceAsn(String device) {
    return getDeviceAsn(Configuration.DEFAULT_VRF_NAME, device);
  }

  /** Returns the local BGP ASN of {@code device} in {@code vrf}, or {@code null} if none. */
  @Nullable
  public Long getDeviceAsn(String vrf, String device) {
    Configuration cfg = _snap.getConfigurations().get(device);
    if (cfg == null) {
      return null;
    }
    Vrf vrfObj = cfg.getVrfs().get(vrf);
    if (vrfObj == null || vrfObj.getBgpProcess() == null) {
      return null;
    }
    for (BgpActivePeerConfig peer : vrfObj.getBgpProcess().getActiveNeighbors().values()) {
      if (peer.getLocalAs() != null) {
        return peer.getLocalAs();
      }
    }
    return BatfishSimulationAdapter.getStoredBgpAsn(cfg, vrf);
  }

  /**
   * Returns physical L3 neighbors of {@code device} that belong to a different AS and do not yet
   * have an active bidirectional BGP session (valid candidates for missing eBGP peer creation).
   */
  public List<String> getCandidateEbgpNeighbors(String device) {
    return getCandidateEbgpNeighbors(Configuration.DEFAULT_VRF_NAME, device);
  }

  public List<String> getCandidateEbgpNeighbors(String vrf, String device) {
    Long localAsn = getDeviceAsn(vrf, device);
    if (localAsn == null) {
      return Collections.emptyList();
    }
    Set<String> active = new LinkedHashSet<>(getActivePeerDevices(vrf, device));
    List<String> candidates = new ArrayList<>();
    for (String nbr : getPhysicalL3Neighbors(device)) {
      if (active.contains(nbr)) {
        continue;
      }
      Long nbrAsn = getDeviceAsn(vrf, nbr);
      if (nbrAsn != null && !localAsn.equals(nbrAsn)) {
        candidates.add(nbr);
      }
    }
    Collections.sort(candidates);
    return candidates;
  }

  /**
   * Returns same-AS devices that do not yet have an active bidirectional BGP session with {@code
   * device} (candidates for missing iBGP peer creation).
   */
  public List<String> getCandidateIbgpNeighbors(String device) {
    return getCandidateIbgpNeighbors(Configuration.DEFAULT_VRF_NAME, device);
  }

  public List<String> getCandidateIbgpNeighbors(String vrf, String device) {
    Long localAsn = getDeviceAsn(vrf, device);
    if (localAsn == null) {
      return Collections.emptyList();
    }
    Set<String> active = new LinkedHashSet<>(getActivePeerDevices(vrf, device));
    List<String> candidates = new ArrayList<>();
    for (String other : _snap.getConfigurations().keySet()) {
      if (other.equals(device) || active.contains(other)) {
        continue;
      }
      Long otherAsn = getDeviceAsn(vrf, other);
      if (localAsn.equals(otherAsn)) {
        candidates.add(other);
      }
    }
    Collections.sort(candidates);
    return candidates;
  }

  /**
   * Returns forwarding rows on {@code device} for {@code prefix} that were blocked by an outgoing
   * or remote incoming interface ACL filter.
   */
  public List<BatfishSimulationAdapter.ForwardingRow> getAclBlockedRows(
      String device, Prefix prefix) {
    return getAclBlockedRows(Configuration.DEFAULT_VRF_NAME, device, prefix);
  }

  public List<BatfishSimulationAdapter.ForwardingRow> getAclBlockedRows(
      String vrf, String device, Prefix prefix) {
    List<BatfishSimulationAdapter.ForwardingRow> blocked = new ArrayList<>();
    for (BatfishSimulationAdapter.ForwardingRow row : _snap.getForwardingRows()) {
      if (row.getNode().equals(device)
          && row.getVrf().equals(vrf)
          && row.getPrefix().equals(prefix)
          && row.getAction().toLowerCase(Locale.ROOT).startsWith("forwarded_blocked")) {
        blocked.add(row);
      }
    }
    return blocked;
  }

  /**
   * Returns connected and loopback prefixes owned by {@code device} that can back a BGP network
   * origination.
   */
  public Map<Prefix, Interface> getBackingConnectedPrefixes(String device) {
    return getBackingConnectedPrefixes(Configuration.DEFAULT_VRF_NAME, device);
  }

  public Map<Prefix, Interface> getBackingConnectedPrefixes(String vrf, String device) {
    Configuration cfg = _snap.getConfigurations().get(device);
    Map<Prefix, Interface> result = new LinkedHashMap<>();
    if (cfg == null) {
      return result;
    }
    for (Interface iface : cfg.getAllInterfaces().values()) {
      if (!iface.getActive()) {
        continue;
      }
      String ifaceVrf =
          iface.getVrfName() == null ? Configuration.DEFAULT_VRF_NAME : iface.getVrfName();
      if (!vrf.equals(ifaceVrf)) {
        continue;
      }
      for (ConcreteInterfaceAddress addr : iface.getAllConcreteAddresses()) {
        result.put(addr.getPrefix(), iface);
      }
    }
    return result;
  }

  public boolean hasBgpOrigination(String device, Prefix prefix) {
    return hasBgpOrigination(Configuration.DEFAULT_VRF_NAME, device, prefix);
  }

  public boolean hasBgpOrigination(String vrf, String device, Prefix prefix) {
    Configuration cfg = _snap.getConfigurations().get(device);
    if (cfg == null) {
      return false;
    }
    Vrf vrfObj = cfg.getVrfs().get(vrf);
    if (vrfObj == null || vrfObj.getBgpProcess() == null) {
      return false;
    }
    return vrfObj.getBgpProcess().getOriginationSpace().containsPrefix(prefix);
  }

  @Nullable
  public Bgpv4Route getBgpBest(String device, Prefix prefix) {
    return getBgpBest(Configuration.DEFAULT_VRF_NAME, device, prefix);
  }

  @Nullable
  public Bgpv4Route getBgpBest(String vrf, String device, Prefix prefix) {
    Map<Prefix, Bgpv4Route> map = _bgpBestByVrfDev.get(vrfDevKey(vrf, device));
    return map == null ? null : map.get(prefix);
  }

  public Map<Prefix, Bgpv4Route> getAllBgpBest(String device) {
    return getAllBgpBest(Configuration.DEFAULT_VRF_NAME, device);
  }

  public Map<Prefix, Bgpv4Route> getAllBgpBest(String vrf, String device) {
    return _bgpBestByVrfDev.getOrDefault(vrfDevKey(vrf, device), Collections.emptyMap());
  }

  public Map<String, Bgpv4Route> getImportedRoutes(String device, Prefix prefix) {
    return getImportedRoutes(Configuration.DEFAULT_VRF_NAME, device, prefix);
  }

  public Map<String, Bgpv4Route> getImportedRoutes(String vrf, String device, Prefix prefix) {
    Map<Prefix, Map<String, Bgpv4Route>> byPfx = _importedByVrfDev.get(vrfDevKey(vrf, device));
    if (byPfx == null) {
      return Collections.emptyMap();
    }
    return byPfx.getOrDefault(prefix, Collections.emptyMap());
  }

  @Nullable
  public ClauseTrace getExportTrace(String sender, String receiver, Prefix prefix) {
    return getExportTrace(Configuration.DEFAULT_VRF_NAME, sender, receiver, prefix);
  }

  @Nullable
  public ClauseTrace getExportTrace(String vrf, String sender, String receiver, Prefix prefix) {
    return _exportTraces.get(traceKey(vrf, sender, receiver, prefix));
  }

  @Nullable
  public ClauseTrace getImportTrace(String receiver, String sender, Prefix prefix) {
    return getImportTrace(Configuration.DEFAULT_VRF_NAME, receiver, sender, prefix);
  }

  @Nullable
  public ClauseTrace getImportTrace(String vrf, String receiver, String sender, Prefix prefix) {
    return _importTraces.get(traceKey(vrf, receiver, sender, prefix));
  }

  public List<String> getActivePeerDevices(String vrf, String device) {
    Set<String> peers = new LinkedHashSet<>();
    Map<String, BgpActivePeerConfig> map = _peerConfigByVrfDev.get(vrfDevKey(vrf, device));
    if (map != null) {
      for (String p : map.keySet()) {
        if (isEstablishedPeer(vrf, device, p)) {
          peers.add(p);
        }
      }
    }
    List<String> sorted = new ArrayList<>(peers);
    Collections.sort(sorted);
    return sorted;
  }

  public Set<Prefix> getPrefixesForConfig(String configKey) {
    return _configToPrefixes.getOrDefault(configKey.replace(':', '|'), Collections.emptySet());
  }

  /** Returns all directional {@link ConfigUsage}s that traversed {@code configKey}. */
  @Nonnull
  public SortedSet<ConfigUsage> getUsagesForConfig(String configKey) {
    Set<ConfigUsage> usages = _configToUsages.get(configKey.replace(':', '|'));
    return usages == null ? ImmutableSortedSet.of() : ImmutableSortedSet.copyOf(usages);
  }

  /**
   * Returns all 2-stage consumer slice keys ({@code consumerDevice|vrf}) that structurally attach
   * or dynamically traverse {@code configKey}.
   */
  @Nonnull
  public SortedSet<String> getAffectedConsumerSlicesForConfig(String configKey) {
    Set<String> slices = _configToConsumerSlices.get(configKey.replace(':', '|'));
    return slices == null ? ImmutableSortedSet.of() : ImmutableSortedSet.copyOf(slices);
  }

  /**
   * Returns all distinct structural policy/ACL bindings ({@code owner|vrf|peerOrIface|direction})
   * referencing {@code configKey}. Unlike {@link #getAffectedConsumerSlicesForConfig(String)},
   * multiple peer bindings on the same consumer slice (e.g. two import bindings on the same router)
   * remain distinct here so per-peer route-map splitting can tune one peer independently.
   */
  @Nonnull
  public SortedSet<String> getPolicyBindingsForConfig(String configKey) {
    Set<String> bindings = _configToBindings.get(configKey.replace(':', '|'));
    return bindings == null ? ImmutableSortedSet.of() : ImmutableSortedSet.copyOf(bindings);
  }

  public Set<String> getConfigsForPrefix(Prefix prefix) {
    return _prefixToConfigs.getOrDefault(prefix, Collections.emptySet());
  }

  /** Infer which peer device originated a converged {@link Bgpv4Route} via its receivedFromIp. */
  @Nullable
  public String inferRoutePeerDevice(String device, Bgpv4Route route) {
    Ip fromIp = route.getReceivedFromIp();
    if (fromIp == null || Ip.ZERO.equals(fromIp) || Ip.AUTO.equals(fromIp)) {
      return null;
    }
    Set<String> owners = _snap.getIpOwners().getOrDefault(fromIp, Collections.emptySet());
    for (String owner : owners) {
      if (!owner.equals(device)) {
        return owner;
      }
    }
    return null;
  }
}
