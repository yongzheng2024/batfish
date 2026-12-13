package org.batfish.starloom.sim;

import com.google.common.collect.ImmutableList;
import com.google.common.graph.EndpointPair;
import java.util.ArrayList;
import java.util.Collections;
import java.util.Comparator;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Locale;
import java.util.Map;
import java.util.Set;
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
import org.batfish.datamodel.RouteFilterList;
import org.batfish.datamodel.RoutingProtocol;
import org.batfish.datamodel.Vrf;
import org.batfish.datamodel.collections.NodeInterfacePair;
import org.batfish.datamodel.routing_policy.Environment;
import org.batfish.datamodel.routing_policy.RoutingPolicy;
import org.batfish.datamodel.routing_policy.expr.MatchCommunitySet;
import org.batfish.datamodel.routing_policy.expr.NamedCommunitySet;
import org.batfish.datamodel.routing_policy.expr.SelfNextHop;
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
  @Nonnull private final Map<String, ClauseTrace> _exportTraces;
  @Nonnull private final Map<String, ClauseTrace> _importTraces;
  @Nonnull private final Map<String, Set<Prefix>> _configToPrefixes;
  @Nonnull private final Map<Prefix, Set<String>> _prefixToConfigs;

  public PolicySliceInspector(BatfishSimulationAdapter.SimulationSnapshot snap) {
    _snap = snap;
    _peerConfigByDev = new LinkedHashMap<>();
    _establishedPeersByDev = new LinkedHashMap<>();
    _peerConfigByVrfDev = new LinkedHashMap<>();
    _establishedPeersByVrfDev = new LinkedHashMap<>();
    _bgpBestByDev = new LinkedHashMap<>();
    _bgpBestByVrfDev = new LinkedHashMap<>();
    _importedByDev = new LinkedHashMap<>();
    _exportTraces = new LinkedHashMap<>();
    _importTraces = new LinkedHashMap<>();
    _configToPrefixes = new LinkedHashMap<>();
    _prefixToConfigs = new LinkedHashMap<>();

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
            recordIndices(expTrace);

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
            recordIndices(impTrace);

            if (impTrace.accepted
                && impTrace.outputRoute != null
                && Configuration.DEFAULT_VRF_NAME.equals(vrfName)) {
              _importedByDev
                  .computeIfAbsent(receiver, k -> new LinkedHashMap<>())
                  .computeIfAbsent(pfx, k -> new LinkedHashMap<>())
                  .put(sender, impTrace.outputRoute);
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
            recordIndices(impTrace);
            if (impTrace.accepted
                && impTrace.outputRoute != null
                && Configuration.DEFAULT_VRF_NAME.equals(vrfName)) {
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

  /**
   * Indexes data-plane ACL coupling so prefixes traversing the same outgoing or remote incoming
   * interface ACL are linked in {@code config <-> prefixes}.
   */
  private void indexAcls() {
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
      if (iface.getOutgoingFilter() != null) {
        recordConfigPrefix(
            configKey(row.getNode(), "acl", iface.getOutgoingFilter().getName()), pfx);
        recordConfigPrefix(configKey(row.getNode(), "iface_acl", egressIface), pfx);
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
          recordConfigPrefix(
              configKey(nbr.getHostname(), "acl", nbrIface.getIncomingFilter().getName()), pfx);
          recordConfigPrefix(configKey(nbr.getHostname(), "iface_acl", nbr.getInterface()), pfx);
        }
      }
    }
  }

  private void recordConfigPrefix(String key, Prefix pfx) {
    _configToPrefixes.computeIfAbsent(key, x -> new LinkedHashSet<>()).add(pfx);
    _prefixToConfigs.computeIfAbsent(pfx, x -> new LinkedHashSet<>()).add(key);
  }

  private void recordIndices(ClauseTrace tr) {
    if (tr.policyName != null) {
      String k = configKey(tr.ownerDevice, "route_map", tr.policyName);
      _configToPrefixes.computeIfAbsent(k, x -> new LinkedHashSet<>()).add(tr.prefix);
      _prefixToConfigs.computeIfAbsent(tr.prefix, x -> new LinkedHashSet<>()).add(k);
    }
    for (CheckedPrefixList pl : tr.checkedPrefixLists) {
      String k = configKey(tr.ownerDevice, "prefix_list", pl.name);
      _configToPrefixes.computeIfAbsent(k, x -> new LinkedHashSet<>()).add(tr.prefix);
      _prefixToConfigs.computeIfAbsent(tr.prefix, x -> new LinkedHashSet<>()).add(k);
    }
    for (CheckedCommunityList cl : tr.checkedCommunityLists) {
      String k = configKey(tr.ownerDevice, "community_list", cl.name);
      _configToPrefixes.computeIfAbsent(k, x -> new LinkedHashSet<>()).add(tr.prefix);
      _prefixToConfigs.computeIfAbsent(tr.prefix, x -> new LinkedHashSet<>()).add(k);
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
      Bgpv4Route.Builder guardOutBuilder = inputRoute.toBuilder();
      if (envDir == Environment.Direction.OUT) {
        guardOutBuilder.setNextHopIp(Route.UNSET_ROUTE_NEXT_HOP_IP);
      }
      Environment guardEnv =
          Environment.builder(owner)
              .setOriginalRoute(inputRoute)
              .setOutputRoute(guardOutBuilder)
              .setDirection(envDir)
              .build();
      for (String plName : cv.prefixLists) {
        RouteFilterList rfl = owner.getRouteFilterLists().get(plName);
        boolean ok = rfl != null && rfl.permits(inputRoute.getNetwork());
        checkedPls.add(new CheckedPrefixList(cv.seq, plName, ok));
      }
      for (String clName : cv.communityLists) {
        CommunityList cl = owner.getCommunityLists().get(clName);
        boolean ok =
            cl != null
                && new MatchCommunitySet(new NamedCommunitySet(clName))
                    .evaluate(guardEnv)
                    .getBooleanValue();
        checkedCls.add(new CheckedCommunityList(cv.seq, clName, ok));
      }
      boolean matched = cv.ifStmt.getGuard().evaluate(guardEnv).getBooleanValue();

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
    Map<String, BgpActivePeerConfig> peers = _peerConfigByDev.get(device);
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

  /** Returns the local BGP ASN of {@code device}, or {@code null} if none is configured. */
  @Nullable
  public Long getDeviceAsn(String device) {
    Configuration cfg = _snap.getConfigurations().get(device);
    if (cfg == null || cfg.getDefaultVrf().getBgpProcess() == null) {
      return null;
    }
    for (BgpActivePeerConfig peer :
        cfg.getDefaultVrf().getBgpProcess().getActiveNeighbors().values()) {
      if (peer.getLocalAs() != null) {
        return peer.getLocalAs();
      }
    }
    return BatfishSimulationAdapter.getStoredBgpAsn(cfg, cfg.getDefaultVrf().getName());
  }

  /**
   * Returns physical L3 neighbors of {@code device} that belong to a different AS and do not yet
   * have an active bidirectional BGP session (valid candidates for missing eBGP peer creation).
   */
  public List<String> getCandidateEbgpNeighbors(String device) {
    Long localAsn = getDeviceAsn(device);
    if (localAsn == null) {
      return Collections.emptyList();
    }
    Set<String> active = new LinkedHashSet<>(getActivePeerDevices(device));
    List<String> candidates = new ArrayList<>();
    for (String nbr : getPhysicalL3Neighbors(device)) {
      if (active.contains(nbr)) {
        continue;
      }
      Long nbrAsn = getDeviceAsn(nbr);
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
    Long localAsn = getDeviceAsn(device);
    if (localAsn == null) {
      return Collections.emptyList();
    }
    Set<String> active = new LinkedHashSet<>(getActivePeerDevices(device));
    List<String> candidates = new ArrayList<>();
    for (String other : _snap.getConfigurations().keySet()) {
      if (other.equals(device) || active.contains(other)) {
        continue;
      }
      Long otherAsn = getDeviceAsn(other);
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
    List<BatfishSimulationAdapter.ForwardingRow> blocked = new ArrayList<>();
    for (BatfishSimulationAdapter.ForwardingRow row : _snap.getForwardingRows()) {
      if (row.getNode().equals(device)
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
    Configuration cfg = _snap.getConfigurations().get(device);
    Map<Prefix, Interface> result = new LinkedHashMap<>();
    if (cfg == null) {
      return result;
    }
    for (Interface iface : cfg.getAllInterfaces().values()) {
      if (!iface.getActive()) {
        continue;
      }
      for (ConcreteInterfaceAddress addr : iface.getAllConcreteAddresses()) {
        result.put(addr.getPrefix(), iface);
      }
    }
    return result;
  }

  public boolean hasBgpOrigination(String device, Prefix prefix) {
    Configuration cfg = _snap.getConfigurations().get(device);
    if (cfg == null || cfg.getDefaultVrf().getBgpProcess() == null) {
      return false;
    }
    return cfg.getDefaultVrf().getBgpProcess().getOriginationSpace().containsPrefix(prefix);
  }

  @Nullable
  public Bgpv4Route getBgpBest(String device, Prefix prefix) {
    Map<Prefix, Bgpv4Route> map = _bgpBestByDev.get(device);
    return map == null ? null : map.get(prefix);
  }

  public Map<Prefix, Bgpv4Route> getAllBgpBest(String device) {
    return _bgpBestByDev.getOrDefault(device, Collections.emptyMap());
  }

  public Map<String, Bgpv4Route> getImportedRoutes(String device, Prefix prefix) {
    Map<Prefix, Map<String, Bgpv4Route>> byPfx = _importedByDev.get(device);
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
    return _configToPrefixes.getOrDefault(configKey, Collections.emptySet());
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
