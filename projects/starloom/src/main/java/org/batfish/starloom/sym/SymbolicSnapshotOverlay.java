package org.batfish.starloom.sym;

import static java.util.Objects.requireNonNull;

import com.google.common.graph.EndpointPair;
import com.google.common.graph.MutableValueGraph;
import com.google.common.graph.ValueGraph;
import com.google.common.graph.ValueGraphBuilder;
import java.util.ArrayList;
import java.util.Collections;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.SortedMap;
import java.util.SortedSet;
import java.util.TreeSet;
import javax.annotation.Nonnull;
import javax.annotation.Nullable;
import org.batfish.datamodel.AbstractRoute;
import org.batfish.datamodel.AsPath;
import org.batfish.datamodel.AsSet;
import org.batfish.datamodel.BgpActivePeerConfig;
import org.batfish.datamodel.BgpPeerConfigId;
import org.batfish.datamodel.BgpProcess;
import org.batfish.datamodel.BgpSessionProperties;
import org.batfish.datamodel.Bgpv4Route;
import org.batfish.datamodel.Configuration;
import org.batfish.datamodel.ConnectedRoute;
import org.batfish.datamodel.Edge;
import org.batfish.datamodel.Interface;
import org.batfish.datamodel.Ip;
import org.batfish.datamodel.IsisRoute;
import org.batfish.datamodel.OriginType;
import org.batfish.datamodel.OspfExternalRoute;
import org.batfish.datamodel.OspfIntraAreaRoute;
import org.batfish.datamodel.Prefix;
import org.batfish.datamodel.RoutingProtocol;
import org.batfish.datamodel.StaticRoute;
import org.batfish.datamodel.Vrf;
import org.batfish.datamodel.bgp.BgpTopology;
import org.batfish.datamodel.bgp.BgpTopologyUtils.ConfedSessionType;
import org.batfish.datamodel.bgp.community.StandardCommunity;
import org.batfish.datamodel.isis.IsisLevel;
import org.batfish.datamodel.ospf.OspfMetricType;
import org.batfish.datamodel.route.nh.NextHopDiscard;
import org.batfish.starloom.edit.BatfishConfigEditor;
import org.batfish.starloom.model.StarLoomEdit;
import org.batfish.starloom.sim.BatfishSimulationAdapter.ForwardingRow;
import org.batfish.starloom.sim.BatfishSimulationAdapter.SimulationSnapshot;
import org.batfish.starloom.sim.ForwardingGraph;
import org.batfish.starloom.sym.SelectiveSymbolicSimulator.SymbolicSimulationResult;

/**
 * Constructs a zero-IBDP symbolic-overlay {@link SimulationSnapshot} directly from the converged
 * state of {@link SelectiveSymbolicSimulator} plus selectively applied candidate edits.
 *
 * <p>Enables {@link org.batfish.starloom.reactive.SelectiveSymbolicBackend} to expand depth {@code
 * >= 2} cascading multi-fault repairs purely on symbolic state with zero concrete Batfish IBDP
 * re-simulations: untouched prefixes reuse {@code baseSnapshot}'s RIBs and forwarding graphs, while
 * simulated target and underlay prefixes reflect the exact converged symbolic control plane, BGP
 * topology, forwarding graphs, and ACL blocks.
 */
public final class SymbolicSnapshotOverlay {

  private SymbolicSnapshotOverlay() {}

  /**
   * Builds a lightweight symbolic-overlay {@link SimulationSnapshot} from {@code baseSnapshot},
   * {@code normalizedEdits}, and {@code symResult}.
   */
  @Nonnull
  public static SimulationSnapshot build(
      @Nonnull SimulationSnapshot baseSnapshot,
      @Nonnull List<StarLoomEdit> normalizedEdits,
      @Nonnull SymbolicSimulationResult symResult) {
    requireNonNull(baseSnapshot, "baseSnapshot");
    requireNonNull(normalizedEdits, "normalizedEdits");
    requireNonNull(symResult, "symResult");

    SortedMap<String, Configuration> configs =
        BatfishConfigEditor.applyEditsSelective(
            baseSnapshot.getConfigurations(), baseSnapshot.getLayer3Topology(), normalizedEdits);

    Set<Prefix> simulatedTargets = symResult.getSimulatedTargetPrefixes();
    Set<Prefix> refreshedUnderlays = symResult.getRefreshedUnderlayPrefixes();
    Set<Prefix> overlaidMainPrefixes = new TreeSet<>(simulatedTargets);
    overlaidMainPrefixes.addAll(refreshedUnderlays);

    BgpTopology bgpTopo = buildOverlayBgpTopology(baseSnapshot, configs, symResult);
    Map<String, List<AbstractRoute>> mainRibOverlay =
        buildMainRibOverlay(
            baseSnapshot, symResult, simulatedTargets, refreshedUnderlays, overlaidMainPrefixes);
    Map<String, Set<Bgpv4Route>> bgpRouteOverlay =
        buildBgpRouteOverlay(symResult, simulatedTargets);

    List<ForwardingRow> forwardingRows = new ArrayList<>();
    for (ForwardingRow baseRow : baseSnapshot.getForwardingRows()) {
      if (!overlaidMainPrefixes.contains(baseRow.getPrefix())) {
        forwardingRows.add(baseRow);
      }
    }

    Map<String, Map<Prefix, ForwardingGraph>> forwardingGraphsByVrf =
        buildOverlayForwardingGraphs(
            baseSnapshot, configs, symResult, overlaidMainPrefixes, forwardingRows);

    return baseSnapshot.withSymbolicOverlay(
        configs,
        bgpTopo,
        forwardingGraphsByVrf,
        forwardingRows,
        overlaidMainPrefixes,
        simulatedTargets,
        mainRibOverlay,
        bgpRouteOverlay);
  }

  private static BgpTopology buildOverlayBgpTopology(
      SimulationSnapshot baseSnapshot,
      SortedMap<String, Configuration> configs,
      SymbolicSimulationResult symResult) {
    ValueGraph<BgpPeerConfigId, BgpSessionProperties> baseGraph =
        baseSnapshot.getBgpTopology().getGraph();
    MutableValueGraph<BgpPeerConfigId, BgpSessionProperties> merged =
        ValueGraphBuilder.directed().allowsSelfLoops(false).build();
    Set<String> presentKeys = new LinkedHashSet<>();

    Set<String> establishedKeys = symResult.getEstablishedBgpEdgeKeys();
    for (BgpPeerConfigId node : baseGraph.nodes()) {
      merged.addNode(node);
    }
    for (EndpointPair<BgpPeerConfigId> edge : baseGraph.edges()) {
      BgpPeerConfigId src = edge.source();
      BgpPeerConfigId dst = edge.target();
      String key = src.getVrfName() + "|" + src.getHostname() + "|" + dst.getHostname();
      if (src.getVrfName().equals(dst.getVrfName()) && !establishedKeys.contains(key)) {
        continue;
      }
      BgpSessionProperties props = baseGraph.edgeValueOrDefault(src, dst, null);
      if (props != null) {
        merged.putEdgeValue(src, dst, props);
        if (src.getVrfName().equals(dst.getVrfName())) {
          presentKeys.add(key);
        }
      }
    }

    Map<Ip, Set<String>> ipOwners = baseSnapshot.getIpOwners();
    for (String edgeKey : symResult.getEstablishedBgpEdgeKeys()) {
      if (presentKeys.contains(edgeKey)) {
        continue;
      }
      String[] parts = edgeKey.split("\\|", 3);
      if (parts.length != 3) {
        continue;
      }
      String vrfName = parts[0];
      String sender = parts[1];
      String receiver = parts[2];
      BgpActivePeerConfig senderPeer = findPeerConfig(configs, ipOwners, vrfName, sender, receiver);
      BgpActivePeerConfig receiverPeer =
          findPeerConfig(configs, ipOwners, vrfName, receiver, sender);
      if (senderPeer == null
          || receiverPeer == null
          || senderPeer.getPeerAddress() == null
          || receiverPeer.getPeerAddress() == null
          || senderPeer.getLocalAs() == null
          || receiverPeer.getLocalAs() == null) {
        continue;
      }
      BgpPeerConfigId srcId =
          new BgpPeerConfigId(sender, vrfName, senderPeer.getPeerAddress().toPrefix(), false);
      BgpPeerConfigId dstId =
          new BgpPeerConfigId(receiver, vrfName, receiverPeer.getPeerAddress().toPrefix(), false);
      try {
        BgpSessionProperties props =
            BgpSessionProperties.from(
                senderPeer,
                receiverPeer,
                false,
                senderPeer.getLocalAs(),
                receiverPeer.getLocalAs(),
                ConfedSessionType.NO_CONFED);
        merged.putEdgeValue(srcId, dstId, props);
      } catch (IllegalArgumentException | AssertionError ignored) {
        // Skip incomplete peer definitions gracefully; existing sessions remain intact.
      }
    }
    return new BgpTopology(merged);
  }

  @Nullable
  private static BgpActivePeerConfig findPeerConfig(
      SortedMap<String, Configuration> configs,
      Map<Ip, Set<String>> ipOwners,
      String vrfName,
      String owner,
      String peerDevice) {
    Configuration cfg = configs.get(owner);
    if (cfg == null) {
      return null;
    }
    Vrf vrf = cfg.getVrfs().get(vrfName);
    if (vrf == null || vrf.getBgpProcess() == null) {
      return null;
    }
    BgpProcess proc = vrf.getBgpProcess();
    for (BgpActivePeerConfig nb : proc.getActiveNeighbors().values()) {
      if (nb.getPeerAddress() == null) {
        continue;
      }
      Set<String> hosts = ipOwners.getOrDefault(nb.getPeerAddress(), Collections.emptySet());
      if (hosts.contains(peerDevice)) {
        return nb;
      }
    }
    return null;
  }

  private static Map<String, List<AbstractRoute>> buildMainRibOverlay(
      SimulationSnapshot baseSnapshot,
      SymbolicSimulationResult symResult,
      Set<Prefix> simulatedTargets,
      Set<Prefix> refreshedUnderlays,
      Set<Prefix> overlaidPrefixes) {
    Map<String, List<AbstractRoute>> byDevVrf = new LinkedHashMap<>();
    Map<String, List<SymbolicRouteState>> source =
        !symResult.getOverlayMainRoutes().isEmpty()
            ? symResult.getOverlayMainRoutes()
            : wrapSingleRoutes(symResult.getConvergedRoutes());
    Set<String> populatedNodeKeys = new LinkedHashSet<>();
    for (Map.Entry<String, List<SymbolicRouteState>> entry : source.entrySet()) {
      String[] parts = entry.getKey().split("\\|", 3);
      if (parts.length != 3) {
        continue;
      }
      String dev = parts[0];
      String vrf = parts[1];
      for (SymbolicRouteState state : entry.getValue()) {
        if (!state.isReachableCandidate() || !overlaidPrefixes.contains(state.getPrefix())) {
          continue;
        }
        AbstractRoute route = toWitnessAbstractRoute(state, dev);
        byDevVrf.computeIfAbsent(dev + "|" + vrf, k -> new ArrayList<>()).add(route);
        populatedNodeKeys.add(entry.getKey());
      }
    }
    // For non-target refreshed underlay prefixes, preserve untouched base BGP routes on devices
    // that have no underlay route (or only a higher-AD underlay route) so BGP siblings survive.
    if (!refreshedUnderlays.isEmpty()) {
      for (Configuration cfg : baseSnapshot.getConfigurations().values()) {
        String dev = cfg.getHostname();
        for (String vrf : cfg.getVrfs().keySet()) {
          for (AbstractRoute baseRoute : baseSnapshot.getMainRibRoutes(dev, vrf)) {
            Prefix p = baseRoute.getNetwork();
            if (!refreshedUnderlays.contains(p) || simulatedTargets.contains(p)) {
              continue;
            }
            if (baseRoute.getProtocol() != RoutingProtocol.BGP
                && baseRoute.getProtocol() != RoutingProtocol.IBGP) {
              continue;
            }
            String nk = SymbolicRepairPlan.nodeKey(dev, vrf, p);
            if (!populatedNodeKeys.contains(nk)) {
              byDevVrf.computeIfAbsent(dev + "|" + vrf, k -> new ArrayList<>()).add(baseRoute);
            }
          }
        }
      }
    }
    return byDevVrf;
  }

  private static Map<String, Set<Bgpv4Route>> buildBgpRouteOverlay(
      SymbolicSimulationResult symResult, Set<Prefix> simulatedTargets) {
    Map<String, Set<Bgpv4Route>> byDevVrf = new LinkedHashMap<>();
    Map<String, List<SymbolicRouteState>> source =
        !symResult.getOverlayBgpRoutes().isEmpty()
            ? symResult.getOverlayBgpRoutes()
            : wrapSingleRoutes(symResult.getBgpBestRoutes());
    for (Map.Entry<String, List<SymbolicRouteState>> entry : source.entrySet()) {
      String[] parts = entry.getKey().split("\\|", 3);
      if (parts.length != 3) {
        continue;
      }
      String dev = parts[0];
      String vrf = parts[1];
      for (SymbolicRouteState state : entry.getValue()) {
        if (!state.isReachableCandidate()
            || !state.isBgpProtocol()
            || !simulatedTargets.contains(state.getPrefix())) {
          continue;
        }
        Bgpv4Route bgpRoute = toWitnessBgpRoute(state);
        byDevVrf.computeIfAbsent(dev + "|" + vrf, k -> new LinkedHashSet<>()).add(bgpRoute);
      }
    }
    return byDevVrf;
  }

  private static Map<String, List<SymbolicRouteState>> wrapSingleRoutes(
      Map<String, SymbolicRouteState> single) {
    Map<String, List<SymbolicRouteState>> out = new LinkedHashMap<>();
    for (Map.Entry<String, SymbolicRouteState> e : single.entrySet()) {
      out.put(e.getKey(), Collections.singletonList(e.getValue()));
    }
    return out;
  }

  private static Map<String, Map<Prefix, ForwardingGraph>> buildOverlayForwardingGraphs(
      SimulationSnapshot baseSnapshot,
      SortedMap<String, Configuration> configs,
      SymbolicSimulationResult symResult,
      Set<Prefix> simulatedTargets,
      List<ForwardingRow> forwardingRowsOut) {
    Set<String> allVrfs = new TreeSet<>();
    allVrfs.add(Configuration.DEFAULT_VRF_NAME);
    for (Configuration cfg : configs.values()) {
      allVrfs.addAll(cfg.getVrfs().keySet());
    }
    for (String gk : symResult.getForwardingAdjByVrfPrefix().keySet()) {
      int sep = gk.indexOf('|');
      if (sep > 0) {
        allVrfs.add(gk.substring(0, sep));
      }
    }

    Map<String, Map<Prefix, ForwardingGraph>> result = new LinkedHashMap<>();
    for (String vrf : allVrfs) {
      Map<Prefix, ForwardingGraph> perVrf = new LinkedHashMap<>();
      for (Map.Entry<Prefix, ForwardingGraph> e :
          baseSnapshot.getForwardingGraphs(vrf).entrySet()) {
        if (!simulatedTargets.contains(e.getKey())) {
          perVrf.put(e.getKey(), e.getValue());
        }
      }
      result.put(vrf, perVrf);
    }

    for (Map.Entry<String, Map<String, SortedSet<String>>> e :
        symResult.getForwardingAdjByVrfPrefix().entrySet()) {
      int sep = e.getKey().indexOf('|');
      if (sep <= 0) {
        continue;
      }
      String vrf = e.getKey().substring(0, sep);
      Prefix prefix = Prefix.parse(e.getKey().substring(sep + 1));
      String sinkNode = "prefix:" + prefix;
      Set<ForwardingGraph.Edge> edges = new LinkedHashSet<>();

      for (Map.Entry<String, SortedSet<String>> devEntry : e.getValue().entrySet()) {
        String dev = devEntry.getKey();
        SortedSet<String> nextHops = devEntry.getValue();
        String nk = SymbolicRepairPlan.nodeKey(dev, vrf, prefix);
        SymbolicRouteState best = symResult.getConvergedRoutes().get(nk);
        if (best != null
            && best.isReachableCandidate()
            && (best.getProtocol() == RoutingProtocol.CONNECTED
                || best.getProtocol() == RoutingProtocol.LOCAL)) {
          edges.add(new ForwardingGraph.Edge(dev, sinkNode, "accepted", null, null));
          forwardingRowsOut.add(new ForwardingRow(dev, vrf, prefix, "accepted", null, null));
          continue;
        }
        for (String hop : nextHops) {
          LinkInfo link = findDirectLink(baseSnapshot, configs, dev, hop, vrf);
          String outIface = link == null ? null : link.outIface;
          Ip nhIp = link == null ? null : link.remoteIp;
          edges.add(
              new ForwardingGraph.Edge(
                  dev, hop, "forwarded", outIface, nhIp == null ? null : nhIp.toString()));
          forwardingRowsOut.add(new ForwardingRow(dev, vrf, prefix, "forwarded", outIface, nhIp));
        }
      }

      if (!edges.isEmpty()) {
        result
            .computeIfAbsent(vrf, k -> new LinkedHashMap<>())
            .put(prefix, new ForwardingGraph(prefix, edges));
      }
    }

    forwardingRowsOut.addAll(symResult.getAclBlockedRows());
    return result;
  }

  private static final class LinkInfo {
    @Nullable final String outIface;
    @Nullable final Ip remoteIp;

    LinkInfo(@Nullable String outIface, @Nullable Ip remoteIp) {
      this.outIface = outIface;
      this.remoteIp = remoteIp;
    }
  }

  @Nullable
  private static LinkInfo findDirectLink(
      SimulationSnapshot baseSnapshot,
      SortedMap<String, Configuration> configs,
      String src,
      String dst,
      String vrf) {
    Configuration srcCfg = configs.get(src);
    Configuration dstCfg = configs.get(dst);
    if (srcCfg == null || dstCfg == null) {
      return null;
    }
    for (Edge e : baseSnapshot.getLayer3Topology().getEdges()) {
      if (!src.equals(e.getNode1()) || !dst.equals(e.getNode2())) {
        continue;
      }
      Interface out = srcCfg.getAllInterfaces(vrf).get(e.getInt1());
      Interface in = dstCfg.getAllInterfaces().get(e.getInt2());
      if (out != null && out.getActive() && in != null && in.getActive()) {
        Ip remoteIp = in.getConcreteAddress() == null ? null : in.getConcreteAddress().getIp();
        return new LinkInfo(out.getName(), remoteIp);
      }
    }
    return null;
  }

  private static AbstractRoute toWitnessAbstractRoute(SymbolicRouteState state, String dev) {
    if (!state.isSymbolic() && state.getBackingConcreteRoute() != null) {
      return state.getBackingConcreteRoute();
    }
    Prefix p = state.getPrefix();
    Ip nhIp = state.getNextHopIp() == null ? Ip.ZERO : state.getNextHopIp();
    switch (state.getProtocol()) {
      case CONNECTED:
      case LOCAL:
        if (state.getBackingConcreteRoute() != null) {
          return state.getBackingConcreteRoute();
        }
        return ConnectedRoute.builder().setNetwork(p).setNextHopInterface("Loopback0").build();
      case STATIC:
        return StaticRoute.testBuilder()
            .setNetwork(p)
            .setNextHopIp(nhIp)
            .setAdministrativeCost((int) witnessLong(state.getAdminDistance(), 1L))
            .setMetric(witnessLong(state.getIgpMetric(), 0L))
            .build();
      case OSPF:
      case OSPF_IA:
        {
          OspfIntraAreaRoute.Builder ob =
              OspfIntraAreaRoute.builder()
                  .setNetwork(p)
                  .setAdmin((int) witnessLong(state.getAdminDistance(), 110L))
                  .setArea(0L)
                  .setMetric(witnessLong(state.getIgpMetric(), 1L));
          if (!Ip.ZERO.equals(nhIp) && !Ip.AUTO.equals(nhIp)) {
            ob.setNextHopIp(nhIp);
          } else {
            ob.setNextHop(NextHopDiscard.instance());
          }
          return ob.build();
        }
      case OSPF_E1:
      case OSPF_E2:
        {
          OspfExternalRoute.Builder eb =
              OspfExternalRoute.builder()
                  .setNetwork(p)
                  .setAdmin((int) witnessLong(state.getAdminDistance(), 110L))
                  .setArea(0L)
                  .setAdvertiser(dev)
                  .setCostToAdvertiser(witnessLong(state.getIgpMetric(), 1L))
                  .setLsaMetric(witnessLong(state.getOspfExternalMetric(), 20L))
                  .setMetric(witnessLong(state.getOspfExternalMetric(), 20L))
                  .setOspfMetricType(
                      state.getProtocol() == RoutingProtocol.OSPF_E1
                          ? OspfMetricType.E1
                          : OspfMetricType.E2);
          if (!Ip.ZERO.equals(nhIp) && !Ip.AUTO.equals(nhIp)) {
            eb.setNextHopIp(nhIp);
          } else {
            eb.setNextHop(NextHopDiscard.instance());
          }
          return eb.build();
        }
      case ISIS_L1:
      case ISIS_L2:
      case ISIS_EL1:
      case ISIS_EL2:
        {
          IsisLevel level =
              state.getProtocol() == RoutingProtocol.ISIS_L1
                      || state.getProtocol() == RoutingProtocol.ISIS_EL1
                  ? IsisLevel.LEVEL_1
                  : IsisLevel.LEVEL_2;
          IsisRoute.Builder ib =
              IsisRoute.builder()
                  .setNetwork(p)
                  .setAdmin((int) witnessLong(state.getAdminDistance(), 115L))
                  .setArea("49.0001")
                  .setSystemId("0000.0000.0001")
                  .setLevel(level)
                  .setProtocol(state.getProtocol())
                  .setMetric(witnessLong(state.getIgpMetric(), 10L));
          if (!Ip.ZERO.equals(nhIp) && !Ip.AUTO.equals(nhIp)) {
            ib.setNextHopIp(nhIp);
          } else {
            ib.setNextHop(NextHopDiscard.instance());
          }
          return ib.build();
        }
      default:
        return toWitnessBgpRoute(state);
    }
  }

  private static Bgpv4Route toWitnessBgpRoute(SymbolicRouteState state) {
    Ip nhIp = state.getNextHopIp() == null ? Ip.ZERO : state.getNextHopIp();
    Ip receivedFromIp = state.getReceivedFromIp() == null ? nhIp : state.getReceivedFromIp();
    Ip originatorIp = state.getOriginatorId() == null ? Ip.ZERO : state.getOriginatorId();

    Set<StandardCommunity> comms = new TreeSet<>(state.getConcreteCommunities());
    comms.addAll(state.getRequiredCommunities());
    comms.removeAll(state.getForbiddenCommunities());

    AsPath asPath = buildWitnessAsPath(state);
    RoutingProtocol proto = state.isBgpProtocol() ? state.getProtocol() : RoutingProtocol.BGP;
    int admin =
        (int)
            witnessLong(
                state.getAdminDistance(), SymbolicRouteState.defaultAdminDistance(proto));
    return Bgpv4Route.testBuilder()
        .setNetwork(state.getPrefix())
        .setProtocol(proto)
        .setSrcProtocol(proto)
        .setAdmin(admin)
        .setOriginType(state.getOriginType() == null ? OriginType.IGP : state.getOriginType())
        .setOriginatorIp(originatorIp)
        .setReceivedFromIp(receivedFromIp)
        .setNextHopIp(nhIp)
        .setLocalPreference(witnessLong(state.getLocalPref(), 100L))
        .setMetric(witnessLong(state.getMed(), 0L))
        .setAsPath(asPath)
        .setCommunities(comms)
        .setClusterList(state.getClusterList())
        .build();
  }

  private static AsPath buildWitnessAsPath(SymbolicRouteState state) {
    AsPath base = state.toBatfishAsPath();
    int targetLen = (int) Math.min(100_000L, witnessLong(state.getAsPathLen(), base.length()));
    if (base.length() >= targetLen) {
      return base;
    }
    List<AsSet> sets = new ArrayList<>(base.getAsSets());
    long padAsn =
        !sets.isEmpty() && !sets.get(0).getAsns().isEmpty()
            ? sets.get(0).getAsns().first()
            : 65000L;
    while (sets.size() < targetLen) {
      sets.add(0, AsSet.of(padAsn));
    }
    return AsPath.of(sets);
  }

  private static long witnessLong(SymInt value, long fallback) {
    if (value.isConcrete()) {
      return Math.max(0L, value.getConstant());
    }
    long min = value.getMinValue();
    return min >= 0L ? min : Math.max(0L, fallback);
  }
}
