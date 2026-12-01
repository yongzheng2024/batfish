package org.batfish.minesweeper.smt;

import com.microsoft.z3.ArithExpr;
import com.microsoft.z3.BoolExpr;
import com.microsoft.z3.Context;
import com.microsoft.z3.Expr;
import com.microsoft.z3.Solver;
import java.io.File;
import java.io.IOException;
import java.io.PrintWriter;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collections;
import java.util.HashSet;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.SortedSet;
import java.util.TreeMap;
import java.util.TreeSet;
import org.batfish.common.BatfishException;
import org.batfish.common.util.SymbolicUtil;
import org.batfish.datamodel.AbstractRoute;
import org.batfish.datamodel.BgpProcess;
import org.batfish.datamodel.ConcreteInterfaceAddress;
import org.batfish.datamodel.Configuration;
import org.batfish.datamodel.ConfigurationFormat;
import org.batfish.datamodel.ConnectedRoute;
import org.batfish.datamodel.Interface;
import org.batfish.datamodel.IsisRoute;
import org.batfish.datamodel.LocalRoute;
import org.batfish.datamodel.Prefix;
import org.batfish.datamodel.Route;
import org.batfish.datamodel.RoutingProtocol;
import org.batfish.datamodel.StaticRoute;
import org.batfish.datamodel.isis.IsisInterfaceLevelSettings;
import org.batfish.datamodel.isis.IsisInterfaceMode;
import org.batfish.datamodel.isis.IsisLevel;
import org.batfish.datamodel.isis.IsisLevelSettings;
import org.batfish.datamodel.isis.IsisProcess;
import org.batfish.datamodel.route.nh.NextHopDiscard;
import org.batfish.datamodel.route.nh.NextHopIp;
import org.batfish.datamodel.route.nh.NextHopVrf;
import org.batfish.minesweeper.Graph;
import org.batfish.minesweeper.GraphEdge;
import org.batfish.minesweeper.Protocol;

/**
 * Native IPv4 IS-IS SPF over physical adjacencies, shared by all packet/overlay slices.
 *
 * <p>The equations compute distances to advertising routers, not distances through neighbors' MAIN
 * RIBs. Acyclic all-pairs SPF layers cannot invent reachability in disconnected components. Keeping
 * origins separate lets overload prohibit transit without hiding a router's own advertisements (RFC
 * 3787 section 4).
 *
 * <p>See docs/isis-symbolic-encoding.md for the intentionally checked support boundary.
 */
final class IsisSpfEncoder {
  static final long MAX_COMPATIBILITY_METRIC = 63;
  static final long MAX_LINK_METRIC = 0xFFFFFFL;
  static final long INFINITY = 0xFE000000L;
  private static final List<Protocol> LEVELS = List.of(Protocol.ISIS_L1, Protocol.ISIS_L2);
  private static final List<Protocol> ROUTES =
      List.of(Protocol.ISIS_L1, Protocol.ISIS_L2, Protocol.ISIS_EL1, Protocol.ISIS_EL2);
  private final EncoderSlice _base;
  private final Map<Protocol, Map<String, Map<String, ArithExpr>>> _distances =
      new LinkedHashMap<>();
  private final Map<Protocol, List<Origin>> _origins = new LinkedHashMap<>();

  private static final class Origin {
    final String router;
    final Prefix prefix;
    final BoolExpr up;
    final ArithExpr metric;
    final boolean attached;

    Origin(String router, Prefix prefix, BoolExpr up, ArithExpr metric) {
      this(router, prefix, up, metric, false);
    }

    Origin(String router, Prefix prefix, BoolExpr up, ArithExpr metric, boolean attached) {
      this.router = router;
      this.prefix = prefix;
      this.up = up;
      this.metric = metric;
      this.attached = attached;
    }
  }

  IsisSpfEncoder(EncoderSlice slice) {
    _base = slice;
    exportAdjacencies();
    for (Protocol level : LEVELS) {
      Map<String, Map<String, ArithExpr>> distances = new LinkedHashMap<>();
      _distances.put(level, distances);
      List<String> routers = routers(level);
      // Native positive-cost simple paths (including the prefix attachment) are below this
      // bound. Refuse a metric-saturating domain until capped-path ECMP is implemented.
      if ((long) routers.size() * MAX_LINK_METRIC >= INFINITY) {
        throw new BatfishException(
            "Unsupported IS-IS symbolic encoding: possible saturated path metrics");
      }
      // Floyd-Warshall layers are acyclic definitions. Besides a unique SPF result, this
      // permits SpecLens to eliminate internal distances instead of publishing them as free
      // variables in a configuration subspec. One shared O(V^3) computation serves every slice.
      for (String origin : routers) {
        Map<String, ArithExpr> toOrigin = new LinkedHashMap<>();
        distances.put(origin, toOrigin);
        for (String router : routers) {
          ArithExpr initial = slice.mkInt(INFINITY);
          if (router.equals(origin)) {
            initial = slice.mkIf(nodeUp(router), slice.mkInt(0), initial);
          } else {
            for (GraphEdge edge : edges(router)) {
              if (origin.equals(edge.getPeer()) && adjacent(edge, level)) {
                initial =
                    min(
                        initial,
                        slice.mkIf(
                            adjacencyUp(edge, level),
                            cost(edge.getStart(), level),
                            slice.mkInt(INFINITY)));
              }
            }
          }
          toOrigin.put(router, defineDistance(level, origin, router, 0, initial));
        }
      }
      int step = 0;
      for (String intermediate : routers) {
        if (process(intermediate).getOverload()) {
          continue; // Its own prefixes are reachable, but it cannot connect two other nodes.
        }
        step++;
        Map<String, Map<String, ArithExpr>> next = new LinkedHashMap<>();
        for (String origin : routers) {
          Map<String, ArithExpr> toOrigin = new LinkedHashMap<>();
          next.put(origin, toOrigin);
          for (String router : routers) {
            if (router.equals(origin)
                || router.equals(intermediate)
                || origin.equals(intermediate)) {
              toOrigin.put(router, distances.get(origin).get(router));
              continue; // Nonnegative paths cannot improve by returning to an endpoint.
            }
            ArithExpr via =
                plus(
                    distances.get(intermediate).get(router),
                    distances.get(origin).get(intermediate));
            toOrigin.put(
                router,
                defineDistance(
                    level, origin, router, step, min(distances.get(origin).get(router), via)));
          }
        }
        distances = next;
      }
      _distances.put(level, distances);
      List<Origin> origins = new ArrayList<>();
      _origins.put(level, origins);
      for (String router : routers) {
        for (Interface iface :
            new TreeMap<>(config(router).getAllInterfaces(Configuration.DEFAULT_VRF_NAME))
                .values()) {
          IsisInterfaceLevelSettings settings = settings(iface, level);
          if (!iface.getActive() || settings == null || iface.getAllConcreteAddresses().isEmpty()) {
            continue;
          }
          ArithExpr metric =
              settings.getMode() == IsisInterfaceMode.PASSIVE ? slice.mkInt(0) : cost(iface, level);
          BoolExpr up = interfaceUp(router, iface);
          for (ConcreteInterfaceAddress address : iface.getAllConcreteAddresses()) {
            origins.add(new Origin(router, address.getPrefix(), up, metric));
          }
        }
      }
    }
    addRedistribution();
    addLevelTransitions();
  }

  private void exportAdjacencies() {
    SortedSet<String> peers = new TreeSet<>();
    SortedSet<String> nextHops = new TreeSet<>();
    for (Protocol level : LEVELS) {
      for (String router : routers(level)) {
        for (GraphEdge edge : edges(router)) {
          if (adjacent(edge, level)) {
            peers.add(
                router
                    + ","
                    + edge.getName()
                    + " -> "
                    + edge.getPeer()
                    + ","
                    + _base.getGraph().getOtherEnd().get(edge).getName());
            nextHops.add(
                router + "\t" + edge.getEnd().getConcreteAddress().getIp() + "\t" + edge.getName());
          }
        }
      }
    }
    try (PrintWriter writer =
        new PrintWriter(new File(_base.getEncoder().getDirectoryName(), "0_sim_isis_peers.txt"))) {
      peers.forEach(writer::println);
      try (PrintWriter nextHopWriter =
          new PrintWriter(
              new File(_base.getEncoder().getDirectoryName(), "0_sim_isis_next_hops.txt"))) {
        nextHops.forEach(nextHopWriter::println);
      }
    } catch (IOException e) {
      throw new BatfishException("Cannot export IS-IS adjacencies", e);
    }
  }

  private void addRedistribution() {
    _origins.put(Protocol.ISIS_EL1, new ArrayList<>());
    _origins.put(Protocol.ISIS_EL2, new ArrayList<>());
    for (Configuration c : _base.getGraph().getConfigurations().values()) {
      IsisProcess process = c.getDefaultVrf().getIsisProcess();
      if (process == null || process.getExportPolicy() == null) {
        continue;
      }
      IsisRedistributionPolicy policy = new IsisRedistributionPolicy(c);
      String router = c.getHostname();
      Map<AbstractRoute, BoolExpr> sources = new LinkedHashMap<>();
      for (Interface iface : c.getActiveInterfaces(Configuration.DEFAULT_VRF_NAME).values()) {
        if (!iface.getAddressMetadata().isEmpty()) {
          unsupported(c, "custom connected/local route metadata in a redistribution domain");
        }
        for (ConcreteInterfaceAddress address : iface.getAllConcreteAddresses()) {
          sources.put(
              new ConnectedRoute(address.getPrefix(), iface.getName()), interfaceUp(router, iface));
          if (address.getNetworkBits() < 32) {
            sources.put(new LocalRoute(address, iface.getName()), interfaceUp(router, iface));
          }
        }
      }
      Set<Prefix> exportedPrefixes = new HashSet<>();
      List<AbstractRoute> candidates = new ArrayList<>(sources.keySet());
      candidates.addAll(c.getDefaultVrf().getStaticRoutes());
      for (AbstractRoute route : candidates) {
        if (!(route instanceof LocalRoute) && policy.export(route) != null) {
          exportedPrefixes.add(route.getNetwork());
        }
      }
      List<AbstractRoute> unmodeledSources = new ArrayList<>(c.getDefaultVrf().getKernelRoutes());
      unmodeledSources.addAll(c.getDefaultVrf().getGeneratedRoutes());
      if (unmodeledSources.stream().anyMatch(r -> exportedPrefixes.contains(r.getNetwork()))) {
        unsupported(c, "kernel/generated MAIN route competing with a redistributed prefix");
      }
      for (StaticRoute route : c.getDefaultVrf().getStaticRoutes()) {
        if (route.getNonRouting()) {
          continue;
        }
        BoolExpr up = _base.mkFalse();
        if (route.getNextHop() instanceof NextHopDiscard) {
          up = nodeUp(router);
        } else {
          for (Interface iface : c.getActiveInterfaces(Configuration.DEFAULT_VRF_NAME).values()) {
            if (iface.getName().equals(route.getNextHopInterface())
                || (Route.UNSET_NEXT_HOP_INTERFACE.equals(route.getNextHopInterface())
                    && iface.getAllConcreteAddresses().stream()
                        .anyMatch(a -> a.getPrefix().containsIp(route.getNextHopIp())))) {
              up = _base.mkOr(up, interfaceUp(router, iface));
            }
          }
        }
        if (exportedPrefixes.contains(route.getNetwork())) {
          boolean ipOnly = route.getNextHop() instanceof NextHopIp;
          if (route.getNextHop() instanceof NextHopVrf
              || (ipOnly
                  && (up.isFalse()
                      || route.getNetwork().containsIp(route.getNextHopIp())
                      || _base.getEncoder().getQuestion().getFailures() != 0
                      || _base.getEncoder().getQuestion().getNodeFailures() != 0))) {
            unsupported(
                c,
                "static redistribution requires recursive next-hop resolution: "
                    + route.getNetwork());
          }
        }
        if (policy.export(route) != null) {
          if (c.getDefaultVrf().getRipProcess() != null
              || !c.getDefaultVrf().getEigrpProcesses().isEmpty()) {
            unsupported(c, "unmodeled MAIN protocol competing with redistributed static");
          }
          BgpProcess bgp = c.getDefaultVrf().getBgpProcess();
          if ((bgp != null
                  && (route.getAdministrativeCost() >= bgp.getAdminCost(RoutingProtocol.BGP)
                      || route.getAdministrativeCost() >= bgp.getAdminCost(RoutingProtocol.IBGP)))
              || c.getDefaultVrf().getOspfProcesses().values().stream()
                  .anyMatch(
                      p ->
                          p.getAdminCosts().values().stream()
                              .anyMatch(ad -> route.getAdministrativeCost() >= ad))) {
            unsupported(c, "custom dynamic preference competes with redistributed static");
          }
          for (RoutingProtocol dynamic :
              new RoutingProtocol[] {
                RoutingProtocol.BGP, RoutingProtocol.OSPF,
                RoutingProtocol.ISIS_L1, RoutingProtocol.ISIS_L2,
                RoutingProtocol.ISIS_EL1, RoutingProtocol.ISIS_EL2
              }) {
            if (route.getAdministrativeCost()
                >= dynamic.getDefaultAdministrativeCost(c.getConfigurationFormat())) {
              unsupported(c, "redistribution of floating static " + route.getNetwork());
            }
          }
        }
        sources.put(route, up);
      }
      for (Map.Entry<AbstractRoute, BoolExpr> entry : sources.entrySet()) {
        AbstractRoute source = entry.getKey();
        if (source instanceof LocalRoute) {
          continue;
        }
        IsisRoute exported = policy.export(source);
        if (exported == null) {
          continue;
        }
        if (exported.getMetric() < 0 || exported.getMetric() >= INFINITY) {
          unsupported(c, "out-of-range redistributed prefix metric");
        }
        BoolExpr selected = entry.getValue();
        for (Map.Entry<AbstractRoute, BoolExpr> competitor : sources.entrySet()) {
          AbstractRoute other = competitor.getKey();
          if (source.getNetwork().equals(other.getNetwork())
              && (other.getAdministrativeCost() < source.getAdministrativeCost()
                  || (other.getAdministrativeCost() == source.getAdministrativeCost()
                      && other.getMetric() < source.getMetric()))) {
            selected = _base.mkAnd(selected, _base.mkNot(competitor.getValue()));
          }
        }
        for (Protocol level : LEVELS) {
          if ((level.isIsisL1() ? process.getLevel1() : process.getLevel2()) == null
              || !exported
                  .getLevel()
                  .includes(level.isIsisL1() ? IsisLevel.LEVEL_1 : IsisLevel.LEVEL_2)) {
            continue;
          }
          if (level.isIsisL1()
              && !process.getLevel1().getWideMetricsOnly()
              && exported.getMetric() > MAX_COMPATIBILITY_METRIC) {
            unsupported(
                c, "redistribution into narrow/mixed L1 exceeds the shared 0..63 metric domain");
          }
          long maximumTransit =
              (long) (routers(Protocol.ISIS_L1).size() + routers(Protocol.ISIS_L2).size())
                  * MAX_LINK_METRIC;
          if (exported.getMetric() + maximumTransit >= INFINITY) {
            unsupported(c, "possible saturated redistributed path metric");
          }
          Protocol external = level.isIsisL1() ? Protocol.ISIS_EL1 : Protocol.ISIS_EL2;
          Origin origin =
              new Origin(
                  router, exported.getNetwork(), selected, _base.mkInt(exported.getMetric()));
          _origins.get(external).add(origin);
        }
      }
    }
  }

  private void addLevelTransitions() {
    boolean hierarchical =
        routers(Protocol.ISIS_L1).stream().anyMatch(r -> process(r).getLevel2() != null);
    if (hierarchical
        && (long) (routers(Protocol.ISIS_L1).size() + routers(Protocol.ISIS_L2).size())
                * MAX_LINK_METRIC
            >= INFINITY) {
      throw new BatfishException(
          "Unsupported IS-IS symbolic encoding: possible saturated inter-level metric");
    }
    // Original L1 advertisements are complete before any upward or attached-default origins
    // are synthesized. MAIN arbitration is per exact prefix and cannot depend on L2 exports
    // feeding back into their own eligibility.
    SortedSet<Prefix> l1Prefixes = new TreeSet<>();
    for (Protocol protocol : List.of(Protocol.ISIS_L1, Protocol.ISIS_EL1)) {
      for (Origin origin : _origins.get(protocol)) {
        l1Prefixes.add(origin.prefix);
      }
    }
    for (Protocol protocol : List.of(Protocol.ISIS_L1, Protocol.ISIS_EL1)) {
      for (String boundary : routers(Protocol.ISIS_L1)) {
        if (process(boundary).getLevel2() == null || process(boundary).getOverload()) {
          continue;
        }
        Set<String> component = new HashSet<>();
        ArrayDeque<String> pending = new ArrayDeque<>();
        pending.add(boundary);
        while (!pending.isEmpty()) {
          String router = pending.remove();
          if (!component.add(router)) {
            continue;
          }
          for (GraphEdge edge : edges(router)) {
            if (adjacent(edge, Protocol.ISIS_L1)) {
              pending.add(edge.getPeer());
            }
          }
        }
        for (Prefix prefix : l1Prefixes) {
          ArithExpr metric = _base.mkInt(INFINITY);
          for (Origin origin : _origins.get(protocol)) {
            if (!origin.prefix.equals(prefix) || !component.contains(origin.router)) {
              continue;
            }
            BoolExpr selected = origin.up;
            ArithExpr candidate =
                plus(
                    _distances.get(Protocol.ISIS_L1).get(origin.router).get(boundary),
                    origin.metric);
            if (!origin.router.equals(boundary)) {
              requireDynamicPreference(boundary, prefix, protocol);
              selected =
                  _base.mkAnd(selected, fixedMainAllows(boundary, prefix, protocol, candidate));
              // All installed L1 candidates compete before any of them is advertised upward.
              for (Protocol otherProtocol : List.of(Protocol.ISIS_L1, Protocol.ISIS_EL1)) {
                int admin = admin(boundary, protocol);
                int otherAdmin = admin(boundary, otherProtocol);
                if (otherAdmin > admin) {
                  continue;
                }
                for (Origin other : _origins.get(otherProtocol)) {
                  if (!other.prefix.equals(prefix)
                      || !component.contains(other.router)
                      || other.router.equals(boundary)) {
                    continue;
                  }
                  ArithExpr otherMetric =
                      plus(
                          _distances.get(Protocol.ISIS_L1).get(other.router).get(boundary),
                          other.metric);
                  BoolExpr better =
                      otherAdmin < admin ? _base.mkTrue() : _base.mkLt(otherMetric, candidate);
                  selected =
                      _base.mkAnd(
                          selected,
                          _base.mkNot(
                              _base.mkAnd(
                                  other.up,
                                  _base.mkLt(otherMetric, _base.mkInt(INFINITY)),
                                  better)));
                }
              }
            } else if (!protocol.isIsisExternal()) {
              // A native local advertisement corresponds to an installed connected source,
              // even when a cheaper *remote* L1 advertisement exists for the same prefix.
              for (Interface iface :
                  config(boundary).getActiveInterfaces(Configuration.DEFAULT_VRF_NAME).values()) {
                if (!iface.getAddressMetadata().isEmpty()) {
                  unsupported(config(boundary), "custom connected metadata at an L1/L2 boundary");
                }
              }
            }
            metric = min(metric, _base.mkIf(selected, candidate, _base.mkInt(INFINITY)));
          }
          _origins
              .get(protocol.isIsisExternal() ? Protocol.ISIS_EL2 : Protocol.ISIS_L2)
              .add(new Origin(boundary, prefix, _base.mkLt(metric, _base.mkInt(INFINITY)), metric));
        }
      }
    }
    for (String boundary : routers(Protocol.ISIS_L1)) {
      if (process(boundary).getLevel2() == null || process(boundary).getOverload()) {
        continue;
      }
      BoolExpr attached = _base.mkFalse();
      for (String other : routers(Protocol.ISIS_L2)) {
        if (!Arrays.equals(
            process(boundary).getNetAddress().getAreaId(),
            process(other).getNetAddress().getAreaId())) {
          attached =
              _base.mkOr(
                  attached,
                  _base.mkLt(
                      _distances.get(Protocol.ISIS_L2).get(other).get(boundary),
                      _base.mkInt(INFINITY)));
        }
      }
      _origins
          .get(Protocol.ISIS_L1)
          .add(new Origin(boundary, Prefix.ZERO, attached, _base.mkInt(0), true));
    }
  }

  private int admin(String router, Protocol protocol) {
    return Protocol.toRoutingProtocol(protocol)
        .getDefaultAdministrativeCost(config(router).getConfigurationFormat());
  }

  /** A lower-priority dynamic protocol cannot displace this exact-prefix L1 route. */
  private void requireDynamicPreference(String router, Prefix prefix, Protocol protocol) {
    Configuration c = config(router);
    int preference = admin(router, protocol);
    BgpProcess bgp = c.getDefaultVrf().getBgpProcess();
    if ((bgp != null
            && (bgp.getAdminCost(RoutingProtocol.BGP) <= preference
                || bgp.getAdminCost(RoutingProtocol.IBGP) <= preference))
        || c.getDefaultVrf().getOspfProcesses().values().stream()
            .anyMatch(p -> p.getAdminCosts().values().stream().anyMatch(ad -> ad <= preference))
        || c.getDefaultVrf().getRipProcess() != null
        || !c.getDefaultVrf().getEigrpProcesses().isEmpty()) {
      unsupported(c, "dynamic MAIN-route competition at L1/L2 boundary for " + prefix);
    }
  }

  private BoolExpr staticUp(String router, StaticRoute route) {
    if (route.getNextHop() instanceof NextHopDiscard) {
      return nodeUp(router);
    }
    BoolExpr up = _base.mkFalse();
    for (Interface iface :
        config(router).getActiveInterfaces(Configuration.DEFAULT_VRF_NAME).values()) {
      if (iface.getName().equals(route.getNextHopInterface())
          || (route.getNextHop() instanceof NextHopIp
              && iface.getAllConcreteAddresses().stream()
                  .anyMatch(a -> a.getPrefix().containsIp(route.getNextHopIp())))) {
        up = _base.mkOr(up, interfaceUp(router, iface));
      }
    }
    if (route.getNextHop() instanceof NextHopVrf
        || (route.getNextHop() instanceof NextHopIp
            && (up.isFalse()
                || route.getNetwork().containsIp(route.getNextHopIp())
                || _base.getEncoder().getQuestion().getFailures() != 0
                || _base.getEncoder().getQuestion().getNodeFailures() != 0))) {
      unsupported(
          config(router), "recursive static MAIN-route competition for " + route.getNetwork());
    }
    return up;
  }

  private BoolExpr fixedMainAllows(
      String router, Prefix prefix, Protocol protocol, ArithExpr metric) {
    Configuration c = config(router);
    BoolExpr allowed = _base.mkTrue();
    for (Interface iface : c.getActiveInterfaces(Configuration.DEFAULT_VRF_NAME).values()) {
      if (iface.getAllConcreteAddresses().stream()
          .anyMatch(
              address ->
                  address.getPrefix().equals(prefix)
                      || address.getIp().toPrefix().equals(prefix))) {
        if (!iface.getAddressMetadata().isEmpty()) {
          unsupported(c, "custom connected/local MAIN metadata");
        }
        allowed = _base.mkAnd(allowed, _base.mkNot(interfaceUp(router, iface)));
      }
    }
    if (protocol.isIsisExternal() && admin(router, Protocol.ISIS_L2) < admin(router, protocol)) {
      for (Origin origin : _origins.get(Protocol.ISIS_L2)) {
        if (!origin.prefix.equals(prefix)) {
          continue;
        }
        ArithExpr distance =
            plus(_distances.get(Protocol.ISIS_L2).get(origin.router).get(router), origin.metric);
        allowed =
            _base.mkAnd(
                allowed,
                _base.mkNot(_base.mkAnd(origin.up, _base.mkLt(distance, _base.mkInt(INFINITY)))));
      }
    }
    for (StaticRoute route : c.getDefaultVrf().getStaticRoutes()) {
      if (route.getNonRouting()
          || !route.getNetwork().equals(prefix)
          || route.getAdministrativeCost() > admin(router, protocol)) {
        continue;
      }
      BoolExpr better =
          route.getAdministrativeCost() < admin(router, protocol)
              ? _base.mkTrue()
              : _base.mkLt(_base.mkInt(route.getMetric()), metric);
      allowed = _base.mkAnd(allowed, _base.mkNot(_base.mkAnd(staticUp(router, route), better)));
    }
    if (c.getDefaultVrf().getKernelRoutes().stream().anyMatch(r -> r.getNetwork().equals(prefix))
        || c.getDefaultVrf().getGeneratedRoutes().stream()
            .anyMatch(r -> r.getNetwork().equals(prefix))) {
      unsupported(c, "kernel/generated MAIN-route competition for " + prefix);
    }
    return allowed;
  }

  private ArithExpr defineDistance(
      Protocol level, String origin, String router, int step, ArithExpr expression) {
    ArithExpr variable =
        _base
            .getCtx()
            .mkIntConst(
                _base.getEncoder().getId()
                    + "_ISIS-SPF_"
                    + level.name()
                    + "_"
                    + token(origin)
                    + "_"
                    + token(router)
                    + "_step"
                    + step
                    + "_distance");
    _base.getAllVariables().put(variable.toString(), variable);
    _base.add(_base.mkEq(variable, expression));
    return variable;
  }

  /** Populate protocol RIBs and physical ECMP forwarding for this packet's destination. */
  Map<String, Map<GraphEdge, BoolExpr>> encodeRoutes(EncoderSlice slice) {
    Map<String, Map<GraphEdge, BoolExpr>> forwarding = new LinkedHashMap<>();
    for (Protocol level : ROUTES) {
      Protocol topologyLevel = level.isIsisL1() ? Protocol.ISIS_L1 : Protocol.ISIS_L2;
      for (String router : routers(level)) {
        SymbolicRouteBV best =
            slice.getSymbolicDecisions().getBestVars(slice.getOptimizations(), router, level);
        BoolExpr permitted = slice.mkFalse();
        BoolExpr witness = slice.mkFalse();
        Map<GraphEdge, BoolExpr> hops = new LinkedHashMap<>();
        forwarding.put(router + ":" + level.name(), hops);
        for (Origin origin : _origins.get(level)) {
          if (level.isIsisExternal() && router.equals(origin.router)) {
            continue;
          }
          if (origin.attached && process(router).getLevel2() != null) {
            continue; // Only L1-only routers install the implicit attached default.
          }
          if (!slice.relevantPrefix(origin.prefix)) {
            continue; // Safe prefix slicing; SPF topology remains shared and intact.
          }
          ArithExpr distance = _distances.get(topologyLevel).get(origin.router).get(router);
          ArithExpr metric = plus(distance, origin.metric);
          BoolExpr available =
              slice.mkAnd(
                  origin.up,
                  slice.mkLt(metric, slice.mkInt(INFINITY)),
                  slice.isRelevantFor(origin.prefix, slice.getSymbolicPacket().getDstIp()));
          ArithExpr length = slice.mkInt(origin.prefix.getPrefixLength());
          BoolExpr selected =
              slice.mkAnd(
                  available,
                  slice.mkEq(best.getPrefixLength(), length),
                  slice.mkEq(best.getMetric(), metric));
          permitted = slice.mkOr(permitted, available);
          witness = slice.mkOr(witness, selected);
          slice.add(
              slice.mkImplies(
                  available,
                  slice.mkOr(
                      slice.mkGt(best.getPrefixLength(), length),
                      slice.mkAnd(
                          slice.mkEq(best.getPrefixLength(), length),
                          slice.mkLe(best.getMetric(), metric)))));
          if (!router.equals(origin.router)) {
            for (GraphEdge edge : edges(router)) {
              if (!adjacent(edge, level)
                  || !_distances.get(topologyLevel).get(origin.router).containsKey(edge.getPeer())
                  || (process(edge.getPeer()).getOverload()
                      && !edge.getPeer().equals(origin.router))) {
                continue;
              }
              BoolExpr via =
                  slice.mkAnd(
                      selected,
                      adjacencyUp(edge, level),
                      slice.mkEq(
                          distance,
                          plus(
                              cost(edge.getStart(), level),
                              _distances
                                  .get(topologyLevel)
                                  .get(origin.router)
                                  .get(edge.getPeer()))));
              hops.merge(edge, via, slice::mkOr);
            }
          }
        }
        slice.add(slice.mkEq(best.getPermitted(), permitted));
        slice.add(slice.mkImplies(permitted, witness));
        slice.add(
            slice.mkImplies(
                permitted,
                slice.safeEq(
                    best.getAdminDist(),
                    slice.mkInt(
                        Protocol.toRoutingProtocol(level)
                            .getDefaultAdministrativeCost(
                                config(router).getConfigurationFormat())))));
        // The single-protocol optimization aliases this record with OVERALL, which may
        // retain generic MED/local-pref fields even though IS-IS has no such attributes.
        slice.add(slice.mkImplies(permitted, slice.safeEq(best.getMed(), slice.mkInt(0))));
        slice.add(slice.mkImplies(permitted, slice.safeEq(best.getLocalPref(), slice.mkInt(100))));
        if (best.getCommunitiesBitVec() != null) {
          slice.add(
              SymbolicRouteBV.communitiesEmpty(
                  slice.getCtx(),
                  best.getCommunitiesBitVec(),
                  slice.getGraph().getAllCommunitiesIndex().size()));
        }
      }
    }
    return forwarding;
  }

  private ArithExpr min(ArithExpr a, ArithExpr b) {
    return _base.mkIf(_base.mkLe(a, b), a, b);
  }

  private ArithExpr plus(ArithExpr a, ArithExpr b) {
    return min(_base.mkSum(a, b), _base.mkInt(INFINITY));
  }

  private Configuration config(String router) {
    return _base.getGraph().getConfigurations().get(router);
  }

  private IsisProcess process(String router) {
    return config(router).getDefaultVrf().getIsisProcess();
  }

  private List<String> routers(Protocol level) {
    List<String> routers = new ArrayList<>();
    for (String router : new TreeMap<>(_base.getGraph().getConfigurations()).keySet()) {
      IsisProcess p = process(router);
      if (p != null && (level.isIsisL1() ? p.getLevel1() : p.getLevel2()) != null) {
        routers.add(router);
      }
    }
    return routers;
  }

  private List<GraphEdge> edges(String router) {
    return _base.getGraph().getEdgeMap().getOrDefault(router, Collections.emptyList());
  }

  private static IsisInterfaceLevelSettings settings(Interface iface, Protocol level) {
    return iface.getIsis() == null
        ? null
        : level.isIsisL1() ? iface.getIsis().getLevel1() : iface.getIsis().getLevel2();
  }

  private boolean adjacent(GraphEdge edge, Protocol level) {
    return adjacent(_base.getGraph(), edge, level);
  }

  private static boolean adjacent(Graph graph, GraphEdge edge, Protocol level) {
    if (graph.getOtherEnd().get(edge) == null
        || edge.isAbstract()
        || edge.getPeer() == null
        || edge.getEnd() == null
        || !edge.getStart().getActive()
        || !edge.getEnd().getActive()) {
      return false;
    }
    IsisProcess peer =
        graph.getConfigurations().get(edge.getPeer()).getDefaultVrf().getIsisProcess();
    IsisInterfaceLevelSettings a = settings(edge.getStart(), level);
    IsisInterfaceLevelSettings b = settings(edge.getEnd(), level);
    if (peer == null
        || (level.isIsisL1() ? peer.getLevel1() : peer.getLevel2()) == null
        || a == null
        || b == null
        || a.getMode() != IsisInterfaceMode.ACTIVE
        || b.getMode() != IsisInterfaceMode.ACTIVE) {
      return false;
    }
    IsisProcess local =
        graph.getConfigurations().get(edge.getRouter()).getDefaultVrf().getIsisProcess();
    return !Arrays.equals(local.getNetAddress().getSystemId(), peer.getNetAddress().getSystemId())
        && (!level.isIsisL1()
            || Arrays.equals(local.getNetAddress().getAreaId(), peer.getNetAddress().getAreaId()));
  }

  private BoolExpr nodeUp(String router) {
    return _base.mkEq(
        _base.getEncoder().getSymbolicFailures().getFailedNodes().get(router), _base.mkInt(0));
  }

  private BoolExpr edgeUp(GraphEdge edge) {
    BoolExpr up =
        _base.mkAnd(
            nodeUp(edge.getRouter()),
            _base.mkEq(
                _base.getEncoder().getSymbolicFailures().getFailedVariable(edge), _base.mkInt(0)));
    return edge.getPeer() == null ? up : _base.mkAnd(up, nodeUp(edge.getPeer()));
  }

  private BoolExpr interfaceUp(String router, Interface iface) {
    ArithExpr attachment =
        _base.getEncoder().getSymbolicFailures().getInterfaceFailure(router, iface.getName());
    if (attachment != null) {
      return _base.mkAnd(nodeUp(router), _base.mkEq(attachment, _base.mkInt(0)));
    }
    if (iface.isLoopback()) {
      return nodeUp(router);
    }
    BoolExpr up = _base.mkFalse();
    boolean found = false;
    for (GraphEdge edge : edges(router)) {
      if (!edge.isAbstract() && edge.getStart().getName().equals(iface.getName())) {
        found = true;
        up = _base.mkOr(up, edgeUp(edge));
      }
    }
    return found ? up : nodeUp(router);
  }

  private BoolExpr adjacencyUp(GraphEdge edge, Protocol level) {
    return _base.mkAnd(
        edgeUp(edge), _base.mkLt(cost(edge.getStart(), level), _base.mkInt(MAX_LINK_METRIC)));
  }

  private ArithExpr cost(Interface iface, Protocol level) {
    return (ArithExpr)
        _base
            .getAllVariables()
            .get(costName(iface.getOwner().getHostname(), iface.getName(), level));
  }

  static String costName(String router, String iface, Protocol level) {
    return "Config_"
        + router
        + "_Interface_"
        + SymbolicUtil.format(iface)
        + "_Isis_"
        + (level.isIsisL1() ? "L1" : "L2")
        + "__Line1__cost";
  }

  // UTF-8 hex prevents collisions between hostnames such as a-b and a_b.
  private static String token(String value) {
    StringBuilder result = new StringBuilder();
    for (byte b : value.getBytes(java.nio.charset.StandardCharsets.UTF_8)) {
      result.append(String.format("%02x", b & 0xff));
    }
    return result.toString();
  }

  static void initCosts(Context ctx, Solver solver, Map<String, Expr> variables, Graph graph) {
    for (Configuration c : graph.getConfigurations().values()) {
      IsisProcess p = c.getDefaultVrf().getIsisProcess();
      if (p == null) {
        continue;
      }
      if (!p.getGeneratedRoutes().isEmpty()) {
        unsupported(c, "generated routes");
      }
      new IsisRedistributionPolicy(c).validateSources();
      for (Protocol level : LEVELS) {
        IsisLevelSettings ls = level.isIsisL1() ? p.getLevel1() : p.getLevel2();
        if (ls == null) {
          continue;
        }
        long maximumCost = MAX_LINK_METRIC;
        if (!ls.getWideMetricsOnly()) {
          // Junos compatibility mode emits both TLV styles with an effective cost <= 63.
          // Without a potential L1 adjacency, no received TLV or multi-hop narrow path can
          // affect SPF: only local native/exported prefixes contribute to upward L2 origination.
          // Check topology before symbolic failures/cost pins; a failed neighbor is not proof
          // of isolation. Other vendors and L2 compatibility SPF need explicit metric-style data.
          if (!level.isIsisL1()
              || (c.getConfigurationFormat() != ConfigurationFormat.JUNIPER
                  && c.getConfigurationFormat() != ConfigurationFormat.FLAT_JUNIPER)) {
            unsupported(c, "narrow/mixed metrics require isolated Juniper L1 origination");
          }
          if (graph.getEdgeMap().getOrDefault(c.getHostname(), Collections.emptyList()).stream()
              .anyMatch(edge -> adjacent(graph, edge, level))) {
            unsupported(c, "narrow/mixed L1 adjacency requires TLV-aware SPF");
          }
          maximumCost = MAX_COMPATIBILITY_METRIC;
        }
        for (Interface iface : c.getAllInterfaces(Configuration.DEFAULT_VRF_NAME).values()) {
          IsisInterfaceLevelSettings settings = settings(iface, level);
          if (settings == null || !iface.getActive()) {
            continue;
          }
          if (iface.getAllConcreteAddresses().size() > 1
              && (!iface.isLoopback()
                  || settings.getMode() != IsisInterfaceMode.PASSIVE
                  || iface.getAllConcreteAddresses().stream()
                      .anyMatch(a -> a.getNetworkBits() != 32))) {
            unsupported(
                c, "secondary IPv4 requires passive loopback /32 addresses on " + iface.getName());
          }
          if (iface.getConcreteAddress() == null) {
            if (graph.getEdgeMap().getOrDefault(c.getHostname(), Collections.emptyList()).stream()
                .anyMatch(edge -> edge.getStart().getName().equals(iface.getName()))) {
              unsupported(c, "unnumbered IPv4 adjacency on " + iface.getName());
            }
            // In the fixed IPv4 topology this interface has neither a prefix nor an edge.
            // It contributes no IPv4 SPF state; this is not support for unnumbered transit.
            continue;
          }
          if (settings.getMode() == IsisInterfaceMode.PASSIVE) {
            continue; // Passive prefix metric is zero; no circuit metric influences SPF.
          }
          if (settings.getHelloAuthenticationKey() != null
              || settings.getHelloAuthenticationType() != null) {
            unsupported(c, "authenticated adjacency on " + iface.getName());
          }
          long pin = settings.getCost() == null ? IsisRoute.DEFAULT_METRIC : settings.getCost();
          if (pin < 1 || pin > maximumCost) {
            unsupported(c, "non-positive/out-of-range circuit cost on " + iface.getName());
          }
          String name = costName(c.getHostname(), iface.getName(), level);
          ArithExpr value = ctx.mkIntConst(name);
          if (variables.putIfAbsent(name, value) != null) {
            unsupported(c, "colliding normalized metric identifier " + name);
          }
          solver.add(ctx.mkEq(value, ctx.mkInt(pin)));
          // Keep these domain constraints when SpecLens removes the concrete pin.
          solver.add(ctx.mkGe(value, ctx.mkInt(1)));
          solver.add(ctx.mkLe(value, ctx.mkInt(maximumCost)));
        }
      }
    }
  }

  private static void unsupported(Configuration c, String feature) {
    throw new BatfishException(
        "Unsupported IS-IS symbolic encoding on " + c.getHostname() + ": " + feature);
  }
}
