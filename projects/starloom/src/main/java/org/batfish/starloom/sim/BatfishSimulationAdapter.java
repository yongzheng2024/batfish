package org.batfish.starloom.sim;

import com.google.common.cache.Cache;
import com.google.common.cache.CacheBuilder;
import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableMap;
import com.google.common.collect.ImmutableSet;
import java.io.ByteArrayInputStream;
import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Collection;
import java.util.Collections;
import java.util.Comparator;
import java.util.HashMap;
import java.util.HashSet;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Locale;
import java.util.Map;
import java.util.Set;
import java.util.SortedMap;
import java.util.TreeMap;
import java.util.TreeSet;
import java.util.stream.Collectors;
import java.util.stream.LongStream;
import java.util.stream.Stream;
import javax.annotation.Nonnull;
import javax.annotation.Nullable;
import org.apache.commons.lang3.SerializationUtils;
import org.batfish.common.BatfishLogger;
import org.batfish.common.NetworkSnapshot;
import org.batfish.common.topology.IpOwners;
import org.batfish.config.Settings;
import org.batfish.datamodel.AbstractRoute;
import org.batfish.datamodel.AclIpSpace;
import org.batfish.datamodel.AclIpSpaceLine;
import org.batfish.datamodel.AclLine;
import org.batfish.datamodel.AnnotatedRoute;
import org.batfish.datamodel.Bgpv4Route;
import org.batfish.datamodel.Configuration;
import org.batfish.datamodel.DataPlane;
import org.batfish.datamodel.ExprAclLine;
import org.batfish.datamodel.Flow;
import org.batfish.datamodel.ForwardingAnalysis;
import org.batfish.datamodel.GenericRib;
import org.batfish.datamodel.HeaderSpace;
import org.batfish.datamodel.Interface;
import org.batfish.datamodel.Ip;
import org.batfish.datamodel.IpAccessList;
import org.batfish.datamodel.IpIpSpace;
import org.batfish.datamodel.IpSpace;
import org.batfish.datamodel.IpSpaceMetadata;
import org.batfish.datamodel.IpSpaceReference;
import org.batfish.datamodel.IpWildcard;
import org.batfish.datamodel.IpWildcardIpSpace;
import org.batfish.datamodel.IpWildcardSetIpSpace;
import org.batfish.datamodel.LineAction;
import org.batfish.datamodel.Prefix;
import org.batfish.datamodel.PrefixIpSpace;
import org.batfish.datamodel.Route;
import org.batfish.datamodel.RoutingProtocol;
import org.batfish.datamodel.Topology;
import org.batfish.datamodel.acl.AclLineMatchExpr;
import org.batfish.datamodel.acl.AndMatchExpr;
import org.batfish.datamodel.acl.MatchHeaderSpace;
import org.batfish.datamodel.acl.NotMatchExpr;
import org.batfish.datamodel.acl.OrMatchExpr;
import org.batfish.datamodel.bgp.BgpTopology;
import org.batfish.datamodel.collections.NodeInterfacePair;
import org.batfish.datamodel.route.nh.NextHopDiscard;
import org.batfish.datamodel.route.nh.NextHopVrf;
import org.batfish.datamodel.routing_policy.RoutingPolicy;
import org.batfish.datamodel.routing_policy.expr.BooleanExprs;
import org.batfish.datamodel.routing_policy.statement.If;
import org.batfish.datamodel.routing_policy.statement.Statement;
import org.batfish.datamodel.routing_policy.statement.Statements;
import org.batfish.dataplane.ibdp.IncrementalDataPlane;
import org.batfish.dataplane.ibdp.IncrementalDataPlanePlugin;
import org.batfish.identifiers.NetworkId;
import org.batfish.identifiers.SnapshotId;
import org.batfish.identifiers.StorageBasedIdResolver;
import org.batfish.main.Batfish;
import org.batfish.representation.cisco.CiscoConfiguration;
import org.batfish.representation.cisco.RouteMap;
import org.batfish.starloom.model.SpecPredicate;
import org.batfish.storage.FileBasedStorage;
import org.batfish.vendor.VendorConfiguration;

/**
 * Native Batfish IBDP simulation adapter for StarLoom.
 *
 * <p>Loads vendor configurations (or mutated in-memory {@link Configuration} snapshots), runs
 * Batfish's real incremental data-plane engine, extracts Cornetto-faithful per-prefix forwarding
 * graphs {@code G_P}, and exposes native RIB/BGP/topology/prefix-tracer facts for reactive
 * analysis.
 */
public final class BatfishSimulationAdapter {

  private static final Comparator<AbstractRoute> CORNETTO_ROUTE_ORDER =
      Comparator.comparing(AbstractRoute::getNetwork)
          .thenComparing(
              BatfishSimulationAdapter::nullableNextHopInterface,
              Comparator.nullsFirst(Comparator.naturalOrder()))
          .thenComparing(
              AbstractRoute::getNextHopIp, Comparator.nullsFirst(Comparator.naturalOrder()))
          .thenComparing(r -> r.getProtocol().protocolName());

  public static final String BGP_ASN_METADATA_PREFIX = "~STARLOOM_BGP_ASN:";

  private static final Set<String> BLOCKING_ACTIONS =
      ImmutableSet.of("denied", "denied_in", "denied_out", "drop", "dropped", "null_routed");

  /** Returns the preserved vendor local BGP ASN metadata for {@code vrfName}, if available. */
  @Nullable
  public static Long getStoredBgpAsn(Configuration config, String vrfName) {
    IpSpaceMetadata meta = config.getIpSpaceMetadata().get(BGP_ASN_METADATA_PREFIX + vrfName + "~");
    if (meta == null) {
      return null;
    }
    try {
      return Long.parseLong(meta.getSourceName());
    } catch (NumberFormatException ignored) {
      return null;
    }
  }

  public static final class ForwardingRow {
    @Nonnull private final String _node;
    @Nonnull private final String _vrf;
    @Nonnull private final Prefix _prefix;
    @Nonnull private final String _action;
    @Nullable private final String _nextHopInterface;
    @Nullable private final Ip _nextHopIp;

    public ForwardingRow(
        @Nonnull String node,
        @Nonnull String vrf,
        @Nonnull Prefix prefix,
        @Nonnull String action,
        @Nullable String nextHopInterface,
        @Nullable Ip nextHopIp) {
      _node = node;
      _vrf = vrf;
      _prefix = prefix;
      _action = action;
      _nextHopInterface = nextHopInterface;
      _nextHopIp = nextHopIp;
    }

    @Nonnull
    public String getNode() {
      return _node;
    }

    @Nonnull
    public String getVrf() {
      return _vrf;
    }

    @Nonnull
    public Prefix getPrefix() {
      return _prefix;
    }

    @Nonnull
    public String getAction() {
      return _action;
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

  public static final class SimulationSnapshot {
    @Nonnull private final SortedMap<String, Configuration> _configurations;
    @Nonnull private final IncrementalDataPlane _dataPlane;
    @Nonnull private final Topology _layer3Topology;
    @Nonnull private final BgpTopology _bgpTopology;
    @Nonnull private final Map<String, Map<Prefix, ForwardingGraph>> _forwardingGraphsByVrf;
    @Nonnull private final List<ForwardingRow> _forwardingRows;
    @Nonnull private final Map<Ip, Set<String>> _ipOwners;
    @Nullable private final Set<Prefix> _overlaidMainPrefixes;
    @Nullable private final Set<Prefix> _overlaidBgpPrefixes;
    @Nullable private final Map<String, List<AbstractRoute>> _mainRibOverlay;
    @Nullable private final Map<String, Set<Bgpv4Route>> _bgpRouteOverlay;

    SimulationSnapshot(
        SortedMap<String, Configuration> configurations,
        IncrementalDataPlane dataPlane,
        Topology layer3Topology,
        BgpTopology bgpTopology,
        Map<String, Map<Prefix, ForwardingGraph>> forwardingGraphsByVrf,
        List<ForwardingRow> forwardingRows,
        Map<Ip, Set<String>> ipOwners) {
      this(
          configurations,
          dataPlane,
          layer3Topology,
          bgpTopology,
          forwardingGraphsByVrf,
          forwardingRows,
          ipOwners,
          null,
          null,
          null,
          null);
    }

    private SimulationSnapshot(
        SortedMap<String, Configuration> configurations,
        IncrementalDataPlane dataPlane,
        Topology layer3Topology,
        BgpTopology bgpTopology,
        Map<String, Map<Prefix, ForwardingGraph>> forwardingGraphsByVrf,
        List<ForwardingRow> forwardingRows,
        Map<Ip, Set<String>> ipOwners,
        @Nullable Set<Prefix> overlaidMainPrefixes,
        @Nullable Set<Prefix> overlaidBgpPrefixes,
        @Nullable Map<String, List<AbstractRoute>> mainRibOverlay,
        @Nullable Map<String, Set<Bgpv4Route>> bgpRouteOverlay) {
      _configurations = configurations;
      _dataPlane = dataPlane;
      _layer3Topology = layer3Topology;
      _bgpTopology = bgpTopology;
      _forwardingGraphsByVrf = forwardingGraphsByVrf;
      _forwardingRows = forwardingRows;
      _ipOwners = ipOwners;
      _overlaidMainPrefixes = overlaidMainPrefixes;
      _overlaidBgpPrefixes = overlaidBgpPrefixes;
      _mainRibOverlay = mainRibOverlay;
      _bgpRouteOverlay = bgpRouteOverlay;
    }

    /**
     * Creates a lightweight symbolic-overlay snapshot reusing this snapshot's baseline Batfish
     * data plane for untouched prefixes while overriding mutated configurations, BGP topology,
     * forwarding graphs/rows, and simulated prefix routes without running concrete Batfish IBDP.
     */
    @Nonnull
    public SimulationSnapshot withSymbolicOverlay(
        @Nonnull SortedMap<String, Configuration> configurations,
        @Nonnull BgpTopology bgpTopology,
        @Nonnull Map<String, Map<Prefix, ForwardingGraph>> forwardingGraphsByVrf,
        @Nonnull List<ForwardingRow> forwardingRows,
        @Nonnull Set<Prefix> overlaidMainPrefixes,
        @Nonnull Set<Prefix> overlaidBgpPrefixes,
        @Nonnull Map<String, List<AbstractRoute>> mainRibOverlay,
        @Nonnull Map<String, Set<Bgpv4Route>> bgpRouteOverlay) {
      return new SimulationSnapshot(
          configurations,
          _dataPlane,
          _layer3Topology,
          bgpTopology,
          forwardingGraphsByVrf,
          forwardingRows,
          _ipOwners,
          ImmutableSet.copyOf(overlaidMainPrefixes),
          ImmutableSet.copyOf(overlaidBgpPrefixes),
          mainRibOverlay,
          bgpRouteOverlay);
    }

    public boolean isSymbolicOverlay() {
      return _overlaidMainPrefixes != null;
    }

    @Nonnull
    public SortedMap<String, Configuration> getConfigurations() {
      return _configurations;
    }

    /** Deep-clone all Batfish Configuration objects for immutable candidate branching. */
    @Nonnull
    public SortedMap<String, Configuration> cloneConfigurations() {
      SortedMap<String, Configuration> copy = new TreeMap<>();
      for (Map.Entry<String, Configuration> entry : _configurations.entrySet()) {
        copy.put(entry.getKey(), SerializationUtils.clone(entry.getValue()));
      }
      return copy;
    }

    @Nonnull
    public IncrementalDataPlane getDataPlane() {
      return _dataPlane;
    }

    @Nonnull
    public Topology getLayer3Topology() {
      return _layer3Topology;
    }

    @Nonnull
    public BgpTopology getBgpTopology() {
      return _bgpTopology;
    }

    @Nonnull
    public Map<Prefix, ForwardingGraph> getForwardingGraphs() {
      return getForwardingGraphs(Configuration.DEFAULT_VRF_NAME);
    }

    @Nonnull
    public Map<Prefix, ForwardingGraph> getForwardingGraphs(String vrf) {
      return _forwardingGraphsByVrf.getOrDefault(vrf, Collections.emptyMap());
    }

    @Nonnull
    public List<ForwardingRow> getForwardingRows() {
      return _forwardingRows;
    }

    @Nonnull
    public Collection<AbstractRoute> getMainRibRoutes(String hostname, String vrf) {
      SortedMap<String, GenericRib<AnnotatedRoute<AbstractRoute>>> vrfRibs =
          _dataPlane.getRibs().get(hostname);
      GenericRib<AnnotatedRoute<AbstractRoute>> baseRib = vrfRibs == null ? null : vrfRibs.get(vrf);
      if (_overlaidMainPrefixes == null || _mainRibOverlay == null) {
        return baseRib == null ? Collections.emptyList() : baseRib.getRoutes();
      }
      List<AbstractRoute> merged = new ArrayList<>();
      if (baseRib != null) {
        for (AbstractRoute r : baseRib.getRoutes()) {
          if (!_overlaidMainPrefixes.contains(r.getNetwork())) {
            merged.add(r);
          }
        }
      }
      List<AbstractRoute> ov = _mainRibOverlay.get(hostname + "|" + vrf);
      if (ov != null) {
        merged.addAll(ov);
      }
      return merged;
    }

    @Nonnull
    public Set<Bgpv4Route> getBgpRoutes(String hostname, String vrf) {
      Set<Bgpv4Route> baseRoutes = _dataPlane.getBgpRoutesAll().get(hostname, vrf);
      if (_overlaidBgpPrefixes == null || _bgpRouteOverlay == null) {
        return baseRoutes == null ? Collections.emptySet() : baseRoutes;
      }
      Set<Bgpv4Route> merged = new LinkedHashSet<>();
      if (baseRoutes != null) {
        for (Bgpv4Route r : baseRoutes) {
          if (!_overlaidBgpPrefixes.contains(r.getNetwork())) {
            merged.add(r);
          }
        }
      }
      Set<Bgpv4Route> ov = _bgpRouteOverlay.get(hostname + "|" + vrf);
      if (ov != null) {
        merged.addAll(ov);
      }
      return merged;
    }

    @Nonnull
    public Map<Ip, Set<String>> getIpOwners() {
      return _ipOwners;
    }

    public boolean evaluatePredicate(SpecPredicate pred) {
      return evaluatePredicate(pred, Configuration.DEFAULT_VRF_NAME);
    }

    public boolean evaluatePredicate(SpecPredicate pred, String vrf) {
      ForwardingGraph graph = getForwardingGraphs(vrf).get(pred.getPrefix());
      if (graph == null) {
        return pred.getType() == SpecPredicate.Type.ISOLATION
            && _configurations.containsKey(pred.getNode());
      }
      return graph.evaluate(pred, _configurations.keySet());
    }
  }

  private BatfishSimulationAdapter() {}

  /** Load vendor configuration files from {@code configsDir} and run Batfish IBDP. */
  public static SimulationSnapshot simulateFromConfigsDir(Path configsDir) throws IOException {
    Map<String, byte[]> files = new LinkedHashMap<>();
    try (Stream<Path> stream = Files.list(configsDir)) {
      List<Path> cfgPaths =
          stream.filter(p -> p.toString().endsWith(".cfg")).sorted().collect(Collectors.toList());
      for (Path p : cfgPaths) {
        files.put(p.getFileName().toString(), Files.readAllBytes(p));
      }
    }
    if (files.isEmpty()) {
      throw new IllegalArgumentException("No .cfg files found in " + configsDir);
    }

    Path storageRoot = Files.createTempDirectory("starloom-bf-");
    try {
      NetworkSnapshot snapshot =
          new NetworkSnapshot(new NetworkId("starloom"), new SnapshotId("current"));
      Settings settings = new Settings(new String[0]);
      settings.setLogger(new BatfishLogger("warn", false));
      settings.setStorageBase(storageRoot);
      settings.setContainer(snapshot.getNetwork().getId());
      settings.setTestrig(snapshot.getSnapshot().getId());
      settings.setSnapshotName("current");

      FileBasedStorage storage = new FileBasedStorage(storageRoot, settings.getLogger());
      for (Map.Entry<String, byte[]> entry : files.entrySet()) {
        storage.storeSnapshotInputObject(
            new ByteArrayInputStream(entry.getValue()), "configs/" + entry.getKey(), snapshot);
      }

      Batfish batfish =
          new Batfish(
              settings,
              CacheBuilder.newBuilder().softValues().maximumSize(5).build(),
              CacheBuilder.newBuilder().softValues().maximumSize(5).build(),
              Collections.synchronizedMap(new HashMap<>()),
              CacheBuilder.newBuilder().softValues().maximumSize(5).build(),
              storage,
              new StorageBasedIdResolver(storage));
      new IncrementalDataPlanePlugin().initialize(batfish);
      return computeSnapshot(batfish, snapshot, true);
    } finally {
      deleteDirectoryQuietly(storageRoot);
    }
  }

  /** Run Batfish IBDP directly on an in-memory map of Batfish {@link Configuration} objects. */
  public static SimulationSnapshot simulateFromConfigurations(
      SortedMap<String, Configuration> configurations) throws IOException {
    Path storageRoot = Files.createTempDirectory("starloom-bf-mem-");
    try {
      NetworkSnapshot snapshot =
          new NetworkSnapshot(new NetworkId("starloom"), new SnapshotId("current"));
      Settings settings = new Settings(new String[0]);
      settings.setLogger(new BatfishLogger("warn", false));
      settings.setStorageBase(storageRoot);
      settings.setContainer(snapshot.getNetwork().getId());
      settings.setTestrig(snapshot.getSnapshot().getId());
      settings.setSnapshotName("current");

      Cache<NetworkSnapshot, SortedMap<String, Configuration>> testrigs =
          CacheBuilder.newBuilder().softValues().maximumSize(5).build();
      testrigs.put(snapshot, configurations);

      FileBasedStorage storage = new FileBasedStorage(storageRoot, settings.getLogger());
      Batfish batfish =
          new Batfish(
              settings,
              testrigs,
              CacheBuilder.newBuilder().softValues().maximumSize(5).build(),
              Collections.synchronizedMap(new HashMap<>()),
              CacheBuilder.newBuilder().softValues().maximumSize(5).build(),
              storage,
              new StorageBasedIdResolver(storage));
      new IncrementalDataPlanePlugin().initialize(batfish);
      return computeSnapshot(batfish, snapshot, false);
    } finally {
      deleteDirectoryQuietly(storageRoot);
    }
  }

  private static void deleteDirectoryQuietly(Path root) {
    try (Stream<Path> walk = Files.walk(root)) {
      walk.sorted(Comparator.reverseOrder())
          .forEach(
              p -> {
                try {
                  Files.deleteIfExists(p);
                } catch (IOException ignored) {
                  // best-effort cleanup of temp storage
                }
              });
    } catch (IOException ignored) {
      // best-effort cleanup
    }
  }

  private static SimulationSnapshot computeSnapshot(
      Batfish batfish, NetworkSnapshot snapshot, boolean enrichFromVendor) {
    SortedMap<String, Configuration> configs = batfish.loadConfigurations(snapshot);
    if (enrichFromVendor) {
      Map<String, VendorConfiguration> vendorConfigs = batfish.loadVendorConfigurations(snapshot);
      if (vendorConfigs != null) {
        enrichConfigurationsFromVendor(configs, vendorConfigs);
      }
    }
    batfish.computeDataPlane(snapshot);
    DataPlane dp = batfish.loadDataPlane(snapshot);
    if (!(dp instanceof IncrementalDataPlane)) {
      throw new IllegalStateException("Expected IncrementalDataPlane, got " + dp.getClass());
    }
    IncrementalDataPlane idp = (IncrementalDataPlane) dp;
    Topology l3 = batfish.getTopologyProvider().getLayer3Topology(snapshot);
    BgpTopology bgpTopo = batfish.getTopologyProvider().getBgpTopology(snapshot);

    // Build IP -> owning device hostnames map (matching Batfish IpOwners)
    IpOwners ipOwnersObj = new IpOwners(configs);
    Map<Ip, Set<String>> ipOwners = new HashMap<>();
    ipOwnersObj
        .getActiveDeviceOwnedIps()
        .forEach((ip, byHost) -> ipOwners.put(ip, ImmutableSet.copyOf(byHost.keySet())));

    // Build interface adjacency map from Layer 3 topology
    Map<NodeInterfacePair, Set<String>> l3NeighborsByIface = new HashMap<>();
    l3.getEdges()
        .forEach(
            edge ->
                l3NeighborsByIface
                    .computeIfAbsent(edge.getTail(), k -> new LinkedHashSet<>())
                    .add(edge.getNode2()));

    List<ForwardingRow> rows = collectCornettoRows(configs, idp, l3, ipOwners);
    Map<String, Map<Prefix, ForwardingGraph>> graphsByVrf =
        buildCornettoForwardingGraphsByVrf(rows, configs, l3, l3NeighborsByIface, ipOwners);

    return new SimulationSnapshot(
        configs,
        idp,
        l3,
        bgpTopo,
        ImmutableMap.copyOf(graphsByVrf),
        ImmutableList.copyOf(rows),
        ImmutableMap.copyOf(ipOwners));
  }

  private static void enrichConfigurationsFromVendor(
      SortedMap<String, Configuration> configs, Map<String, VendorConfiguration> vendorConfigs) {
    for (VendorConfiguration vc : vendorConfigs.values()) {
      if (!(vc instanceof CiscoConfiguration)) {
        continue;
      }
      CiscoConfiguration cisco = (CiscoConfiguration) vc;
      Configuration vi = configs.get(cisco.getHostname());
      if (vi == null) {
        continue;
      }
      // Preserve local BGP ASNs per VRF even when no BGP neighbors exist yet.
      Map<String, IpSpaceMetadata> meta = new TreeMap<>(vi.getIpSpaceMetadata());
      for (Map.Entry<String, org.batfish.representation.cisco.Vrf> ve :
          cisco.getVrfs().entrySet()) {
        org.batfish.representation.cisco.BgpProcess bgp = ve.getValue().getBgpProcess();
        if (bgp != null) {
          meta.put(
              BGP_ASN_METADATA_PREFIX + ve.getKey() + "~",
              new IpSpaceMetadata(Long.toString(bgp.getProcnum()), "starloom-bgp-asn"));
        }
      }
      vi.setIpSpaceMetadata(meta);

      // Restore exact IOS sequence numbers on trailing catch-all clauses flattened by simplify().
      for (Map.Entry<String, RouteMap> rme : cisco.getRouteMaps().entrySet()) {
        RouteMap rm = rme.getValue();
        if (rm.getClauses().isEmpty()) {
          continue;
        }
        RoutingPolicy policy = vi.getRoutingPolicies().get(rme.getKey());
        if (policy != null) {
          restoreFlattenedCatchAllClause(policy, rme.getKey(), rm.getClauses().lastKey());
        }
      }
    }
  }

  private static void restoreFlattenedCatchAllClause(
      RoutingPolicy policy, String rmName, int trailingSeq) {
    List<Statement> current = policy.getStatements();
    If parentIf = null;
    while (current != null && !current.isEmpty()) {
      If found = null;
      for (Statement s : current) {
        if (s instanceof If) {
          found = (If) s;
          break;
        }
      }
      if (found == null) {
        if (hasExplicitClauseReturn(current)) {
          If wrapped =
              new If(
                  "~" + rmName + "~" + trailingSeq + "~",
                  BooleanExprs.TRUE,
                  new ArrayList<>(current),
                  new ArrayList<>(
                      Collections.singletonList(
                          Statements.ReturnLocalDefaultAction.toStaticStatement())));
          List<Statement> replacement = new ArrayList<>(Collections.singletonList(wrapped));
          if (parentIf == null) {
            policy.setStatements(replacement);
          } else {
            parentIf.setFalseStatements(replacement);
          }
        }
        return;
      }
      parentIf = found;
      current = found.getFalseStatements();
    }
  }

  private static boolean hasExplicitClauseReturn(List<Statement> stmts) {
    for (Statement s : stmts) {
      if (s.equals(Statements.ReturnTrue.toStaticStatement())
          || s.equals(Statements.ExitAccept.toStaticStatement())
          || s.equals(Statements.ReturnFalse.toStaticStatement())
          || s.equals(Statements.ExitReject.toStaticStatement())) {
        return true;
      }
    }
    return false;
  }

  private static List<ForwardingRow> collectCornettoRows(
      SortedMap<String, Configuration> configs,
      IncrementalDataPlane dp,
      Topology l3,
      Map<Ip, Set<String>> ipOwners) {
    ForwardingAnalysis fa = dp.getForwardingAnalysis();
    List<ForwardingRow> rows = new ArrayList<>();

    for (Configuration config : configs.values()) {
      String node = config.getHostname();
      SortedMap<String, GenericRib<AnnotatedRoute<AbstractRoute>>> vrfRibs = dp.getRibs().get(node);
      if (vrfRibs == null) {
        continue;
      }
      for (Map.Entry<String, GenericRib<AnnotatedRoute<AbstractRoute>>> entry :
          new TreeMap<>(vrfRibs).entrySet()) {
        String vrf = entry.getKey();
        GenericRib<AnnotatedRoute<AbstractRoute>> rib = entry.getValue();
        List<AbstractRoute> sortedRoutes =
            rib.getRoutes().stream().sorted(CORNETTO_ROUTE_ORDER).collect(Collectors.toList());
        for (AbstractRoute route : sortedRoutes) {
          ResolvedEgress egress = resolveEgress(route, rib);
          String iface = egress.iface;
          Ip resolvedNhIp = egress.nextHopIp;
          List<Ip> samples = sampleDestinations(route.getNetwork());
          String action =
              filterAction(
                  config, iface, resolvedNhIp, route.getNetwork(), samples, configs, l3, ipOwners);
          if (action == null) {
            action = routeAction(node, vrf, route, iface, samples, fa, config.getIpSpaces());
          }
          rows.add(
              new ForwardingRow(node, vrf, route.getNetwork(), action, iface, resolvedNhIp));
        }
      }
    }
    return rows;
  }

  private static Map<String, Map<Prefix, ForwardingGraph>> buildCornettoForwardingGraphsByVrf(
      List<ForwardingRow> rows,
      Map<String, Configuration> configs,
      Topology l3,
      Map<NodeInterfacePair, Set<String>> l3NeighborsByIface,
      Map<Ip, Set<String>> ipOwners) {
    Map<String, Map<Prefix, List<ForwardingRow>>> byVrfAndPrefix = new LinkedHashMap<>();
    for (ForwardingRow row : rows) {
      byVrfAndPrefix
          .computeIfAbsent(row.getVrf(), k -> new LinkedHashMap<>())
          .computeIfAbsent(row.getPrefix(), k -> new ArrayList<>())
          .add(row);
    }

    Map<String, Map<Prefix, ForwardingGraph>> graphsByVrf = new LinkedHashMap<>();
    for (Map.Entry<String, Map<Prefix, List<ForwardingRow>>> vrfEntry : byVrfAndPrefix.entrySet()) {
      String vrf = vrfEntry.getKey();
      Map<Prefix, ForwardingGraph> graphs = new LinkedHashMap<>();
      for (Map.Entry<Prefix, List<ForwardingRow>> entry : vrfEntry.getValue().entrySet()) {
        Prefix prefix = entry.getKey();
        String sink = "prefix:" + prefix;
        Set<ForwardingGraph.Edge> edges = new LinkedHashSet<>();
        Set<String> blockedNodes = new HashSet<>();
        Set<NodeInterfacePair> blockedOutgoingEgress = new HashSet<>();
        Set<String> blockedIncomingPeers = new HashSet<>();

        for (ForwardingRow row : entry.getValue()) {
          String node = row.getNode();
          String action = row.getAction();
          String norm = action.toLowerCase(Locale.ROOT);
          String iface = row.getNextHopInterface();
          Ip nhIp = row.getNextHopIp();
          String nhIpStr = (nhIp == null || Ip.AUTO.equals(nhIp)) ? null : nhIp.toString();

          if ("forwarded".equals(norm)) {
            Set<String> targets =
                resolveForwardTargets(
                    node, vrf, iface, nhIp, configs, l3, l3NeighborsByIface, ipOwners);
            for (String target : targets) {
              edges.add(new ForwardingGraph.Edge(node, target, action, iface, nhIpStr));
            }
          } else {
            String terminal = "accepted".equals(norm) ? sink : "terminal:" + norm;
            edges.add(new ForwardingGraph.Edge(node, terminal, action, iface, nhIpStr));
            if (BLOCKING_ACTIONS.contains(norm) || norm.startsWith("forwarded_blocked")) {
              if (norm.startsWith("forwarded_blocked_incoming") && iface != null) {
                Set<String> blockedTargets =
                    resolveForwardTargets(
                        node, vrf, iface, nhIp, configs, l3, l3NeighborsByIface, ipOwners);
                for (String target : blockedTargets) {
                  blockedIncomingPeers.add(node + "|" + iface + "|" + target);
                }
              } else if (norm.startsWith("forwarded_blocked") && iface != null) {
                blockedOutgoingEgress.add(NodeInterfacePair.of(node, iface));
              } else {
                blockedNodes.add(node);
              }
            }
          }
        }

        if (!blockedNodes.isEmpty()
            || !blockedOutgoingEgress.isEmpty()
            || !blockedIncomingPeers.isEmpty()) {
          edges.removeIf(
              e ->
                  "forwarded".equalsIgnoreCase(e.getAction())
                      && (blockedNodes.contains(e.getSrc())
                          || (e.getNextHopInterface() != null
                              && (blockedOutgoingEgress.contains(
                                      NodeInterfacePair.of(e.getSrc(), e.getNextHopInterface()))
                                  || blockedIncomingPeers.contains(
                                      e.getSrc()
                                          + "|"
                                          + e.getNextHopInterface()
                                          + "|"
                                          + e.getDst())))));
        }

        if (!edges.isEmpty()) {
          graphs.put(prefix, new ForwardingGraph(prefix, edges));
        }
      }
      graphsByVrf.put(vrf, ImmutableMap.copyOf(graphs));
    }
    return graphsByVrf;
  }

  private static Set<String> resolveForwardTargets(
      String node,
      String vrf,
      @Nullable String iface,
      @Nullable Ip nextHopIp,
      Map<String, Configuration> configs,
      Topology l3,
      Map<NodeInterfacePair, Set<String>> l3NeighborsByIface,
      Map<Ip, Set<String>> ipOwners) {
    Set<String> targets = new LinkedHashSet<>();
    if (nextHopIp != null && !Ip.AUTO.equals(nextHopIp)) {
      // 1. Prefer directly attached L3 neighbor interfaces on the egress link owning nextHopIp.
      if (iface != null) {
        for (NodeInterfacePair peer : l3.getNeighbors(NodeInterfacePair.of(node, iface))) {
          if (peer.getHostname().equals(node)) {
            continue;
          }
          if (interfaceOwnsIp(configs.get(peer.getHostname()), peer.getInterface(), nextHopIp)) {
            targets.add(peer.getHostname());
          }
        }
      }
      // 2. Fallback to same-VRF interface IP owners before consulting global ipOwners.
      if (targets.isEmpty()) {
        for (Configuration cfg : configs.values()) {
          if (cfg.getHostname().equals(node)) {
            continue;
          }
          for (Interface cand : cfg.getAllInterfaces(vrf).values()) {
            if (cand.getActive() && hasConcreteIp(cand, nextHopIp)) {
              targets.add(cfg.getHostname());
            }
          }
        }
      }
      if (targets.isEmpty()) {
        Set<String> owners = ipOwners.get(nextHopIp);
        if (owners != null) {
          for (String owner : owners) {
            if (!owner.equals(node)) {
              targets.add(owner);
            }
          }
        }
      }
    }
    if (targets.isEmpty() && iface != null) {
      Set<String> peers = l3NeighborsByIface.get(NodeInterfacePair.of(node, iface));
      if (peers != null) {
        for (String peer : peers) {
          if (!peer.equals(node)) {
            targets.add(peer);
          }
        }
      }
    }
    if (targets.isEmpty()) {
      if (iface != null) {
        targets.add("interface:" + node + ":" + iface);
      } else if (nextHopIp != null && !Ip.AUTO.equals(nextHopIp)) {
        targets.add("next-hop:" + nextHopIp);
      } else {
        targets.add("unknown-next-hop");
      }
    }
    return targets;
  }

  @Nullable
  private static String nullableNextHopInterface(AbstractRoute route) {
    String name = route.getNextHopInterface();
    return Route.UNSET_NEXT_HOP_INTERFACE.equals(name) ? null : name;
  }

  @Nullable
  private static final class ResolvedEgress {
    @Nullable final String iface;
    @Nullable final Ip nextHopIp;

    ResolvedEgress(@Nullable String iface, @Nullable Ip nextHopIp) {
      this.iface = iface;
      this.nextHopIp = nextHopIp;
    }
  }

  /**
   * Resolves both the physical egress interface and immediate physical next-hop IP for a
   * (potentially recursive) route, so forwarding graphs always point to the actual transit router
   * rather than jumping to a remote third-party recursive next hop.
   */
  private static ResolvedEgress resolveEgress(
      AbstractRoute route, GenericRib<AnnotatedRoute<AbstractRoute>> rib) {
    String iface = nullableNextHopInterface(route);
    Ip address = route.getNextHopIp();
    Ip resolvedNh = address;
    Set<Ip> seen = new HashSet<>();
    while (iface == null
        && address != null
        && !Ip.AUTO.equals(address)
        && seen.size() < 10
        && seen.add(address)) {
      List<AbstractRoute> matches =
          rib.longestPrefixMatch(address).stream()
              .map(AnnotatedRoute::getRoute)
              .sorted(CORNETTO_ROUTE_ORDER)
              .collect(Collectors.toList());
      AbstractRoute resolved =
          matches.stream()
              .filter(r -> nullableNextHopInterface(r) != null)
              .findFirst()
              .orElse(null);
      if (resolved != null) {
        iface = nullableNextHopInterface(resolved);
        Ip stepNh = resolved.getNextHopIp();
        resolvedNh = (stepNh != null && !Ip.AUTO.equals(stepNh)) ? stepNh : address;
        break;
      }
      address =
          matches.stream()
              .map(AbstractRoute::getNextHopIp)
              .filter(ip -> ip != null && !Ip.AUTO.equals(ip))
              .findFirst()
              .orElse(null);
      if (address != null) {
        resolvedNh = address;
      }
    }
    return new ResolvedEgress(iface, resolvedNh);
  }

  private static List<Ip> sampleDestinations(Prefix prefix) {
    long lo = prefix.getStartIp().asLong();
    long hi = prefix.getEndIp().asLong();
    return LongStream.of(lo, Math.min(hi, lo + 1), Math.max(lo, hi - 1), lo + (hi - lo + 1) / 2, hi)
        .distinct()
        .mapToObj(Ip::create)
        .collect(Collectors.toList());
  }

  /**
   * Computes a sound set of destination probe IPs covering every destination-IP equivalence class
   * induced by {@code acl}'s lines intersected with {@code prefix}, plus all active router-owned
   * IPs inside {@code prefix} and prefix boundary points.
   */
  @Nonnull
  public static List<Ip> collectPrefixAclProbes(
      @Nonnull Prefix prefix,
      @Nullable IpAccessList acl,
      @Nonnull Map<String, IpSpace> ipSpaces,
      @Nonnull Map<Ip, Set<String>> ipOwners) {
    long lo = prefix.getStartIp().asLong();
    long hi = prefix.getEndIp().asLong();
    Set<Long> points = new TreeSet<>();
    for (Ip base : sampleDestinations(prefix)) {
      points.add(base.asLong());
    }
    for (Ip owned : ipOwners.keySet()) {
      long v = owned.asLong();
      if (v >= lo && v <= hi) {
        points.add(v);
      }
    }
    if (acl != null) {
      Set<String> seenSpaces = new HashSet<>();
      for (AclLine line : acl.getLines()) {
        if (line instanceof ExprAclLine) {
          collectMatchExprDstPoints(
              ((ExprAclLine) line).getMatchCondition(), lo, hi, ipSpaces, seenSpaces, points);
        }
      }
    }
    List<Ip> result = new ArrayList<>(points.size());
    for (Long v : points) {
      result.add(Ip.create(v));
    }
    return result;
  }

  private static void collectMatchExprDstPoints(
      @Nullable AclLineMatchExpr expr,
      long lo,
      long hi,
      Map<String, IpSpace> ipSpaces,
      Set<String> seenSpaces,
      Set<Long> out) {
    if (expr == null) {
      return;
    }
    if (expr instanceof MatchHeaderSpace) {
      HeaderSpace hs = ((MatchHeaderSpace) expr).getHeaderspace();
      collectIpSpacePoints(hs.getDstIps(), lo, hi, ipSpaces, seenSpaces, out);
      collectIpSpacePoints(hs.getNotDstIps(), lo, hi, ipSpaces, seenSpaces, out);
    } else if (expr instanceof AndMatchExpr) {
      for (AclLineMatchExpr c : ((AndMatchExpr) expr).getConjuncts()) {
        collectMatchExprDstPoints(c, lo, hi, ipSpaces, seenSpaces, out);
      }
    } else if (expr instanceof OrMatchExpr) {
      for (AclLineMatchExpr d : ((OrMatchExpr) expr).getDisjuncts()) {
        collectMatchExprDstPoints(d, lo, hi, ipSpaces, seenSpaces, out);
      }
    } else if (expr instanceof NotMatchExpr) {
      collectMatchExprDstPoints(
          ((NotMatchExpr) expr).getOperand(), lo, hi, ipSpaces, seenSpaces, out);
    }
  }

  private static void collectIpSpacePoints(
      @Nullable IpSpace space,
      long lo,
      long hi,
      Map<String, IpSpace> ipSpaces,
      Set<String> seenSpaces,
      Set<Long> out) {
    if (space == null) {
      return;
    }
    if (space instanceof IpIpSpace) {
      long ipVal = ((IpIpSpace) space).getIp().asLong();
      addIntervalBoundaries(ipVal, ipVal, lo, hi, out);
    } else if (space instanceof PrefixIpSpace) {
      Prefix p = ((PrefixIpSpace) space).getPrefix();
      addIntervalBoundaries(p.getStartIp().asLong(), p.getEndIp().asLong(), lo, hi, out);
    } else if (space instanceof IpWildcardIpSpace) {
      IpWildcard wc = ((IpWildcardIpSpace) space).getIpWildcard();
      if (wc.isPrefix()) {
        Prefix p = wc.toPrefix();
        addIntervalBoundaries(p.getStartIp().asLong(), p.getEndIp().asLong(), lo, hi, out);
      } else {
        long base = wc.getIp().asLong() & ~wc.getWildcardMask();
        addIntervalBoundaries(base, base | wc.getWildcardMask(), lo, hi, out);
      }
    } else if (space instanceof IpWildcardSetIpSpace) {
      IpWildcardSetIpSpace set = (IpWildcardSetIpSpace) space;
      for (IpWildcard wc : set.getWhitelist()) {
        collectIpSpacePoints(wc.toIpSpace(), lo, hi, ipSpaces, seenSpaces, out);
      }
      for (IpWildcard wc : set.getBlacklist()) {
        collectIpSpacePoints(wc.toIpSpace(), lo, hi, ipSpaces, seenSpaces, out);
      }
    } else if (space instanceof AclIpSpace) {
      for (AclIpSpaceLine line : ((AclIpSpace) space).getLines()) {
        collectIpSpacePoints(line.getIpSpace(), lo, hi, ipSpaces, seenSpaces, out);
      }
    } else if (space instanceof IpSpaceReference) {
      String name = ((IpSpaceReference) space).getName();
      if (seenSpaces.add(name)) {
        collectIpSpacePoints(ipSpaces.get(name), lo, hi, ipSpaces, seenSpaces, out);
      }
    }
  }

  private static void addIntervalBoundaries(
      long sLo, long sHi, long pLo, long pHi, Set<Long> out) {
    long cLo = Math.max(sLo, pLo);
    long cHi = Math.min(sHi, pHi);
    if (cLo > cHi) {
      return;
    }
    out.add(cLo);
    out.add(cHi);
    if (cLo > pLo) {
      out.add(cLo - 1L);
    }
    if (cHi < pHi) {
      out.add(cHi + 1L);
    }
  }

  private static boolean containsAny(
      @Nullable IpSpace space, List<Ip> samples, Map<String, IpSpace> namedSpaces) {
    if (space == null) {
      return false;
    }
    for (Ip ip : samples) {
      if (space.containsIp(ip, namedSpaces)) {
        return true;
      }
    }
    return false;
  }

  private static String routeAction(
      String node,
      String vrf,
      AbstractRoute route,
      @Nullable String iface,
      List<Ip> samples,
      ForwardingAnalysis fa,
      Map<String, IpSpace> namedSpaces) {
    if (route.getNextHop() instanceof NextHopVrf) {
      return "delegated_to_vrf";
    }
    if (route.getNextHop() instanceof NextHopDiscard) {
      return "null_routed";
    }
    String lowerIface = iface == null ? "" : iface.toLowerCase(Locale.ROOT);
    if (lowerIface.startsWith("loopback")) {
      return "accepted";
    }
    if (lowerIface.startsWith("null")) {
      return "null_routed";
    }
    if (route.getProtocol() == RoutingProtocol.LOCAL) {
      return "accepted";
    }
    if (route.getProtocol() == RoutingProtocol.CONNECTED) {
      return "delivered_to_subnet";
    }
    if (iface != null) {
      IpSpace delivered = lookupIfaceSpace(fa.getDeliveredToSubnet(), node, vrf, iface);
      if (containsAny(delivered, samples, namedSpaces)) {
        return "delivered_to_subnet";
      }
      IpSpace accepted = lookupIfaceSpace(fa.getAcceptsIps(), node, vrf, iface);
      if (containsAny(accepted, samples, namedSpaces)) {
        return "accepted";
      }
      IpSpace exits = lookupIfaceSpace(fa.getExitsNetwork(), node, vrf, iface);
      if (containsAny(exits, samples, namedSpaces)) {
        return "forwarded";
      }
      IpSpace insuff = lookupIfaceSpace(fa.getInsufficientInfo(), node, vrf, iface);
      if (containsAny(insuff, samples, namedSpaces)) {
        return "insufficient_info";
      }
      IpSpace unreach = lookupIfaceSpace(fa.getNeighborUnreachable(), node, vrf, iface);
      if (containsAny(unreach, samples, namedSpaces)) {
        return "neighbor_unreachable";
      }
    }
    IpSpace nullRouted = lookupVrfSpace(fa.getNullRoutedIps(), node, vrf);
    if (containsAny(nullRouted, samples, namedSpaces)) {
      return "null_routed";
    }
    IpSpace routable = lookupVrfSpace(fa.getRoutableIps(), node, vrf);
    if (routable != null && !containsAny(routable, samples, namedSpaces)) {
      return "no_route";
    }
    return iface == null ? "unknown" : "forwarded";
  }

  @Nullable
  private static IpSpace lookupIfaceSpace(
      Map<String, Map<String, Map<String, IpSpace>>> table, String node, String vrf, String iface) {
    Map<String, Map<String, IpSpace>> byVrf = table.get(node);
    if (byVrf == null) {
      return null;
    }
    Map<String, IpSpace> byIface = byVrf.get(vrf);
    return byIface == null ? null : byIface.get(iface);
  }

  @Nullable
  private static IpSpace lookupVrfSpace(
      Map<String, Map<String, IpSpace>> table, String node, String vrf) {
    Map<String, IpSpace> byVrf = table.get(node);
    return byVrf == null ? null : byVrf.get(vrf);
  }

  private static boolean deniesAll(
      Interface port,
      @Nullable IpAccessList acl,
      Ip source,
      Prefix prefix,
      List<Ip> fallbackSamples,
      Map<Ip, Set<String>> ipOwners) {
    if (acl == null) {
      return false;
    }
    Configuration config = port.getOwner();
    List<Ip> probes = collectPrefixAclProbes(prefix, acl, config.getIpSpaces(), ipOwners);
    if (probes.isEmpty()) {
      probes = fallbackSamples;
    }
    for (Ip dst : probes) {
      Flow flow =
          Flow.builder()
              .setIngressNode(config.getHostname())
              .setIngressInterface(port.getName())
              .setSrcIp(source)
              .setDstIp(dst)
              .build();
      if (acl.filter(flow, port.getName(), config.getIpAccessLists(), config.getIpSpaces())
              .getAction()
          == LineAction.PERMIT) {
        return false;
      }
    }
    return true;
  }

  @Nullable
  private static String filterAction(
      Configuration config,
      @Nullable String iface,
      @Nullable Ip nextHopIp,
      Prefix prefix,
      List<Ip> samples,
      Map<String, Configuration> configs,
      Topology l3,
      Map<Ip, Set<String>> ipOwners) {
    if (iface == null) {
      return null;
    }
    Interface output = config.getAllInterfaces().get(iface);
    if (output == null) {
      return null;
    }
    Ip source = output.getConcreteAddress() == null ? Ip.ZERO : output.getConcreteAddress().getIp();
    if (deniesAll(output, output.getOutgoingFilter(), source, prefix, samples, ipOwners)) {
      return "forwarded_blocked_outgoing_filter";
    }
    Set<NodeInterfacePair> allPeers =
        l3.getNeighbors(NodeInterfacePair.of(config.getHostname(), iface));
    Set<NodeInterfacePair> selectedPeers = allPeers;
    if (nextHopIp != null && !Ip.AUTO.equals(nextHopIp)) {
      Set<NodeInterfacePair> ipMatched = new LinkedHashSet<>();
      for (NodeInterfacePair peer : allPeers) {
        if (interfaceOwnsIp(configs.get(peer.getHostname()), peer.getInterface(), nextHopIp)) {
          ipMatched.add(peer);
        }
      }
      if (!ipMatched.isEmpty()) {
        selectedPeers = ipMatched;
      }
    }
    for (NodeInterfacePair peer : selectedPeers) {
      Configuration remote = configs.get(peer.getHostname());
      Interface input = remote == null ? null : remote.getAllInterfaces().get(peer.getInterface());
      if (input == null
          || !deniesAll(input, input.getIncomingFilter(), source, prefix, samples, ipOwners)) {
        return null;
      }
    }
    return selectedPeers.isEmpty() ? null : "forwarded_blocked_incoming_filter";
  }

  private static boolean interfaceOwnsIp(
      @Nullable Configuration cfg, String ifaceName, Ip targetIp) {
    if (cfg == null) {
      return false;
    }
    Interface iface = cfg.getAllInterfaces().get(ifaceName);
    return iface != null && iface.getActive() && hasConcreteIp(iface, targetIp);
  }

  private static boolean hasConcreteIp(Interface iface, Ip targetIp) {
    for (org.batfish.datamodel.ConcreteInterfaceAddress addr : iface.getAllConcreteAddresses()) {
      if (targetIp.equals(addr.getIp())) {
        return true;
      }
    }
    return false;
  }
}
