package org.batfish.starloom.reactive;

import static java.util.Objects.requireNonNull;

import com.google.common.collect.ImmutableList;
import java.util.ArrayList;
import java.util.Collections;
import java.util.HashSet;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Locale;
import java.util.Map;
import java.util.Set;
import javax.annotation.Nonnull;
import javax.annotation.Nullable;
import org.batfish.datamodel.AbstractRoute;
import org.batfish.datamodel.Bgpv4Route;
import org.batfish.datamodel.ConcreteInterfaceAddress;
import org.batfish.datamodel.Configuration;
import org.batfish.datamodel.Edge;
import org.batfish.datamodel.Interface;
import org.batfish.datamodel.Ip;
import org.batfish.datamodel.Prefix;
import org.batfish.datamodel.RoutingProtocol;
import org.batfish.datamodel.Vrf;
import org.batfish.starloom.model.NetworkIntent;
import org.batfish.starloom.model.ReactiveMessage.Option;
import org.batfish.starloom.model.ReactiveMessage.RouteProfile;
import org.batfish.starloom.model.StarLoomEdit;
import org.batfish.starloom.sim.BatfishSimulationAdapter.SimulationSnapshot;
import org.batfish.starloom.sim.ForwardingGraph;
import org.batfish.starloom.sim.PolicySliceInspector;

/**
 * Shared read-only analysis context over a single converged {@link SimulationSnapshot}, passed to
 * every pluggable {@link ReactiveRepairContributor} during Step 3b reactive slice analysis.
 */
public final class ReactiveContext {

  /**
   * Controls whether Pillar 1 emits full concrete CLI edit micro-variants ({@link #CONCRETE_CLI})
   * or canonical protocol-level behavioral actions ({@link #ABSTRACT_BEHAVIORAL}, used by default
   * Path B {@code SELECTIVE_SYMBOLIC} -&gt; SpecLoom synthesis).
   */
  public enum ReactiveMode {
    CONCRETE_CLI,
    ABSTRACT_BEHAVIORAL
  }

  /** Cached untainted root-level options for one specialized goal along with required hop depth. */
  public static final class RootGoalCacheEntry {
    @Nonnull private final ImmutableList<Option> _options;
    private final int _requiredHopDepth;

    RootGoalCacheEntry(List<Option> options, int requiredHopDepth) {
      _options = ImmutableList.copyOf(options);
      _requiredHopDepth = requiredHopDepth;
    }

    @Nonnull
    public List<Option> getOptions() {
      return _options;
    }

    public int getRequiredHopDepth() {
      return _requiredHopDepth;
    }
  }

  @Nonnull private final SimulationSnapshot _snapshot;
  @Nonnull private final PolicySliceInspector _inspector;
  @Nonnull private final ConstraintEvaluator _evaluator;
  @Nonnull private final ImmutableList<NetworkIntent> _intactIntents;
  @Nonnull private final ReactiveMode _mode;
  @Nonnull private final Map<String, RootGoalCacheEntry> _rootGoalOptionCache;
  private int _trialSeq;

  public ReactiveContext(
      @Nonnull SimulationSnapshot snapshot,
      @Nonnull PolicySliceInspector inspector,
      @Nonnull List<NetworkIntent> intactIntents) {
    this(snapshot, inspector, intactIntents, ReactiveMode.CONCRETE_CLI);
  }

  public ReactiveContext(
      @Nonnull SimulationSnapshot snapshot,
      @Nonnull PolicySliceInspector inspector,
      @Nonnull List<NetworkIntent> intactIntents,
      @Nonnull ReactiveMode mode) {
    _snapshot = requireNonNull(snapshot, "snapshot");
    _inspector = requireNonNull(inspector, "inspector");
    _evaluator = new ConstraintEvaluator(snapshot);
    _intactIntents = ImmutableList.copyOf(requireNonNull(intactIntents, "intactIntents"));
    _mode = requireNonNull(mode, "mode");
    _rootGoalOptionCache = new LinkedHashMap<>();
  }

  @Nullable
  public RootGoalCacheEntry getRootGoalEntry(@Nonnull String key) {
    return _rootGoalOptionCache.get(key);
  }

  public void putRootGoalEntry(
      @Nonnull String key, @Nonnull List<Option> options, int requiredHopDepth) {
    _rootGoalOptionCache.put(key, new RootGoalCacheEntry(options, requiredHopDepth));
  }

  @Nonnull
  public ReactiveMode getMode() {
    return _mode;
  }

  public boolean isAbstractBehavioral() {
    return _mode == ReactiveMode.ABSTRACT_BEHAVIORAL;
  }

  @Nonnull
  public SimulationSnapshot getSnapshot() {
    return _snapshot;
  }

  @Nonnull
  public PolicySliceInspector getInspector() {
    return _inspector;
  }

  @Nonnull
  public ConstraintEvaluator getEvaluator() {
    return _evaluator;
  }

  @Nonnull
  public List<NetworkIntent> getIntactIntents() {
    return _intactIntents;
  }

  @Nonnull
  public String nextTrialId(@Nonnull String prefix) {
    _trialSeq++;
    return prefix + "_" + _trialSeq;
  }

  /**
   * Registers an option deduplicated by its normalized edits and symbolic assumptions. In {@link
   * ReactiveMode#ABSTRACT_BEHAVIORAL} mode, maintains an assumption antichain per edit bundle: an
   * incoming option is dropped only when an already-recorded option for the exact same bundle has
   * equal or strictly weaker (subset) assumptions, while incompatible/alternative proofs survive
   * for conjunctive composition.
   */
  public void recordOption(@Nonnull Map<String, Option> outOptions, @Nonnull Option option) {
    String bundleKey = StarLoomEdit.bundleKey(option.getEdits());
    String exactKey = bundleKey + "||" + option.getAssume();
    if (_mode != ReactiveMode.ABSTRACT_BEHAVIORAL) {
      outOptions.putIfAbsent(exactKey, option);
      return;
    }
    if (outOptions.containsKey(exactKey)) {
      return;
    }
    String prefix = bundleKey + "||";
    List<String> subsumedKeys = new ArrayList<>();
    for (Map.Entry<String, Option> entry : outOptions.entrySet()) {
      if (!entry.getKey().startsWith(prefix)) {
        continue;
      }
      Option existing = entry.getValue();
      if (option.getAssume().containsAll(existing.getAssume())) {
        // Existing option has equal or strictly weaker assumptions on the identical edit bundle.
        return;
      }
      if (existing.getAssume().containsAll(option.getAssume())) {
        subsumedKeys.add(entry.getKey());
      }
    }
    for (String k : subsumedKeys) {
      outOptions.remove(k);
    }
    outOptions.put(exactKey, option);
  }

  public boolean hasBgpProcess(@Nonnull String device, @Nonnull String vrf) {
    Configuration cfg = _snapshot.getConfigurations().get(device);
    if (cfg == null) {
      return false;
    }
    Vrf v = cfg.getVrfs().get(vrf);
    return v != null && v.getBgpProcess() != null;
  }

  public boolean hasIntactReachabilityOn(
      @Nonnull String device, @Nonnull String vrf, @Nonnull Prefix prefix) {
    for (NetworkIntent intact : _intactIntents) {
      if (device.equals(intact.getDevice())
          && vrf.equals(intact.getVrf())
          && intact.getTarget().contains(prefix)
          && ("reachability".equals(intact.getCategory())
              || "waypointing".equals(intact.getCategory())
              || "load_balancing".equals(intact.getCategory()))) {
        return true;
      }
    }
    return false;
  }

  /**
   * Returns {@code true} iff every forwarding path from {@code peer} to the sink visits {@code w}.
   */
  public boolean peerReachesViaWaypoint(
      @Nonnull ForwardingGraph graph, @Nonnull String peer, @Nonnull String waypoint) {
    if (peer.equals(waypoint)) {
      return graph.getReachableNodes().contains(peer);
    }
    if (!graph.getReachableNodes().contains(peer)) {
      return false;
    }
    Set<String> visited = new HashSet<>();
    List<String> queue = new ArrayList<>();
    queue.add(peer);
    visited.add(peer);
    for (int i = 0; i < queue.size(); i++) {
      String cur = queue.get(i);
      if (cur.equals(waypoint)) {
        continue;
      }
      for (ForwardingGraph.Edge edge : graph.getEdges()) {
        if (!edge.getSrc().equals(cur)) {
          continue;
        }
        if ("accepted".equalsIgnoreCase(edge.getAction())) {
          return false;
        }
        if ("forwarded".equalsIgnoreCase(edge.getAction())
            && !edge.getDst().equals(waypoint)
            && visited.add(edge.getDst())) {
          queue.add(edge.getDst());
        }
      }
    }
    return true;
  }

  @Nullable
  public Ip findNeighborLinkIp(
      @Nonnull String device, @Nonnull String neighbor, @Nonnull String vrf) {
    Configuration devCfg = _snapshot.getConfigurations().get(device);
    Configuration nbrCfg = _snapshot.getConfigurations().get(neighbor);
    if (devCfg == null || nbrCfg == null) {
      return null;
    }
    for (Edge e : _snapshot.getLayer3Topology().getEdges()) {
      if (device.equals(e.getNode1()) && neighbor.equals(e.getNode2())) {
        Interface local = devCfg.getAllInterfaces(vrf).get(e.getInt1());
        Interface remote = nbrCfg.getAllInterfaces().get(e.getInt2());
        if (local != null && remote != null) {
          ConcreteInterfaceAddress addr = remote.getConcreteAddress();
          if (addr != null) {
            return addr.getIp();
          }
        }
      }
    }
    return null;
  }

  @Nullable
  public String findSingleL3Peer(@Nonnull String device, @Nonnull String ifaceName) {
    for (Edge e : _snapshot.getLayer3Topology().getEdges()) {
      if (device.equals(e.getNode1()) && ifaceName.equals(e.getInt1())) {
        return e.getNode2();
      }
    }
    return null;
  }

  @Nullable
  public String findRemoteL3Interface(@Nonnull String device, @Nonnull String ifaceName) {
    for (Edge e : _snapshot.getLayer3Topology().getEdges()) {
      if (device.equals(e.getNode1()) && ifaceName.equals(e.getInt1())) {
        return e.getInt2();
      }
    }
    return null;
  }

  public long readPeerRibMetric(@Nonnull String peer, @Nonnull String vrf, @Nonnull Prefix prefix) {
    long best = Long.MAX_VALUE;
    for (AbstractRoute r : _snapshot.getMainRibRoutes(peer, vrf)) {
      if (prefix.equals(r.getNetwork())) {
        best = Math.min(best, r.getMetric());
      }
    }
    return best == Long.MAX_VALUE ? 0L : best;
  }

  @Nonnull
  public static RouteProfile toRouteProfile(@Nonnull Bgpv4Route r) {
    return new RouteProfile(
        true,
        r.getProtocol(),
        (long) r.getAsPath().length(),
        r.getLocalPreference(),
        r.getMetric(),
        r.getMetric(),
        (long) r.getAdministrativeCost(),
        r.getTag(),
        r.getStandardCommunities(),
        r.getNextHopIp(),
        r.getProtocol() == RoutingProtocol.IBGP,
        r.getProtocol().protocolName());
  }

  @Nonnull
  public static String objectId(
      @Nonnull String device, @Nonnull String kind, @Nonnull String name) {
    return device + "|" + kind + "|" + name;
  }

  @Nonnull
  public static Set<String> collectEditObjectIds(@Nonnull List<StarLoomEdit> edits) {
    Set<String> ids = new LinkedHashSet<>();
    for (StarLoomEdit e : edits) {
      ids.add(
          objectId(
              e.getDevice(), e.getDomain().name().toLowerCase(Locale.ROOT), e.getTargetObject()));
    }
    return ids;
  }

  @Nonnull
  public static String uniquePrefixListName(@Nonnull Configuration cfg, @Nonnull String base) {
    if (!cfg.getRouteFilterLists().containsKey(base)) {
      return base;
    }
    int idx = 1;
    while (cfg.getRouteFilterLists().containsKey(base + "_" + idx)) {
      idx++;
    }
    return base + "_" + idx;
  }

  @Nonnull
  public static String uniqueRouteMapName(@Nonnull Configuration cfg, @Nonnull String base) {
    if (!cfg.getRoutingPolicies().containsKey(base)) {
      return base;
    }
    int idx = 1;
    while (cfg.getRoutingPolicies().containsKey(base + "_" + idx)) {
      idx++;
    }
    return base + "_" + idx;
  }

  @Nonnull
  public static String uniqueAclName(@Nonnull Configuration cfg, @Nonnull String base) {
    if (!cfg.getIpAccessLists().containsKey(base)) {
      return base;
    }
    int idx = 1;
    while (cfg.getIpAccessLists().containsKey(base + "_" + idx)) {
      idx++;
    }
    return base + "_" + idx;
  }

  @Nonnull
  public static String sanitize(@Nonnull String raw) {
    return raw.replaceAll("[^A-Za-z0-9]", "_");
  }

  @Nonnull
  public static List<Set<String>> chooseSubsets(@Nonnull List<String> items, int k) {
    if (k <= 0 || k > items.size()) {
      return Collections.emptyList();
    }
    List<Set<String>> result = new ArrayList<>();
    buildSubsets(items, k, 0, new ArrayList<>(), result);
    return result;
  }

  private static void buildSubsets(
      List<String> items, int k, int idx, List<String> cur, List<Set<String>> out) {
    if (cur.size() == k) {
      out.add(new LinkedHashSet<>(cur));
      return;
    }
    for (int i = idx; i < items.size(); i++) {
      cur.add(items.get(i));
      buildSubsets(items, k, i + 1, cur, out);
      cur.remove(cur.size() - 1);
    }
  }
}
