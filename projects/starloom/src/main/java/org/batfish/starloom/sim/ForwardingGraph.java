package org.batfish.starloom.sim;

import com.google.common.collect.ImmutableSet;
import java.util.ArrayDeque;
import java.util.Collections;
import java.util.HashMap;
import java.util.HashSet;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.Map;
import java.util.Objects;
import java.util.Queue;
import java.util.Set;
import javax.annotation.Nonnull;
import javax.annotation.Nullable;
import org.batfish.datamodel.Prefix;
import org.batfish.starloom.model.SpecPredicate;

/**
 * Per-prefix Cornetto forwarding graph G_P and exact evaluator for the four forwarding predicates:
 * reachability, isolation, waypointing, and load_balancing.
 */
public final class ForwardingGraph {

  public static final class Edge {
    @Nonnull private final String _src;
    @Nonnull private final String _dst;
    @Nonnull private final String _action;
    @Nullable private final String _nextHopInterface;
    @Nullable private final String _nextHopIp;

    public Edge(
        @Nonnull String src,
        @Nonnull String dst,
        @Nonnull String action,
        @Nullable String nextHopInterface,
        @Nullable String nextHopIp) {
      _src = src;
      _dst = dst;
      _action = action;
      _nextHopInterface = nextHopInterface;
      _nextHopIp = nextHopIp;
    }

    @Nonnull
    public String getSrc() {
      return _src;
    }

    @Nonnull
    public String getDst() {
      return _dst;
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
    public String getNextHopIp() {
      return _nextHopIp;
    }

    @Override
    public boolean equals(Object o) {
      if (this == o) {
        return true;
      }
      if (!(o instanceof Edge)) {
        return false;
      }
      Edge edge = (Edge) o;
      return _src.equals(edge._src)
          && _dst.equals(edge._dst)
          && _action.equals(edge._action)
          && Objects.equals(_nextHopInterface, edge._nextHopInterface)
          && Objects.equals(_nextHopIp, edge._nextHopIp);
    }

    @Override
    public int hashCode() {
      return Objects.hash(_src, _dst, _action, _nextHopInterface, _nextHopIp);
    }
  }

  @Nonnull private final Prefix _prefix;
  @Nonnull private final String _sinkNode;
  @Nonnull private final Set<Edge> _edges;
  @Nonnull private final Map<String, Set<String>> _deviceAdj;
  @Nonnull private final Map<String, Set<String>> _forwardedTargets;
  @Nonnull private final Set<String> _deviceNodesInGraph;
  @Nonnull private final Set<String> _reachableToSink;

  public ForwardingGraph(@Nonnull Prefix prefix, @Nonnull Set<Edge> edges) {
    _prefix = prefix;
    _sinkNode = "prefix:" + prefix;
    _edges = ImmutableSet.copyOf(edges);

    Map<String, Set<String>> adj = new LinkedHashMap<>();
    Map<String, Set<String>> rev = new HashMap<>();
    Map<String, Set<String>> forwarded = new HashMap<>();
    Set<String> devices = new LinkedHashSet<>();

    adj.put(_sinkNode, new LinkedHashSet<>());
    rev.put(_sinkNode, new LinkedHashSet<>());

    for (Edge e : _edges) {
      boolean srcOk = isDeviceNode(e.getSrc()) || isSink(e.getSrc());
      boolean dstOk = isDeviceNode(e.getDst()) || isSink(e.getDst());
      if (!srcOk || !dstOk) {
        continue;
      }
      adj.computeIfAbsent(e.getSrc(), k -> new LinkedHashSet<>()).add(e.getDst());
      rev.computeIfAbsent(e.getDst(), k -> new LinkedHashSet<>()).add(e.getSrc());
      if (isDeviceNode(e.getSrc())) {
        devices.add(e.getSrc());
      }
      if (isDeviceNode(e.getDst())) {
        devices.add(e.getDst());
      }
      if ("forwarded".equalsIgnoreCase(e.getAction()) && isDeviceNode(e.getSrc())) {
        forwarded.computeIfAbsent(e.getSrc(), k -> new LinkedHashSet<>()).add(e.getDst());
      }
    }

    _deviceAdj = adj;
    _forwardedTargets = forwarded;
    _deviceNodesInGraph = ImmutableSet.copyOf(devices);

    // Reverse BFS from synthetic prefix sink
    Set<String> reach = new HashSet<>();
    Queue<String> queue = new ArrayDeque<>();
    reach.add(_sinkNode);
    queue.add(_sinkNode);
    while (!queue.isEmpty()) {
      String cur = queue.poll();
      for (String prev : rev.getOrDefault(cur, Collections.emptySet())) {
        if (reach.add(prev)) {
          queue.add(prev);
        }
      }
    }
    reach.remove(_sinkNode);
    _reachableToSink = ImmutableSet.copyOf(reach);
  }

  public boolean isSink(String node) {
    return _sinkNode.equals(node);
  }

  public static boolean isDeviceNode(String node) {
    return !(node.startsWith("prefix:")
        || node.startsWith("terminal:")
        || node.startsWith("interface:")
        || node.startsWith("next-hop:")
        || node.startsWith("unknown-"));
  }

  @Nonnull
  public Prefix getPrefix() {
    return _prefix;
  }

  @Nonnull
  public String getSinkNode() {
    return _sinkNode;
  }

  @Nonnull
  public Set<Edge> getEdges() {
    return _edges;
  }

  @Nonnull
  public Set<String> getReachableNodes() {
    return _reachableToSink;
  }

  @Nonnull
  public Set<String> getForwardedTargets(String device) {
    return Collections.unmodifiableSet(
        _forwardedTargets.getOrDefault(device, Collections.emptySet()));
  }

  @Nonnull
  public Set<String> getOutgoingTargets(String device) {
    return Collections.unmodifiableSet(_deviceAdj.getOrDefault(device, Collections.emptySet()));
  }

  /**
   * Evaluates a forwarding predicate against this per-prefix forwarding graph.
   *
   * <p>Predicate semantics:
   *
   * <ul>
   *   <li>{@code reachability(node, P)}: {@code node} has a directed path to {@code prefix:P}.
   *   <li>{@code isolation(node, P)}: {@code node} is a known device and has no directed path to
   *       {@code prefix:P}.
   *   <li>{@code waypointing(node, P, w)}: {@code node} reaches {@code prefix:P}, {@code node !=
   *       w}, and every directed path from {@code node} to {@code prefix:P} visits {@code w} (the
   *       accepting router may itself be {@code w}).
   *   <li>{@code load_balancing(node, P, k)}: {@code node} reaches {@code prefix:P} and has exactly
   *       {@code k} distinct {@code forwarded} outgoing targets.
   * </ul>
   */
  public boolean evaluate(SpecPredicate pred, Set<String> allKnownDevices) {
    String node = pred.getNode();
    switch (pred.getType()) {
      case REACHABILITY:
        return _reachableToSink.contains(node);

      case ISOLATION:
        return (allKnownDevices.contains(node) || _deviceNodesInGraph.contains(node))
            && !_reachableToSink.contains(node);

      case WAYPOINTING:
        {
          String waypoint = pred.getWaypoint();
          if (waypoint == null || node.equals(waypoint) || !_reachableToSink.contains(node)) {
            return false;
          }
          // True iff node CANNOT reach _sinkNode when `waypoint` is removed from the graph.
          return !canReachSinkWithout(node, waypoint);
        }

      case LOAD_BALANCING:
        {
          Integer k = pred.getNumRoutes();
          if (k == null || !_reachableToSink.contains(node)) {
            return false;
          }
          Set<String> targets = _forwardedTargets.getOrDefault(node, Collections.emptySet());
          return targets.size() == k;
        }

      default:
        throw new IllegalArgumentException("Unsupported predicate type: " + pred.getType());
    }
  }

  private boolean canReachSinkWithout(String start, String excludedWaypoint) {
    if (start.equals(excludedWaypoint)) {
      return false;
    }
    Set<String> visited = new HashSet<>();
    Queue<String> queue = new ArrayDeque<>();
    visited.add(start);
    queue.add(start);
    while (!queue.isEmpty()) {
      String cur = queue.poll();
      for (String nxt : _deviceAdj.getOrDefault(cur, Collections.emptySet())) {
        if (nxt.equals(excludedWaypoint)) {
          continue;
        }
        if (nxt.equals(_sinkNode)) {
          return true;
        }
        if (visited.add(nxt)) {
          queue.add(nxt);
        }
      }
    }
    return false;
  }
}
