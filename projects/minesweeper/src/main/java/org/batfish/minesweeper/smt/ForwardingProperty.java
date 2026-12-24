package org.batfish.minesweeper.smt;

import com.microsoft.z3.ArithExpr;
import com.microsoft.z3.BoolExpr;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.function.Function;
import javax.annotation.Nullable;
import org.batfish.minesweeper.GraphEdge;

/** Global predicates over a single packet and forwarding state in the main slice. */
final class ForwardingProperty {
  private final EncoderSlice _slice;
  private final String _prefix;
  private final Map<String, BoolExpr> _delivered = new HashMap<>();

  ForwardingProperty(EncoderSlice slice, Set<GraphEdge> destinations) {
    _slice = slice;
    _prefix = slice.getEncoder().getId() + "_GLOBAL-PROPERTY_";
    PropertyAdder adder = new PropertyAdder(slice);
    slice
        .getGraph()
        .getEdgeMap()
        .forEach((router, edges) -> _delivered.put(router, adder.delivered(edges, destinations)));
  }

  private BoolExpr variable(String name) {
    BoolExpr result = _slice.getCtx().mkBoolConst(_prefix + name);
    _slice.getAllVariables().put(result.toString(), result);
    return result;
  }

  /** Export a single Boolean slice root per source, including for constant-false predicates. */
  private Map<String, BoolExpr> define(
      String name, Set<String> sources, Function<String, BoolExpr> predicate) {
    Map<String, BoolExpr> result = new HashMap<>();
    for (String source : sources) {
      BoolExpr root = variable(name + "_" + source);
      _slice.add(_slice.mkEq(root, predicate.apply(source)));
      result.put(source, root);
    }
    return result;
  }

  /**
   * Compute the least reachability fixed point. Closure forces every predecessor of a reachable
   * node to be reachable. A strictly descending witness rules out unsupported cycles. Only one
   * witness needs to descend, so a cycle with an exit is still feasible. Avoidance masks a vertex
   * in this traversal without changing the routing state.
   */
  private Map<String, BoolExpr> reachable(@Nullable String avoid) {
    String scope = avoid == null ? "reach_" : "bypass_";
    Map<String, BoolExpr> reach = new HashMap<>();
    Map<String, ArithExpr> rank = new HashMap<>();
    for (String router : _delivered.keySet()) {
      reach.put(router, variable(scope + router));
      ArithExpr id = _slice.getCtx().mkIntConst(_prefix + "rank_" + scope + router);
      _slice.getAllVariables().put(id.toString(), id);
      rank.put(router, id);
    }
    for (Map.Entry<String, List<GraphEdge>> entry : _slice.getGraph().getEdgeMap().entrySet()) {
      String router = entry.getKey();
      BoolExpr here = reach.get(router);
      if (router.equals(avoid)) {
        _slice.add(_slice.mkNot(here));
        continue;
      }
      BoolExpr via = _delivered.get(router);
      BoolExpr witness = via;
      for (GraphEdge edge : entry.getValue()) {
        String peer = edge.getPeer();
        if (edge.isAbstract() || edge.isNullEdge() || peer == null) {
          continue;
        }
        BoolExpr step = _slice.mkAnd(_slice.getForwardsAcross().get(router, edge), reach.get(peer));
        via = _slice.mkOr(via, step);
        witness =
            _slice.mkOr(witness, _slice.mkAnd(step, _slice.mkGt(rank.get(router), rank.get(peer))));
      }
      _slice.add(_slice.mkEq(here, via));
      _slice.add(_slice.mkImplies(here, witness));
    }
    return reach;
  }

  Map<String, BoolExpr> reachability(Set<String> sources) {
    return define("reachability_new", sources, reachable(null)::get);
  }

  Map<String, BoolExpr> isolation(Set<String> sources) {
    // The exported root always means isolation. PropertyChecker applies user negation to it.
    Map<String, BoolExpr> reach = reachable(null);
    return define("isolation_new", sources, source -> _slice.mkNot(reach.get(source)));
  }

  private ArithExpr nextHopCount(String source) {
    // Cornetto counts distinct outgoing targets at a reachable source. Parallel links
    // to the same router count once. A downstream drop does not undo a local send.
    Map<String, BoolExpr> targets = new HashMap<>();
    for (GraphEdge edge : _slice.getGraph().getEdgeMap().get(source)) {
      if (!edge.isAbstract() && !edge.isNullEdge() && edge.getPeer() != null) {
        BoolExpr sent = _slice.getSymbolicDecisions().getDataForwarding().get(source, edge);
        targets.merge(edge.getPeer(), sent, _slice::mkOr);
      }
    }
    ArithExpr count = _slice.mkInt(0);
    for (BoolExpr sent : targets.values()) {
      count = _slice.getCtx().mkAdd(count, _slice.mkIf(sent, _slice.mkInt(1), _slice.mkInt(0)));
    }
    return count;
  }

  Map<String, BoolExpr> loadBalancing(Set<String> sources, int numRoutes) {
    Map<String, BoolExpr> reach = reachable(null);
    return define(
        "load_balancing_new",
        sources,
        source ->
            _slice.mkAnd(
                reach.get(source), _slice.mkEq(nextHopCount(source), _slice.mkInt(numRoutes))));
  }

  Map<String, BoolExpr> waypointing(Set<String> sources, String waypoint) {
    if (!_delivered.containsKey(waypoint)) {
      throw new IllegalArgumentException("Unknown waypoint router: " + waypoint);
    }
    Map<String, BoolExpr> reach = reachable(null);
    Map<String, BoolExpr> bypass = reachable(waypoint);
    return define(
        "waypointing_new",
        sources,
        source ->
            source.equals(waypoint)
                ? _slice.mkFalse()
                : _slice.mkAnd(reach.get(source), _slice.mkNot(bypass.get(source))));
  }
}
