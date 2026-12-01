package org.batfish.minesweeper.smt;

import com.microsoft.z3.BitVecExpr;
import com.microsoft.z3.BoolExpr;
import com.microsoft.z3.Context;
import com.microsoft.z3.Expr;
import java.util.Map;

/**
 * BGP attributes needed for iBGP propagation. NEXT_HOP, ORIGINATOR_ID and the received-from
 * relationship have different lifetimes; in particular a reflected route retains its next hop while
 * its received-from-client flag is determined anew at each receiver.
 *
 * <p>Cluster membership is a bit set over the encoder's configured cluster IDs, matching the set
 * representation in Batfish's BgpRoute. These attributes are not additional path ranking criteria.
 * The existing configurable Minesweeper ranking is retained; this does not implement all of
 * Batfish's BGP tie breakers (for example, cluster-list length).
 *
 * <p>NEXT_HOP is an IPv4 address. Resolution uses the default-VRF IS-IS/OSPF/static/connected
 * slices; recursive resolution through BGP, other VRFs, and non-IP next-hop types are outside this
 * model.
 */
final class SymbolicBgpState {
  private BitVecExpr _nextHop;
  private final BitVecExpr _originator;
  private final BitVecExpr _clusters;
  private final BoolExpr _receivedFromClient;

  SymbolicBgpState(Context ctx, String name, int clusterWidth, Map<String, Expr> variables) {
    _nextHop = ctx.mkBVConst(name + "_nextHop", 32);
    _originator = ctx.mkBVConst(name + "_originator", 32);
    _clusters = ctx.mkBVConst(name + "_clusters", clusterWidth);
    _receivedFromClient = ctx.mkBoolConst(name + "_receivedFromClient");
    for (Expr expr : new Expr[] {_nextHop, _originator, _clusters, _receivedFromClient}) {
      variables.put(expr.toString(), expr);
    }
  }

  SymbolicBgpState(SymbolicBgpState other) {
    _nextHop = other._nextHop;
    _originator = other._originator;
    _clusters = other._clusters;
    _receivedFromClient = other._receivedFromClient;
  }

  BitVecExpr getNextHop() {
    return _nextHop;
  }

  void setNextHop(BitVecExpr nextHop) {
    _nextHop = nextHop;
  }

  BitVecExpr getOriginator() {
    return _originator;
  }

  BitVecExpr getClusters() {
    return _clusters;
  }

  BoolExpr getReceivedFromClient() {
    return _receivedFromClient;
  }

  BoolExpr equalTo(Context ctx, SymbolicBgpState other) {
    return ctx.mkAnd(
        ctx.mkEq(_nextHop, other._nextHop),
        ctx.mkEq(_originator, other._originator),
        ctx.mkEq(_clusters, other._clusters),
        ctx.mkEq(_receivedFromClient, other._receivedFromClient));
  }

  BoolExpr isDefault(Context ctx) {
    return ctx.mkAnd(
        ctx.mkEq(_nextHop, ctx.mkBV(0, 32)),
        ctx.mkEq(_originator, ctx.mkBV(0, 32)),
        ctx.mkEq(_clusters, ctx.mkBV(0, _clusters.getSortSize())),
        ctx.mkNot(_receivedFromClient));
  }

  /** The iBGP reflection gate from BgpProtocolHelper.transformBgpRoutePreExport. */
  static BoolExpr canExport(Context ctx, BoolExpr internal, BoolExpr fromClient, boolean toClient) {
    return ctx.mkOr(ctx.mkNot(internal), fromClient, ctx.mkBool(toClient));
  }
}
