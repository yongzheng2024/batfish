package org.batfish.minesweeper.smt;

import com.google.common.collect.ImmutableList;
import com.microsoft.z3.BoolExpr;
import com.microsoft.z3.Context;
import com.microsoft.z3.Expr;
import com.microsoft.z3.IntExpr;
import java.util.ArrayList;
import java.util.List;
import javax.annotation.Nullable;

/**
 * One reserved route-policy object with finite calls in a symbolic destination slice.
 *
 * <p>The allowed observation family is canonical prefix/length, modeled AS-path length, MED, local
 * preference and current community set. Peer identity, invocation guards and receiver-local
 * administrative distance are not policy inputs. This bounded abstraction is not a claim that every
 * native policy matcher is expressible. Cross-context implementation consistency and concrete
 * configuration realization remain obligations of the contract/candidate checker. Sharing across
 * import and export directions is rejected until their different postprocessing is separated from
 * the shared policy-result boundary.
 */
final class ProgrammableRoutingPolicy {
  private final List<ModuleInvocation> _calls = new ArrayList<>();

  void addCall(ModuleInvocation call) {
    if (call.getProgrammable() == null) {
      throw new IllegalArgumentException("A fresh policy requires a programmable invocation");
    }
    if (!_calls.isEmpty() && _calls.get(0).getDirection() != call.getDirection()) {
      throw new IllegalArgumentException(
          "A shared fresh policy currently requires one import/export direction");
    }
    _calls.add(call);
  }

  List<ModuleInvocation> getCalls() {
    return ImmutableList.copyOf(_calls);
  }

  /** Borrow expressions; do not allocate per-call route copies or uninterpreted functions. */
  private static Expr canonicalPrefix(Context ctx, RouteInterface route) {
    return ctx.mkBVAND(
        route.getDestinationIp(),
        ctx.mkBVSHL(
            ctx.mkBV(-1, 32),
            ctx.mkBVSub(ctx.mkBV(32, 32), ctx.mkInt2BV(32, (IntExpr) route.getPrefixLength()))));
  }

  private static void equalField(
      Context ctx, List<BoolExpr> equalities, @Nullable Expr left, @Nullable Expr right) {
    if ((left == null) != (right == null)
        || (left != null && !left.getSort().equals(right.getSort()))) {
      throw new IllegalArgumentException("Shared policy calls have incompatible route schemas");
    }
    if (left != null) {
      equalities.add(ctx.mkEq(left, right));
    }
  }

  private static BoolExpr sameAttributes(Context ctx, RouteInterface a, RouteInterface b) {
    List<BoolExpr> equalities = new ArrayList<>();
    equalField(ctx, equalities, a.getPrefixLength(), b.getPrefixLength());
    equalField(ctx, equalities, a.getMetric(), b.getMetric());
    equalField(ctx, equalities, a.getMed(), b.getMed());
    equalField(ctx, equalities, a.getLocalPref(), b.getLocalPref());
    equalField(ctx, equalities, a.getCommunities(), b.getCommunities());
    return ctx.mkAnd(equalities.toArray(new BoolExpr[0]));
  }

  List<BoolExpr> consistencyConstraints(Context ctx) {
    List<BoolExpr> result = new ArrayList<>();
    for (int i = 0; i < _calls.size(); i++) {
      ModuleInvocation a = _calls.get(i);
      RouteInterface inA = a.getEncoding().getPolicyInput();
      for (int j = 0; j < i; j++) {
        ModuleInvocation b = _calls.get(j);
        RouteInterface inB = b.getEncoding().getPolicyInput();
        BoolExpr sameInput =
            ctx.mkAnd(
                ctx.mkEq(canonicalPrefix(ctx, inA), canonicalPrefix(ctx, inB)),
                sameAttributes(ctx, inA, inB));
        BoolExpr sameOutput =
            ctx.mkAnd(
                ctx.mkEq(a.getOutput().getPermitted(), b.getOutput().getPermitted()),
                ctx.mkImplies(
                    a.getOutput().getPermitted(),
                    sameAttributes(ctx, a.getOutput(), b.getOutput())));
        result.add(
            ctx.mkImplies(
                ctx.mkAnd(
                    a.getProgrammable().getEnabled(),
                    b.getProgrammable().getEnabled(),
                    a.getInvoked(),
                    b.getInvoked(),
                    sameInput),
                sameOutput));
      }
    }
    return result;
  }
}
