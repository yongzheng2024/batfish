package org.batfish.minesweeper.smt;

import com.microsoft.z3.BitVecExpr;
import com.microsoft.z3.BoolExpr;
import com.microsoft.z3.Context;
import java.util.List;

/**
 * One named community-list over the existing graph's community BitVec universe. The input is the
 * whole current community set, not prefix, peer, or a selected community bit. Empty sets never
 * match under the native list semantics. Other outputs are a behavioral abstraction; realization by
 * concrete ordered list entries must still be checked separately.
 */
final class ProgrammableCommunitySet extends ProgrammablePredicate {
  ProgrammableCommunitySet(Encoder encoder, String name) {
    super(encoder, name);
  }

  ProgrammableCommunitySet(Encoder encoder, String name, boolean fresh) {
    super(encoder, name, fresh);
  }

  @Override
  List<BoolExpr> consistencyConstraints(Context ctx) {
    List<BoolExpr> constraints = super.consistencyConstraints(ctx);
    for (Evaluation evaluation : getEvaluations()) {
      BitVecExpr input = (BitVecExpr) evaluation.getInput();
      constraints.add(
          ctx.mkImplies(
              ctx.mkAnd(getEnabled(), ctx.mkEq(input, ctx.mkBV(0, input.getSortSize()))),
              ctx.mkNot(evaluation.getMatches())));
    }
    return constraints;
  }
}
