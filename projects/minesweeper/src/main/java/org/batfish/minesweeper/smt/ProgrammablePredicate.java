package org.batfish.minesweeper.smt;

import com.google.common.collect.ImmutableList;
import com.microsoft.z3.BoolExpr;
import com.microsoft.z3.Context;
import com.microsoft.z3.Expr;
import java.util.ArrayList;
import java.util.List;

/**
 * Scalar evaluations of one shared programmable predicate. Input expressions and native bindings
 * are supplied by the concrete block; identical inputs reuse one result. Congruence relates
 * distinct symbolic inputs without introducing uninterpreted functions or new input attributes.
 */
class ProgrammablePredicate {
  static final class Evaluation {
    private final Expr _input;
    private final BoolExpr _matches;
    private final BoolExpr _nativeMatch;

    private Evaluation(Expr input, BoolExpr matches, BoolExpr nativeMatch) {
      _input = java.util.Objects.requireNonNull(input);
      _matches = matches;
      _nativeMatch = nativeMatch;
    }

    Expr getInput() {
      return _input;
    }

    BoolExpr getMatches() {
      return _matches;
    }

    BoolExpr getNativeMatch() {
      return _nativeMatch;
    }
  }

  private final BoolExpr _enabled;
  private final List<Evaluation> _evaluations = new ArrayList<>();

  ProgrammablePredicate(Encoder encoder, String name) {
    this(encoder, name, false);
  }

  /** A reserved fresh object has no native body; it is always a shared symbolic predicate. */
  ProgrammablePredicate(Encoder encoder, String name, boolean fresh) {
    _enabled = fresh ? encoder.getCtx().mkTrue() : encoder.getCtx().mkBoolConst(name + "_enabled");
    if (!fresh) {
      encoder.registerProgrammableEnable(_enabled);
    }
  }

  BoolExpr getEnabled() {
    return _enabled;
  }

  List<Evaluation> getEvaluations() {
    return ImmutableList.copyOf(_evaluations);
  }

  Evaluation evaluate(Encoder encoder, String callSite, Expr input, BoolExpr nativeMatch) {
    for (Evaluation evaluation : _evaluations) {
      if (evaluation.getInput().equals(input)) {
        if (!evaluation.getNativeMatch().equals(nativeMatch)) {
          throw new IllegalArgumentException(
              "A shared object's native predicate changed for the same input");
        }
        return evaluation;
      }
    }
    BoolExpr matches = encoder.getCtx().mkBoolConst(callSite + "_programmable_matches");
    if (encoder.getAllVariables().containsKey(matches.toString())) {
      throw new IllegalArgumentException(
          "Distinct predicate inputs share a call-site name: " + callSite);
    }
    encoder.getAllVariables().put(matches.toString(), matches);
    Evaluation evaluation = new Evaluation(input, matches, nativeMatch);
    _evaluations.add(evaluation);
    return evaluation;
  }

  /** This definition belongs to the calling policy and follows its whole-policy enable guard. */
  BoolExpr nativeBinding(Context ctx, Evaluation evaluation) {
    return ctx.mkImplies(
        ctx.mkNot(_enabled), ctx.mkEq(evaluation.getMatches(), evaluation.getNativeMatch()));
  }

  /** Object-wide consistency; only compare evaluations of this object, never all network calls. */
  List<BoolExpr> consistencyConstraints(Context ctx) {
    List<BoolExpr> constraints = new ArrayList<>();
    for (int i = 0; i < _evaluations.size(); i++) {
      Evaluation a = _evaluations.get(i);
      for (int j = 0; j < i; j++) {
        Evaluation b = _evaluations.get(j);
        constraints.add(
            ctx.mkImplies(
                ctx.mkAnd(_enabled, ctx.mkEq(a.getInput(), b.getInput())),
                ctx.mkEq(a.getMatches(), b.getMatches())));
      }
    }
    return constraints;
  }
}
