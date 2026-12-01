package org.batfish.minesweeper.smt;

import com.google.common.collect.ImmutableList;
import com.microsoft.z3.BoolExpr;
import com.microsoft.z3.Context;
import com.microsoft.z3.IntExpr;
import java.util.HashSet;
import java.util.List;

/** One bounded source-level reference choice, shared by every evaluation of that reference. */
final class ProgrammableReference {
  private final BoolExpr _enabled;
  private final IntExpr _choice;
  private final List<String> _candidates;
  private final boolean _hasFresh;
  private int _calls;

  ProgrammableReference(Encoder encoder, String name, List<String> candidates, boolean hasFresh) {
    if (candidates.size() < 2 || new HashSet<>(candidates).size() != candidates.size()) {
      throw new IllegalArgumentException(
          "A reference needs distinct bounded candidates, native first");
    }
    _candidates = ImmutableList.copyOf(candidates);
    _hasFresh = hasFresh;
    Context ctx = encoder.getCtx();
    _enabled = ctx.mkBoolConst(name + "_enabled");
    _choice = ctx.mkIntConst(name + "_choice");
    if (encoder.getAllVariables().containsKey(_choice.toString())
        || encoder.getAllVariables().containsKey(_enabled.toString())) {
      throw new IllegalArgumentException("Duplicate reference identity: " + name);
    }
    encoder.registerProgrammableEnable(_enabled);
    encoder.getAllVariables().put(_choice.toString(), _choice);
  }

  BoolExpr getEnabled() {
    return _enabled;
  }

  IntExpr getChoice() {
    return _choice;
  }

  List<String> getCandidates() {
    return _candidates;
  }

  boolean hasFresh() {
    return _hasFresh;
  }

  int getCalls() {
    return _calls;
  }

  List<BoolExpr> constraints(Context ctx) {
    return ImmutableList.of(
        ctx.mkGe(_choice, ctx.mkInt(0)),
        ctx.mkLt(_choice, ctx.mkInt(_candidates.size())),
        ctx.mkImplies(ctx.mkNot(_enabled), ctx.mkEq(_choice, ctx.mkInt(0))));
  }

  /** No new result variable: choose among the existing object evaluation expressions. */
  BoolExpr select(Context ctx, List<BoolExpr> results) {
    if (results.size() != _candidates.size()) {
      throw new IllegalArgumentException("Reference candidate/result count mismatch");
    }
    _calls++;
    BoolExpr value = results.get(results.size() - 1);
    for (int i = results.size() - 2; i >= 0; i--) {
      value = (BoolExpr) ctx.mkITE(ctx.mkEq(_choice, ctx.mkInt(i)), results.get(i), value);
    }
    return value;
  }
}
