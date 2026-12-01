package org.batfish.minesweeper.smt;

import com.google.common.collect.ImmutableList;
import com.microsoft.z3.BoolExpr;
import com.microsoft.z3.Context;
import java.util.List;

/**
 * A native/programmable switch for one eBGP import/export invocation, not a shared-object rewrite.
 * The programmable result reuses the native output attributes and their domains. This is a
 * single-call relational abstraction, not a shared function or proof of configuration
 * realizability. Multiple calls/prefixes require explicit shared-implementation consistency.
 * Community domains are unchanged.
 */
final class ProgrammableTransfer {
  private final BoolExpr _enabled;
  private final TransferEncoding _nativeEncoding;
  private final TransferEncoding _symbolicEncoding;
  private final BoolExpr _invoked;

  ProgrammableTransfer(
      BoolExpr enabled,
      BoolExpr invoked,
      TransferEncoding nativeEncoding,
      TransferEncoding symbolicEncoding) {
    _enabled = enabled;
    _nativeEncoding = nativeEncoding;
    _symbolicEncoding = symbolicEncoding;
    _invoked = invoked;
  }

  BoolExpr getEnabled() {
    return _enabled;
  }

  TransferEncoding getNativeEncoding() {
    return _nativeEncoding;
  }

  TransferEncoding getSymbolicEncoding() {
    return _symbolicEncoding;
  }

  BoolExpr getInvoked() {
    return _invoked;
  }

  /** Unguarded transfer relation, used with an explicit invocation condition by its caller. */
  BoolExpr getRelation(Context ctx) {
    return (BoolExpr)
        ctx.mkITE(_enabled, _symbolicEncoding.getRelation(), _nativeEncoding.getRelation());
  }

  /** Scalar invocation definition, no-input rule, and the accepted-output relation. */
  List<BoolExpr> getSideConstraints(Context ctx, BoolExpr invocationCondition) {
    BoolExpr permitted = _symbolicEncoding.getPolicyResult().getPermitted();
    return ImmutableList.of(
        ctx.mkEq(_invoked, invocationCondition),
        ctx.mkImplies(ctx.mkAnd(_enabled, ctx.mkNot(_invoked)), ctx.mkNot(permitted)),
        ctx.mkImplies(_enabled, _symbolicEncoding.getRelation()));
  }

  /** Keep preprocessing shared; native policy definitions belong only to native mode. */
  BoolExpr guardDefinition(Context ctx, TransferEncoding.Definition definition) {
    return definition.getPhase() == TransferEncoding.Phase.POLICY
        ? ctx.mkImplies(ctx.mkNot(_enabled), definition.getConstraint())
        : definition.getConstraint();
  }
}
