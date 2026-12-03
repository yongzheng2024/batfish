package org.batfish.minesweeper.smt;

import static java.util.Objects.requireNonNull;

import com.microsoft.z3.BoolExpr;
import com.microsoft.z3.Context;
import javax.annotation.Nullable;
import org.batfish.minesweeper.GraphEdge;

/**
 * One encoded call to a native import/export transfer, including its protocol processing.
 *
 * <p>This identifies a call site, not a shared configuration object or a pure route-map function.
 * The policy name identifies the entry routing policy on this edge's router, which may itself call
 * other policies. Recording a call does not clone the policy or introduce shared-function
 * constraints; object identity and reference selection belong to a later layer.
 *
 * <p>Invoked describes route availability and the existing operational guard. It is not a repair
 * enable flag. If not invoked, there is no output route; if invoked, the transfer may accept or
 * reject. No assumption is made that input and output attributes have identical modeled fields.
 */
final class ModuleInvocation {
  enum Direction {
    IMPORT,
    EXPORT
  }

  private final GraphEdge _edge;
  private final Direction _direction;
  @Nullable private final String _policyName;
  private final RouteInterface _input;
  private final RouteInterface _output;
  private final BoolExpr _invoked;
  private final TransferEncoding _encoding;

  ModuleInvocation(
      GraphEdge edge,
      Direction direction,
      @Nullable String policyName,
      RouteInterface input,
      RouteInterface output,
      BoolExpr invoked,
      TransferEncoding encoding) {
    _edge = requireNonNull(edge);
    _direction = requireNonNull(direction);
    _policyName = policyName;
    _input = requireNonNull(input);
    _output = requireNonNull(output);
    _invoked = requireNonNull(invoked);
    _encoding = requireNonNull(encoding);
  }

  GraphEdge getEdge() {
    return _edge;
  }

  Direction getDirection() {
    return _direction;
  }

  @Nullable
  String getPolicyName() {
    return _policyName;
  }

  RouteInterface getInput() {
    return _input;
  }

  RouteInterface getOutput() {
    return _output;
  }

  BoolExpr getInvoked() {
    return _invoked;
  }

  TransferEncoding getEncoding() {
    return _encoding;
  }

  /** Reproduces the native guard; auxiliary definitions are emitted separately, unconditionally. */
  BoolExpr guard(Context ctx) {
    return (BoolExpr)
        ctx.mkITE(_invoked, _encoding.getRelation(), ctx.mkNot(_output.getPermitted()));
  }
}
