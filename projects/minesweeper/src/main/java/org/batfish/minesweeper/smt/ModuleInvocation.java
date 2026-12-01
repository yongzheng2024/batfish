package org.batfish.minesweeper.smt;

import static java.util.Objects.requireNonNull;

import com.google.common.collect.ImmutableList;
import com.microsoft.z3.BoolExpr;
import com.microsoft.z3.Context;
import java.util.List;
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
  @Nullable private final ProgrammableTransfer _programmable;

  ModuleInvocation(
      GraphEdge edge,
      Direction direction,
      @Nullable String policyName,
      RouteInterface input,
      RouteInterface output,
      BoolExpr invoked,
      TransferEncoding encoding) {
    this(edge, direction, policyName, input, output, invoked, encoding, null);
  }

  ModuleInvocation(
      GraphEdge edge,
      Direction direction,
      @Nullable String policyName,
      RouteInterface input,
      RouteInterface output,
      BoolExpr invoked,
      TransferEncoding encoding,
      @Nullable ProgrammableTransfer programmable) {
    _edge = requireNonNull(edge);
    _direction = requireNonNull(direction);
    _policyName = policyName;
    _input = requireNonNull(input);
    _output = requireNonNull(output);
    _invoked = requireNonNull(invoked);
    _encoding = requireNonNull(encoding);
    _programmable = programmable;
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
    return _programmable == null ? _invoked : _programmable.getInvoked();
  }

  /** Native expression defining the invocation coordinate in programmable mode. */
  BoolExpr getInvocationCondition() {
    return _invoked;
  }

  TransferEncoding getEncoding() {
    return _encoding;
  }

  @Nullable
  ProgrammableTransfer getProgrammable() {
    return _programmable;
  }

  /** Invocation definition and symbolic behavior; native route domains remain unchanged. */
  List<BoolExpr> getSideConstraints(Context ctx) {
    return _programmable == null
        ? ImmutableList.of()
        : _programmable.getSideConstraints(ctx, _invoked);
  }

  /** Auxiliary definitions and side constraints must also be emitted with their guards. */
  BoolExpr guard(Context ctx) {
    BoolExpr nativeCall =
        (BoolExpr) ctx.mkITE(_invoked, _encoding.getRelation(), ctx.mkNot(_output.getPermitted()));
    return _programmable == null
        ? nativeCall
        : ctx.mkImplies(ctx.mkNot(_programmable.getEnabled()), nativeCall);
  }
}
