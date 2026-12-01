package org.batfish.minesweeper.smt;

import static java.util.Objects.requireNonNull;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableMap;
import com.microsoft.z3.BoolExpr;
import java.util.List;
import java.util.Map;
import javax.annotation.Nullable;

/**
 * The native transfer's expressions and constraints, before the operational invocation guard.
 *
 * <p>Protocol preprocessing and policy evaluation use SSA expressions, not necessarily separate
 * assertions or fresh boundary variables. The policy input is captured after preprocessing; the
 * policy result contains the decision and transformed attributes before output binding. These views
 * do not turn the policy into an independent unknown function.
 *
 * <p>Output bindings are conditional: they apply only when invoked, the policy accepts, and the
 * output validity check passes. They must not be asserted unconditionally. Auxiliary definitions
 * are unconditional definitions of native SSA temporaries and must accompany the relation. Config
 * parameter constraints, route domains, best-route selection and forwarding remain outside here.
 */
final class TransferEncoding {
  enum Phase {
    PROTOCOL_INPUT,
    POLICY
  }

  /** Labels refer to native record fields, not permission to modify those fields. */
  enum OutputField {
    PERMITTED,
    PREFIX_LENGTH,
    ADMIN_DISTANCE,
    MED,
    LOCAL_PREFERENCE,
    METRIC,
    ROUTER_ID,
    ORIGINATOR_ID,
    OSPF_TYPE,
    OSPF_AREA,
    COMMUNITIES,
    PROTOCOL_HISTORY,
    BGP_INTERNAL,
    IGP_METRIC
  }

  static final class Definition {
    private final Phase _phase;
    @Nullable private final String _policyScope;
    private final BoolExpr _constraint;

    Definition(Phase phase, @Nullable String policyScope, BoolExpr constraint) {
      _phase = requireNonNull(phase);
      _policyScope = policyScope;
      _constraint = requireNonNull(constraint);
    }

    Phase getPhase() {
      return _phase;
    }

    /** Null denotes the entry policy (or preprocessing), identified by the owning invocation. */
    @Nullable
    String getPolicyScope() {
      return _policyScope;
    }

    BoolExpr getConstraint() {
      return _constraint;
    }
  }

  private final RouteInterface _policyInput;
  private final RouteInterface _policyResult;
  private final ImmutableList<Definition> _definitions;
  private final ImmutableMap<OutputField, BoolExpr> _outputBindings;
  private final BoolExpr _outputValidity;
  private final BoolExpr _relation;

  TransferEncoding(
      RouteInterface policyInput,
      RouteInterface policyResult,
      List<Definition> definitions,
      Map<OutputField, BoolExpr> outputBindings,
      BoolExpr outputValidity,
      BoolExpr relation) {
    _policyInput = requireNonNull(policyInput);
    _policyResult = requireNonNull(policyResult);
    _definitions = ImmutableList.copyOf(definitions);
    _outputBindings = ImmutableMap.copyOf(outputBindings);
    _outputValidity = requireNonNull(outputValidity);
    _relation = requireNonNull(relation);
  }

  RouteInterface getPolicyInput() {
    return _policyInput;
  }

  /** Permitted is the policy decision here, rather than the input route's availability. */
  RouteInterface getPolicyResult() {
    return _policyResult;
  }

  List<Definition> getDefinitions() {
    return _definitions;
  }

  Map<OutputField, BoolExpr> getOutputBindings() {
    return _outputBindings;
  }

  BoolExpr getOutputValidity() {
    return _outputValidity;
  }

  /** Native accept/reject relation; excludes auxiliary definitions and the invocation guard. */
  BoolExpr getRelation() {
    return _relation;
  }
}
