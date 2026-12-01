"""Exact contracts for ONE symbolic local encoding and shared implementations.

The contract is a relation on retained scalar coordinates, not a synthesized
function. Candidate programs are checked over all declared contexts and by
two-context self-composition for each object's allowed observations. This makes
cross-destination sharing explicit without instantiating a network per prefix.
"""

from dataclasses import dataclass, field
from time import monotonic
from typing import Mapping, Optional, Tuple

import z3
from utils.util_contract_compact import compact_boolean


class ContractError(ValueError):
    pass


class Inconclusive(RuntimeError):
    pass


def walk(expr):
    todo, seen = [expr], set()
    while todo:
        node = todo.pop()
        if node.get_id() in seen:
            continue
        seen.add(node.get_id())
        yield node
        todo.extend(node.children())


def variables(expr):
    return tuple(
        t
        for t in walk(expr)
        if z3.is_const(t) and t.decl().kind() == z3.Z3_OP_UNINTERPRETED
    )


def _ids(expressions):
    return {e.get_id() for e in expressions}


def _scalar(variable):
    return (
        isinstance(variable, z3.ExprRef)
        and z3.is_const(variable)
        and variable.decl().kind() == z3.Z3_OP_UNINTERPRETED
    )


def _check(expression, timeout_ms, label):
    solver = z3.Solver(ctx=expression.ctx)
    solver.set(timeout=timeout_ms)
    solver.add(expression)
    status = solver.check()
    if status == z3.unknown:
        raise Inconclusive(f"{label}: {solver.reason_unknown()}")
    return status


def equivalent(left, right, timeout_ms=30000):
    if _check(z3.Xor(left, right), timeout_ms, "equivalence") != z3.unsat:
        raise ContractError("Transformation changed the retained relation")


def _tactic(expression, names, timeout_ms):
    goal = z3.Goal(ctx=expression.ctx)
    goal.add(expression)
    try:
        chain = z3.Then(*[z3.Tactic(name, ctx=expression.ctx) for name in names])
        goals = z3.TryFor(chain, timeout_ms)(goal)
    except z3.Z3Exception as error:
        raise Inconclusive(str(error)) from error
    return z3.Or(*[g.as_expr() for g in goals])


def simplify_exact(expression, timeout_ms=30000):
    """Keep interface definitions; do not use solve-eqs/model-completion defaults."""
    result = z3.simplify(
        _tactic(
            expression,
            (
                "simplify",
                "propagate-values",
                "ctx-solver-simplify",
                "propagate-ineqs",
                "propagate-values",
                "simplify",
            ),
            timeout_ms,
        )
    )
    equivalent(expression, result, timeout_ms)
    compact = compact_boolean(result)
    # Prefer reduced serialized size; do not expand a small relation for style.
    if len(compact.sexpr()) < len(result.sexpr()):
        equivalent(result, compact, timeout_ms)
        result = compact
    return result


def _canonical_aliases(expression, keep, timeout_ms):
    """Eliminate hidden masked coordinates only after an invariance proof.

    For a top-level p=(q & mask), if F(q,p) == F(q & mask,p), then
    Exists q.F(q,p) == F(p,p). The reverse witness is q=p and the retained
    equality requires p=p&mask. This changes only existential hidden variables.
    """
    keep_ids, eliminated = _ids(keep), []
    result = expression
    conjuncts, todo = [], [expression]
    while todo:
        item = todo.pop()
        if z3.is_and(item):
            todo.extend(item.children())
        else:
            conjuncts.append(item)
    for item in conjuncts:
        if not z3.is_eq(item):
            continue
        for alias, masked in (item.children(), tuple(reversed(item.children()))):
            if not _scalar(alias) or alias.get_id() not in keep_ids:
                continue
            if masked.decl().kind() != z3.Z3_OP_BAND or masked.num_args() != 2:
                continue
            a, b = masked.children()
            source, mask = (a, b) if z3.is_bv_value(b) else (b, a)
            if (
                not _scalar(source)
                or not z3.is_bv_value(mask)
                or source.get_id() in keep_ids
            ):
                continue
            if source.get_id() not in _ids(variables(result)):
                continue
            invariant = z3.Xor(result, z3.substitute(result, (source, masked)))
            if _check(invariant, timeout_ms, "canonical alias invariance") == z3.unsat:
                result = z3.substitute(result, (source, alias))
                eliminated.append(str(source))
    return result, eliminated


def project(expression, keep, timeout_ms=30000):
    """Simplify before elimination; certify the exact existential relation."""
    start = monotonic()
    preprocessed, canonicalized = _canonical_aliases(expression, keep, timeout_ms)
    reduced = simplify_exact(preprocessed, timeout_ms)
    hidden = [v for v in variables(reduced) if v.get_id() not in _ids(keep)]
    scoped = z3.Exists(hidden, reduced) if hidden else reduced
    projected = z3.simplify(_tactic(scoped, ("qe-light", "simplify"), timeout_ms))
    general_qe = any(z3.is_quantifier(n) for n in walk(projected))
    if general_qe:
        projected = z3.simplify(_tactic(projected, ("qe", "simplify"), timeout_ms))
    if any(z3.is_quantifier(n) for n in walk(projected)):
        raise Inconclusive("Projection left quantifiers")
    if _ids(variables(projected)) - _ids(keep):
        raise ContractError("Private variables escaped projection")
    equivalent(scoped, projected, timeout_ms)
    return projected, {
        "seconds": monotonic() - start,
        "general_qe": general_qe,
        "hidden_variables": len(hidden),
        "canonicalized_hidden": canonicalized,
    }


def compact_contract(expression, coordinates, timeout_ms=30000):
    """Expose only PROVED interface constants, retaining their defining equations.

    This runs after projection on the small retained interface, never on every
    native state variable. Models suggest values; an UNSAT inequality proves them.
    """
    compact = simplify_exact(expression, timeout_ms)
    solver = z3.Solver(ctx=expression.ctx)
    solver.set(timeout=timeout_ms)
    solver.add(compact)
    status = solver.check()
    if status == z3.unknown:
        raise Inconclusive(solver.reason_unknown())
    if status == z3.unsat:
        return z3.BoolVal(False, ctx=expression.ctx), {}
    model = solver.model()
    present = _ids(variables(compact))
    constants = []
    for variable in coordinates:
        if variable.get_id() not in present:
            continue
        value = model.eval(variable, model_completion=True)
        solver.push()
        solver.add(variable != value)
        status = solver.check()
        reason = solver.reason_unknown() if status == z3.unknown else ""
        solver.pop()
        if status == z3.unknown:
            raise Inconclusive(f"Interface constant proof: {reason}")
        if status == z3.unsat:
            constants.append((variable, value))
    if constants:
        compact = z3.And(
            z3.substitute(compact, *constants), *[v == value for v, value in constants]
        )
        compact = simplify_exact(compact, timeout_ms)
        equivalent(expression, compact, timeout_ms)
    return compact, {str(v): value.sexpr() for v, value in constants}


def compact_by_values(expression, coordinate, values, timeout_ms=30000):
    """Regroup an extracted relation over a proved exhaustive finite BV domain.

    This is post-projection substitution, not a network/QE query per prefix.
    Other coordinates remain free. A disjoint partition certificate proves full
    equivalence: both relations are false outside the supplied values, and their
    cofactors are equivalent at every value. Unknown never accepts a rewrite.
    """
    start = monotonic()
    if not _scalar(coordinate) or not z3.is_bv(coordinate):
        raise ContractError("Finite compaction requires a scalar bit-vector coordinate")
    if not z3.is_bool(expression) or any(z3.is_quantifier(n) for n in walk(expression)):
        raise ContractError("Finite compaction requires a quantifier-free relation")
    values = tuple(values)
    if not values or any(
        type(value) is not int or not 0 <= value < (1 << coordinate.size())
        for value in values
    ):
        raise ContractError(
            "Finite compaction values must fit the coordinate's unsigned domain"
        )
    values = sorted(set(values))
    groups, cofactors = {}, []
    for value in values:
        literal = z3.BitVecVal(value, coordinate.size(), ctx=coordinate.ctx)
        residual = z3.simplify(z3.substitute(expression, (coordinate, literal)))
        cofactors.append((literal, residual))
        groups.setdefault(residual.get_id(), (residual, []))[1].append(literal)
    candidate = compact_boolean(
        z3.simplify(
            z3.Or(
                *[
                    z3.And(z3.Or(*[coordinate == v for v in members]), residual)
                    for residual, members in groups.values()
                ]
            )
        )
    )
    # The certificate's partition must not depend on the candidate rewrite: a
    # buggy compactor could otherwise broaden BOTH candidate and coverage guard.
    domain = z3.Or(*[coordinate == literal for literal, _ in cofactors])
    if (
        _check(
            z3.And(z3.Or(expression, candidate), z3.Not(domain)),
            timeout_ms,
            "finite compaction coverage",
        )
        != z3.unsat
    ):
        raise ContractError("Finite compaction values do not cover both relations")
    # Retain ASTs while caching identities. Printed names alone do not distinguish
    # overloaded declarations/sorts in a programmatically constructed formula.
    proved, trivial = {}, 0
    for literal, residual in cofactors:
        rewritten = z3.simplify(z3.substitute(candidate, (coordinate, literal)))
        difference = z3.simplify(z3.Xor(residual, rewritten))
        if z3.is_false(difference):
            trivial += 1
            continue
        key = difference.get_id()
        if key not in proved:
            equivalent(residual, rewritten, timeout_ms)
            proved[key] = difference
    smaller = len(candidate.sexpr()) < len(expression.sexpr())
    return candidate if smaller else expression, {
        "coordinate": str(coordinate),
        "values": values,
        "groups": len(groups),
        "proof_method": "exhaustive disjoint partition; all other coordinates free",
        "outside_domain": "unsat",
        "distinct_cofactor_xor_checks": len(proved),
        "syntactically_equal_cofactors": trivial,
        "accepted": smaller,
        "input_nodes": sum(1 for _ in walk(expression)),
        "output_nodes": sum(1 for _ in walk(candidate if smaller else expression)),
        "seconds": monotonic() - start,
    }


@dataclass(frozen=True)
class SharedCall:
    object_id: str
    inputs: Tuple[z3.ExprRef, ...]
    outputs: Tuple[z3.ExprRef, ...]
    # For route transformers outputs=(accept, fields...) and accept_index=0;
    # predicate outputs=(matches,) with accept_index=None.
    accept_index: Optional[int] = None
    active: z3.BoolRef = field(default_factory=lambda: z3.BoolVal(True))


@dataclass(frozen=True)
class SymbolicProblem:
    base: z3.BoolRef
    guarantee: z3.BoolRef
    keep: Tuple[z3.ExprRef, ...]
    # All required exogenous/input contexts, independent of repair/output vars.
    coverage: z3.BoolRef
    choices: Tuple[z3.ExprRef, ...] = ()
    calls: Tuple[SharedCall, ...] = ()


@dataclass
class Contract:
    raw: z3.BoolRef
    compact: z3.BoolRef
    stats: dict
    positive: z3.BoolRef
    safety_query: z3.BoolRef


def _validate(problem):
    if not all(
        z3.is_bool(e) for e in (problem.base, problem.guarantee, problem.coverage)
    ):
        raise ContractError("Base, guarantee and coverage must be Boolean")
    if not all(_scalar(v) for v in (*problem.keep, *problem.choices)):
        raise ContractError("Retained coordinates and choices must be scalar variables")
    if len(_ids(problem.keep)) != len(problem.keep) or len(
        _ids(problem.choices)
    ) != len(problem.choices):
        raise ContractError("Duplicate retained coordinates or choices")
    if _ids(problem.choices) - _ids(problem.keep):
        raise ContractError("Shared choices must remain in the contract")
    signatures, outputs = {}, []
    expressions = [problem.base, problem.guarantee, problem.coverage, *problem.keep]
    for call in problem.calls:
        if not call.object_id or not call.inputs or not call.outputs:
            raise ContractError(
                "Calls require object identity, observations and outputs"
            )
        if not all(_scalar(v) for v in call.outputs) or not z3.is_bool(call.active):
            raise ContractError("Call outputs must be variables and activation Boolean")
        if call.accept_index is not None:
            if not 0 <= call.accept_index < len(call.outputs) or not z3.is_bool(
                call.outputs[call.accept_index]
            ):
                raise ContractError("Invalid accept coordinate")
        signature = (
            tuple(v.sort().sexpr() for v in call.inputs),
            tuple(v.sort().sexpr() for v in call.outputs),
            call.accept_index,
        )
        if signatures.setdefault(call.object_id, signature) != signature:
            raise ContractError("One object has incompatible call schemas")
        observed = [v for e in call.inputs for v in variables(e)]
        if _ids((*observed, *call.outputs)) - _ids(problem.keep):
            raise ContractError("Call input dependencies and outputs must be retained")
        outputs.extend(call.outputs)
        expressions.extend((*call.inputs, *call.outputs, call.active))
    coverage_vars = _ids(variables(problem.coverage))
    if coverage_vars & _ids((*problem.choices, *outputs)):
        raise ContractError("Coverage must not depend on repair choices or outputs")
    if _ids(outputs) & _ids(problem.choices):
        raise ContractError("A choice cannot also be a call output")
    if any(_ids(variables(call.active)) & _ids(outputs) for call in problem.calls):
        raise ContractError("Call activation must not depend on repair outputs")
    if any(
        _ids(variables(expr)) & _ids(outputs)
        for call in problem.calls
        for expr in call.inputs
    ):
        raise ContractError("Call observations must not depend on repair outputs")
    sorts = {}
    for expression in expressions:
        for node in walk(expression):
            if z3.is_quantifier(node) or z3.is_var(node):
                raise ContractError("Source formulas must be quantifier-free")
            if node.sort().kind() not in (
                z3.Z3_BOOL_SORT,
                z3.Z3_INT_SORT,
                z3.Z3_BV_SORT,
            ):
                raise ContractError("Only Bool/Int/BitVec expressions are supported")
            if node.decl().kind() == z3.Z3_OP_UNINTERPRETED:
                if node.num_args():
                    raise ContractError(
                        "Use scalar variables and assert constraints, not UFs"
                    )
                name, sort = str(node), node.sort().sexpr()
                if sorts.setdefault(name, sort) != sort:
                    raise ContractError("One name has multiple sorts")


def derive(problem, timeout_ms=30000):
    """Compute C = feasible AND no bad completion, for the retained interface.

    Good-state projection is only a fast path after its no-bad certificate. No
    repair existence claim is made by C being SAT at one symbolic input.
    """
    _validate(problem)
    if timeout_ms <= 0:
        raise ContractError("Timeout must be positive")
    start = monotonic()
    base = z3.And(problem.base, problem.coverage, call_consistency(problem.calls))
    positive, pstats = project(
        z3.And(base, problem.guarantee), problem.keep, timeout_ms
    )
    safety_query = z3.And(positive, base, z3.Not(problem.guarantee))
    certificate = _check(safety_query, timeout_ms, "positive safety")
    stats = {"positive": pstats, "safety_certificate": str(certificate)}
    if certificate == z3.unsat:
        raw = positive
    else:
        feasible, stats["feasible"] = project(base, problem.keep, timeout_ms)
        bad, stats["bad"] = project(
            z3.And(base, z3.Not(problem.guarantee)), problem.keep, timeout_ms
        )
        raw = z3.And(feasible, z3.Not(bad))
    compact, fixed = compact_contract(raw, problem.keep, timeout_ms)
    stats.update(
        seconds=monotonic() - start,
        robust_fallback=certificate == z3.sat,
        raw_nodes=len(tuple(walk(raw))),
        compact_nodes=len(tuple(walk(compact))),
        fixed_interface=fixed,
    )
    return Contract(raw, compact, stats, positive, safety_query)


def _output_equal(call, left, right):
    if call.accept_index is None:
        return z3.And(*[a == b for a, b in zip(left, right)])
    i = call.accept_index
    return z3.And(
        left[i] == right[i],
        z3.Implies(
            left[i],
            z3.And(*[a == b for j, (a, b) in enumerate(zip(left, right)) if j != i]),
        ),
    )


def call_consistency(calls):
    """Finite-call congruence; cross-context consistency still needs a program check."""
    constraints = []
    for index, left in enumerate(calls):
        for right in calls[index + 1 :]:
            if left.object_id == right.object_id:
                constraints.append(
                    z3.Implies(
                        z3.And(
                            left.active,
                            right.active,
                            *[a == b for a, b in zip(left.inputs, right.inputs)],
                        ),
                        _output_equal(left, left.outputs, right.outputs),
                    )
                )
    return z3.And(*constraints)


def check_candidate(problem, bindings: Mapping, timeout_ms=30000):
    """Check one fixed choice assignment and shared, observation-only programs.

    Outputs are expressions over native input/context variables. Self-composition
    proves they depend only on each object's legal observations (including across
    different prefixes). Native feasibility and no-bad checks cover every declared
    context, not just contexts that happen to admit a favorable native completion.
    """
    _validate(problem)
    output_vars = tuple(
        {v.get_id(): v for call in problem.calls for v in call.outputs}.values()
    )
    required = (*problem.choices, *output_vars)
    if _ids(bindings) != _ids(required):
        raise ContractError("Bind exactly all shared choices and call outputs")
    context = variables(problem.coverage)
    native_ids = _ids(variables(z3.And(problem.base, problem.coverage))) | _ids(
        problem.keep
    )
    for key, value in bindings.items():
        if not isinstance(value, z3.ExprRef) or key.sort() != value.sort():
            raise ContractError("Candidate binding sort mismatch")
        if key.get_id() in _ids(problem.choices):
            if not (
                z3.is_true(value)
                or z3.is_false(value)
                or z3.is_int_value(value)
                or z3.is_bv_value(value)
            ):
                raise ContractError("Shared choices must be fixed literal values")
        elif _ids(variables(value)) - native_ids or _ids(variables(value)) & _ids(
            required
        ):
            raise ContractError(
                "Candidate expression uses undeclared state or repair outputs/choices"
            )
        for node in walk(value):
            if (
                z3.is_quantifier(node)
                or z3.is_var(node)
                or (node.decl().kind() == z3.Z3_OP_UNINTERPRETED and node.num_args())
            ):
                raise ContractError("Candidate must be a scalar expression program")
    if _check(problem.coverage, timeout_ms, "coverage feasibility") != z3.sat:
        raise ContractError("Empty coverage is not candidate success")
    # Rejected/inactive output attributes have no program semantics. Binding them
    # unconditionally could intersect native zero defaults and remove a bad state.
    # Let native constraints own those values; only bind a call's meaningful result.
    binding_pairs = tuple(bindings.items())
    constraints = [v == bindings[v] for v in problem.choices]
    for call in problem.calls:
        active = z3.substitute(call.active, *binding_pairs)
        accepted = (
            bindings[call.outputs[call.accept_index]]
            if call.accept_index is not None
            else z3.BoolVal(True)
        )
        for index, output in enumerate(call.outputs):
            condition = (
                active
                if call.accept_index is None or index == call.accept_index
                else z3.And(active, accepted)
            )
            constraints.append(z3.Implies(condition, output == bindings[output]))
    equalities = z3.And(*constraints)
    candidate_base = z3.And(problem.base, problem.coverage, equalities)
    # Establish that the proposed expression IS a function before using native
    # equations. Native congruence must never filter a non-functional candidate's
    # bad contexts. Derived input symbols not constrained by coverage are arbitrary
    # here: express a candidate in those input symbols, not unproved hidden aliases.
    all_variables = tuple(
        {
            v.get_id(): v
            for v in (
                *variables(candidate_base),
                *(
                    v
                    for call in problem.calls
                    for e in (*call.inputs, call.active)
                    for v in variables(e)
                ),
            )
        }.values()
    )
    rename = tuple((v, z3.FreshConst(v.sort(), "context")) for v in all_variables)
    other = lambda e: z3.substitute(e, *rename)
    substituted = lambda e: z3.substitute(e, *tuple(bindings.items()))
    for index, left in enumerate(problem.calls):
        for right in problem.calls[index:]:
            if left.object_id != right.object_id:
                continue
            in_left = tuple(substituted(e) for e in left.inputs)
            in_right = tuple(other(substituted(e)) for e in right.inputs)
            active_left, active_right = substituted(left.active), other(
                substituted(right.active)
            )
            observed = (*in_left, *in_right, active_left, active_right)
            if any(
                _ids(variables(e)) - _ids((*all_variables, *(b for _, b in rename)))
                for e in observed
            ):
                raise ContractError(
                    "Candidate activation/observations need explicit covered context"
                )
            eq_outputs = _output_equal(
                left,
                [bindings[v] for v in left.outputs],
                [other(bindings[v]) for v in right.outputs],
            )
            bad_sharing = z3.And(
                problem.coverage,
                other(problem.coverage),
                active_left,
                active_right,
                *[a == b for a, b in zip(in_left, in_right)],
                z3.Not(eq_outputs),
            )
            if _check(bad_sharing, timeout_ms, "shared object consistency") != z3.unsat:
                return {
                    "valid": False,
                    "reason": "object behavior depends on unobserved context",
                    "object": left.object_id,
                }
    feasible, feasibility_stats = project(candidate_base, context, timeout_ms)
    if (
        _check(
            z3.And(problem.coverage, z3.Not(feasible)),
            timeout_ms,
            "all-context feasibility",
        )
        != z3.unsat
    ):
        return {
            "valid": False,
            "reason": "candidate has no native completion for some covered context",
        }
    bad = z3.And(problem.coverage, candidate_base, z3.Not(problem.guarantee))
    if _check(bad, timeout_ms, "all-context safety") != z3.unsat:
        return {
            "valid": False,
            "reason": "candidate violates guarantee in some native completion",
        }
    return {
        "valid": True,
        "reason": "shared program is feasible and safe over all covered contexts",
        "feasibility": feasibility_stats,
    }
