"""Exact finite-application adapter and conservative functional subspecifications.

Network SMT stays unchanged. Fresh scalar coordinates exist only inside projection.
A pointwise contract is not a proof that one implementation works for every context;
validate_candidate performs that separate, universally covered context check.
"""
from dataclasses import dataclass
from itertools import combinations

import z3


class Inconclusive(RuntimeError):
    pass


def walk(expression):
    seen = set()
    stack = [expression]
    while stack:
        node = stack.pop()
        if node.get_id() in seen:
            continue
        seen.add(node.get_id())
        yield node
        stack.extend(node.children())


def scalars(expression):
    return {n for n in walk(expression)
            if z3.is_const(n) and n.decl().kind() == z3.Z3_OP_UNINTERPRETED}


def scalar_sort(sort):
    return sort.kind() in (z3.Z3_BOOL_SORT, z3.Z3_INT_SORT, z3.Z3_BV_SORT)


def solve(formula, timeout_ms=30000):
    solver = z3.Solver()
    solver.set(timeout=timeout_ms)
    solver.add(formula)
    answer = solver.check()
    if answer == z3.unknown:
        raise Inconclusive(solver.reason_unknown())
    return answer


def exists(variables, formula):
    ordered = sorted(variables, key=lambda v: v.sexpr())
    return z3.Exists(ordered, formula) if ordered else formula


def eliminate(formula, timeout_ms=30000):
    goal = z3.Goal()
    goal.add(formula)
    try:
        result = z3.TryFor(z3.Then('simplify', 'qe-light', 'qe', 'simplify'), timeout_ms)(goal)
    except z3.Z3Exception as error:
        raise Inconclusive(str(error)) from error
    simplified = z3.simplify(z3.Or(*[g.as_expr() for g in result]))
    if any(z3.is_quantifier(n) for n in walk(simplified)):
        raise Inconclusive('Projection still contains quantifiers')
    return simplified


def project(formula, hidden, timeout_ms=30000):
    """Eliminate explicit hidden definitions before general QE, preserving retained coordinates."""
    goal = z3.Goal(); goal.add(formula)
    try:
        reduced = z3.TryFor(z3.Then('simplify', 'propagate-values', 'simplify'), timeout_ms)(goal)
    except z3.Z3Exception as error:
        raise Inconclusive(str(error)) from error
    body = z3.simplify(z3.Or(*[g.as_expr() for g in reduced]))
    remaining = set(hidden)
    while True:
        clauses = body.children() if z3.is_and(body) else [body]
        definition = None
        for clause in clauses:
            if clause in remaining and z3.is_bool(clause):
                definition = (clause, z3.BoolVal(True)); break
            if z3.is_not(clause) and clause.arg(0) in remaining:
                definition = (clause.arg(0), z3.BoolVal(False)); break
            if z3.is_eq(clause):
                left, right = clause.children()
                for variable, value in ((left, right), (right, left)):
                    if variable in remaining and variable not in scalars(value):
                        definition = (variable, value); break
                if definition: break
        if definition is None:
            break
        remaining.remove(definition[0])
        body = z3.simplify(z3.substitute(body, definition))
    return eliminate(exists(remaining & scalars(body), body), timeout_ms)


@dataclass
class Application:
    original: z3.ExprRef
    arguments: tuple
    coordinates: tuple
    value: z3.ExprRef
    reconstruction: tuple


class FiniteFunctions:
    """Ackermannize selected UFs, including Reject | Accept(scalar fields) results.

    Nested applications are processed bottom-up. Congruence compares accepted
    payloads only; selector values on Reject are shared per datatype/accessor,
    as required by SMT datatype semantics, and hidden during projection.
    """
    def __init__(self, formulas, functions):
        self.functions = set(functions)
        self.applications = []
        self._replacement = {}
        self._reject_selectors = {}
        self._reject_restore = {}
        self._visited = set()
        for formula in formulas:
            self._visit(formula)
        self.congruence = []
        for left, right in combinations(self.applications, 2):
            if left.original.decl() != right.original.decl():
                continue
            same_input = z3.And(*[a == b for a, b in zip(left.arguments, right.arguments)])
            a, b = left.coordinates, right.coordinates
            same_result = a[0] == b[0]
            if len(a) > 1:
                same_result = z3.And(same_result, z3.Implies(a[0],
                    z3.And(*[x == y for x, y in zip(a[1:], b[1:])])))
            self.congruence.append(z3.Implies(same_input, same_result))

    def _visit(self, node):
        if node.get_id() in self._visited:
            return
        self._visited.add(node.get_id())
        if z3.is_quantifier(node):
            raise ValueError('The finite network adapter requires quantifier-free input')
        for child in node.children():
            self._visit(child)
        if not z3.is_app(node) or node.decl().kind() != z3.Z3_OP_UNINTERPRETED:
            return
        if node.num_args() == 0:
            if not scalar_sort(node.sort()):
                raise ValueError('Unsupported native scalar sort: ' + str(node.sort()))
            return
        if node.decl() not in self.functions:
            raise ValueError('Unregistered function: ' + str(node.decl()))
        arguments = tuple(self.lower(a) for a in node.children())
        if not all(scalar_sort(a.sort()) for a in arguments):
            raise ValueError('Only scalar function arguments are supported')
        sort = node.sort()
        if scalar_sort(sort):
            coordinate = z3.FreshConst(sort, 'projection_result')
            coordinates = (coordinate,)
            value = coordinate
            reconstruction = ((coordinate, node),)
        elif sort.kind() == z3.Z3_DATATYPE_SORT:
            if (sort.num_constructors() != 2 or sort.constructor(0).arity() != 0
                    or sort.constructor(1).arity() == 0):
                raise ValueError('Expected Reject | Accept(scalar fields)')
            fields = [sort.accessor(1, i) for i in range(sort.constructor(1).arity())]
            if not all(scalar_sort(field.range()) for field in fields):
                raise ValueError('Policy result fields must be scalar')
            accepted = z3.FreshBool('projection_accepted')
            payload = tuple(z3.FreshConst(field.range(), 'projection_field') for field in fields)
            coordinates = (accepted,) + payload
            value = z3.If(accepted, sort.constructor(1)(*payload), sort.constructor(0)())
            reconstruction = ((accepted, sort.recognizer(1)(node)),) + tuple(
                (coordinate, field(node)) for coordinate, field in zip(payload, fields))
            for field in fields:
                selector = field(sort.constructor(0)())
                if selector not in self._reject_selectors:
                    coordinate = z3.FreshConst(field.range(), 'projection_reject_selector')
                    self._reject_selectors[selector] = coordinate
                    self._reject_restore[coordinate] = selector
        else:
            raise ValueError('Unsupported function result sort: ' + str(sort))
        self._replacement[node] = value
        self.applications.append(Application(node, arguments, coordinates, value, reconstruction))

    def lower(self, formula):
        # Z3 substitution is simultaneous; values were already built bottom-up.
        result = z3.substitute(formula, *self._replacement.items()) if self._replacement else formula
        # Z3's generic simplifier deliberately leaves selectors of datatype ITEs
        # intact. Distribute those terms explicitly before hiding scalar state.
        memo = {}
        def scalarize(node):
            if node in memo:
                return memo[node]
            children = [scalarize(c) for c in node.children()]
            term = node.decl()(*children) if children else node
            if not z3.is_app_of(term, z3.Z3_OP_ITE):
                for index, child in enumerate(children):
                    if child.sort().kind() == z3.Z3_DATATYPE_SORT and z3.is_app_of(child, z3.Z3_OP_ITE):
                        yes, no = list(children), list(children)
                        yes[index], no[index] = child.arg(1), child.arg(2)
                        term = scalarize(z3.If(child.arg(0), node.decl()(*yes), node.decl()(*no)))
                        break
            term = z3.simplify(term)
            memo[node] = term
            return term
        result = scalarize(result)
        if self._reject_selectors:
            result = z3.substitute(result, *self._reject_selectors.items())
        return z3.simplify(result)

    def restore(self, formula):
        replacements = [pair for app in self.applications for pair in app.reconstruction]
        replacements.extend(self._reject_restore.items())
        return z3.simplify(z3.substitute(formula, *replacements)) if replacements else formula

    @property
    def coordinates(self):
        return {v for app in self.applications for v in app.coordinates}

    @property
    def observations(self):
        return {v for app in self.applications for arg in app.arguments for v in scalars(arg)}

    def check_forward_correspondence(self, original, lowered, timeout_ms=30000):
        # A real function interpretation gives a witness for all lowered coordinates.
        restored = self.restore(z3.And(lowered, *self.congruence))
        if solve(z3.Xor(original, restored), timeout_ms) != z3.unsat:
            raise AssertionError('Function lowering changed the formula')


    def check_reverse_correspondence(self, original, lowered, timeout_ms=30000):
        # Construct a finite-table interpretation. Congruence makes overlapping
        # argument tuples agree; the arbitrary default completes a total function.
        bodies = []
        for function in self.functions:
            calls = [app for app in self.applications if app.original.decl() == function]
            if not calls:
                continue
            body = calls[0].value
            for app in calls:
                matches = z3.And(*[z3.Var(i, arg.sort()) == arg
                                  for i, arg in enumerate(app.arguments)])
                body = z3.If(matches, app.value, body)
            bodies.append((function, body))
        interpreted = z3.substitute_funs(original, *bodies) if bodies else original
        interpreted = self.lower(interpreted)
        difference = z3.And(*self.congruence, z3.Xor(lowered, interpreted))
        if solve(difference, timeout_ms) != z3.unsat:
            raise AssertionError('Scalar function coordinates have no consistent interpretation')


@dataclass
class Contract:
    raw: z3.BoolRef
    compact: z3.BoolRef
    functional: z3.BoolRef
    feasibility: z3.BoolRef
    bad_completion: z3.BoolRef
    adapter: FiniteFunctions
    hidden: set
    positive_projection_certified: bool


def extract(base, guarantee, functions, retained=(), timeout_ms=30000):
    adapter = FiniteFunctions((base, guarantee), functions)
    lowered = adapter.lower(base)
    wanted = adapter.lower(guarantee)
    adapter.check_forward_correspondence(base, lowered, timeout_ms)
    adapter.check_forward_correspondence(guarantee, wanted, timeout_ms)
    adapter.check_reverse_correspondence(base, lowered, timeout_ms)
    adapter.check_reverse_correspondence(guarantee, wanted, timeout_ms)
    base_scalar = z3.And(lowered, *adapter.congruence)
    keep = adapter.coordinates | adapter.observations | set(retained)
    hidden = scalars(z3.And(base_scalar, wanted)) - keep
    feasible = exists(hidden, base_scalar)
    bad = exists(hidden, z3.And(base_scalar, z3.Not(wanted)))
    raw = z3.And(feasible, z3.Not(bad))
    good_state = z3.And(base_scalar, wanted)
    good_qf = (z3.BoolVal(False) if solve(good_state, timeout_ms) == z3.unsat
               else project(good_state, hidden, timeout_ms))
    # This quantifier-free certificate is equivalent to good_qf AND exists H.(B AND NOT G).
    # A positive witness plus no bad completion proves exactly the conservative contract.
    certificate = solve(z3.And(good_qf, base_scalar, z3.Not(wanted)), timeout_ms)
    if certificate == z3.unsat:
        compact = good_qf
        feasible_qf, bad_qf = feasible, bad
    else:
        feasible_qf = project(base_scalar, hidden, timeout_ms)
        bad_qf = project(z3.And(base_scalar, z3.Not(wanted)), hidden, timeout_ms)
        compact = z3.simplify(z3.And(feasible_qf, z3.Not(bad_qf)))
        if solve(eliminate(z3.Xor(raw, compact), timeout_ms), timeout_ms) != z3.unsat:
            raise AssertionError('Projection/compaction equivalence failed')
    restored = adapter.restore(compact)
    goal = z3.Goal(); goal.add(restored)
    try:
        simplified = z3.TryFor(z3.Then('simplify', 'propagate-values', 'ctx-solver-simplify', 'simplify'), timeout_ms)(goal)
    except z3.Z3Exception as error:
        raise Inconclusive(str(error)) from error
    functional = z3.simplify(z3.Or(*[g.as_expr() for g in simplified]))
    if solve(z3.Xor(restored, functional), timeout_ms) != z3.unsat:
        raise AssertionError('Functional simplification changed the contract')
    return Contract(raw, compact, functional, feasible_qf, bad_qf, adapter, hidden, certificate == z3.unsat)


def instantiate(formula, candidates):
    """Candidate bodies use Var(0), Var(1), ... for the declaration's arguments.

    No free per-call/per-environment constants or other unknown functions are allowed.
    The result is one expression implementation for each whole function interpretation.
    """
    for function, body in candidates.items():
        if function.range() != body.sort():
            raise ValueError('Candidate result sort mismatch')
        body = z3.simplify(body)
        for node in walk(body):
            if z3.is_app(node) and node.decl().kind() in (
                    z3.Z3_OP_DT_ACCESSOR, z3.Z3_OP_DIV, z3.Z3_OP_IDIV, z3.Z3_OP_REM, z3.Z3_OP_MOD):
                raise ValueError('Candidate contains an unsupported partial operator')
            if z3.is_quantifier(node):
                raise ValueError('Candidate bodies must be quantifier-free')
            if z3.is_var(node):
                index = z3.get_var_index(node)
                if index >= function.arity() or node.sort() != function.domain(index):
                    raise ValueError('Candidate formal argument mismatch')
            elif z3.is_app(node) and node.decl().kind() == z3.Z3_OP_UNINTERPRETED:
                raise ValueError('Candidates must not capture free state or unknown functions')
    result = z3.simplify(z3.substitute_funs(formula, *candidates.items()))
    if any(z3.is_app(n) and n.num_args() and n.decl().kind() == z3.Z3_OP_UNINTERPRETED
           for n in walk(result)):
        raise ValueError('Every relevant function needs one concrete candidate')
    return result


def validate_candidate(base, environment, guarantee, environment_variables, candidates,
                       timeout_ms=30000):
    """Check a fixed implementation over ALL E, with existential hidden network state.

    E must be supplied independently of repair outputs; environment_variables is an
    explicit audited boundary (e.g. external input routes and packet coordinates).
    B includes fixed mode choices. Unknown/timeouts raise Inconclusive, never pass.
    """
    env = set(environment_variables)
    if not scalars(environment) <= env:
        raise ValueError('Environment uses undeclared context coordinates')
    if any(z3.is_app(n) and n.num_args() and n.decl().kind() == z3.Z3_OP_UNINTERPRETED
           for n in walk(environment)):
        raise ValueError('Environment must not depend on repair functions')
    if solve(environment, timeout_ms) != z3.sat:
        return {'valid': False, 'reason': 'empty environment domain'}
    fixed_base = instantiate(base, candidates)
    fixed_goal = instantiate(guarantee, candidates)
    bad = z3.And(environment, fixed_base, z3.Not(fixed_goal))
    bad_result = solve(bad, timeout_ms)
    if bad_result == z3.sat:
        return {'valid': False, 'bad_completion': 'sat',
                'infeasible_context': 'not checked after safety counterexample'}
    hidden = scalars(fixed_base) - env
    # E is independent of H: E AND NOT exists H.B equals E AND NOT exists H.(E AND B).
    # Keeping the supplied context during projection enables native constant propagation.
    feasible = project(z3.And(environment, fixed_base), hidden, timeout_ms)
    gap = z3.And(environment, z3.Not(feasible))
    gap_result = solve(gap, timeout_ms)
    return {'valid': bad_result == z3.unsat and gap_result == z3.unsat,
            'bad_completion': str(bad_result), 'infeasible_context': str(gap_result)}
