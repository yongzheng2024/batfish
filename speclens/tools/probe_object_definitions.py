#!/usr/bin/env python3
"""Probe native object definitions, shared connections, and the existing QF extractor.

This is an executable design experiment, not a Java compiler implementation or a
claim that arbitrary quantified function axioms can be eliminated.
"""
import argparse
import json
from pathlib import Path
import sys
import time

import z3

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from speclens.utils.functional_subspec import extract, walk


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=False)
    report = {'z3_version': z3.get_version_string(), 'checks': {}, 'extraction': {}}

    def save(name, formula):
        solver = z3.Solver()
        solver.add(formula)
        text = solver.sexpr() + '\n(check-sat)\n'
        # Require syntax round-trip even for quantified examples.
        z3.parse_smt2_string(text)
        (args.output / (name + '.smt2')).write_text(text)

    def check(name, formula, expected, allow_unknown=False):
        solver = z3.Solver()
        solver.set(timeout=10000)
        solver.add(formula)
        start = time.perf_counter()
        status = solver.check()
        record = {'status': str(status), 'seconds': time.perf_counter() - start}
        if status == z3.unknown:
            record['reason'] = solver.reason_unknown()
        report['checks'][name] = record
        save(name, formula)
        if status == z3.unknown and allow_unknown:
            record['inconclusive'] = True
            record['expected'] = str(expected)
        elif status != expected:
            raise AssertionError((name, record))

    def contract(name, base, guarantee, functions, expected_error=False, retained=()):
        start = time.perf_counter()
        try:
            result = extract(base, guarantee, functions, retained=retained, timeout_ms=10000)
        except ValueError as error:
            if not expected_error or 'quantifier-free' not in str(error):
                raise
            report['extraction'][name] = {'status': 'rejected', 'reason': str(error)}
            return None
        if expected_error:
            raise AssertionError('Expected the current QF adapter to reject quantifiers')
        report['extraction'][name] = {
            'status': 'extracted', 'seconds': time.perf_counter() - start,
            'formula': result.functional.sexpr()}
        save(name + '_functional_subspec', result.functional)
        return result.functional

    route = z3.Datatype('Result_route')
    route.declare('Reject_route')
    route.declare('Accept_route', ('asPathLength', z3.IntSort()), ('med', z3.IntSort()),
                  ('localPreference', z3.IntSort()), ('communities', z3.BitVecSort(1)))
    route = route.create()
    sorts = [z3.BitVecSort(32), z3.IntSort(), z3.IntSort(), z3.IntSort(),
             z3.IntSort(), z3.BitVecSort(1)]
    formal = [z3.Const(name, sort) for name, sort in zip(
        ['network', 'prefixLength', 'metric', 'inputMed', 'inputLocalPreference', 'inputCommunities'], sorts)]
    f = z3.Function('Function_r0_route_map_IMPORT', *sorts, route)
    enabled = z3.Bool('Enabled_r0_route_map_IMPORT')
    active, accepted = z3.Bools('connection_active output_accepted')
    metric, med, lp = z3.Ints('output_metric output_med output_localPreference')
    communities = z3.BitVec('output_communities', 1)
    inputs = [z3.BitVecVal(0xcb007100, 32), z3.IntVal(24), z3.IntVal(1),
              z3.IntVal(0), z3.IntVal(100), z3.BitVecVal(0, 1)]
    application = f(*inputs)
    output = z3.If(accepted, route.Accept_route(metric, med, lp, communities), route.Reject_route)
    # Connection bindings do not depend on repair mode and do not contain native policy code.
    connection = z3.And(z3.Implies(active, application == output),
                        z3.Implies(accepted, active))
    capability = z3.Implies(z3.And(enabled, accepted), metric >= inputs[2])
    definition = z3.Implies(z3.Not(enabled), z3.ForAll(formal, f(*formal) == route.Reject_route))
    base = z3.And(definition, connection, capability, active)
    guarantee = z3.And(accepted, metric == 1, med == 0, lp == 100, communities == 0)
    wanted = application == route.Accept_route(1, 0, 100, z3.BitVecVal(0, 1))
    save('01_object_definition', definition)
    save('02_connection', connection)
    save('03_quantified_network', base)
    save('04_network_guarantee', guarantee)
    check('native_reject_feasible', z3.And(base, z3.Not(enabled), z3.Not(accepted)), z3.sat)
    check('native_cannot_accept', z3.And(base, z3.Not(enabled), guarantee), z3.unsat)
    check('opened_can_accept', z3.And(base, enabled, guarantee), z3.sat)
    check('inactive_cannot_accept', z3.And(definition, connection, z3.Not(active), accepted), z3.unsat)
    # Two references to the same object at the same inputs cannot choose different answers.
    check('shared_conflict', z3.And(definition, enabled, application == route.Reject_route,
                                    application == route.Accept_route(1, 0, 100, z3.BitVecVal(0, 1))), z3.unsat)
    contract('raw_guarded_forall', base, guarantee, [f], expected_error=True)
    # Merely conjoining the mode does not pre-process the extractor input.
    contract('open_mode_without_preprocessing', z3.And(base, enabled), guarantee, [f], expected_error=True)
    opened = z3.simplify(z3.substitute(base, (enabled, z3.BoolVal(True))))
    check('mode_substitution_equivalence', z3.And(enabled, z3.Xor(base, opened)), z3.unsat)
    opened_contract = contract('open_after_mode_substitution', opened, guarantee, [f])
    check('open_subspec_expected', z3.Xor(opened_contract, wanted), z3.unsat)
    closed = z3.simplify(z3.substitute(base, (enabled, z3.BoolVal(False))))
    contract('closed_forall', closed, guarantee, [f], expected_error=True)
    # QE is not general elimination of a universally constrained unknown function.
    goal = z3.Goal(); goal.add(closed)
    try:
        reduced = z3.TryFor(z3.Then('simplify', 'qe', 'simplify'), 3000)(goal)
        result = z3.Or(*[g.as_expr() for g in reduced])
        report['qe_closed'] = {'quantifiers_remain': any(z3.is_quantifier(n) for n in walk(result))}
        save('closed_after_qe', result)
    except z3.Z3Exception as error:
        report['qe_closed'] = {'inconclusive': str(error)}

    # A finite application instance is sufficient for this query, but not a full definition.
    instance = z3.Implies(z3.Not(enabled), application == route.Reject_route)
    finite = z3.And(instance, connection, capability, active)
    check('forall_implies_instance', z3.And(definition, z3.Not(instance)), z3.unsat)
    off_inputs = [z3.BitVecVal(0xc6336400, 32), *inputs[1:]]
    off_accept = f(*off_inputs) == route.Accept_route(1, 0, 100, z3.BitVecVal(0, 1))
    check('finite_does_not_define_uncalled_input', z3.And(finite, z3.Not(enabled), off_accept), z3.sat)
    check('forall_does_define_uncalled_input', z3.And(base, z3.Not(enabled), off_accept), z3.unsat)
    finite_contract = contract('finite_instance_modes_retained', finite, guarantee, [f], retained=[enabled])
    check('finite_subspec_expected', z3.Xor(finite_contract, z3.And(enabled, wanted)), z3.unsat)
    # Closed function substitution removes the implementation definition itself as a tautology.
    closed_rewritten = z3.simplify(z3.substitute_funs(closed, (f, route.Reject_route)))
    check('closed_function_substitution', z3.And(closed_rewritten, guarantee), z3.unsat)

    # More meaningful composition: a CLOSED route-map calls an OPEN prefix-list.
    prefix = z3.Function('Function_r0_prefix_list_MATCH', z3.BitVecSort(32), z3.IntSort(), z3.BoolSort())
    prefix_enabled = z3.Bool('Enabled_r0_prefix_list_MATCH')
    native_prefix = z3.And(formal[0] == z3.BitVecVal(0xc6336400, 32), formal[1] == 24)
    prefix_definition = z3.Implies(z3.Not(prefix_enabled), z3.ForAll(formal[:2], prefix(*formal[:2]) == native_prefix))
    parent_body = z3.If(prefix(*formal[:2]),
                       route.Accept_route(formal[2], formal[3], z3.IntVal(100), formal[5]), route.Reject_route)
    parent_definition = z3.Implies(z3.Not(enabled), z3.ForAll(formal, f(*formal) == parent_body))
    mixed = z3.And(parent_definition, prefix_definition, connection, capability, active,
                   z3.Not(enabled), prefix_enabled)
    check('closed_parent_open_child_accepts', z3.And(mixed, guarantee), z3.sat, allow_unknown=True)
    contract('mixed_parent_child_forall', mixed, guarantee, [f, prefix], expected_error=True)
    # Eliminate only the selected CLOSED, total, acyclic definition; leave the open child symbolic.
    formal_body = z3.substitute(parent_body, *[(v, z3.Var(i, v.sort())) for i, v in enumerate(formal)])
    mixed_modes = z3.substitute(mixed, (enabled, z3.BoolVal(False)), (prefix_enabled, z3.BoolVal(True)))
    mixed_qf = z3.simplify(z3.substitute_funs(mixed_modes, (f, formal_body)))
    save('mixed_after_closed_definition_substitution', mixed_qf)
    check('mixed_qf_accepts', z3.And(mixed_qf, guarantee), z3.sat)
    witness = z3.simplify(z3.substitute_funs(mixed_qf, (prefix, z3.BoolVal(True))))
    check('mixed_concrete_child_witness', z3.And(witness, guarantee), z3.sat)
    check('mixed_rewrite_under_original_definitions', z3.And(mixed, z3.Not(mixed_qf)), z3.unsat)
    # Extension witness: for every child interpretation define parent = its native expression.
    # Substitution makes its forall equation true for ALL inputs, not just the queried one.
    extended_definition = z3.simplify(z3.substitute_funs(
        z3.ForAll(formal, f(*formal) == parent_body), (f, formal_body)))
    if not z3.is_true(extended_definition):
        raise AssertionError('Failed to construct a total native parent interpretation')
    report['closed_parent_extension_witness'] = 'total definition becomes true under substitution'
    mixed_contract = contract('mixed_after_closed_definition_substitution', mixed_qf, guarantee, [prefix])
    check('mixed_subspec_expected', z3.Xor(mixed_contract, prefix(*inputs[:2])), z3.unsat)

    # Z3 can also recognize this restricted defining forall as a macro, after fixing modes.
    macro_goal = z3.Goal(); macro_goal.add(mixed_modes)
    started = time.perf_counter()
    macro_result = z3.TryFor(z3.Then('simplify', 'macro-finder', 'simplify'), 3000)(macro_goal)
    macro_qf = z3.Or(*[g.as_expr() for g in macro_result])
    report['macro_finder'] = {
        'seconds': time.perf_counter() - started,
        'quantifiers_remain': any(z3.is_quantifier(n) for n in walk(macro_qf))}
    save('mixed_after_macro_finder', macro_qf)
    check('macro_matches_explicit_definition_substitution', z3.Xor(macro_qf, mixed_qf), z3.unsat)
    macro_contract = contract('mixed_after_macro_finder', macro_qf, guarantee, [prefix])
    check('macro_subspec_expected', z3.Xor(macro_contract, prefix(*inputs[:2])), z3.unsat)

    # define-fun is an executable known-body representation, not a freely repairable function.
    define_source = '''(define-fun Native_r0_prefix_list_MATCH ((network (_ BitVec 32)) (length Int)) Bool
  (and (= network #xc6336400) (= length 24)))
(declare-fun Function_r0_prefix_list_MATCH ((_ BitVec 32) Int) Bool)
(declare-fun Enabled_r0_prefix_list_MATCH () Bool)
(define-fun Object_r0_prefix_list_MATCH ((network (_ BitVec 32)) (length Int)) Bool
  (ite Enabled_r0_prefix_list_MATCH
       (Function_r0_prefix_list_MATCH network length)
       (Native_r0_prefix_list_MATCH network length)))
(declare-fun network () (_ BitVec 32))
(declare-fun length () Int)
(assert (Object_r0_prefix_list_MATCH network length))
'''
    (args.output / 'define_fun_alternative.smt2').write_text(define_source + '(check-sat)\n')
    parsed = z3.And(*z3.parse_smt2_string(define_source))
    report['define_fun_alternative'] = {
        'quantifiers_after_parse': any(z3.is_quantifier(n) for n in walk(parsed)),
        'remaining_functions': sorted({str(n.decl().name()) for n in walk(parsed)
                                      if z3.is_app(n) and n.num_args() and n.decl().kind() == z3.Z3_OP_UNINTERPRETED}),
        'note': 'Known definitions are expanded by this Z3 parser; only the replacement UF remains.'}
    (args.output / 'report.json').write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps(report, indent=2))


if __name__ == '__main__':
    main()
