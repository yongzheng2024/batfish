import unittest

import z3

from speclens.utils.functional_subspec import (
    FiniteFunctions, extract, instantiate, scalars, validate_candidate,
)


class FunctionalSubspecTest(unittest.TestCase):
    def test_predicate_contract_preserves_bad_completions(self):
        x, hidden = z3.Bools('prefix_x native_hidden')
        f = z3.Function('predicate', z3.BoolSort(), z3.BoolSort())
        # Merely projecting B & G would accept f(x), despite a hidden bad completion.
        result = extract(z3.BoolVal(True), z3.And(hidden, f(x)), [f])
        self.assertTrue(z3.is_false(z3.simplify(result.functional)))
        self.assertFalse(result.positive_projection_certified)
        required = extract(z3.BoolVal(True), f(x), [f])
        solver = z3.Solver(); solver.add(z3.Xor(required.functional, f(x)))
        self.assertEqual(solver.check(), z3.unsat)

    def test_shared_equal_input_conflict(self):
        x, y = z3.Ints('input_x input_y')
        f = z3.Function('shared', z3.IntSort(), z3.BoolSort())
        result = extract(z3.And(x == y, f(x), z3.Not(f(y))), z3.BoolVal(True), [f])
        solver = z3.Solver(); solver.add(result.functional)
        self.assertEqual(solver.check(), z3.unsat)

    def test_device_identity_is_not_input(self):
        x = z3.Int('input_x')
        a = z3.Function('device_a', z3.IntSort(), z3.BoolSort())
        b = z3.Function('device_b', z3.IntSort(), z3.BoolSort())
        result = extract(z3.And(a(x), z3.Not(b(x))), z3.BoolVal(True), [a, b])
        solver = z3.Solver(); solver.add(result.functional)
        self.assertEqual(solver.check(), z3.sat)

    @staticmethod
    def policy():
        datatype = z3.Datatype('TestPolicyResult')
        datatype.declare('reject')
        datatype.declare('accept', ('metric', z3.IntSort()), ('communities', z3.BitVecSort(2)))
        return datatype.create()

    def test_datatype_result_and_serialization(self):
        result = self.policy()
        x, hidden = z3.Ints('input_x hidden_output')
        f = z3.Function('route', z3.IntSort(), result)
        base = z3.And(result.is_accept(f(x)), hidden == result.metric(f(x)), hidden >= x)
        contract = extract(base, hidden == x + 1, [f])
        solver = z3.Solver(); solver.add(contract.functional)
        reread = z3.parse_smt2_string(solver.to_smt2())
        solver2 = z3.Solver(); solver2.add(reread)
        self.assertEqual(solver2.check(), z3.sat)
        solver.add(result.metric(f(x)) != x + 1)
        self.assertEqual(solver.check(), z3.unsat)

    def test_reject_selectors_are_shared_not_independent_payloads(self):
        result = self.policy()
        f = z3.Function('route', z3.IntSort(), result)
        base = z3.And(f(1) == result.reject, f(2) == result.reject,
                      result.metric(f(1)) != result.metric(f(2)))
        adapter = FiniteFunctions([base], [f])
        lowered = adapter.lower(base)
        adapter.check_forward_correspondence(base, lowered)
        solver = z3.Solver(); solver.add(lowered, *adapter.congruence)
        self.assertEqual(solver.check(), z3.unsat)

    def test_nested_applications_have_congruence_after_lowering(self):
        x = z3.Int('input_x')
        f = z3.Function('first', z3.IntSort(), z3.IntSort())
        g = z3.Function('second', z3.IntSort(), z3.BoolSort())
        base = z3.And(f(x) == x, g(f(x)) != g(x))
        contract = extract(base, z3.BoolVal(True), [f, g])
        solver = z3.Solver(); solver.add(contract.functional)
        self.assertEqual(solver.check(), z3.unsat)

    def test_same_candidate_covers_both_external_contexts(self):
        x, output = z3.Bools('external_x output')
        f = z3.Function('shared', z3.BoolSort(), z3.BoolSort())
        # Caller identity x is NOT observable when the object argument is always true.
        base = output == f(z3.BoolVal(True))
        guarantee = output == x
        for body in (z3.BoolVal(True), z3.BoolVal(False)):
            report = validate_candidate(base, z3.BoolVal(True), guarantee, [x], {f: body})
            self.assertFalse(report['valid'])
            self.assertEqual(report['bad_completion'], 'sat')
        # A legitimate argument can distinguish x; one shared implementation now works.
        report = validate_candidate(output == f(x), z3.BoolVal(True), guarantee,
                                    [x], {f: z3.Var(0, z3.BoolSort())})
        self.assertTrue(report['valid'])

    def test_candidate_cannot_win_by_making_a_context_infeasible(self):
        x = z3.Bool('external_x')
        f = z3.Function('policy', z3.BoolSort(), z3.BoolSort())
        report = validate_candidate(z3.And(f(x), x), z3.BoolVal(True), z3.BoolVal(True),
                                    [x], {f: z3.BoolVal(True)})
        self.assertFalse(report['valid'])
        self.assertEqual(report['infeasible_context'], 'sat')

    def test_candidate_must_not_capture_network_state(self):
        x = z3.Bool('external_x')
        f = z3.Function('policy', z3.BoolSort(), z3.BoolSort())
        with self.assertRaisesRegex(ValueError, 'capture'):
            instantiate(f(x), {f: x})

    def test_unsupported_uf_is_rejected(self):
        f = z3.Function('unknown', z3.IntSort(), z3.IntSort())
        with self.assertRaisesRegex(ValueError, 'Unregistered'):
            FiniteFunctions([f(1) == 0], [])

    def test_projection_preserves_retained_coordinates_and_cycles(self):
        from speclens.utils.functional_subspec import project, eliminate
        x, y, retained = z3.Ints('hidden_x hidden_y retained')
        for base in (z3.And(x == y + 1, y == retained, retained >= 0),
                     z3.And(x == y + 1, y == x + 1),
                     z3.And(x == retained, retained == 24)):
            projected = project(base, {x, y})
            difference = eliminate(z3.Xor(z3.Exists([x, y], base), projected))
            solver = z3.Solver(); solver.add(difference)
            self.assertEqual(solver.check(), z3.unsat)

    def test_serialization_of_quoted_quantifier_names(self):
        from speclens.tools.extract_functional_subspec import save_smt
        from pathlib import Path
        import tempfile
        x = z3.Int('0_route_metric'); y = z3.Int('0_route-permitted_value')
        formula = z3.And(z3.Exists([x], x > y), z3.Not(z3.Exists([x], x == y)))
        with tempfile.TemporaryDirectory() as temporary:
            save_smt(Path(temporary) / 'raw.smt2', formula)

    def test_external_boundary_rejects_internal_outputs(self):
        from speclens.tools.extract_functional_subspec import Problem
        problem = Problem('(declare-const external Int)(declare-const output Int)(assert (= output external))',
                          {'schemaVersion': 1, 'objects': [], 'externalContext': ['external']})
        self.assertEqual(len(problem.external_context(['external'])), 1)
        with self.assertRaisesRegex(ValueError, 'external compiler input'):
            problem.external_context(['output'])

    def test_candidate_formals_do_not_collide_with_native_names(self):
        from speclens.tools.extract_functional_subspec import Problem
        problem = Problem('(declare-fun F (Int) Bool)(declare-const argument0 Int)(assert (F argument0))',
            {'schemaVersion': 1, 'objects': [{'function': 'F', 'domain': ['Int'], 'range': 'Bool',
                                            'enabled': 'mode'}], 'externalContext': ['argument0']})
        function = problem.functions['F']
        native = z3.Int('argument0')
        actual = instantiate(function(native), problem.candidates({'F': '(> argument0 0)'}))
        solver = z3.Solver(); solver.add(z3.Xor(actual, native > 0))
        self.assertEqual(solver.check(), z3.unsat)

    def test_candidate_rejects_undefined_datatype_payload(self):
        result = self.policy()
        f = z3.Function('candidate_route', z3.IntSort(), result)
        body = result.accept(result.metric(result.reject), z3.BitVecVal(0, 2))
        with self.assertRaisesRegex(ValueError, 'partial operator'):
            instantiate(f(1), {f: body})

    def test_candidate_rejects_undefined_integer_division(self):
        f = z3.Function('candidate_int', z3.IntSort(), z3.IntSort())
        with self.assertRaisesRegex(ValueError, 'partial operator'):
            instantiate(f(1), {f: z3.Var(0, z3.IntSort()) / 0})


if __name__ == '__main__':
    unittest.main()
