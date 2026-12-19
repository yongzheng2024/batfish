import unittest
import z3
from speclens.utils.native_objects import NativeObjects
from speclens.utils.functional_subspec import extract


class NativeObjectsTest(unittest.TestCase):
    def test_query_defaults_open_all_and_replays_explicit_modes(self):
        from speclens.tools.extract_functional_subspec import Problem

        declarations = ['(declare-const output Bool)']
        objects = []
        for name, body in [('Child', 'false'), ('Parent', '(Child x)')]:
            flag = 'Enabled_' + name
            definition = f'(=> (not {flag}) (forall ((x Int)) (= ({name} x) {body})))'
            declarations.extend([f'(declare-const {flag} Bool)', f'(declare-fun {name} (Int) Bool)',
                                 f'(assert {definition})'])
            objects.append({'function': name, 'domain': ['Int'], 'range': 'Bool',
                            'repairable': True, 'enabled': flag, 'definition': definition})
        declarations.append('(assert (= output (Parent 1)))')
        problem = Problem('\n'.join(declarations), {'schemaVersion': 2, 'objects': objects})
        output = z3.Bool('output')
        self.assertEqual(problem.query_modes({}), {'Child': True, 'Parent': True})
        self.equivalent(problem.modes({}), output == problem.functions['Parent'](1))
        child_only = {'modes': {'Parent': False, 'Child': True}}
        self.equivalent(problem.modes(child_only), output == problem.functions['Child'](1))
        self.equivalent(problem.modes({'modes': problem.repair_modes(False)}), z3.Not(output))
        with self.assertRaisesRegex(ValueError, 'every repairable object'):
            problem.modes({'modes': {'Parent': False}})

    def test_review_fragment_preserves_configuration_bindings(self):
        from speclens.tools.export_object_review import select_assertions
        x = z3.Int('input')
        permit, unrelated = z3.Bools('Config_permit unrelated_network_state')
        f = z3.Function('ReviewPredicate', z3.IntSort(), z3.BoolSort())
        body = z3.If(z3.BoolVal(True), permit, z3.BoolVal(False))
        definition = z3.ForAll([x], f(x) == body)
        binding = z3.Not(permit)
        selected = select_assertions([definition, binding, unrelated], [f], [permit])
        self.assertEqual(len(selected), 2)
        self.assertTrue(z3.eq(selected[0], definition))
        self.assertTrue(z3.eq(selected[1], binding))
        solver = z3.Solver(); solver.add(definition, f(17))
        self.assertEqual(solver.check(), z3.sat)  # Incomplete excerpt can change configuration.
        solver.add(*selected)
        self.assertEqual(solver.check(), z3.unsat)

    def problem(self, declarations, constraints, configuration=()):
        # Exercise asserted definitions, including rejection of metadata-only axioms.
        base = z3.And(*constraints)
        expressions = {x.sexpr(): x for x in constraints}
        objects, functions = {}, {}
        for function, mode, definition in declarations:
            name = str(function.name())
            functions[name] = function
            if mode is not None:
                expressions[mode.sexpr()] = mode
            objects[name] = {'repairable': mode is not None,
                             'enabled': mode.sexpr() if mode is not None else 'false',
                             'definition': definition.sexpr()}
            expressions[definition.sexpr()] = definition
        for c in configuration:
            expressions[c.sexpr()] = c
        return NativeObjects(base, objects, functions, expressions.__getitem__,
                             [c.sexpr() for c in configuration])

    def equivalent(self, first, second):
        solver = z3.Solver(); solver.add(z3.Xor(first, second))
        self.assertEqual(solver.check(), z3.unsat)

    def test_closed_parent_open_child_and_guarantee_rewriting(self):
        x = z3.Int('formal')
        child = z3.Function('Child', z3.IntSort(), z3.BoolSort())
        parent = z3.Function('Parent', z3.IntSort(), z3.BoolSort())
        enabled = z3.Bool('Enabled_child')
        cd = z3.Implies(z3.Not(enabled), z3.ForAll([x], child(x) == (x > 5)))
        pd = z3.ForAll([x], parent(x) == child(x + 1))
        output = z3.Bool('output')
        p = self.problem([(child, enabled, cd), (parent, None, pd)], [cd, pd, output == parent(2)])
        qf = p.network_for({'Child': True})
        self.equivalent(qf, output == child(3))
        self.equivalent(p.normalize(parent(7), {'Child': True}), child(8))
        subspec = extract(qf, output, [child]).functional
        self.equivalent(subspec, child(3))
        self.equivalent(p.network_for({'Child': False}), z3.Not(output))

    def test_all_parent_child_modes(self):
        x = z3.Int('input'); a, b = z3.Bools('enabled_parent enabled_child')
        parent = z3.Function('Parent_modes', z3.IntSort(), z3.IntSort())
        child = z3.Function('Child_modes', z3.IntSort(), z3.IntSort())
        pd = z3.Implies(z3.Not(a), z3.ForAll([x], parent(x) == child(x) + 2))
        cd = z3.Implies(z3.Not(b), z3.ForAll([x], child(x) == x + 1))
        y = z3.Int('output')
        p = self.problem([(parent, a, pd), (child, b, cd)], [pd, cd, y == parent(1)])
        for pa in [False, True]:
            for ch in [False, True]:
                value = parent(1) if pa else child(1) + 2 if ch else z3.IntVal(4)
                self.equivalent(p.network_for({'Parent_modes': pa, 'Child_modes': ch}), y == value)

    def test_two_argument_order_and_config_constants(self):
        x, y, c = z3.Ints('formal_x formal_y config_value')
        f = z3.Function('TwoArguments', z3.IntSort(), z3.IntSort(), z3.IntSort())
        d = z3.ForAll([x, y], f(x, y) == x - y + c)
        p = self.problem([(f, None, d)], [d, c == 10, f(8, 3) == 15], [c])
        self.equivalent(p.network_for({}), c == 10)

    def test_cycle_is_rejected_even_if_modes_open(self):
        x = z3.Int('x'); mode = z3.Bool('mode')
        f = z3.Function('Recursive', z3.IntSort(), z3.IntSort())
        d = z3.Implies(z3.Not(mode), z3.ForAll([x], f(x) == f(x + 1)))
        with self.assertRaisesRegex(ValueError, 'Cyclic'):
            self.problem([(f, mode, d)], [d])

    def test_finite_instance_is_not_a_definition(self):
        x = z3.Int('x'); f = z3.Function('Finite', z3.IntSort(), z3.IntSort())
        d = z3.ForAll([x], f(0) == x)
        with self.assertRaisesRegex(ValueError, 'every formal'):
            self.problem([(f, None, d)], [d])

    def test_missing_asserted_definition_is_rejected(self):
        x = z3.Int('x'); f = z3.Function('Missing', z3.IntSort(), z3.IntSort())
        d = z3.ForAll([x], f(x) == x)
        with self.assertRaisesRegex(ValueError, 'not asserted'):
            self.problem([(f, None, d)], [f(1) == 1])

    def test_captured_network_state_is_rejected(self):
        x, hidden = z3.Ints('x hidden_native')
        f = z3.Function('Capture', z3.IntSort(), z3.IntSort())
        d = z3.ForAll([x], f(x) == hidden)
        with self.assertRaisesRegex(ValueError, 'captures state'):
            self.problem([(f, None, d)], [d])

    def test_unrecognized_quantifier_is_rejected(self):
        x = z3.Int('x'); predicate = z3.Function('Extra', z3.IntSort(), z3.BoolSort())
        p = self.problem([], [z3.ForAll([x], predicate(x))])
        with self.assertRaisesRegex(ValueError, 'Unsupported quantifier'):
            p.network_for({})


if __name__ == '__main__':
    unittest.main()
