import itertools
from types import SimpleNamespace
import unittest

from predicate_experiments import fixture
from predicate_flow import Flow, Terms, OutsideModel, derive, realize, parse, coordinate


class PredicateFlowTest(unittest.TestCase):
    def solve(self, configs, spec):
        flow = Flow(configs).propagate()
        requirements = coordinate(flow, flow.obligations(spec))
        self.assertEqual(requirements['status'], 'FUNCTIONAL_REQUIREMENTS_DERIVED')
        candidate, implementation = realize(flow, requirements['decisions'])
        self.assertIsNotNone(candidate, implementation)
        emitted = Flow(candidate).propagate()
        for row in emitted.obligations(spec):
            self.assertEqual(emitted.terms.value(row['term'], emitted.baseline()), row['desired'], row['id'])
        return flow, requirements, implementation

    def test_shared_objects_and_hidden_serial_dependencies(self):
        configs, spec = fixture(prefixes=48, depth=4, leaves=8)
        flow, _, implementation = self.solve(configs, spec)
        self.assertEqual(len(flow.cells), 16)  # Four actual inputs to each of four device-local objects.
        self.assertEqual(flow.policy_evaluations, 48+16)
        self.assertEqual(len(implementation['objects']), 4)
        self.assertEqual(flow.messages, 48*12)
        cell = next(c for c in flow.cells.values() if c['device'] == 'n004' and c['input'] == ['65000:10'])
        self.assertFalse(cell['native'])  # Its failing route was hidden by n001 in concrete execution.

    def test_prefix_replication_shares_behavior_inputs(self):
        small, _ = fixture(prefixes=4)
        large, _ = fixture(prefixes=128)
        self.assertEqual(Flow(small).propagate().cells, Flow(large).propagate().cells)

    def test_long_chain_keeps_shared_predecessors(self):
        configs, spec = fixture(prefixes=4, depth=128, leaves=1)
        flow = Flow(configs).propagate()
        references = sum(len(node[1]) for node in flow.terms.nodes if node[0] in ['and', 'or'])
        self.assertEqual(references, 4*127*2)
        values = flow.terms.values(flow.baseline())
        for row in flow.obligations(spec):
            self.assertEqual(len(row['cube']), 128)
            self.assertEqual(values[row['term']], flow.terms.value(row['term'], flow.baseline()))

    def test_same_input_cannot_mean_two_things(self):
        configs, spec = fixture(prefixes=2, classes=[('65000:10',)]*2,
                               desired=[True, False], permitted=['65000:10'])
        flow = Flow(configs).propagate()
        result = derive(flow, flow.obligations(spec))
        self.assertEqual(result['status'], 'INCONSISTENT_FIXED_MODEL')
        self.assertGreaterEqual(len(result['conflict']), 2)

    def test_literal_language_cannot_match_pair_but_reject_either_member(self):
        configs, spec = fixture(prefixes=3, depth=1, leaves=1,
                               classes=[('65000:10', '65000:20'), ('65000:10',), ('65000:20',)],
                               desired=[True, False, False], permitted=['65000:30'])
        flow = Flow(configs).propagate()
        required = derive(flow, flow.obligations(spec))
        self.assertEqual(required['status'], 'FUNCTIONAL_REQUIREMENTS_DERIVED')
        candidate, result = realize(flow, required['decisions'])
        self.assertIsNone(candidate)
        self.assertEqual(result['status'], 'NO_IMPLEMENTATION_IN_LITERAL_LANGUAGE')

    def test_protected_negative_has_witness_even_when_already_satisfied(self):
        configs, spec = fixture(prefixes=4, depth=2, leaves=1)
        flow, result, _ = self.solve(configs, spec)
        for row in flow.obligations(spec):
            if not row['desired'] and row['cube'] is not None:
                self.assertTrue(any(k in result['decisions'] and result['decisions'][k] != v
                                    for k, v in row['cube'].items()))

    def test_fixed_send_community_loss_is_language_failure(self):
        configs, spec = fixture(prefixes=4, depth=1, leaves=1)
        configs['n000'] = '\n'.join(line for line in configs['n000'].split('\n') if 'send-community' not in line)
        flow = Flow(configs).propagate()
        result = derive(flow, flow.obligations(spec))
        # Equal empty inputs encounter contradictory positive and negative obligations.
        self.assertEqual(result['status'], 'INCONSISTENT_FIXED_MODEL')

    def test_local_implementation_feedback_moves_a_negative_witness(self):
        configs, spec = fixture(prefixes=3, depth=2, leaves=1,
                               classes=[('65000:10', '65000:20'), ('65000:10',), ('65000:20',)],
                               desired=[True, False, False], permitted=['65000:30'])
        flow = Flow(configs).propagate()
        abstract = derive(flow, flow.obligations(spec))
        self.assertIsNone(realize(flow, abstract['decisions'])[0])
        _, result, implementation = self.solve(configs, spec)
        self.assertTrue(result['implementation_feedback'])
        self.assertEqual(len(implementation['objects']), 2)

    def test_greedy_stall_is_not_reported_as_global_impossibility(self):
        terms = Terms()
        cells = {key: dict(device=node, name='C', input=tags, native=False) for key, node, tags in
                 [('a_pair', 'a', ['1:1', '1:2']), ('a_one', 'a', ['1:1']), ('a_two', 'a', ['1:2']),
                  ('b_pair', 'b', ['1:1', '1:2']), ('b_one', 'b', ['1:1'])]}
        variables = {key: terms.var(key) for key in cells}
        flow = SimpleNamespace(terms=terms, cells=cells, baseline=lambda: {key: False for key in cells})
        rows = []
        for i, (keys, desired) in enumerate([(['a_pair', 'b_pair'], True), (['a_one', 'b_one'], False), (['a_two'], False)]):
            term = terms.combine('and', *(variables[k] for k in keys))
            rows.append(dict(id=str(i), term=term, cube=terms.cube(term), desired=desired))
        result = coordinate(flow, rows)
        self.assertEqual(result['status'], 'UNRESOLVED_IMPLEMENTATION_CHOICES')
        # There is an alternative realizable witness assignment, which greedy does not search.
        alternative = dict(a_pair=True, b_pair=True, a_one=True, a_two=False, b_one=False)
        self.assertTrue(all(terms.value(row['term'], alternative) == row['desired'] for row in rows))

    def test_negative_already_implied_by_positive_requirements_needs_no_new_choice(self):
        terms = Terms()
        variable = terms.var('x')
        flow = SimpleNamespace(terms=terms, cells={'x': dict(device='a', name='C', input=['1:1'], native=True)},
                               baseline=lambda: {'x': True})
        rows = [dict(id='positive', term=variable, cube={'x': True}, desired=True),
                dict(id='negative', term=terms.negate(variable), cube={'x': False}, desired=False)]
        self.assertEqual(coordinate(flow, rows)['status'], 'FUNCTIONAL_REQUIREMENTS_DERIVED')

    def test_default_permit_after_deny_means_negative_function_literal(self):
        configs, spec = fixture(prefixes=4, depth=1, leaves=1)
        configs['n001'] = configs['n001'].replace('route-map FILTER permit 10', 'route-map FILTER deny 10')
        configs['n001'] = configs['n001'].replace('end\n', 'route-map FILTER permit 20\nend\n')
        flow, _, _ = self.solve(configs, spec)
        positive = next(row for row in flow.obligations(spec) if row['desired'])
        self.assertEqual(set(positive['cube'].values()), {False})

    def test_fail_closed_for_semantics_we_do_not_model(self):
        configs, _ = fixture(prefixes=4)
        with self.assertRaises(OutsideModel):
            parse(configs['n001'].replace(' match community SHARED', ' match community SHARED\n set local-preference 250'))
        duplicate_as = dict(configs)
        duplicate_as['n002'] = duplicate_as['n002'].replace('router bgp 64514', 'router bgp 64512')
        with self.assertRaises(OutsideModel):
            Flow(duplicate_as)
        missing = dict(configs)
        missing['n000'] = '\n'.join(line for line in missing['n000'].split('\n') if not line.startswith('ip route '))
        with self.assertRaises(OutsideModel):
            Flow(missing)

    def test_alternative_attribute_outputs_are_not_cartesianized(self):
        configs, _ = fixture(prefixes=4, depth=1)
        configs['n001'] = configs['n001'].replace('end\n', ' set community 65000:90\nroute-map FILTER permit 20\n set community 65000:91\nend\n')
        with self.assertRaises(OutsideModel):
            Flow(configs).propagate()

    def test_uniform_negative_selection_against_exhaustive_small_oracle(self):
        terms = Terms()
        variables = [terms.var(k) for k in ['a', 'b', 'c']]
        guards = [terms.combine('and', *[variables[i] for i in range(3) if mask & (1 << i)]) for mask in range(8)]
        flow = SimpleNamespace(terms=terms, baseline=lambda: dict(a=True, b=False, c=True))
        for left, right, desired_left, desired_right in itertools.product(guards, guards, [False, True], [False, True]):
            rows = [dict(id=str(i), term=t, desired=d, cube=terms.cube(t))
                    for i, (t, d) in enumerate([(left, desired_left), (right, desired_right)])]
            expected = any(all(terms.value(row['term'], dict(zip(['a', 'b', 'c'], values))) == row['desired'] for row in rows)
                           for values in itertools.product([False, True], repeat=3))
            result = derive(flow, rows)
            self.assertEqual(result['status'] == 'FUNCTIONAL_REQUIREMENTS_DERIVED', expected)
            if expected:
                # Every unspecified cell can vary without invalidating the selected obligations.
                for values in itertools.product([False, True], repeat=3):
                    assignment = dict(zip(['a', 'b', 'c'], values)) | result['decisions']
                    self.assertTrue(all(terms.value(row['term'], assignment) == row['desired'] for row in rows))


if __name__ == '__main__':
    unittest.main()
