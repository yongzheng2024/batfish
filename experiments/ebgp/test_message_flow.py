import itertools
import unittest

from message_experiments import diamond, greedy_trap, branches
from message_flow import MessageFlow
from message_guards import Guards, WorkLimit
from message_repair import negotiate
from predicate_flow import Flow, coordinate, realize


class GuardTest(unittest.TestCase):
    def test_boolean_operations_and_restriction_against_truth_table(self):
        g = Guards()
        a, b, c = [g.var(k) for k in 'abc']
        expression = g.combine('or', g.combine('and', a, g.negate(b)), g.combine('and', b, c))
        self.assertEqual(g.combine('or', a, g.negate(a)), 1)
        self.assertEqual(g.combine('and', expression, expression), expression)
        for values in itertools.product([False, True], repeat=3):
            assignment = dict(zip('abc', values))
            expected = (assignment['a'] and not assignment['b']) or (assignment['b'] and assignment['c'])
            self.assertEqual(g.value(expression, assignment), expected)
            for key in 'abc':
                self.assertEqual(g.value(g.restrict(expression, {key: assignment[key]}), assignment), expected)
        self.assertEqual(g.support(expression), set('abc'))


class MessageTest(unittest.TestCase):
    def repair(self, configs, spec):
        flow = MessageFlow(configs).propagate()
        result = negotiate(flow, flow.obligations(spec))
        self.assertEqual(result['status'], 'FUNCTIONAL_REQUIREMENTS_DERIVED', result)
        candidate, _ = realize(flow, result['decisions'])
        self.assertIsNotNone(candidate)
        changed = MessageFlow(candidate).propagate()
        self.assertTrue(all(changed.terms.value(row['term'], changed.baseline()) == row['desired']
                            for row in changed.obligations(spec)))
        return flow, result, changed

    def test_reselection_repairs_the_old_greedy_trap(self):
        configs, spec = greedy_trap()
        old = Flow(configs).propagate()
        self.assertEqual(coordinate(old, old.obligations(spec))['status'], 'UNRESOLVED_IMPLEMENTATION_CHOICES')
        _, result, _ = self.repair(configs, spec)
        self.assertGreater(result['stats']['backtracks'], 0)
        self.assertGreater(result['stats']['learned_conflicts'], 0)

    def test_search_budget_is_unknown_not_no_solution(self):
        configs, spec = greedy_trap()
        flow = MessageFlow(configs).propagate()
        self.assertEqual(negotiate(flow, flow.obligations(spec), budget=2)['status'], 'UNKNOWN_SEARCH_BUDGET')

    def test_competing_paths_switch_on_local_preference(self):
        flow, _, changed = self.repair(*diamond())
        key = 'n003', '172.20.0.0/24'
        self.assertNotEqual(flow.concrete()[key][0].via, changed.concrete()[key][0].via)
        self.assertEqual(changed.concrete()[key][0].attributes.local_preference, 250)
        self.assertEqual(changed.concrete()[key][0].attributes.communities, frozenset(['65000:10']))

    def test_med_competition_is_modeled(self):
        _, _, changed = self.repair(*diamond(metric=True))
        route = changed.concrete()['n003', '172.20.0.0/24'][0]
        self.assertEqual((route.attributes.local_preference, route.attributes.metric), (150, 5))

    def test_replaced_announcements_withdraw_the_old_selected_route(self):
        flow, _, changed = self.repair(*diamond(long_path=True))
        self.assertGreater(flow.withdrawals, 0)
        route = changed.concrete()['n003', '172.20.0.0/24'][0]
        self.assertEqual(len(route.as_path), 3)
        self.assertEqual(route.attributes.communities, frozenset(['65000:10']))

    def test_overwriting_branches_merge_whole_attribute_tuples(self):
        configs, _ = branches(stages=12)
        flow = MessageFlow(configs).propagate()
        variants = flow.selected['n013', '172.20.0.0/24']
        self.assertEqual(len(variants), 2)
        pairs = {(tuple(sorted(r.attributes.communities)), r.attributes.local_preference, r.attributes.metric) for r in variants}
        self.assertEqual(pairs, {(('65000:10',), 250, 5), (('65000:20',), 50, 50)})
        self.assertEqual(flow.max_variants, 2)

    def test_nonmergeable_attributes_exhaust_budget_explicitly(self):
        configs, _ = branches(stages=7, additive=True, prefixes=1)
        with self.assertRaises(WorkLimit):
            MessageFlow(configs, variant_limit=16).propagate()

    def test_one_selected_route_per_assignment(self):
        flow = MessageFlow(diamond(prefixes=2)[0]).propagate()
        keys = list(flow.cells)
        for bits in itertools.product([False, True], repeat=len(keys)):
            selected = flow.concrete(dict(zip(keys, bits)))
            self.assertTrue(all(len(routes) == 1 for routes in selected.values()))

    def test_independent_objects_are_separate_repair_components(self):
        # Create independently named filters in one small symbolic input; same object,
        # different input must stay coupled, while separate objects may be independent.
        from types import SimpleNamespace
        g = Guards(); cells = {}; rows = []
        for i in range(24):
            key = f'cell{i}'
            cells[key] = dict(device=f'n{i}', name='C', input=['1:1'], native=False)
            rows.append(dict(id=key, term=g.var(key), desired=True))
        flow = SimpleNamespace(terms=g, cells=cells)
        result = negotiate(flow, rows)
        self.assertEqual(result['status'], 'FUNCTIONAL_REQUIREMENTS_DERIVED')
        self.assertEqual(result['stats']['components'], 24)
        self.assertEqual(result['stats']['decisions_tried'], 24)


if __name__ == '__main__': unittest.main()
