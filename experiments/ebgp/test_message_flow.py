import itertools
import unittest

from message_experiments import diamond, diamonds, greedy_trap, branches, parallel_traps, suppressed_backup
from message_flow import MessageFlow
from message_guards import Guards, WorkLimit
from message_repair import negotiate
from predicate_flow import Flow, coordinate, realize
from predicate_flow import OutsideModel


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

    def test_path_projection_preserves_conditional_loop_membership(self):
        flow = MessageFlow(diamonds(stages=3, prefixes=1)[0]).propagate()
        keys = list(flow.cells)
        self.assertEqual(len(keys), 3)
        for bits in itertools.product([False, True], repeat=3):
            assignment = dict(zip(keys, bits))
            concrete = flow.concrete(assignment)
            path = concrete['n009', '172.20.0.0/24'][0].as_path
            expected = []
            for stage in reversed(range(3)):
                expected += [64512+3*stage+(1 if bits[stage] else 2), 64512+3*stage]
            self.assertEqual(path, tuple(expected))
            for (node, _), variants in flow.selected.items():
                for shape, message in variants.items():
                    active = flow.paths.concrete(message, assignment)
                    if active is None: continue
                    self.assertEqual(len(active), shape.length)
                    self.assertNotIn(flow.routers[node].asn, active)
                    for asn in range(64512, 64522):
                        self.assertEqual(flow.terms.value(flow.paths.contains(message, asn), assignment), asn in active)

    def test_many_diamonds_do_not_enumerate_complete_paths(self):
        configs, spec = diamonds(stages=24, prefixes=2)
        flow, result, _ = self.repair(configs, spec)
        self.assertLessEqual(flow.max_variants, 3)
        self.assertLess(flow.messages, 1000)
        self.assertEqual(result['stats']['components'], 24)

    def test_separate_inputs_of_one_object_are_one_component(self):
        from types import SimpleNamespace
        g = Guards()
        cells = {k: dict(device='n', name='C', input=[tag], native=False)
                 for k, tag in [('x', '1:1'), ('y', '1:2')]}
        flow = SimpleNamespace(terms=g, cells=cells)
        rows = [dict(id=k, term=g.var(k), desired=True) for k in cells]
        self.assertEqual(negotiate(flow, rows)['stats']['components'], 1)

    def test_guard_and_message_budgets_fail_closed(self):
        configs, _ = diamond()
        with self.assertRaises(WorkLimit): MessageFlow(configs, guard_limit=3).propagate()
        with self.assertRaises(WorkLimit): MessageFlow(configs, message_limit=2).propagate()

    def test_independent_traps_backtrack_without_global_cartesian_search(self):
        _, result, _ = self.repair(*parallel_traps(16))
        self.assertEqual(result['stats']['components'], 16)
        self.assertEqual(result['stats']['backtracks'], 16)
        self.assertLess(result['stats']['decisions_tried'], 16*10)

    def test_export_rejection_does_not_export_the_runner_up(self):
        configs, spec = suppressed_backup()
        # The backup is permitted, but unavailable to export until best-path changes.
        configs['n003'] = configs['n003'].replace('EXIT permit 65000:99', 'EXIT permit 65000:30')
        flow = MessageFlow(configs).propagate()
        self.assertFalse(flow.concrete()['n004', '172.20.0.0/24'])
        self.assertTrue(flow.concrete()['n004', '172.20.1.0/24'])
        self.repair(configs, spec)

    def test_joint_path_choice_and_downstream_filter(self):
        flow, result, _ = self.repair(*suppressed_backup())
        objects = {flow.cells[key]['device'] for key in result['decisions']}
        self.assertEqual(objects, {'n001', 'n003'})

    def test_default_exact_path_ties_are_not_silently_router_id_ties(self):
        configs, _ = diamond()
        configs['n001'] = (configs['n001'].replace('set local-preference 250', 'set local-preference 150')
                           .replace('set local-preference 50', 'set local-preference 150')
                           .replace('set metric 5\n', 'set metric 20\n').replace('set metric 50\n', 'set metric 20\n'))
        with self.assertRaisesRegex(OutsideModel, 'EXACT_PATH'): MessageFlow(configs).propagate()
        configs['n003'] = configs['n003'].replace('router bgp 64515\n', 'router bgp 64515\n bgp bestpath as-path multipath-relax\n')
        self.assertTrue(MessageFlow(configs).propagate().concrete()['n003', '172.20.0.0/24'])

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
