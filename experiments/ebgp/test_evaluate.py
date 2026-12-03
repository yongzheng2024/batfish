import unittest
from run import evaluate


class IntentEvaluationTest(unittest.TestCase):
    def evaluate_route(self, routes, **extra):
        intent = dict(id='p', kind='main_rib', node='r', prefix='192.0.2.0/24', present=True)
        intent.update(extra)
        return evaluate({'main_ribs': {'r/default': routes}}, {'targets': [intent], 'protect': []})['all_passed']

    def test_wrong_next_hop_is_not_reachability_success(self):
        route = {'prefix': '192.0.2.0/24', 'next_hop_ip': '10.0.0.2'}
        self.assertFalse(self.evaluate_route([route], next_hop='10.0.0.1'))

    def test_extra_selected_path_is_rejected(self):
        routes = [{'prefix': '192.0.2.0/24', 'next_hop_ip': ip} for ip in ['10.0.0.1', '10.0.0.2']]
        self.assertFalse(self.evaluate_route(routes, next_hop='10.0.0.1'))

    def test_negative_intent_checks_exact_prefix(self):
        self.assertTrue(self.evaluate_route([{'prefix': '0.0.0.0/0', 'next_hop_ip': '10.0.0.1'}], present=False))

    def test_missing_router_is_error_not_absence(self):
        with self.assertRaises(KeyError):
            evaluate({'main_ribs': {}}, {'targets': [dict(id='p', kind='main_rib', node='r', prefix='p', present=False)], 'protect': []})

    def test_session_requires_both_ebgp_directions(self):
        spec = {'targets': [dict(id='s', kind='session', node='r', peer='s', present=True)], 'protect': []}
        one = {'source': 'r', 'target': 's', 'ebgp': True}
        self.assertFalse(evaluate({'sessions': [one]}, spec)['all_passed'])
        self.assertTrue(evaluate({'sessions': [one, {'source': 's', 'target': 'r', 'ebgp': True}]}, spec)['all_passed'])

    def test_protection_failure_rejects_candidate(self):
        spec = {'targets': [], 'protect': [dict(id='p', kind='main_rib', node='r', prefix='192.0.2.0/24', present=True)]}
        self.assertFalse(evaluate({'main_ribs': {'r/default': []}}, spec)['all_passed'])


if __name__ == '__main__':
    unittest.main()
