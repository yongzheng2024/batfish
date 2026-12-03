import unittest
from frontier import candidates


CONFIG = '''ip prefix-list P seq 5 permit 192.0.2.0/24
ip community-list standard C permit 65001:42
route-map IMPORT permit 10
 match ip address prefix-list P
 match community C
 set local-preference 200
'''


def observed(communities):
    return {'route_message_observation': {'samples': [dict(stage='IMPORT_POLICY_REJECT', action='ADD',
            source='s', target='r', policy='IMPORT', input=dict(prefix='192.0.2.0/24', communities=communities))]}}


class WitnessCandidateTest(unittest.TestCase):
    def test_candidate_uses_actual_message_value(self):
        edits = candidates({'r': CONFIG}, observed(['65000:42']), '192.0.2.0/24')
        self.assertEqual(len(edits), 1)
        self.assertEqual(edits[0]['new'], 'ip community-list standard C permit 65000:42')
        self.assertEqual(edits[0]['node'], 'r')

    def test_missing_community_does_not_invent_value(self):
        self.assertEqual(candidates({'r': CONFIG}, observed([]), '192.0.2.0/24'), [])

    def test_multi_entry_object_is_outside_supported_semantics(self):
        cfg = CONFIG + 'ip community-list standard C deny 65000:1\n'
        self.assertEqual(candidates({'r': cfg}, observed(['65000:42']), '192.0.2.0/24'), [])

    def test_unknown_extra_guard_is_not_ignored(self):
        cfg = CONFIG + ' match as-path OTHER\n'
        self.assertEqual(candidates({'r': cfg}, observed(['65000:42']), '192.0.2.0/24'), [])

    def test_withdrawal_is_not_an_available_route_witness(self):
        snapshot = observed(['65000:42'])
        snapshot['route_message_observation']['samples'][0]['action'] = 'WITHDRAW'
        self.assertEqual(candidates({'r': CONFIG}, snapshot, '192.0.2.0/24'), [])


if __name__ == '__main__':
    unittest.main()
