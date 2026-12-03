import unittest
from inspect_missing import inspect


def device(asn, address, peers=None, networks=None, statics=None):
    return dict(asn=asn, interfaces=[dict(name='eth0', address=address, network='10.0.0.0/30')],
                peers=peers or {}, network_statements=networks or [], static_statements=statics or [])


class MissingEvidenceTest(unittest.TestCase):
    def test_absent_both_peer_objects_still_have_inventory_candidate(self):
        devices = {'a': device(1, '10.0.0.1'), 'b': device(2, '10.0.0.2')}
        spec = {'targets': [dict(id='s', kind='session', node='a', peer='b', present=True)]}
        snapshot = {'sessions': []}
        result = inspect(devices, snapshot, spec)
        endpoints = result['gaps'][0]['direct_subnet_candidates'][0]['endpoints']
        self.assertTrue(all(x['state'] == 'missing_peer_object' for x in endpoints))
        self.assertEqual(snapshot['sessions'], [])

    def test_configured_but_inactive_backing_is_not_treated_as_active(self):
        prefix = '192.0.2.0/24'
        devices = {'a': device(1, '10.0.0.1', networks=[prefix], statics=[dict(prefix=prefix, next_hop='10.9.9.9')])}
        spec = {'targets': [dict(id='p', kind='main_rib', prefix=prefix, present=True)]}
        result = inspect(devices, {'main_ribs': {'a/default': []}}, spec)
        self.assertEqual(result['gaps'][0]['kind'], 'origination_without_active_backing')

    def test_missing_network_remains_hypothesis_not_creation_instruction(self):
        prefix = '192.0.2.0/24'
        devices = {'a': device(1, '10.0.0.1', statics=[dict(prefix=prefix, next_hop='Null0')])}
        spec = {'targets': [dict(id='p', kind='main_rib', prefix=prefix, present=True)]}
        result = inspect(devices, {'main_ribs': {'a/default': [dict(prefix=prefix)]}}, spec)
        self.assertEqual(result['gaps'][0]['status'], 'HYPOTHESIS')


if __name__ == '__main__':
    unittest.main()
