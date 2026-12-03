import json
import unittest

from device_boundary import BoundaryStore, attributes_record, replay_snapshot
from message_experiments import diamond
from message_flow import MessageFlow, Attributes
from predicate_flow import OutsideModel


class DeviceBoundaryTest(unittest.TestCase):
    def base(self):
        configs, _ = diamond(prefixes=4)
        configs['n001'] = configs['n001'].replace('CHOOSE permit 65000:99', 'CHOOSE permit 65000:7')
        store = BoundaryStore()
        flow = MessageFlow(configs, boundary_store=store).propagate()
        return configs, store, flow

    def test_upstream_changes_reuse_local_relation_without_global_guards(self):
        configs, store, before = self.base()
        owned = before.boundaries['n001']
        evaluations = owned.evaluations
        configs['n000'] = configs['n000'].replace('set community 65000:7', 'set community 65000:8')
        after = MessageFlow(configs, boundary_store=store).propagate()
        self.assertIs(after.boundaries['n001'], owned)
        self.assertEqual(owned.evaluations, evaluations)
        self.assertNotEqual(before.concrete()['n003', '172.20.0.0/24'], after.concrete()['n003', '172.20.0.0/24'])
        self.assertEqual(after.concrete(), MessageFlow(configs).propagate().concrete())
        self.assertTrue(all(json.loads(key)[0] == 'n001' for key in owned.artifact()['guard_keys']))

    def test_new_input_extends_only_necessary_owner_relation(self):
        configs, store, before = self.base()
        owned = before.boundaries['n001']; count = owned.evaluations
        constant = before.boundaries['n002']; constant_count = constant.evaluations
        configs['n000'] = configs['n000'].replace('set community 65000:7', 'set community 65000:9')
        after = MessageFlow(configs, boundary_store=store).propagate()
        self.assertIs(after.boundaries['n001'], owned)
        self.assertEqual(owned.evaluations, count+1)
        self.assertEqual(constant.evaluations, constant_count)
        self.assertEqual(after.concrete(), MessageFlow(configs).propagate().concrete())
        self.assertFalse(any(cell['input'] == ['65000:7'] for cell in after.cells.values()))

    def test_local_change_invalidates_owner_but_not_neighbors(self):
        configs, store, before = self.base()
        configs['n001'] = configs['n001'].replace('set local-preference 250', 'set local-preference 300')
        after = MessageFlow(configs, boundary_store=store).propagate()
        self.assertIsNot(before.boundaries['n001'], after.boundaries['n001'])
        self.assertIs(before.boundaries['n002'], after.boundaries['n002'])
        self.assertEqual(after.concrete(), MessageFlow(configs).propagate().concrete())

    def test_serialized_relation_replays_without_global_model(self):
        _, _, before = self.base()
        artifact = json.loads(json.dumps(before.boundaries['n001'].artifact()))
        original = attributes_record(Attributes(frozenset(['65000:7'])))
        output = attributes_record(Attributes(frozenset(['65000:7'])))
        result = replay_snapshot(artifact, 'BRANCH', '192.0.2.0/24', original, output,
                                 config_sha256=artifact['config_sha256'])
        self.assertEqual(result, [dict(communities=['65000:10'], local_preference=250, metric=5)])
        changed_unused = dict(original, local_preference=999, metric=777)
        self.assertEqual(replay_snapshot(artifact, 'BRANCH', '203.0.113.0/24', changed_unused, changed_unused,
                                        config_sha256=artifact['config_sha256']), result)
        unknown = attributes_record(Attributes(frozenset(['65000:99'])))
        self.assertIsNone(replay_snapshot(artifact, 'BRANCH', '192.0.2.0/24', unknown, unknown,
                                         config_sha256=artifact['config_sha256']))
        with self.assertRaises(OutsideModel):
            replay_snapshot(artifact, 'BRANCH', '192.0.2.0/24', original, output, config_sha256='changed')

    def test_prefix_read_is_not_removed_from_boundary_key(self):
        _, _, before = self.base()
        module = before.boundaries['n000']
        original = output = Attributes()
        a = module.evaluate('TAG', '172.20.0.0/24', original, output)
        b = module.evaluate('TAG', '172.20.1.0/24', original, output)
        self.assertNotEqual(a, b)

    def test_policy_reuse_does_not_override_selection_assumption_failure(self):
        configs, store, before = self.base()
        configs['n001'] = configs['n001'].replace('set local-preference 250', 'set local-preference 150').replace('set metric 5\n', 'set metric 20\n')
        with self.assertRaisesRegex(OutsideModel, 'EXACT_PATH'):
            MessageFlow(configs, boundary_store=store).propagate()
        self.assertIs(store.get(before.routers['n003']), before.boundaries['n003'])

    def test_preserved_output_fields_remain_in_the_input_projection(self):
        configs, _, _ = self.base()
        configs['n001'] = configs['n001'].replace(' set local-preference 50\n', '')
        flow = MessageFlow(configs)
        module = flow.boundaries['n001']
        original = Attributes(frozenset(['65000:8']))
        a = module.evaluate('BRANCH', '172.20.0.0/24', original, Attributes(local_preference=110))
        b = module.evaluate('BRANCH', '172.20.0.0/24', original, Attributes(local_preference=120))
        self.assertNotEqual(a, b)
        self.assertEqual(module.evaluations, 2)
        self.assertIn('output.local_preference', module.artifact()['relations'][0]['read_fields'])

    def test_exported_snapshot_does_not_mutate_when_live_boundary_grows(self):
        _, _, before = self.base()
        module = before.boundaries['n001']
        snapshot = module.artifact()
        encoded = json.dumps(snapshot, sort_keys=True)
        module.evaluate('BRANCH', '172.20.0.0/24', Attributes(frozenset(['65000:9'])), Attributes())
        self.assertEqual(json.dumps(snapshot, sort_keys=True), encoded)


if __name__ == '__main__': unittest.main()
