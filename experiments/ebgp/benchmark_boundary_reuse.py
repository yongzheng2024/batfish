#!/usr/bin/env python3
"""Change neighbors while reusing owner-local policy relations; compare cold and native runs."""
import argparse
import json
from pathlib import Path
import time

from device_boundary import BoundaryStore, attributes_record, replay_snapshot
from generate import write_configs, write_json
from message_experiments import diamond, diamonds
from message_flow import MessageFlow, Attributes, compare_native, SOURCE_HASHES
from message_guards import Guards
from predicate_flow import OutsideModel
from run import simulate, evaluate
from runtime import LAB, classpath


def equivalent(left, right):
    """Compare all guards and conditional paths, not just their current concrete values."""
    common = Guards(1000000)
    for key in sorted(set(left.cells) | set(right.cells)): common.var(key)
    def normalize(flow):
        memo = {0: 0, 1: 1}
        def convert(guard):
            if guard not in memo:
                variable, low, high = flow.terms.nodes[guard]
                key = common.var(flow.terms.keys[variable])
                memo[guard] = common.combine('or', common.combine('and', key, convert(high)),
                                             common.combine('and', common.negate(key), convert(low)))
            return memo[guard]
        return {key: {shape: (convert(message.guard), tuple(tuple((asn, convert(g)) for asn, g in slot)
                        for slot in message.slots)) for shape, message in variants.items()}
                for key, variants in flow.selected.items()}
    assert normalize(left) == normalize(right), 'Warm/cold symbolic relations differ'


def exercise(name, base, spec, root, runtime, cp):
    store = BoundaryStore()
    snapshots, reports = {}, []
    baseline_selected = None
    for stage in ['baseline', 'upstream-known-input', 'upstream-new-input', 'local-policy-change', 'restore']:
        configs = dict(base)
        if stage == 'upstream-known-input': configs['n000'] = configs['n000'].replace('set community 65000:7', 'set community 65000:8')
        if stage == 'upstream-new-input': configs['n000'] = configs['n000'].replace('set community 65000:7', 'set community 65000:9')
        if stage == 'local-policy-change': configs['n001'] = configs['n001'].replace('set local-preference 250', 'set local-preference 300')
        destination = root/stage
        write_configs(destination/'configs', configs)
        old_modules = dict(store.modules)
        old_counts = {key: module.evaluations for key, module in old_modules.items()}
        started = time.monotonic()
        warm = MessageFlow(configs, boundary_store=store).propagate()
        warm_seconds = time.monotonic()-started
        started = time.monotonic()
        cold = MessageFlow(configs).propagate()
        cold_seconds = time.monotonic()-started
        equivalent(warm, cold)
        native = simulate(destination/'configs', destination/'native', runtime, cp, 180)
        compare_native(warm, native)
        checked = evaluate(native, spec)
        write_json(destination/'original-intents.json', checked)
        artifact = warm.boundaries['n001'].artifact()
        write_json(destination/'n001-boundary.json', artifact)
        snapshots[stage] = artifact
        reused = [node for node, boundary in warm.boundaries.items() if (node, boundary.fingerprint) in old_modules]
        new_evaluations = {node: boundary.evaluations-old_counts.get((node, boundary.fingerprint), 0)
                           for node, boundary in warm.boundaries.items()}
        concrete = warm.concrete()
        if baseline_selected is None: baseline_selected = concrete
        changed_nodes = sorted({node for (node, prefix), routes in concrete.items() if routes != baseline_selected[node, prefix]})
        report = dict(family=name, stage=stage, status='WARM_EQUALS_COLD_AND_NATIVE', devices=len(configs),
                      reused_devices=reused, local_relation_evaluations=new_evaluations,
                      warm_policy_evaluations=warm.policy_evaluations, cold_policy_evaluations=cold.policy_evaluations,
                      warm_symbolic_seconds=warm_seconds, cold_symbolic_seconds=cold_seconds,
                      original_intents_passed=checked['all_passed'], changed_selected_route_devices=changed_nodes,
                      message_transfers=warm.messages, store=store.stats(), source_hashes=SOURCE_HASHES)
        reports.append(report); write_json(destination/'result.json', report)
        print(name, stage, 'new local evaluations', sum(new_evaluations.values()), 'cold', cold.policy_evaluations,
              'reused devices', len(reused), 'changed selected routes', len(changed_nodes), flush=True)
        if stage in ['upstream-known-input', 'upstream-new-input', 'restore']:
            assert warm.boundaries['n001'].fingerprint == snapshots['baseline']['config_sha256']
        if stage == 'upstream-known-input': assert new_evaluations['n001'] == 0
        if stage == 'upstream-new-input': assert new_evaluations['n001'] == 1
        if stage == 'restore': assert sum(new_evaluations.values()) == 0
    original = attributes_record(Attributes(frozenset(['65000:7'])))
    original['local_preference'], original['metric'] = 999, 777  # Unread incoming fields are deliberately different.
    preprocessed = attributes_record(Attributes(frozenset(['65000:7'])))
    replay = replay_snapshot(json.loads(json.dumps(snapshots['baseline'])), 'BRANCH', '203.0.113.0/24', original, preprocessed,
                             config_sha256=snapshots['baseline']['config_sha256'])
    assert replay is not None
    unknown = dict(original, communities=['65000:9'])
    assert replay_snapshot(snapshots['baseline'], 'BRANCH', '203.0.113.0/24', unknown, unknown,
                           config_sha256=snapshots['baseline']['config_sha256']) is None
    assert replay_snapshot(snapshots['upstream-new-input'], 'BRANCH', '203.0.113.0/24', unknown,
                           attributes_record(Attributes(frozenset(['65000:9']))),
                           config_sha256=snapshots['baseline']['config_sha256']) is not None
    write_json(root/'serialized-replay.json', dict(status='PASSED', known_projection_replayed=replay,
               unseen_projection_reported_cache_miss=True, new_projection_extended=True))
    return reports


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--runtime', type=Path, default=LAB/'.runtime/fresh')
    args = parser.parse_args(); args.output.mkdir(parents=True, exist_ok=False)
    cp = classpath(args.runtime.resolve()); reports = []
    for name, (configs, spec) in [('diamond', diamond(prefixes=16)), ('serial-diamonds', diamonds(stages=12, prefixes=16))]:
        for node in configs: configs[node] = configs[node].replace('CHOOSE permit 65000:99', 'CHOOSE permit 65000:7')
        root = args.output/name; root.mkdir()
        write_json(root/'intents.json', spec)
        reports.extend(exercise(name, configs, spec, root, args.runtime, cp))
        write_json(args.output/'summary.json', reports)
    # Local policy reuse is NOT a certificate that changed network selection assumptions still hold.
    configs, _ = diamond()
    store = BoundaryStore(); MessageFlow(configs, boundary_store=store).propagate()
    configs['n001'] = (configs['n001'].replace('set local-preference 250', 'set local-preference 150')
                       .replace('set local-preference 50', 'set local-preference 150')
                       .replace('set metric 5\n', 'set metric 20\n').replace('set metric 50\n', 'set metric 20\n'))
    try:
        MessageFlow(configs, boundary_store=store).propagate()
        raise AssertionError('A reused policy boundary must not hide selection assumption failure')
    except OutsideModel as error:
        assert 'EXACT_PATH' in str(error)
        write_json(args.output/'assumption-failure.json', dict(status='OUTSIDE_MODEL', reason=str(error)))


if __name__ == '__main__': main()
