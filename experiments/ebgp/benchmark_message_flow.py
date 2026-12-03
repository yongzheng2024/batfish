#!/usr/bin/env python3
"""Native differential and scale controls for message-based object repair."""
import argparse
import json
from pathlib import Path
from types import SimpleNamespace

from generate import write_configs, write_json
from message_experiments import greedy_trap, diamond, diamonds, branches, parallel_traps, suppressed_backup
from message_flow import MessageFlow, compare_native, run, SOURCE_HASHES, OutsideModel
from message_guards import WorkLimit
from predicate_experiments import fixture
from run import simulate
from runtime import LAB, classpath


def cases():
    yield 'greedy-trap', greedy_trap(), 'SATISFIED_IN_SNAPSHOT'
    yield 'shared-trap-p96', greedy_trap(prefixes=96, leaves=8), 'SATISFIED_IN_SNAPSHOT'
    yield 'parallel-traps-16', parallel_traps(16), 'SATISFIED_IN_SNAPSHOT'
    yield 'diamond-lp-p512', diamond(prefixes=512), 'SATISFIED_IN_SNAPSHOT'
    yield 'diamond-med', diamond(metric=True), 'SATISFIED_IN_SNAPSHOT'
    yield 'late-better-path', diamond(prefixes=16, long_path=True), 'SATISFIED_IN_SNAPSHOT'
    yield 'suppressed-backup', suppressed_backup(), 'SATISFIED_IN_SNAPSHOT'
    yield 'overwrite-branches-d32', branches(stages=32, prefixes=16), 'SATISFIED_IN_SNAPSHOT'
    yield 'serial-diamonds-d24', diamonds(stages=24, prefixes=16), 'SATISFIED_IN_SNAPSHOT'
    yield 'old-tree-p128', fixture(prefixes=128, depth=4, leaves=8), 'SATISFIED_IN_SNAPSHOT'
    yield 'same-input-conflict', fixture(prefixes=2, depth=2, leaves=1, classes=[('65000:10',)]*2,
                                       desired=[True, False], permitted=['65000:10']), 'EXHAUSTED_FINITE_CHOICES'
    yield 'literal-gap', fixture(prefixes=3, depth=1, leaves=1,
                                classes=[('65000:10','65000:20'),('65000:10',),('65000:20',)],
                                desired=[True,False,False],permitted=['65000:30']), 'EXHAUSTED_FINITE_CHOICES'
    configs, spec = diamond()
    configs['n001'] = '\n'.join(line for line in configs['n001'].split('\n') if 'send-community' not in line)
    yield 'export-generated-community-without-send', (configs, spec), 'SATISFIED_IN_SNAPSHOT'


def native_rank_controls(output, runtime):
    controls = []
    cp = classpath(runtime.resolve())
    for name, long_path in [('router-id-tie', False), ('length-before-router-id', True)]:
        configs, _ = diamond(prefixes=2, long_path=long_path)
        branch = 'n005' if long_path else 'n001'
        configs[branch] = (configs[branch].replace('set local-preference 250', 'set local-preference 150')
                           .replace('set local-preference 50', 'set local-preference 150')
                           .replace('set metric 5\n', 'set metric 20\n').replace('set metric 50\n', 'set metric 20\n'))
        if long_path:
            configs[branch] = configs[branch].replace('bgp router-id 10.255.0.6', 'bgp router-id 10.0.0.1')
            expected_peer = 'n001'  # Shorter path wins even though the longer one's router ID is lower.
        else:
            configs[branch] = configs[branch].replace('bgp router-id 10.255.0.2', 'bgp router-id 10.255.0.100')
            expected_peer = 'n002'  # Lower router ID wins before lower neighbor IP.
            try:
                MessageFlow(configs).propagate()
                raise AssertionError('Default exact-path tie must not be approximated by router ID')
            except OutsideModel as error:
                assert 'EXACT_PATH' in str(error)
                controls.append(dict(case='default-exact-path-tie', status='OUTSIDE_MODEL', reason=str(error)))
            # This is part of the fixture's explicit semantics, never an edit silently inserted by repair.
            configs['n003'] = configs['n003'].replace('router bgp 64515\n',
                'router bgp 64515\n bgp bestpath as-path multipath-relax\n')
        root = output/name
        write_configs(root/'configs', configs)
        flow = MessageFlow(configs).propagate()
        native = simulate(root/'configs', root/'native', runtime, cp, 180)
        compare_native(flow, native)
        assert all(routes[0].via == flow.links['n003', expected_peer]
                   for (node, _), routes in flow.concrete().items() if node == 'n003')
        controls.append(dict(case=name, status='MATCHED_NATIVE', expected_peer=expected_peer,
                             checked_node_prefix_pairs=len(flow.routes), source_hashes=SOURCE_HASHES))
    return controls


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--runtime', type=Path, default=LAB/'.runtime/fresh')
    args = parser.parse_args(); args.output.mkdir(parents=True, exist_ok=False)
    summary = []
    for name, (configs, spec), expected in cases():
        root = args.output/name
        write_configs(root/'input/configs', configs); write_json(root/'input/intents.json', spec)
        output = root/'result'; output.mkdir()
        report = run(SimpleNamespace(configs=root/'input/configs', intents=root/'input/intents.json', output=output,
                                    runtime=args.runtime, timeout=180))
        report.update(case=name, expected=expected)
        write_json(output/'result.json', report)
        summary.append({k: v for k, v in report.items() if k != 'input_sha256'})
        write_json(args.output/'summary.json', summary)
        print(name, report['status'], 'guards', report['guard_nodes'], 'messages', report['message_transfers'],
              'variants', report['max_candidate_variants'], 'search', report.get('search'), flush=True)
        if report['status'] != expected: raise RuntimeError(name+' unexpected result')
    # Independently set the two filter functions in all four ways and compare EXACT native paths/attributes.
    controls = []
    cp = classpath(args.runtime.resolve())
    for mask in range(4):
        configs, _ = diamonds(stages=2, prefixes=1)
        for stage in range(2):
            if mask & (1 << stage):
                node = f'n{3*stage+1:03d}'
                configs[node] = configs[node].replace('CHOOSE permit 65000:99','CHOOSE permit 65000:7')
        root = args.output/f'path-control-{mask}'
        write_configs(root/'configs', configs)
        flow = MessageFlow(configs).propagate()
        native = simulate(root/'configs', root/'native', args.runtime, cp, 180)
        compare_native(flow, native)
        controls.append(dict(mask=mask, checked_node_prefix_pairs=len(flow.routes), status='MATCHED_NATIVE',
                             source_hashes=SOURCE_HASHES))
    # A representational limit must stay unknown, even though native all-reject predicates give a stable run.
    configs, _ = branches(stages=7, additive=True, prefixes=1)
    flow = MessageFlow(configs, variant_limit=16)
    try:
        flow.propagate()
        raise AssertionError('Expected nonmergeable variants to exceed the configured budget')
    except WorkLimit as error:
        controls.append(dict(case='nonmergeable-attribute-budget', status='UNKNOWN_SIMULATION_BUDGET', reason=str(error),
                             messages=flow.messages, guard_nodes=len(flow.terms.nodes), source_hashes=SOURCE_HASHES))
    controls.extend(native_rank_controls(args.output, args.runtime))
    write_json(args.output/'controls.json', controls)
    print('native path controls and explicit budget limit: PASS', flush=True)


if __name__ == '__main__': main()
