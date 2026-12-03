#!/usr/bin/env python3
"""Predeclared interventions exposing masked downstream faults; NOT automated repair.

Only concrete native messages discover which blockers are currently exercised.
The experimental intervention order knows injected faults and is evaluation-only.
"""
import argparse
import json
from pathlib import Path
from generate import intent, write_configs, write_json
from run import evaluate, simulate
from runtime import LAB, classpath
from scale import fixture


def make_fixture(size, barriers):
    if not 1 <= barriers < size:
        raise ValueError('barriers must be between 1 and devices-1')
    configs, _ = fixture('chain', size, 2)
    positions = sorted({1 + i * (size - 2) // barriers for i in range(barriers)})
    faults = []
    previous_tag = 42
    for index in positions:
        node = f'n{index:03d}'
        # Chain interface 0 faces the preceding node; derive address from the generator.
        import re
        peer = re.search(r'^ neighbor (\S+) remote-as ', configs[node], re.M).group(1)
        configs[node] = configs[node].replace(
            f' neighbor {peer} send-community both',
            f' neighbor {peer} route-map FRONTIER_IMPORT in\n neighbor {peer} send-community both')
        new_tag = 1000 + index
        correct = f'ip community-list standard EXPECT_UPSTREAM permit 65000:{previous_tag}'
        wrong = f'ip community-list standard EXPECT_UPSTREAM permit 65001:{previous_tag}'
        policy = ['ip prefix-list TARGET seq 5 permit 198.18.0.0/24', correct,
                  'route-map FRONTIER_IMPORT permit 10',
                  ' match ip address prefix-list TARGET', ' match community EXPECT_UPSTREAM',
                  f' set community 65000:{new_tag}',
                  'route-map FRONTIER_IMPORT deny 20', ' match ip address prefix-list TARGET',
                  'route-map FRONTIER_IMPORT permit 30', '!']
        configs[node] = configs[node].replace('end\n', '\n'.join(policy) + '\nend\n')
        faults.append({'node': node, 'correct': correct, 'wrong': wrong})
        previous_tag = new_tag
    return configs, faults


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--devices', type=int, default=32)
    p.add_argument('--barriers', type=int, default=4)
    p.add_argument('--output', type=Path, required=True)
    p.add_argument('--runtime', type=Path, default=LAB/'.runtime')
    p.add_argument('--timeout', type=int, default=180)
    args = p.parse_args()
    args.output.mkdir(parents=True, exist_ok=False)
    cp = classpath(args.runtime.resolve())
    reference, faults = make_fixture(args.devices, args.barriers)
    spec = {'targets': [intent('p_at_destination', f'n{args.devices-1:03d}', '198.18.0.0/24')],
            'protect': [intent(f'q_at_{i}', f'n{i:03d}', '198.18.1.0/24') for i in range(1, args.devices)]}
    write_json(args.output/'intents.json', spec)
    write_json(args.output/'evaluation-only-faults.json', faults)
    rows = []
    for repaired in range(args.barriers+1):
        configs = dict(reference)
        for fault in faults[repaired:]:
            configs[fault['node']] = configs[fault['node']].replace(fault['correct'], fault['wrong'])
        root = args.output/f'restored-{repaired:03d}'
        write_configs(root/'configs', configs)
        snapshot = simulate(root/'configs', root/'simulation', args.runtime, cp, args.timeout)
        verdict = evaluate(snapshot, spec)
        observed = snapshot['route_message_observation']
        reached = sorted(node.split('/')[0] for node, routes in snapshot['main_ribs'].items()
                         if any(r['prefix'] == '198.18.0.0/24' for r in routes))
        rejections = sorted({e['target'] for e in observed.get('samples', [])
                             if e['stage'] == 'IMPORT_POLICY_REJECT'
                             and e['input']['prefix'] == '198.18.0.0/24' and e['action'] == 'ADD'})
        target = next(x['passed'] for x in verdict['intents'] if x['role'] == 'targets')
        protected = all(x['passed'] for x in verdict['intents'] if x['role'] == 'protect')
        expected_reached = int(faults[repaired]['node'][1:]) if repaired < len(faults) else args.devices
        row = {'restored_objects': repaired, 'target_passed': target, 'protected': protected,
               'devices_with_target_route': len(reached), 'observed_rejecting_receivers': rejections,
               'trace_omitted_events': observed.get('omitted_events'),
               'messages_received': observed.get('counts', {}).get('RECEIVE'),
               'process_wall_seconds': snapshot['process_wall_seconds'],
               'simulation_seconds': snapshot['simulation_seconds'],
               'validated': target == (repaired == args.barriers) and protected
                            and len(reached) == expected_reached}
        rows.append(row)
        write_json(root/'evaluation.json', verdict)
        write_json(args.output/'barriers.json', {
            'scope': 'Predeclared upstream-first interventions, oracle-assisted evaluation, not synthesis or incremental updates',
            'devices': args.devices, 'barriers': args.barriers, 'results': rows})
        print(repaired, 'PASS' if row['validated'] else 'FAIL', len(reached), rejections, flush=True)
        if not row['validated']:
            raise SystemExit(1)


if __name__ == '__main__':
    main()
