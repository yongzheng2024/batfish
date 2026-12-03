#!/usr/bin/env python3
"""Negative controls: shared-object regression, silent origin, unsupported structure."""
import argparse
import json
from pathlib import Path
import subprocess
import sys
from barriers import make_fixture
from generate import intent, write_configs, write_json
from runtime import LAB


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--output', type=Path, required=True)
    args = p.parse_args()
    args.output.mkdir(parents=True, exist_ok=False)
    configs, faults = make_fixture(8, 1)
    fault = faults[0]
    configs[fault['node']] = configs[fault['node']].replace(fault['correct'], fault['wrong'])
    # Q legitimately uses the shared list's current value. Editing it for P breaks Q.
    configs['n000'] = configs['n000'].replace('end\n', '\n'.join([
        'ip prefix-list Q_ONLY seq 5 permit 198.18.1.0/24',
        'route-map TRANSIT_EXPORT permit 5', ' match ip address prefix-list Q_ONLY',
        ' set community 65001:42 additive', 'end', '']))
    configs['n001'] = configs['n001'].replace('end\n', '\n'.join([
        'ip prefix-list Q_ONLY seq 5 permit 198.18.1.0/24',
        'route-map FRONTIER_IMPORT permit 25', ' match ip address prefix-list Q_ONLY',
        ' match community EXPECT_UPSTREAM',
        'route-map FRONTIER_IMPORT deny 26', ' match ip address prefix-list Q_ONLY', 'end', '']))
    shared = args.output/'shared-object-input'
    write_configs(shared/'configs', configs)
    write_json(shared/'intents.json', {'targets': [intent('p', 'n007', '198.18.0.0/24')],
                                     'protect': [intent('q', 'n007', '198.18.1.0/24')]})
    tasks = [('shared-object', shared/'configs', shared/'intents.json', 'STALLED'),
             ('silent-origin', LAB/'cases/05_missing_origination/faulty/configs', LAB/'cases/05_missing_origination/intents.json', 'STALLED'),
             ('missing-peer', LAB/'cases/04_missing_peer/faulty/configs', LAB/'cases/04_missing_peer/intents.json', 'UNSUPPORTED'),
             ('wrong-next-hop', LAB/'cases/07_wrong_best_path/faulty/configs', LAB/'cases/07_wrong_best_path/intents.json', 'UNSUPPORTED')]
    rows = []
    for name, configs, intents, expected in tasks:
        output = args.output/name
        result = subprocess.run([sys.executable, str(LAB/'frontier.py'), '--configs', str(configs),
                                 '--intents', str(intents), '--allow-community-edits', '--budget', '4',
                                 '--output', str(output)], check=False)
        report = json.loads((output/'result.json').read_text())
        valid = result.returncode == 2 and report['status'] == expected
        if name == 'shared-object':
            trials = json.loads((output/'trials.json').read_text())
            valid = valid and len(trials) == 1 and not trials[0]['protected'] and not report['accepted_edits']
        rows.append({'name': name, 'status': report['status'], 'validated': valid})
        write_json(args.output/'controls.json', rows)
        if not valid:
            raise AssertionError(rows[-1])


if __name__ == '__main__':
    main()
