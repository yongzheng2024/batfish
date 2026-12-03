#!/usr/bin/env python3
"""Check observation accounting and exact RIB/session parity with a saved baseline."""
import argparse
import json
from pathlib import Path
import subprocess
from runtime import LAB, classpath


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--baseline', type=Path, required=True)
    p.add_argument('--observed', type=Path, required=True)
    p.add_argument('--runtime', type=Path, default=LAB/'.runtime')
    args = p.parse_args()
    cp = classpath(args.runtime.resolve())
    dest = args.runtime.resolve()/'test-classes'
    dest.mkdir(exist_ok=True)
    subprocess.run(['javac', '--release', '11', '-cp', cp, '-d', str(dest),
                    str(LAB/'java/RouteMessageObserverTest.java')], check=True)
    subprocess.run(['java', '-cp', str(dest)+':'+cp, 'org.junit.runner.JUnitCore',
                    'org.batfish.starloom.RouteMessageObserverTest'], check=True)
    paths = sorted(args.baseline.glob('*/snapshot.json'))
    if not paths:
        raise ValueError('Baseline contains no snapshots')
    for path in paths:
        original = json.loads(path.read_text())
        observed = json.loads((args.observed/path.relative_to(args.baseline)).read_text())
        for key in ['main_ribs', 'bgp_ribs', 'sessions']:
            if original[key] != observed[key]:
                raise AssertionError(f'{path.parent.name}: {key} changed')
        trace = observed['route_message_observation']
        counts = trace['counts']
        outcomes = sum(counts[s] for s in ['IMPORT_ACCEPT', 'IMPORT_PROTOCOL_REJECT', 'IMPORT_POLICY_REJECT'])
        if outcomes != counts['RECEIVE']:
            raise AssertionError('Every delivery must have exactly one import outcome')
        if len(trace['samples']) != min(trace['sample_limit'], trace['eligible_events']):
            raise AssertionError('Sample cap violated or eligible samples lost')
        print(path.parent.name, 'RIB/session parity and accounting PASS')


if __name__ == '__main__':
    main()
