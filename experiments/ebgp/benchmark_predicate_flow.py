#!/usr/bin/env python3
"""Sequential native controls for the deliberately restricted predicate-flow experiment."""
import argparse
import json
from pathlib import Path
from types import SimpleNamespace

from generate import write_configs, write_json
from predicate_experiments import fixture
from predicate_flow import run
from runtime import LAB


def cases():
    for prefixes in [16, 128, 512]:
        yield f'shared-p{prefixes}', fixture(prefixes=prefixes, depth=4, leaves=8), 'SATISFIED_IN_SNAPSHOT'
    for depth in [32, 128]:
        yield f'deep-d{depth}', fixture(prefixes=16, depth=depth, leaves=1), 'SATISFIED_IN_SNAPSHOT'
    options = dict(classes=[('65000:10', '65000:20'), ('65000:10',), ('65000:20',)],
                   desired=[True, False, False], permitted=['65000:30'])
    yield 'implementation-feedback', fixture(prefixes=3, depth=2, leaves=1, **options), 'SATISFIED_IN_SNAPSHOT'
    yield 'literal-gap', fixture(prefixes=3, depth=1, leaves=1, **options), 'UNRESOLVED_IMPLEMENTATION_CHOICES'
    yield 'equal-input-conflict', fixture(prefixes=2, depth=2, leaves=1, classes=[('65000:10',)]*2,
                                          desired=[True, False], permitted=['65000:10']), 'INCONSISTENT_FIXED_MODEL'
    configs, spec = fixture(prefixes=4, depth=1, leaves=1)
    configs['n001'] = configs['n001'].replace('route-map FILTER permit 10', 'route-map FILTER deny 10')
    configs['n001'] = configs['n001'].replace('end\n', 'route-map FILTER permit 20\nend\n')
    yield 'deny-complement', (configs, spec), 'SATISFIED_IN_SNAPSHOT'
    configs, spec = fixture(prefixes=3, depth=1, leaves=1, **options)
    configs['n001'] = configs['n001'].replace('ip community-list standard SHARED permit 65000:30',
        'ip community-list standard SHARED deny 65000:10\nip community-list standard SHARED permit 65000:20')
    yield 'ordered-list', (configs, spec), 'UNRESOLVED_IMPLEMENTATION_CHOICES'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--runtime', type=Path, default=LAB/'.runtime/fresh')
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=False)
    reports = []
    for name, (configs, spec), expected in cases():
        root = args.output/name
        write_configs(root/'input/configs', configs)
        write_json(root/'input/intents.json', spec)
        output = root/'result'
        output.mkdir()
        result = run(SimpleNamespace(configs=root/'input/configs', intents=root/'input/intents.json',
                                   output=output, runtime=args.runtime, timeout=180))
        write_json(output/'result.json', result)
        summary = {k: v for k, v in result.items() if k not in ['initial_failed_intents', 'input_sha256']}
        summary.update(case=name, initial_failures=len(result['initial_failed_intents']), expected=expected)
        reports.append(summary)
        write_json(args.output/'summary.json', reports)
        print(json.dumps(summary), flush=True)
        if result['status'] != expected:
            raise RuntimeError(f'{name}: expected {expected}, got {result["status"]}')


if __name__ == '__main__':
    main()
