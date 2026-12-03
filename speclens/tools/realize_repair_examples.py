#!/usr/bin/env python3
"""Realize the three verified, bounded example candidates as Cisco configuration.

This intentionally supports only the checked example templates: permit-all prefix
list, one exact standard community, and accept/preserve route-map with LP=100.
It is not a general vendor policy synthesizer. Actual parser/native re-verification
is required after emitting a configuration, and is performed by --verify-native.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re
import sys

import z3

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from speclens.tools.extract_functional_subspec import Problem
from speclens.tools.check_functional_subspec_encoding import query_for
from speclens.utils.functional_subspec import instantiate, scalars, solve, validate_candidate

PREFIXES = ['203.0.113.0/24', '198.51.100.0/24', '192.0.2.0/24']


def realize(source, kind, name):
    if not re.fullmatch(r'[A-Za-z0-9_.-]+', name):
        raise ValueError('Unsupported Cisco object token')
    if kind == 'prefix_list':
        prefix, replacement = f'ip prefix-list {name} ', f'ip prefix-list {name} permit 0.0.0.0/0 le 32'
    elif kind == 'community_list':
        prefix, replacement = f'ip community-list standard {name} ', f'ip community-list standard {name} permit 65000:100'
    elif kind == 'route_map':
        prefix, replacement = f'route-map {name} ', f'route-map {name} permit 10\n set local-preference 100'
    else:
        raise ValueError('Unsupported template')
    result, found, skip_body = [], False, False
    for line in source.splitlines():
        if line.startswith(prefix):
            if not found:
                result.append(replacement)
            found = True
            skip_body = kind == 'route_map'
            continue
        if skip_body and line.startswith(' '):
            continue
        skip_body = False
        result.append(line)
    if not found:
        raise ValueError('Source object not found')
    return '\n'.join(result) + '\n'


def prepare(artifacts, contracts, output):
    if output.exists():
        raise ValueError('Choose a new realization output directory')
    for kind in ('prefix_list', 'community_list', 'route_map'):
        case = artifacts / (kind + '_multi')
        certificate = contracts / (kind + '_multi') / 'subspec'
        report = json.loads((certificate / 'report.json').read_text())
        if not report['candidate']['valid']:
            raise ValueError('Candidate has not passed functional validation')
        for filename, digest in report['source_sha256'].items():
            if sha256(Path(filename).read_bytes()).hexdigest() != digest:
                raise ValueError('Validated input changed: ' + filename)
        problem = Problem((case / 'modified_encoding.smt2').read_text(),
                          json.loads((case / 'semantic_interface.json').read_text()))
        query = json.loads((certificate / 'query.json').read_text())
        function = problem.functions[next(name for name, opened in query['modes'].items() if opened)]
        obj = problem.objects[str(function.name())]
        arguments = [z3.Const('template_argument' + str(i), function.domain(i)) for i in range(function.arity())]
        if kind == 'prefix_list':
            expected = z3.BoolVal(True)
        elif kind == 'community_list':
            bit = next(c['bit'] for c in problem.metadata['communityDictionary'] if c['literal'] == '65000:100')
            expected = (arguments[0] & (1 << bit)) != 0
        else:
            expected = function.range().constructor(1)(arguments[2], arguments[3], z3.IntVal(100), *arguments[5:])
        candidate = instantiate(function(*arguments), problem.candidates(query['candidates']))
        if solve(candidate != expected) != z3.unsat:
            raise ValueError('Candidate is outside the supported realization template')
        destination = output / kind
        (destination / 'configs').mkdir(parents=True)
        original = case / 'r0.cfg'
        generated = realize(original.read_text(), kind, obj['name'])
        (destination / 'configs' / 'r0.cfg').write_text(generated)
        (destination / 'request.json').write_text(json.dumps({'prefixes': PREFIXES, 'targets': [], 'nativeBaseline': True}, indent=2) + '\n')
        (destination / 'candidate.json').write_text(json.dumps(query['candidates'], indent=2) + '\n')
        (destination / 'provenance.json').write_text(json.dumps({
            'source_config': str(original), 'source_sha256': sha256(original.read_bytes()).hexdigest(),
            'generated_sha256': sha256(generated.encode()).hexdigest(),
            'template': kind, 'native_verification': 'pending'}, indent=2) + '\n')


def verify_native(root):
    reports = []
    for kind in ('prefix_list', 'community_list', 'route_map'):
        case = root / kind
        problem = Problem((case / 'native' / 'network.smt2').read_text(),
                          json.loads((case / 'native' / 'interface.json').read_text()))
        if problem.objects:
            raise AssertionError('Repaired configuration must use the ordinary native encoder')
        provenance = json.loads((case / 'provenance.json').read_text())
        config = case / 'configs' / 'r0.cfg'
        if sha256(config.read_bytes()).hexdigest() != provenance['generated_sha256']:
            raise ValueError('Configuration changed after realization')
        compiled = json.loads((case / 'native' / 'input_sha256.json').read_text())
        for name, digest in compiled['sourceConfigSha256'].items():
            if sha256((case / 'configs' / name).read_bytes()).hexdigest() != digest:
                raise ValueError('Native encoding was compiled from different configuration bytes')
        if sha256((case / 'native' / 'network.smt2').read_bytes()).hexdigest() != compiled['networkSha256']:
            raise ValueError('Native encoding changed after compilation')
        if sha256((case / 'request.json').read_bytes()).hexdigest() != compiled['requestSha256']:
            raise ValueError('Compilation request changed')
        query, _ = query_for(problem, 'multi')
        environment, guarantee = problem.expression(query['environment']), problem.expression(query['guarantee'])
        report = validate_candidate(problem.base, environment, guarantee, scalars(environment), {}, 60000)
        if not report['valid']:
            raise AssertionError((kind, report))
        report['kind'] = kind
        report['scope'] = 'All supplied external contexts over three prefixes, native repaired configuration, no repair objects'
        (case / 'native_verification.json').write_text(json.dumps(report, indent=2) + '\n')
        provenance['native_verification'] = 'passed'
        (case / 'provenance.json').write_text(json.dumps(provenance, indent=2) + '\n')
        reports.append(report)
    print(json.dumps(reports, indent=2))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--artifacts', type=Path)
    parser.add_argument('--contracts', type=Path)
    parser.add_argument('--output', type=Path)
    parser.add_argument('--verify-native', type=Path)
    args = parser.parse_args()
    if args.verify_native:
        verify_native(args.verify_native)
    elif args.artifacts and args.contracts and args.output:
        prepare(args.artifacts, args.contracts, args.output)
    else:
        parser.error('Supply artifacts/contracts/output, or verify-native')


if __name__ == '__main__':
    main()
