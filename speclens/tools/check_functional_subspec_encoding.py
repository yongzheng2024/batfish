#!/usr/bin/env python3
"""Exercise contracts/candidates on the Java-generated single/shared/multi-device/multi-prefix fixtures."""
import argparse
import json
from pathlib import Path
import sys

import z3

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from speclens.tools.extract_functional_subspec import Problem, run, save_smt
from speclens.utils.functional_subspec import extract, scalars, solve

PREFIXES = (0xcb0071, 0xc63364, 0xc00002)


def query_for(problem, scenario):
    connections = sorted((c for c in problem.metadata['connections'] if c['direction'] == 'IMPORT'),
                         key=lambda c: (c['device'], c['interface']))
    facts, requirements = [], []
    for index, call in enumerate(connections):
        inputs = {k: problem.expression(v) for k, v in call['input'].items() if k != 'record'}
        output = {k: problem.expression(v) for k, v in call['output'].items() if k != 'record'}
        facts.extend((problem.expression(call['active']), inputs['prefixLength'] == 24,
                      inputs['asPathLength'] == 1, inputs['med'] == 0))
        facts.append(z3.Or(*[z3.Extract(31, 8, inputs['destinationIp']) == z3.BitVecVal(p, 24)
                            for p in (PREFIXES if scenario == 'multi' else PREFIXES[:1])]))
        if 'communities' in inputs:
            bit = next((c['bit'] for c in problem.metadata['communityDictionary'] if c['literal'] == '65000:100'), None)
            facts.append(inputs['communities'] == (0 if bit is None else 1 << bit))
        required = z3.Not(output['accepted']) if scenario in ('shared', 'devices') and index > 0 else z3.And(
            output['accepted'], output['prefixLength'] == 24, output['asPathLength'] == 1,
            output['med'] == 0, output['localPreference'] == 100)
        requirements.append((call, required))
    environment = z3.And(*facts)
    candidates = {}
    for name, function in problem.functions.items():
        if name not in problem.repair_modes(True):
            continue
        obj = problem.objects[name]
        reject = scenario == 'devices' and obj['device'] != connections[0]['device']
        if function.range() == z3.BoolSort():
            if reject:
                body = 'false'
            elif obj['kind'] == 'community_list':
                bit = next(c['bit'] for c in problem.metadata['communityDictionary'] if c['literal'] == '65000:100')
                width = function.domain(0).size()
                body = f'(not (= (bvand argument0 (_ bv{1 << bit} {width})) (_ bv0 {width})))'
            else:
                body = 'true'
        elif reject:
            body = str(function.range().constructor(0).name())
        else:
            body = '(' + str(function.range().constructor(1).name()) + ' argument2 argument3 100' + (' argument5' if function.arity() == 6 else '') + ')'
        candidates[name] = body
    network_goals = []
    accepted_devices = {call['device'] for index, call in enumerate(connections)
                        if scenario not in ('shared', 'devices') or index == 0}
    for row in problem.metadata['routing']:
        best = {k: problem.expression(v) for k, v in row['best'].items() if k != 'record'}
        if row['device'] in accepted_devices:
            network_goals.append(z3.And(best['accepted'], best['prefixLength'] == 24,
                                       best['asPathLength'] == 1, best['med'] == 0,
                                       best['localPreference'] == 100))
        else:
            network_goals.append(z3.Not(best['accepted']))
    imports = {(c['device'], c['interface']): c for c in connections}
    for row in problem.metadata['forwarding']:
        call = imports.get((row['device'], row['interface']))
        if call:
            control = problem.expression(row['control'])
            network_goals.append(control == problem.expression(call['output']['accepted']))
            if 'data' in row:
                network_goals.append(problem.expression(row['data']) == control)
    query = {'modes': problem.repair_modes(True), 'environment': environment.sexpr(),
             'guarantee': z3.And(*[g for _, g in requirements], *network_goals).sexpr(),
             'environment_variables': sorted(v.sexpr() for v in scalars(environment)), 'candidates': candidates}
    return query, requirements


def check_fixture(case, scenario, output):
    network = case / ('network.smt2' if scenario in ('shared', 'devices') else 'modified_encoding.smt2')
    interface = case / ('interface.json' if scenario in ('shared', 'devices') else 'semantic_interface.json')
    problem = Problem(network.read_text(), json.loads(interface.read_text()))
    query, requirements = query_for(problem, scenario)
    output.mkdir(parents=True)
    query_path = output / 'input_query.json'
    query_path.write_text(json.dumps(query, indent=2) + '\n')
    report = run(network, interface, query_path, output / 'subspec', 60000)
    expected = 'unsat' if scenario == 'shared' else 'sat'
    if report['contract_status'] != expected or report['candidate']['valid'] != (scenario != 'shared'):
        raise AssertionError((case.name, report))
    environment = problem.expression(query['environment'])
    closed = problem.modes({'modes': problem.repair_modes(False)})
    if solve(z3.And(closed, environment)) != z3.sat:
        raise AssertionError('Native diagnostic domain is empty')
    diagnoses = []
    for index, (call, guarantee) in enumerate(requirements):
        status = solve(z3.And(closed, environment, z3.Not(guarantee)))
        diagnoses.append({'device': call['device'], 'interface': call['interface'],
                          'native_bad_completion': str(status)})
        if scenario == 'shared':
            separate = extract(z3.And(problem.modes(query), environment), guarantee,
                               problem.functions.values(), scalars(environment), 60000)
            if solve(separate.functional) != z3.sat:
                raise AssertionError('Individual connection requirement must be feasible')
            save_smt(output / f'connection_{index}_requirement.smt2', separate.functional)
    if scenario == 'shared' and [d['native_bad_completion'] for d in diagnoses] != ['sat', 'unsat', 'unsat']:
        raise AssertionError('Expected one broken attachment and two already-correct uses')
    if scenario == 'multi':
        call, _ = requirements[0]
        guarantee = problem.expression(query['guarantee'])
        destination = problem.expression(call['input']['destinationIp'])
        statuses = [str(solve(z3.And(closed, environment,
                         z3.Extract(31, 8, destination) == z3.BitVecVal(prefix, 24), z3.Not(guarantee))))
                    for prefix in PREFIXES]
        if statuses != ['sat', 'unsat', 'unsat']:
            raise AssertionError(('Protected prefixes changed in native fixture', statuses))
        report['native_prefix_bad_completions'] = statuses
    report['connection_diagnosis'] = diagnoses
    report['connection_view_scope'] = 'Separate requirements, not independent repairs; joint sharing remains enforced in subspec'
    (output / 'checks.json').write_text(json.dumps(report, indent=2) + '\n')
    return {'fixture': case.name, 'contract': report['contract_status'], 'candidate': report['candidate'],
            'connections': diagnoses, 'elapsed_seconds': report['elapsed_seconds']}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('artifacts', type=Path)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    if args.output.exists():
        raise ValueError('Choose a new output directory')
    results = []
    for kind in ('prefix_list', 'community_list', 'route_map'):
        for scenario in ('programmable', 'shared', 'devices', 'multi'):
            result = check_fixture(args.artifacts / (kind + '_' + scenario), scenario,
                                   args.output / (kind + '_' + scenario))
            print(json.dumps(result), flush=True)
            results.append(result)
    (args.output / 'checks.json').write_text(json.dumps(results, indent=2) + '\n')


if __name__ == '__main__':
    main()
