#!/usr/bin/env python3
"""Recompile and verify the preserved one-router cases without writing into their directory."""
import argparse
from hashlib import sha256
from ipaddress import ip_network
import json
import os
from pathlib import Path
import subprocess
import sys

import z3

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from speclens.tools.extract_functional_subspec import Problem, run, save_smt
from speclens.tools.realize_repair_examples import realize
from speclens.utils.functional_subspec import extract, scalars, solve, validate_candidate

FIELDS = {'accepted': 'accepted', 'prefix_length': 'prefixLength',
          'as_path_length': 'asPathLength', 'med': 'med', 'local_preference': 'localPreference'}


def make_query(problem, specification, routes):
    imports = {c['interface']: c for c in problem.metadata['connections'] if c['direction'] == 'IMPORT'}
    dictionary = {c['literal']: c['bit'] for c in problem.metadata['communityDictionary'] if c['literal']}
    destination = problem.expression(next(iter(imports.values()))['input']['destinationIp'])

    def prefix(text):
        network = ip_network(text)
        return destination & z3.BitVecVal(int(network.netmask), 32) == int(network.network_address)

    def fields(view, values, fallback=None):
        constraints = []
        for old, new in FIELDS.items():
            if old not in values:
                continue
            text = view.get(new, (fallback or {}).get(new))
            if text is None:
                raise ValueError('Unrepresented supplied field: ' + new)
            constraints.append(problem.expression(text) == values[old])
        if 'communities' in values:
            mask = sum(1 << dictionary[value] for value in set(values['communities']))
            if 'communities' in view:
                constraints.append(problem.expression(view['communities']) == mask)
            elif mask:
                raise ValueError('Missing community coordinate')
        return z3.And(*constraints)

    assumptions = [z3.Or(*[prefix(p) for p in specification['prefixes']])]
    for row in routes['rows']:
        call = imports[row['peer_interface']]
        supplied = fields(call['input'], row['input'], call['preparedInput'])
        if row['input']['accepted']:
            supplied = z3.And(supplied, problem.expression(call['active']))
        assumptions.append(z3.Implies(prefix(row['prefix']), supplied))
    environment = z3.And(*assumptions)
    requirements = []
    for row in specification['requirements']:
        call = imports[row['peer_interface']]
        requirement = fields(call['output'], row['required_import'])
        requirements.append((row, prefix(row['prefix']), requirement))
    guarantees = [z3.Implies(guard, requirement) for _, guard, requirement in requirements]
    for row in problem.metadata['routing']:
        if row['device'] != 'r0':
            raise ValueError('The preserved-case schema is explicitly one-router')
        for requirement in specification['requirements']:
            if requirement['required_import']['accepted']:
                guarantees.append(z3.Implies(prefix(requirement['prefix']),
                                  fields(row['best'], requirement['required_import'])))
    for row in problem.metadata['forwarding']:
        if row['interface'] in imports:
            control = problem.expression(row['control'])
            guarantees.append(control == problem.expression(imports[row['interface']]['output']['accepted']))
            if 'data' in row:
                guarantees.append(problem.expression(row['data']) == control)
    # In cases 05 and 06 distinct route-maps call the same predicate. A policy
    # attached only to protected, rejected imports can keep rejecting them.
    accepting = {app['function'] for row in specification['requirements']
                 if row['required_import']['accepted']
                 for app in imports[row['peer_interface']]['applications']}
    modes = problem.repair_modes(True)
    candidates = {}
    for name in modes:
        function = problem.functions[name]
        if function.range() == z3.BoolSort():
            if problem.objects[name]['kind'] == 'community_list':
                literals = {literal for row in routes['rows'] for literal in row['input']['communities']}
                mask = sum(1 << dictionary[value] for value in literals)
                width = function.domain(0).size()
                body = f'(not (= (bvand argument0 (_ bv{mask} {width})) (_ bv0 {width})))'
            else:
                body = 'true'
        elif name not in accepting:
            body = str(function.range().constructor(0).name())
        else:
            body = '(' + str(function.range().constructor(1).name()) + ' argument2 argument3 100' + (' argument5' if function.arity() == 6 else '') + ')'
        candidates[name] = body
    return {'modes': modes, 'environment': environment.sexpr(),
            'guarantee': z3.And(*guarantees).sexpr(),
            'environment_variables': sorted(v.sexpr() for v in scalars(environment)),
            'candidates': candidates}, requirements


def compile_case(driver, configs, prefixes, output, *, native=False):
    output.parent.mkdir(parents=True, exist_ok=True)
    request = output.parent / (output.name + '_request.json')
    request.write_text(json.dumps({'prefixes': prefixes, 'nativeBaseline': native}, indent=2) + '\n')
    environment = os.environ.copy()
    environment['SMT_DIRECTORY_PREFIX'] = str(output.parent / (output.name + '_scratch'))
    with (output.parent / (output.name + '_compile.log')).open('w') as log:
        subprocess.run([str(driver), str(configs), str(request), str(output)], env=environment,
                       check=True, stdout=log, stderr=subprocess.STDOUT, timeout=120)
    return Problem((output / 'network.smt2').read_text(), json.loads((output / 'interface.json').read_text()))


def check_case(source, output, driver):
    specification = json.loads((source / 'spec.json').read_text())
    routes = json.loads((source / 'route_attributes.json').read_text())
    kind = specification['kind'].replace('-', '_')
    native = compile_case(driver, source / 'configs', specification['prefixes'], output / 'native', native=True)
    problem = compile_case(driver, source / 'configs', specification['prefixes'], output / 'programmable')
    if not problem.objects or set(problem.repair_modes(True)) != set(problem.objects):
        raise AssertionError('Expected a repair mode for every encoded object in ' + source.name)
    closed = problem.modes({'modes': problem.repair_modes(False)})
    if solve(z3.Xor(native.base, closed)) != z3.unsat:
        raise AssertionError('Closed native equivalence failed for ' + source.name)
    query, requirements = make_query(problem, specification, routes)
    query_path = output / 'input_query.json'; query_path.write_text(json.dumps(query, indent=2) + '\n')
    result = run(output / 'programmable/network.smt2', output / 'programmable/interface.json',
                 query_path, output / 'subspec', 60000)
    shared = len({row['peer_interface'] for row in specification['requirements']}) > 1
    # Only 04 shares the entire route-map on equal inputs. In 05 and 06 each
    # caller can be repaired independently while the list stays shared.
    conflict = shared and kind == 'route_map'
    if result['contract_status'] != ('unsat' if conflict else 'sat') or result['candidate']['valid'] == conflict:
        raise AssertionError((source.name, result))
    environment = problem.expression(query['environment'])
    if solve(z3.And(native.base, environment)) != z3.sat:
        raise AssertionError('Empty native diagnostic domain')
    diagnosis = []
    for index, (row, guard, requirement) in enumerate(requirements):
        bad = solve(z3.And(native.base, environment, guard, z3.Not(requirement)))
        expected = z3.sat if row['role'] == 'repair' else z3.unsat
        if bad != expected:
            raise AssertionError((source.name, row, str(bad)))
        diagnosis.append({'prefix': row['prefix'], 'interface': row['peer_interface'],
                          'role': row['role'], 'native_bad_completion': str(bad)})
        if shared:
            separate = extract(z3.And(problem.modes(query), environment), z3.Implies(guard, requirement),
                               problem.functions.values(), scalars(environment), 60000)
            if solve(separate.functional) != z3.sat:
                raise AssertionError('Individual requirement is not feasible')
            save_smt(output / f'connection_requirement_{index + 1}.smt2', separate.functional)
    summary = {'case': source.name, 'closed_native_difference': 'unsat',
               'contract': result['contract_status'], 'candidate': result['candidate'],
               'connection_diagnosis': diagnosis}
    if shared and not conflict:
        # Reproduce the original list-only conflict with the same network export.
        modes = {name: obj['kind'] == kind and obj['name'] == specification['object']
                 for name, obj in problem.objects.items()}
        selected, = [problem.functions[name] for name, enabled in modes.items() if enabled]
        restricted = extract(z3.And(problem.modes({'modes': modes}), environment),
                             problem.expression(query['guarantee']), [selected], scalars(environment), 60000)
        if solve(restricted.functional) != z3.unsat:
            raise AssertionError('Expected conflicting equal inputs for the shared list')
        summary['shared_list_only_contract'] = 'unsat'
    if not conflict:
        configs = output / 'repaired_configs'; configs.mkdir()
        original = source / 'configs/r0.cfg'
        repair_name = specification['object']
        if shared:
            repair_row, = [row for row in specification['requirements'] if row['role'] == 'repair']
            call, = [c for c in problem.metadata['connections'] if c['direction'] == 'IMPORT'
                     and c['interface'] == repair_row['peer_interface']]
            kind = 'route_map'
            repair_name = call['entryPolicy']
        repaired = realize(original.read_text(), kind, repair_name)
        if kind == 'community_list':
            literals = sorted({literal for row in routes['rows'] for literal in row['input']['communities']})
            replacement = '\n'.join(f"ip community-list standard {specification['object']} permit {value}" for value in literals)
            repaired = repaired.replace(f"ip community-list standard {specification['object']} permit 65000:100", replacement)
        (configs / 'r0.cfg').write_text(repaired)
        verified = compile_case(driver, configs, specification['prefixes'], output / 'repaired_native', native=True)
        native_query, _ = make_query(verified, specification, routes)
        domain = verified.expression(native_query['environment'])
        guarantee = verified.expression(native_query['guarantee'])
        validation = validate_candidate(verified.base, domain, guarantee,
                                        verified.external_context(native_query['environment_variables']), {}, 60000)
        if not validation['valid']:
            raise AssertionError((source.name, 'concrete repair failed', validation))
        summary['native_repaired_configuration'] = validation
    summary['source_sha256'] = {str(p): sha256(p.read_bytes()).hexdigest()
                               for p in (source / 'spec.json', source / 'route_attributes.json', source / 'configs/r0.cfg')}
    (output / 'checks.json').write_text(json.dumps(summary, indent=2) + '\n')
    return summary


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('cases', type=Path)
    parser.add_argument('output', type=Path)
    parser.add_argument('--driver', type=Path, default=Path('bazel-bin/projects/allinone/repair_case_encoder'))
    args = parser.parse_args()
    if args.output.exists():
        raise ValueError('Choose a fresh output directory')
    results = []
    for source in sorted(args.cases.resolve().glob('0[1-9]_*')):
        result = check_case(source, args.output.resolve() / source.name, args.driver.resolve())
        print(json.dumps(result), flush=True); results.append(result)
    if len(results) != 9:
        raise AssertionError('Expected all nine preserved cases')
    (args.output / 'checks.json').write_text(json.dumps(results, indent=2) + '\n')


if __name__ == '__main__':
    main()
