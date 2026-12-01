#!/usr/bin/env python3
"""Replay the user-study-derived iBGP scenarios and audit actual subspec predictions.

Usage: python3 tests/speclens/run_ibgp_study.py --output /tmp/ibgp-study-run
The output must be a fresh directory. Cisco snapshots, traces, SMT exports,
solver queries, pipeline logs, and a machine-readable report are retained.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import importlib.util
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'speclens'))
from utils.util_smt import (extract_smt_assertions, extract_smt_declarations,
                            parse_config_equality_assertion, extract_smt_symbolic_variables,
                            parse_smt2_sexpr, tokenize_smt2_sexpr, serialize_smt2_sexpr)

spec = importlib.util.spec_from_file_location('equivalence', ROOT / 'artifact/check_subspec_equivalence.py')
equivalence = importlib.util.module_from_spec(spec)
spec.loader.exec_module(equivalence)


def run(command, log, timeout=600):
    with log.open('w') as stream:
        process = subprocess.run(command, cwd=ROOT, stdout=stream, stderr=subprocess.STDOUT,
                                 timeout=timeout)
    return process.returncode


def assignments(directory):
    text = (directory / 'smt_encoding.smt2').read_text()
    result = {}
    for assertion in extract_smt_assertions(text.splitlines()):
        item = parse_config_equality_assertion(assertion)
        if item:
            result[item[0]] = item[1]
    return result


def solve(query, path):
    path.write_text(query)
    try:
        result = subprocess.run(['z3', '-in'], input=query, text=True, capture_output=True, timeout=35)
    except subprocess.TimeoutExpired:
        return 'timeout'
    if result.returncode or '(error' in result.stdout or result.stderr:
        return 'error'
    status = result.stdout.strip()
    return status if status in ('sat', 'unsat', 'unknown') else 'error'


def classify_prediction(allowed, rejected, local_results, global_property):
    """Never interpret a failed or inconclusive local oracle as a rejection."""
    pairs = [(row['satisfaction'], row['violation']) for row in local_results.values()]
    if not pairs or any(pair not in (('sat', 'unsat'), ('unsat', 'sat')) for pair in pairs):
        return 'local_oracle_inconclusive', None
    prediction = {('sat', 'unsat'): True, ('unsat', 'sat'): False}.get((allowed, rejected))
    if prediction is None:
        return 'indeterminate', None
    local_preserved = all(pair == ('sat', 'unsat') for pair in pairs)
    status = ('local_mismatch' if prediction != local_preserved
              else 'unsafe_acceptance' if prediction and not global_property
              else 'correct_attribute_rejection' if not prediction and global_property else 'agrees')
    return status, prediction


def audit_mutation(case, observations, output):
    mutation = case['mutation']
    base = Path(observations[mutation['base']]['output'])
    changed = Path(observations[case['name']]['output'])
    old, new = assignments(base), assignments(changed)
    candidates = [name for name in old if mutation['match'] in name
                  and name.endswith('__' + mutation['field'])]
    result = dict(name=case['name'], global_property=observations[case['name']]['symbolic'])
    if len(candidates) != 1:
        return dict(result, status='not_symbolized', candidates=candidates)
    variable = candidates[0]
    changed_variable = variable
    if case['name'] == 'public_localpref160':
        changed_variable = variable.removesuffix('_150') + '_160'
    if changed_variable not in new or new[changed_variable] == old[variable]:
        return dict(result, status='mutation_not_identified', variable=variable)
    value = new[changed_variable]
    consumers = {}
    for path in sorted((base / '4_subspec').glob('field_level_subspecs_*.txt')):
        groups = equivalence.read_subspecs(path, 'field')
        if variable in groups:
            owner = path.stem.removeprefix('field_level_subspecs_')
            consumers[owner] = equivalence.constraints(groups[variable])
    if not consumers:
        return dict(result, status='missing_subspec', variable=variable)
    # An export policy can be consumed by a different router's local guarantee.
    # Conjoin every occurrence instead of guessing ownership from Config_<router>.
    parts = sorted({part for group in consumers.values() for part in group})
    expression = equivalence.conjunction(parts)
    symbols = set(extract_smt_symbolic_variables(expression))
    residual = sorted(symbol for symbol in symbols if symbol != variable)
    declarations = sorted({declaration for owner in consumers
        for declaration in extract_smt_declarations(
            (base / '3_consistency_check' / f'satisfaction_check_{owner}.smt2')
            .read_text().splitlines())})
    prelude = '\n'.join(['(set-option :timeout 30000)', *declarations,
                          f'(assert (= {variable} {value}))'])
    evidence = output / 'audit'
    evidence.mkdir(exist_ok=True)
    allowed = solve(prelude + f'\n(assert {expression})\n(check-sat)\n', evidence / f'{case["name"]}-allow.smt2')
    rejected = solve(prelude + f'\n(assert (not {expression}))\n(check-sat)\n', evidence / f'{case["name"]}-reject.smt2')
    # Independently check the local guarantee before projection/simplification.
    def substitute(program):
        assertions = extract_smt_assertions(program.splitlines())
        replaced = []
        for assertion in assertions:
            item = parse_config_equality_assertion(assertion)
            replaced.append(f'(assert (= {variable} {value}))' if item and item[0] == variable else assertion)
        return '\n'.join(['(set-option :timeout 30000)', *extract_smt_declarations(program.splitlines()), *replaced, '(check-sat)'])
    local_results = {}
    for owner in consumers:
        source_dir = base / '3_consistency_check'
        local_sat = solve(substitute((source_dir / f'satisfaction_check_{owner}.smt2').read_text()),
                          evidence / f'{case["name"]}-{owner}-local-sat.smt2')
        local_violation = solve(substitute((source_dir / f'violation_check_{owner}.smt2').read_text()),
                                evidence / f'{case["name"]}-{owner}-local-violation.smt2')
        local_results[owner] = dict(satisfaction=local_sat, violation=local_violation)
    line_parts = []
    line_consumers = []
    for owner in consumers:
        groups = equivalence.read_subspecs(
            base / '4_subspec' / f'line_level_subspecs_{owner}.txt', 'line')
        for group, entries in groups.items():
            if variable.startswith(group + '__'):
                line_parts.extend(equivalence.constraints(entries))
                line_consumers.append(owner)
    declared = {parse_smt2_sexpr(tokenize_smt2_sexpr(d))[1] for d in declarations}
    # A single-field mutation of a line keeps every sibling Config value fixed.
    line_prelude = prelude + '\n' + '\n'.join(
        f'(assert (= {name} {literal}))' for name, literal in old.items()
        if name != variable and name in declared)
    # Community editor classifications annotate the SMT predicate; they are not
    # extra SMT atoms. Keep the actual community/action constraints intact.
    line_parts = [part for part in line_parts if not re.fullmatch(
        r'(?:non)?configurable(?: \((?:permit|deny)\))?\s*=\s*\{[^}]*\}', part)]
    line_expression = equivalence.conjunction(line_parts)
    line_allow = solve(line_prelude + f'\n(assert {line_expression})\n(check-sat)',
                       evidence / f'{case["name"]}-line-allow.smt2') if line_consumers else 'missing'
    line_reject = solve(line_prelude + f'\n(assert (not {line_expression}))\n(check-sat)',
                        evidence / f'{case["name"]}-line-reject.smt2') if line_consumers else 'missing'
    status, prediction = classify_prediction(allowed, rejected, local_results, result['global_property'])
    line_status, line_prediction = classify_prediction(
        line_allow, line_reject, local_results, result['global_property'])
    return dict(result, status=status, variable=variable, old=old[variable], new=value,
                subspec=expression, residual_symbols=residual, allowed=allowed, rejected=rejected,
                prediction=prediction, local_results=local_results,
                line_allowed=line_allow, line_rejected=line_reject, line_consumers=line_consumers,
                line_status=line_status, line_prediction=line_prediction)


def audit_private_range(observations, audits, output):
    """Prove the projected predicate, not just its answer for a sampled value."""
    target = next(row for row in audits if row['name'] == 'private_ge23')
    base = Path(observations['private']['output'])
    source = (base / '3_consistency_check/satisfaction_check_r3.smt2').read_text()
    declarations = extract_smt_declarations(source.splitlines())
    bindings = []
    for declaration in declarations:
        node = parse_smt2_sexpr(tokenize_smt2_sexpr(declaration))
        if node[1] in target['residual_symbols']:
            bindings.append([node[1], node[3]])
    projected = serialize_smt2_sexpr([
        'exists', bindings, parse_smt2_sexpr(tokenize_smt2_sexpr(target['subspec']))])
    variable = target['variable']
    expected = f'(and (<= 16 {variable}) (<= {variable} 24))'
    query = '\n'.join(['(set-option :timeout 30000)', *declarations,
                        f'(assert (xor {projected} {expected}))', '(check-sat)'])
    status = solve(query, output / 'audit/private-range-projection.smt2')
    return dict(variable=variable, expected=expected, xor_status=status,
                quantified_variables=len(bindings),
                interpretation='UNSAT proves equivalence after existential projection; raw output retains free network state')


def read_consistency(directory):
    """Accept both aggregate and per-router reports, requiring every node."""
    expected = set((directory / '0_all_hostnames.txt').read_text().split())
    nodes = {}
    for path in sorted((directory / '3_consistency_check').glob('consistency_check*.txt')):
        for line in path.read_text().splitlines():
            if line.startswith('Device ') and 'Status:' in line:
                router = line.split()[1]
                passed = bool(re.search(
                    r'Satisfaction:\s+SAT\s*\|\s*Violation:\s+UNSAT\s*\|\s*Status:\s+PASS\s*$', line))
                # Conflicting aggregate/per-router files must never hide a failure.
                prior = nodes.get(router)
                nodes[router] = dict(passed=passed and (prior is None or prior['passed']),
                                     summary=line.strip() if prior is None or not passed else prior['summary'])
    return dict(nodes=nodes, passed=bool(expected) and set(nodes) == expected
                and all(row['passed'] for row in nodes.values()))


def check_all_consistency(observations, completed_pipelines, output):
    def check(row):
        name = row['name']
        directory = Path(row['output'])
        steps = []
        if name in completed_pipelines:
            steps.append(dict(stage='subspec_pipeline', exit=completed_pipelines[name]))
        else:
            for stage in ('1_router_level_subspec.py', '2_router_local_encoding.py', '3_consistency_checker.py'):
                code = run([sys.executable, str(ROOT / 'speclens' / stage), str(directory)],
                           output / f'{name}-{stage}.log', timeout=180)
                steps.append(dict(stage=stage, exit=code))
                if code:
                    break
        result = dict(name=name, steps=steps, **read_consistency(directory))
        result['passed'] &= all(step['exit'] == 0 for step in steps)
        print(f'{name}: consistency passed={result["passed"]}', flush=True)
        return result
    with ThreadPoolExecutor(max_workers=2) as pool:
        results = list(pool.map(check, observations.values()))
    (output / 'consistency_all.json').write_text(json.dumps(results, indent=2))
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--reuse', action='store_true', help='reuse existing Java exports and rerun Python audits')
    args = parser.parse_args()
    output = args.output.resolve()
    if not args.reuse:
        output.mkdir(parents=True, exist_ok=False)
    suite = Path(__file__).resolve().parent / 'fixtures/ibgp'
    cases = json.loads((suite / 'scenarios.json').read_text())
    properties = json.loads((suite / 'properties.json').read_text())['properties']
    if not args.reuse:
        manifest = []
        for case in cases:
            snapshot = output / 'snapshots' / case['name']
            shutil.copytree(suite / 'configs', snapshot / 'configs')
            for edit in case['edits']:
                path = snapshot / 'configs' / f'{edit["file"]}.cfg'
                text = path.read_text()
                if text.count(edit['old']) != 1:
                    raise ValueError(f'Non-unique edit for {case["name"]}: {edit}')
                path.write_text(text.replace(edit['old'], edit['new']))
            manifest.append(dict(case, snapshot=str(snapshot), property=properties[case['property'] - 1]))
        (output / 'manifest.json').write_text(json.dumps(manifest, indent=2))
        code = run(['bazelisk', 'test', '//projects/allinone:smt_property_tests',
                    '--test_filter=IbgpUserStudyTest', '--strategy=TestRunner=local', '--test_output=errors',
                    '--test_timeout=600', f'--test_env=SPECLENS_IBGP_MANIFEST={output / "manifest.json"}',
                    f'--test_env=SMT_DIRECTORY_PREFIX={output}'], output / 'java.log')
        print(f'Java differential suite exit={code}', flush=True)
        (output / 'java_status.json').write_text(json.dumps(code))
    java_status = json.loads((output / 'java_status.json').read_text())
    observations = {row['name']: row for row in json.loads((output / 'observations.json').read_text())}
    pipelines = {}
    for name in ('public', 'private', 'no_transit', 'import_rewrites_next_hop', 'static_underlay'):
        directory = observations[name]['output']
        code = run([sys.executable, str(ROOT / 'speclens/tools/run.py'), directory,
                    '--subspec', '-c', '--threads', '2', '--timeout', '2m'], output / f'{name}-pipeline.log')
        pipelines[name] = code
        print(f'{name}: pipeline exit={code}', flush=True)
    consistency = check_all_consistency(observations, pipelines, output)
    audits = [audit_mutation(case, observations, output) for case in cases if 'mutation' in case]
    projection = audit_private_range(observations, audits, output)
    report = dict(java_status=java_status, observations=list(observations.values()), pipelines=pipelines, mutation_audit=audits,
                  private_range_projection=projection, consistency=consistency)
    (output / 'report.json').write_text(json.dumps(report, indent=2))
    for audit in audits:
        print(f'{audit["name"]}: {audit["status"]}', flush=True)
    bad = java_status != 0
    bad |= any(row['symbolic'] != row['expected'] or any(value != row['symbolic'] for value in row['simulation']) for row in observations.values())
    bad |= bool(set(case['name'] for case in cases) - observations.keys())
    bad |= any(pipelines.values())
    bad |= any(not row['passed'] for row in consistency)
    bad |= projection['xor_status'] != 'unsat'
    bad |= any(audit['status'] not in ('agrees', 'correct_attribute_rejection', 'not_symbolized') for audit in audits)
    bad |= any(audit['line_status'] not in ('agrees', 'correct_attribute_rejection')
               for audit in audits if 'line_status' in audit)
    return int(bad)


if __name__ == '__main__':
    sys.exit(main())
