#!/usr/bin/env python3
"""Replay IS-IS hierarchy, redistribution and circuit configurations with strict consistency.

Usage: python3 tests/speclens/run_isis_study.py --output /tmp/fresh-isis-study
The generic Java routing harness has a historical IbgpUserStudyTest class name.
"""
import argparse
import json
from pathlib import Path
import sys

from run_ibgp_study import ROOT, run, check_all_consistency, audit_mutation, solve


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    output = args.output.resolve()
    output.mkdir(parents=True, exist_ok=False)
    fixture = ROOT / 'tests/speclens/fixtures/isis'
    baseline = {p.name: p.read_text() for p in (fixture / 'configs').glob('*.cfg')}
    cases = []

    def case(name, edits=(), *, l1=False, expected=True, destination='203.0.113.0/24', mutation=None):
        snapshot = output / 'snapshots' / name
        (snapshot / 'configs').mkdir(parents=True)
        texts = dict(baseline)
        if l1:
            texts = {n: text.replace('level 1 disable', 'level 2 disable')
                     .replace('level 2 wide', 'level 1 wide')
                     .replace('level 2 metric', 'level 1 metric') for n, text in texts.items()}
        for node, old, new in edits:
            assert old in texts[node + '.cfg'], (name, node, old)
            texts[node + '.cfg'] = texts[node + '.cfg'].replace(old, new)
        for name_, text in texts.items():
            (snapshot / 'configs' / name_).write_text(text)
        entry = dict(name=name, snapshot=str(snapshot), expected=expected,
                     property=dict(type='reachability', ingressNodeRegex='a', finalNodeRegex='c', dstIps=[destination]))
        if mutation:
            entry['mutation'] = dict(base='l2', match=mutation, field='cost')
        cases.append(entry)

    case('l2')
    case('l1', l1=True)
    case('l1_area_mismatch', [('b', '49.0001.', '49.0002.')], l1=True)
    case('l2_cross_area', [('b', '49.0001.', '49.0002.')])
    case('wide_metric', [('a', 'level 2 metric 10\n', 'level 2 metric 90000\n'),
                         ('a', 'level 2 metric 50\n', 'level 2 metric 100000\n')])
    case('ecmp', [('a', 'level 2 metric 50\n', 'level 2 metric 30\n')])
    case('passive_no_adjacency', [('b', 'interface ge-0/0/1.0 point-to-point', 'interface ge-0/0/1.0 passive')])
    case('duplicate_system_id', [('b', '0000.0000.0002.00', '0000.0000.0001.00')])
    case('active_prefix_metric', [('c', 'interface ge-0/0/2.0 passive',
        'interface ge-0/0/2.0 point-to-point\nset protocols isis interface ge-0/0/2.0 level 2 metric 7')])
    case('overload_bypass', [('b', 'set protocols isis level 1 disable',
                             'set protocols isis overload\nset protocols isis level 1 disable')])
    case('isolated_origin', [('c', 'interface ge-0/0/0.0 point-to-point', 'interface ge-0/0/0.0 disable'),
                             ('c', 'interface ge-0/0/1.0 point-to-point', 'interface ge-0/0/1.0 disable')], expected=False)
    case('unknown_prefix', destination='198.51.100.0/24', expected=False)
    case('used_cost_changed', [('a', 'level 2 metric 10\n', 'level 2 metric 11\n')],
         mutation='Config_a_Interface_ge_0_0_0_0_Isis_L2')
    case('unused_cost_changed', [('a', 'level 2 metric 50\n', 'level 2 metric 60\n')],
         mutation='Config_a_Interface_ge_0_0_1_0_Isis_L2')
    hierarchy_base = {p.name: p.read_text() for p in
                      (ROOT / 'tests/speclens/fixtures/isis-hierarchy/configs').glob('*.cfg')}

    def hierarchy_case(name, edits=(), *, expected=True, ingress='a', final='c', destination='203.0.113.0/24', base=None):
        snapshot = output / 'snapshots' / name
        (snapshot / 'configs').mkdir(parents=True)
        texts = dict(hierarchy_base if base is None else base)
        for node, old, new in edits:
            assert old in texts[node + '.cfg'], (name, node, old)
            texts[node + '.cfg'] = texts[node + '.cfg'].replace(old, new)
        for node, text in texts.items():
            (snapshot / 'configs' / node).write_text(text)
        cases.append(dict(name=name, snapshot=str(snapshot), expected=expected,
                          property=dict(type='reachability', ingressNodeRegex=ingress,
                                        finalNodeRegex=final, dstIps=[destination])))

    hierarchy_case('attached_default')
    hierarchy_case('same_area_not_attached', [('c', '49.0002.', '49.0001.')], expected=False)
    hierarchy_case('backbone_detached', [('b', 'interface ge-0/0/1.0 point-to-point', 'interface ge-0/0/1.0 disable'),
                                        ('c', 'interface ge-0/0/0.0 point-to-point', 'interface ge-0/0/0.0 disable')], expected=False)
    hierarchy_case('l1_to_l2', ingress='c', final='a', destination='10.255.0.1/32')
    hierarchy_case('l1_to_l2_withdrawn', [('a', 'interface ge-0/0/0.0 point-to-point', 'interface ge-0/0/0.0 disable'),
                                        ('b', 'interface ge-0/0/0.0 point-to-point', 'interface ge-0/0/0.0 disable')],
                   ingress='c', final='a', destination='10.255.0.1/32', expected=False)
    hierarchy_case('l1_preferred_over_cheaper_l2',
                   [('c', '10.255.0.3/32', '10.255.0.1/32'),
                    ('b', 'level 2 metric 25', 'level 2 metric 1')],
                   ingress='b', final='a', destination='10.255.0.1/32')
    boundary_base = {p.name: p.read_text() for p in
                     (ROOT / 'tests/speclens/fixtures/isis-boundary/configs').glob('*.cfg')}

    def boundary_case(name, edits=(), **kwargs):
        options = dict(ingress='c', final='a', destination='203.0.114.0/24', base=boundary_base)
        options.update(kwargs)
        hierarchy_case(name, edits, **options)

    fixed = 'set routing-options static route 203.0.114.0/24 discard'
    boundary_case('boundary_native')
    boundary_case('boundary_static_shadow', [('b', 'set system host-name b',
                   'set system host-name b\n' + fixed)], expected=False)
    boundary_case('boundary_static_restored', [('b', 'set system host-name b',
                   'set system host-name b\n' + fixed + '\ndeactivate routing-options static')])
    boundary_case('boundary_more_specific_static', [('b', 'set system host-name b',
                   'set system host-name b\nset routing-options static route 203.0.114.128/25 discard')],
                   destination='203.0.114.0/25')
    local = 'set interfaces ge-0/0/2 unit 0 family inet address 203.0.114.2/24'
    boundary_case('boundary_connected_shadow', [('b', 'set system host-name b',
                   'set system host-name b\n' + local)], expected=False)
    boundary_case('boundary_local_origin', [('b', 'set system host-name b',
                   'set system host-name b\n' + local + '\nset protocols isis interface ge-0/0/2.0 passive')],
                   final='b', destination='203.0.114.2/32')
    export = """set policy-options prefix-list EXPORTED 203.0.114.0/24
set policy-options policy-statement ISIS-EXPORT term connected from protocol direct
set policy-options policy-statement ISIS-EXPORT term connected from prefix-list EXPORTED
set policy-options policy-statement ISIS-EXPORT term connected then metric 5
set policy-options policy-statement ISIS-EXPORT term connected then accept
set policy-options policy-statement ISIS-EXPORT then reject
set protocols isis export ISIS-EXPORT"""
    external_edits = [('a', 'set protocols isis interface ge-0/0/2.0 passive', export)]
    boundary_case('boundary_external_l1', external_edits)
    boundary_case('boundary_external_cost_changed', external_edits + [('b',
        'ge-0/0/0.0 level 1 metric 15', 'ge-0/0/0.0 level 1 metric 16')])
    cases[-1]['mutation'] = dict(base='boundary_external_l1',
                                match='Config_b_Interface_ge_0_0_0_0_Isis_L1', field='cost')
    boundary_case('boundary_external_withdrawn', external_edits + [('a',
        'set interfaces ge-0/0/2 unit 0 family inet address 203.0.114.1/24',
        'set interfaces ge-0/0/2 unit 0 family inet address 203.0.114.1/24\nset interfaces ge-0/0/2 disable')],
        expected=False)
    circuits_base = {p.name: p.read_text() for p in
                     (ROOT / 'tests/speclens/fixtures/isis-circuits/configs').glob('*.cfg')}

    def circuits_case(name, edits=(), *, expected=True, destination='203.0.113.0/24', mutation=None):
        snapshot = output / 'snapshots' / name
        (snapshot / 'configs').mkdir(parents=True)
        texts = dict(circuits_base)
        for node, old, new in edits:
            assert old in texts[node + '.cfg'], (name, node, old)
            texts[node + '.cfg'] = texts[node + '.cfg'].replace(old, new)
        for node, text in texts.items():
            (snapshot / 'configs' / node).write_text(text)
        entry = dict(name=name, snapshot=str(snapshot), expected=expected,
                     property=dict(type='reachability', ingressNodeRegex='a', finalNodeRegex='c', dstIps=[destination]))
        if mutation:
            entry['mutation'] = dict(base='circuits', match=mutation, field='cost')
        cases.append(entry)

    circuits_case('circuits')
    circuits_case('parallel_ecmp', [('a', 'ge-0/0/9.0 level 2 metric 20', 'ge-0/0/9.0 level 2 metric 10')])
    circuits_case('parallel_link_down', [('a', 'set interfaces ge-0/0/0 unit 0 family iso',
                                        'set interfaces ge-0/0/0 disable')])
    circuits_case('broadcast_only', [(n, 'point-to-point', 'disable') for n in 'abc'])
    circuits_case('redistribution_rejected', [('c', 'prefix-list EXPORTED 203.0.113.0/24',
                                              'prefix-list EXPORTED 192.0.2.0/24')], expected=False)
    circuits_case('static_export', [('c', 'from protocol direct', 'from protocol static'),
                                   ('c', 'prefix-list EXPORTED 203.0.113.0/24', 'prefix-list EXPORTED 192.0.2.0/24'),
                                   ('c', 'set protocols isis export ISIS-EXPORT',
                                    'set protocols isis export ISIS-EXPORT\nset routing-options static route 192.0.2.0/24 discard')],
                  expected=False, destination='192.0.2.0/24')
    circuits_case('parallel_unused_cost_changed', [('a', 'ge-0/0/9.0 level 2 metric 20',
                                                  'ge-0/0/9.0 level 2 metric 30')],
                  mutation='Config_a_Interface_ge_0_0_9_0_Isis_L2')
    manifest = output / 'manifest.json'
    manifest.write_text(json.dumps(cases, indent=2))
    code = run(['bazel', 'test', '//projects/allinone:smt_property_tests',
                '--test_filter=org.batfish.allinone.smt.IbgpUserStudyTest',
                '--strategy=TestRunner=local', '--test_output=errors',
                f'--test_env=SPECLENS_IBGP_MANIFEST={manifest}',
                f'--test_env=SMT_DIRECTORY_PREFIX={output}'], output / 'java.log')
    if code:
        raise SystemExit(f'Java differential checks failed: {output / "java.log"}')
    observations = json.loads((output / 'observations.json').read_text())
    by_name = {row['name']: row for row in observations}
    consistency = check_all_consistency(by_name, {}, output)
    for base_name in ('l2', 'circuits', 'boundary_external_l1'):
        base = Path(by_name[base_name]['output'])
        for router in ('a', 'b', 'c'):
            code = run([sys.executable, 'speclens/4_subspec_simplifier.py', str(base), '--device', router],
                       output / f'subspec-{base_name}-{router}.log')
            if code:
                raise SystemExit(f'Subspec calculation failed for {router}')
    audits = [audit_mutation(c, by_name, output) for c in cases if 'mutation' in c]
    proofs = []
    for audit in audits:
        variable = audit['variable']
        expected = (f'(= {variable} 15)' if audit['name'] == 'boundary_external_cost_changed' else
                    f'(= {variable} 10)' if audit['name'] == 'used_cost_changed' else
                    f'(and (> {variable} {10 if audit["name"].startswith("parallel_") else 30}) (<= {variable} 16777215))')
        # Prove the whole field predicate, not just two sampled cost values.
        query = f'(declare-fun {variable} () Int)\n(assert (xor {audit["subspec"]} {expected}))\n(check-sat)'
        status = solve(query, output / 'audit' / f'{audit["name"]}-exact-range.smt2')
        proofs.append(dict(name=audit['name'], expected=expected, xor=status))
    report = dict(observations=observations, consistency=consistency, metric_audits=audits, range_proofs=proofs)
    (output / 'report.json').write_text(json.dumps(report, indent=2))
    expected_audits = ['correct_attribute_rejection' if a['name'] in
                       ('used_cost_changed', 'boundary_external_cost_changed') else 'agrees' for a in audits]
    passed = all(row['passed'] for row in consistency) and [a['status'] for a in audits] == expected_audits
    passed = passed and [a['line_status'] for a in audits] == expected_audits
    passed = passed and all(p['xor'] == 'unsat' for p in proofs)
    print(json.dumps(dict(passed=passed, scenarios=len(cases),
                          metric_audits=[{k: a[k] for k in ('name', 'status', 'line_status')} for a in audits],
                          range_proofs=proofs, report=str(output / 'report.json')), indent=2))
    raise SystemExit(0 if passed else 1)


if __name__ == '__main__':
    main()
