#!/usr/bin/env python3
"""Narrow message-guided community repair experiment; no reference/oracle access.

Supports one positive route-presence prefix, exact-prefix permit clauses, and
single-literal standard community-list objects. Full simulation checks each edit.
Strictly heuristic: stalled search does not establish infeasibility.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import difflib
from generate import write_configs, write_json
from run import evaluate, simulate
from runtime import LAB, classpath


def candidates(configs, snapshot, prefix):
    """Use concrete rejected messages to instantiate editable local object outputs."""
    result = {}
    for event in snapshot['route_message_observation'].get('samples', []):
        if (event['stage'] != 'IMPORT_POLICY_REJECT' or event['action'] != 'ADD'
                or event['input']['prefix'] != prefix):
            continue
        node, policy = event['target'], event['policy']
        if node not in configs or not policy:
            continue
        text = configs[node]
        blocks = re.findall(r'^route-map (\S+) (permit|deny) (\d+)\n((?:[ \t]+[^\n]*\n)*)', text, re.M)
        for name, action, sequence, body in blocks:
            if name != policy or action != 'permit':
                continue
            matches = [line.strip() for line in body.splitlines() if line.strip().startswith('match ')]
            prefixes = [m.split()[-1] for m in matches if re.fullmatch(r'match ip address prefix-list \S+', m)]
            communities = [m.split()[-1] for m in matches if re.fullmatch(r'match community \S+', m)]
            if len(matches) != 2 or len(prefixes) != 1 or len(communities) != 1:
                continue
            # Reject ordered/multi-entry/deny/range lists; this prototype does not model those.
            prefix_lines = re.findall(r'^ip prefix-list '+re.escape(prefixes[0])+r' .+$', text, re.M)
            if len(prefix_lines) != 1 or not re.fullmatch(
                    r'ip prefix-list \S+ seq \d+ permit '+re.escape(prefix), prefix_lines[0]):
                continue
            community = communities[0]
            lines = re.findall(r'^ip community-list standard '+re.escape(community)+r' .+$', text, re.M)
            if len(lines) != 1 or not re.fullmatch(r'ip community-list standard \S+ permit \d+:\d+', lines[0]):
                continue
            old = lines[0]
            for value in sorted(event['input']['communities']):
                if not re.fullmatch(r'\d+:\d+', value):
                    continue
                new = f'ip community-list standard {community} permit {value}'
                if old == new:
                    continue
                key = (node, community, new)
                result[key] = dict(node=node, kind='community-list', name=community,
                                   old=old, new=new, policy=policy, clause=sequence,
                                   witness_source=event['source'], witness_input=event['input'])
    return [result[key] for key in sorted(result)]


def progress(snapshot, spec, prefix):
    verdict = evaluate(snapshot, spec)
    protected = all(x['passed'] for x in verdict['intents'] if x['role'] == 'protect')
    targets = sum(x['passed'] for x in verdict['intents'] if x['role'] == 'targets')
    reached = sum(any(r['prefix'] == prefix for r in routes) for routes in snapshot['main_ribs'].values())
    return verdict, protected, (targets, reached)


def repair(configs, spec, root, runtime, cp, budget, timeout):
    targets = spec.get('targets', [])
    if (not targets or any(t['kind'] != 'main_rib' or not t['present'] or 'next_hop' in t for t in targets)
            or len({t['prefix'] for t in targets}) != 1):
        return {'status': 'UNSUPPORTED', 'reason': 'Requires one prefix with positive presence targets; next-hop, session, and negative targets remain open'}
    prefix = targets[0]['prefix']
    os.environ['STARLOOM_TRACE_PREFIX'] = prefix
    os.environ['STARLOOM_TRACE_LIMIT'] = '4096'
    initial = dict(configs)
    write_configs(root/'initial/configs', configs)
    current = simulate(root/'initial/configs', root/'initial/simulation', runtime, cp, timeout)
    verdict, protected, score = progress(current, spec, prefix)
    trials, accepted, seen = [], [], set()
    status = 'STALLED'
    if not protected:
        return {'status': 'UNSUPPORTED', 'reason': 'Initial protected intents already fail'}
    while True:
        if verdict['all_passed']:
            status = 'SATISFIED_IN_SNAPSHOT'
            break
        options = candidates(configs, current, prefix)
        advanced = False
        for edit in options:
            if len(trials) >= budget:
                status = 'BUDGET_EXHAUSTED'
                break
            proposed = dict(configs)
            proposed[edit['node']] = proposed[edit['node']].replace(edit['old'], edit['new'])
            fingerprint = hashlib.sha256(json.dumps(proposed, sort_keys=True).encode()).hexdigest()
            if fingerprint in seen:
                continue
            seen.add(fingerprint)
            trial = root/f'trial-{len(trials):04d}'
            write_configs(trial/'configs', proposed)
            candidate = simulate(trial/'configs', trial/'simulation', runtime, cp, timeout)
            checked, safe, after = progress(candidate, spec, prefix)
            keep = safe and after > score
            trials.append({'edit': edit, 'score_before': score, 'score_after': after,
                           'protected': safe, 'accepted': keep,
                           'simulation_seconds': candidate['simulation_seconds'],
                           'process_wall_seconds': candidate['process_wall_seconds'],
                           'messages_received': candidate['route_message_observation']['counts']['RECEIVE']})
            write_json(trial/'evaluation.json', checked)
            write_json(root/'trials.json', trials)
            print('trial', len(trials), edit['node'], score, '->', after, 'ACCEPT' if keep else 'REJECT', flush=True)
            if keep:
                configs, current, verdict, score = proposed, candidate, checked, after
                accepted.append(edit)
                advanced = True
                break
        if not advanced:
            break
    write_configs(root/'candidate/configs', configs)
    patch = ''.join(''.join(difflib.unified_diff(initial[n].splitlines(True), configs[n].splitlines(True),
                                             fromfile=f'initial/{n}.cfg', tofile=f'candidate/{n}.cfg'))
                    for n in sorted(configs))
    (root/'candidate.diff').write_text(patch)
    return {'status': status, 'candidate_trials': len(trials), 'accepted_edits': accepted,
            'final_score': score, 'evaluation': verdict,
            'scope': 'One concrete environment; global orchestration with native distributed route computation; full restart per candidate',
            'limitations': ['Observed-message and restricted-syntax candidate generator is incomplete',
                            'Monotone reach-count heuristic can reject necessary intermediate regressions',
                            'No backtracking, structural completion, optimality, or universal assume-guarantee proof',
                            'Shared object changes affect every use; only supplied protected intents are checked',
                            'Sample cap can hide candidates; no candidates does not mean no repair']}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--configs', type=Path, required=True)
    p.add_argument('--intents', type=Path, required=True)
    p.add_argument('--output', type=Path, required=True)
    p.add_argument('--runtime', type=Path, default=LAB/'.runtime')
    p.add_argument('--budget', type=int, default=32)
    p.add_argument('--timeout', type=int, default=180)
    p.add_argument('--allow-community-edits', action='store_true', required=True,
                   help='Explicitly make supported community-list objects in input configs editable')
    args = p.parse_args()
    if args.budget < 0:
        p.error('budget must be nonnegative')
    args.output.mkdir(parents=True, exist_ok=False)
    configs = {p.stem: p.read_text() for p in args.configs.glob('*.cfg')}
    if not configs:
        p.error('No configs')
    spec = json.loads(args.intents.read_text())
    try:
        report = repair(configs, spec, args.output, args.runtime, classpath(args.runtime.resolve()), args.budget, args.timeout)
    except (RuntimeError, ValueError, KeyError) as error:
        write_json(args.output/'result.json', {'status': 'ERROR_OR_UNKNOWN', 'reason': str(error)})
        raise
    write_json(args.output/'result.json', report)
    print(report['status'], flush=True)
    if report['status'] != 'SATISFIED_IN_SNAPSHOT':
        raise SystemExit(2)


if __name__ == '__main__':
    main()
