#!/usr/bin/env python3
"""End-to-end IOS user-study experiment using message simulation and native traces.

Usage: userstudy.py --case PATH --output FRESH_DIR --runtime .runtime/task1
The authorized Null0 -> connected loopback adaptation is recorded separately.
No expected repair, target RIB, fault tokens, SMT or CHC backend is supplied.
"""
import argparse
from collections import Counter, defaultdict
import difflib
import hashlib
import ipaddress
import json
import os
from pathlib import Path
import re
import time

from generate import write_configs, write_json
from ios_adapter import parse_ios, connected_origins
from message_flow import MessageFlow, compare_native
from message_guards import WorkLimit
from message_repair import negotiate
from object_implementation import realize
from predicate_flow import OutsideModel, require
from run import simulate
from runtime import LAB, classpath

SUCCESS = {'ACCEPTED', 'DELIVERED_TO_SUBNET', 'EXITS_NETWORK'}


def load_properties(data, flow, packet_budget=4096):
    properties, requests = [], []
    nets = [ipaddress.IPv4Network(p) for p in flow.origins]
    require(all(not a.overlaps(b) for i,a in enumerate(nets) for b in nets[i+1:]), 'Overlapping originated prefixes require LPM partitioning')
    for network in nets:
        origin = flow.origins[str(network)]
        require(any(a.network == network for a in flow.routers[origin].interfaces.values()), 'Destination requires connected origin')
        for node, router in flow.routers.items():
            for address in router.interfaces.values():
                require(not address.network.overlaps(network) or (node == origin and address.network == network), 'Unmodeled more-specific/overlapping connected route')
            require(not any(ipaddress.IPv4Network(p).overlaps(network) for p in router.statics), 'Overlapping static forwarding outside model')
    for i, row in enumerate(data['properties'], 1):
        require(row['type'] == 'reachability', 'Unsupported property type')
        require(set(row) <= {'type','description','ingressNodeRegex','finalNodeRegex','dstIps','negate'}, 'Unsupported property field')
        sources = [n for n in sorted(flow.routers) if re.fullmatch(row['ingressNodeRegex'], n)]
        targets = [n for n in sorted(flow.routers) if re.fullmatch(row['finalNodeRegex'], n)]
        require(sources and targets and row['dstIps'], 'Empty property domain')
        require(isinstance(row.get('negate', False), bool), 'Non-Boolean negate')
        identifier = f'property-{i:02d}'
        prefixes = [str(ipaddress.IPv4Network(p)) for p in row['dstIps']]
        require(all(p in flow.origins and flow.origins[p] in targets for p in prefixes), 'Property must name connected origin prefix and destination device')
        count = sum(ipaddress.IPv4Network(p).num_addresses for p in prefixes)*len(sources)
        if len(requests)+count > packet_budget: raise WorkLimit('Exhaustive native destination-address validation budget exceeded')
        properties.append(dict(id=identifier, description=row.get('description',''), sources=sources, targets=targets,
                               prefixes=prefixes, negate=row.get('negate',False), addresses=count))
        for source in sources:
            for prefix in prefixes:
                requests.extend(dict(id=identifier, source=source, destination=str(ip)) for ip in ipaddress.IPv4Network(prefix))
    require(properties, 'Empty properties')
    return properties, requests


def forwarding_terms(flow, prefix, targets):
    """Least fixed points on selected next-hop edges, not mere route existence.

    may = some selected forwarding path succeeds; must = every selected path
    succeeds and a route exists. Cycles without delivery are never success.
    Policy guards keep shared object choices correlated across devices.
    """
    g = flow.terms
    base = {node: int(node == flow.origins[prefix] and node in targets) for node in flow.routers}
    may, must = dict(base), dict(base)
    for _ in range(len(flow.routers)):
        next_may, next_must = dict(base), dict(base)
        for node in flow.routers:
            if node == flow.origins[prefix]: continue
            variants = flow.selected[node,prefix]
            existential, universal = [], []
            for route, message in variants.items():
                peers = [other for other in flow.graph[node] if flow.links[node,other] == route.via]
                require(len(peers) == 1, 'Non-adjacent forwarding next hop')
                neighbor = peers[0]
                existential.append(g.combine('and', message.guard, may[neighbor]))
                universal.append(g.combine('or', g.negate(message.guard), must[neighbor]))
            next_may[node] = g.combine('or', *existential)
            next_must[node] = g.combine('and', flow.routes[node,prefix], *universal)
        if (may,must) == (next_may,next_must): break
        may,must = next_may,next_must
    return may,must


def obligations(flow, properties):
    result = []
    for prop in properties:
        terms = []
        for prefix in prop['prefixes']:
            may,must = forwarding_terms(flow,prefix,prop['targets'])
            terms.extend((flow.terms.negate(may[source]) if prop['negate'] else must[source]) for source in prop['sources'])
        result.append(dict(id=prop['id'], role=prop.get('role','targets'), term=flow.terms.combine('and',*terms), desired=True))
    return result


def evaluate_traces(snapshot, properties):
    indexed = defaultdict(list)
    for record in snapshot['flow_traces']:
        for identifier in record['ids']: indexed[identifier].append(record)
    rows = []
    for prop in properties:
        records = indexed[prop['id']]
        require(len(records) == prop['addresses'], 'Native trace coverage mismatch')
        passed, counterexamples, dispositions, paths = True, [], Counter(), Counter()
        for record in records:
            require(record['traces'], 'Missing native trace')
            successes = [t['disposition'] in SUCCESS and t['hops'][-1] in prop['targets'] for t in record['traces']]
            good = not any(successes) if prop['negate'] else all(successes)
            passed &= good
            if not good and len(counterexamples) < 3: counterexamples.append(record)
            for trace in record['traces']:
                dispositions[trace['disposition']] += 1
                paths[' -> '.join(trace['hops'])] += 1
        rows.append(dict(id=prop['id'], description=prop['description'], role=prop.get('role','targets'), passed=passed,
                         addresses_checked=len(records), dispositions=dict(dispositions), paths=dict(paths), counterexamples=counterexamples))
    return dict(all_passed=all(r['passed'] for r in rows), intents=rows)


def ecmp_preservation(flow, properties):
    """Diagnostic only: derive extra obligations from successful positive ingress RIBs.

    This does not silently strengthen the user's JSON. Its separate negotiation
    asks whether the same object language could also retain the baseline ECMP.
    """
    selected, rows, observations = flow.concrete(), [], []
    for prop in properties:
        if prop['negate'] or prop['role'] != 'protect': continue
        for source in prop['sources']:
            for prefix in prop['prefixes']:
                hops = sorted({r.via for r in selected[source,prefix]})
                if len(hops) < 2: continue
                terms = [flow.terms.combine('or', *(m.guard for r,m in flow.selected[source,prefix].items() if r.via == hop)) for hop in hops]
                terms += [flow.terms.negate(m.guard) for r,m in flow.selected[source,prefix].items() if r.via not in hops]
                rows.append(dict(id=f'ecmp-preservation:{source}:{prefix}', role='diagnostic',
                                 term=flow.terms.combine('and',*terms), desired=True))
                observations.append(dict(source=source,prefix=prefix,baseline_next_hops=hops))
    return rows,observations


def exactly(guards, conditions, count):
    """Correlated count, not independent per-route probabilities or enumeration."""
    require(isinstance(count,int) and count > 0, 'Invalid ECMP count')
    if count > len(conditions): return 0
    states = [1]+[0]*count
    for condition in conditions:
        states = [guards.combine('or',guards.combine('and',value,guards.negate(condition)),
                                 guards.combine('and',states[i-1],condition) if i else 0)
                  for i,value in enumerate(states)]
    return states[count]


def ecmp_obligations(flow, clarifications):
    rows = []
    for spec in clarifications.get('ecmp',[]):
        key = spec['node'],spec['prefix']
        require(key in flow.selected, 'Unknown ECMP node/prefix')
        variants = flow.selected[key]
        hops = defaultdict(list)
        for route,message in variants.items(): hops[route.via].append(message.guard)
        count_routes = exactly(flow.terms,[m.guard for m in variants.values()],spec['routes'])
        count_hops = exactly(flow.terms,[flow.terms.combine('or',*conditions) for conditions in hops.values()],spec['distinct_next_hops'])
        rows.append(dict(id=spec['id'],role='protect',term=flow.terms.combine('and',count_routes,count_hops),desired=True))
    return rows


def evaluate_ecmp(snapshot,clarifications):
    rows = []
    for spec in clarifications.get('ecmp',[]):
        routes = [r for r in snapshot['main_ribs'][spec['node']+'/default'] if r['prefix']==spec['prefix'] and r['protocol']=='BGP']
        hops = sorted({r['next_hop_ip'] for r in routes})
        rows.append(dict(id=spec['id'],passed=len(routes)==spec['routes'] and len(hops)==spec['distinct_next_hops'],
                         route_count=len(routes),next_hops=hops,routes=routes))
    return dict(all_passed=all(r['passed'] for r in rows),intents=rows)


def diff(before, after, label):
    return ''.join(''.join(difflib.unified_diff(before[node].splitlines(True), after[node].splitlines(True),
                                              fromfile=f'{label}-before/{node}.cfg', tofile=f'{label}-after/{node}.cfg'))
                   for node in sorted(before) if before[node] != after[node])


def run(args):
    args.output.mkdir(parents=True, exist_ok=False)
    original = {p.stem:p.read_text() for p in sorted((args.case/'configs').glob('*.cfg'))}
    require(original, 'No input configs')
    data = json.loads((args.case/'properties.json').read_text())
    clarification_path = args.clarifications or args.case.parent/'intent-clarifications.json'
    clarifications = json.loads(clarification_path.read_text()) if clarification_path.is_file() else {}
    require(not clarifications or clarifications.get('schema') == 'starloom-intent-clarifications-v1','Unknown clarification schema')
    write_json(args.output/'intent-clarifications.json',clarifications)
    write_configs(args.output/'original/configs', original)
    write_json(args.output/'original/properties.json', data)
    configs, changes = connected_origins(original)
    write_configs(args.output/'environment/configs', configs)
    write_json(args.output/'environment/changes.json', changes)
    (args.output/'environment.diff').write_text(diff(original,configs,'environment'))
    limits = dict(parser=parse_ios, symbolic_prefixes=True, symbolic_dispositions=True, guard_limit=args.guard_limit,
                  variant_limit=args.variant_limit, message_limit=args.message_limit)
    start = time.monotonic()
    flow = MessageFlow(configs, **limits).propagate()
    symbolic_seconds = time.monotonic()-start
    properties, requests = load_properties(data, flow, args.packet_budget)
    write_json(args.output/'flow-requests.json', requests)
    write_json(args.output/'adapter-audit.json', {n:r.adapter_audit for n,r in flow.routers.items()})
    cp = classpath(args.runtime.resolve())
    os.environ['STARLOOM_FLOW_REQUESTS'] = str((args.output/'flow-requests.json').resolve())
    baseline = simulate(args.output/'environment/configs', args.output/'baseline', args.runtime, cp, args.timeout)
    compare_native(flow, baseline)
    initial = evaluate_traces(baseline,properties)
    initial_ecmp = evaluate_ecmp(baseline,clarifications)
    write_json(args.output/'initial-ecmp.json',initial_ecmp)
    for prop,row in zip(properties,initial['intents']):
        prop['role'] = row['role'] = 'protect' if row['passed'] else 'targets'
    write_json(args.output/'properties.json', properties)
    write_json(args.output/'initial.json', initial)
    rows = obligations(flow,properties)+ecmp_obligations(flow,clarifications)
    require([flow.terms.value(r['term'],flow.baseline()) for r in rows] == [r['passed'] for r in initial['intents']+initial_ecmp['intents']], 'Native baseline intent mismatch')
    write_json(args.output/'model.json', dict(cells=flow.cells, guard_keys=flow.terms.keys, guards=flow.terms.nodes, obligations=rows))
    write_json(args.output/'boundaries.json', {n:b.artifact() for n,b in flow.boundaries.items()})
    report = dict(status='STARTED', devices=len(configs), prefixes=len(flow.origins), intents=len(rows),
        initial_passed=sum(r['passed'] for r in initial['intents']+initial_ecmp['intents']),
        initial_reachability_passed=sum(r['passed'] for r in initial['intents']), symbolic_seconds=symbolic_seconds,
        function_cells=len(flow.cells), guard_nodes=len(flow.terms.nodes), message_transfers=flow.messages,
        semantic_predicate_cells=sum(c['kind']!='route-map' for c in flow.cells.values()),
        local_implementation_choices=sum(c['kind']=='route-map' for c in flow.cells.values()),
        max_candidate_variants=flow.max_variants, conditional_withdrawals=flow.withdrawals,
        native_address_checks=len(requests), environment_changes=len(changes), native_simulations=1,
        limits=dict(guard=args.guard_limit,variants=args.variant_limit,messages=args.message_limit,search=args.search_budget,packets=args.packet_budget),
        source_hashes={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(LAB.glob('*.py'))},
        original_sha256={n:hashlib.sha256(t.encode()).hexdigest() for n,t in original.items()},
        properties_sha256=hashlib.sha256((args.case/'properties.json').read_bytes()).hexdigest(),
        semantics='For all destination addresses: positive = all native ECMP traces succeed at a named target; negative = none succeed there. TCP sample is representative only in audited no-ACL/no-PBR/no-NAT scope.',
        limitation='Native Batfish finite snapshot, not physical-router behavior or arbitrary-environment AG proof; native eBGP does not support RFC7911 add-path; maximum-paths is Boolean; no minimum edit proof.')
    _, ecmp = ecmp_preservation(flow,properties)
    restricted = MessageFlow(configs, **dict(limits,symbolic_dispositions=False)).propagate()
    restricted_reach = obligations(restricted,properties)
    restricted_ecmp = ecmp_obligations(restricted,clarifications)
    diagnostic = negotiate(restricted,restricted_reach+restricted_ecmp,args.search_budget)
    diagnostic['pairwise_contradictions'] = [[a['id'],b['id']] for a in restricted_reach for b in restricted_ecmp
        if restricted.terms.combine('and',a['term'],b['term']) == 0]
    write_json(args.output/'predicate-only-diagnostic.json',diagnostic)
    report['predicate_only_diagnostic'] = dict(status=diagnostic['status'],stats=diagnostic['stats'],
                                               pairwise_contradictions=diagnostic['pairwise_contradictions'],
                                               scope='Same actual intents including explicit ECMP; only predicate objects editable')
    start = time.monotonic()
    requirements = negotiate(flow,rows,args.search_budget)
    report.update(status=requirements['status'], search_seconds=time.monotonic()-start, search=requirements['stats'])
    write_json(args.output/'requirements.json',requirements)
    if requirements['status'] != 'FUNCTIONAL_REQUIREMENTS_DERIVED': return report
    candidate, implementation = realize(flow,requirements['decisions'])
    write_json(args.output/'implementation.json',implementation)
    require(candidate is not None,'No object implementation')
    changed = MessageFlow(candidate,**limits).propagate()
    final_rows = obligations(changed,properties)+ecmp_obligations(changed,clarifications)
    require(all(changed.terms.value(r['term'],changed.baseline()) for r in final_rows), 'Realization invalidates derived intent witness')
    write_configs(args.output/'candidate/configs',candidate)
    (args.output/'repair.diff').write_text(diff(configs,candidate,'repair'))
    final = simulate(args.output/'candidate/configs',args.output/'final',args.runtime,cp,args.timeout)
    compare_native(changed,final)
    evaluation = evaluate_traces(final,properties)
    final_ecmp = evaluate_ecmp(final,clarifications)
    write_json(args.output/'final-ecmp.json',final_ecmp)
    write_json(args.output/'final.json',evaluation)
    require(evaluation['all_passed'] and final_ecmp['all_passed'],'Native final trace/ECMP validation failed')
    # Compare whole-state predictions, not only the seven intended outcomes.
    report.update(status='SATISFIED_NATIVE_VALIDATED', final_passed=len(rows), native_simulations=2,
                  initial_ecmp_passed=initial_ecmp['all_passed'],final_ecmp_passed=final_ecmp['all_passed'],
                  changed_objects=len(implementation['objects']), objects=implementation['objects'],
                  node_prefix_pairs=len(changed.selected), native_full_attribute_match=True,
                  baseline_native_seconds=baseline['process_wall_seconds'], final_native_seconds=final['process_wall_seconds'])
    for row in ecmp:
        row['final_next_hops'] = sorted({r.via for r in changed.concrete()[row['source'],row['prefix']]})
        row['preserved'] = row['final_next_hops'] == row['baseline_next_hops']
    report['ecmp_observations'] = ecmp
    return report


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--case',type=Path,default=LAB/'fixtures/userstudy_task1/original')
    p.add_argument('--output',type=Path,required=True)
    p.add_argument('--runtime',type=Path,default=LAB/'.runtime/task1')
    p.add_argument('--clarifications',type=Path,help='Additional explicit intents; defaults to case parent intent-clarifications.json if present')
    p.add_argument('--timeout',type=int,default=120)
    for name,default in [('guard-limit',200000),('variant-limit',2048),('message-limit',1000000),('search-budget',20000),('packet-budget',4096)]:
        p.add_argument('--'+name,type=int,default=default)
    args=p.parse_args()
    try: report=run(args)
    except (WorkLimit,RecursionError) as error: report=dict(status='UNKNOWN_BUDGET',reason=str(error))
    except OutsideModel as error: report=dict(status='OUTSIDE_MODEL',reason=str(error))
    write_json(args.output/'report.json',report)
    print(json.dumps({k:v for k,v in report.items() if k not in ('source_hashes','original_sha256')},ensure_ascii=False,indent=2))
    if report['status'] != 'SATISFIED_NATIVE_VALIDATED': raise SystemExit(1)


if __name__ == '__main__': main()
