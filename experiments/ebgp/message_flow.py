#!/usr/bin/env python3
"""Bounded correlated eBGP message simulation and object-witness repair.

Existing numbered peers and one fixed origin per prefix; arbitrary session graphs.
Conditional routes retain whole attribute tuples. Devices advertise conditional
best paths, replace received messages, and recompute until queues are empty.
No complete-path enumeration, target RIB, or SMT/CHC backend is used.
"""
import argparse
from collections import defaultdict, deque
from dataclasses import dataclass, asdict
import difflib
import hashlib
import ipaddress
import json
from pathlib import Path
import re
import time

from generate import write_configs, write_json
from device_boundary import BoundaryStore
from message_guards import Guards, WorkLimit
from message_paths import Paths, PathMessage
from message_repair import negotiate
from predicate_flow import Flow, OutsideModel, parse, require, realize
from run import simulate, evaluate
from runtime import LAB, classpath

SOURCE_HASHES = {name: hashlib.sha256((Path(__file__).parent/name).read_bytes()).hexdigest()
                 for name in ['message_flow.py', 'device_boundary.py', 'message_guards.py', 'message_paths.py', 'message_repair.py', 'object_implementation.py', 'predicate_flow.py']}


def parse_extended(text):
    """Extend the old fail-closed parser with fixed branch LP/MED actions."""
    stripped, actions, policy, relax = [], {}, None, False
    for raw in text.splitlines():
        if raw and not raw.startswith(' ') and not raw.startswith('!'):
            match = re.fullmatch(r'route-map (\S+) (permit|deny) (\d+)', raw)
            policy = (match[1], int(match[3])) if match else None
        if raw == ' bgp bestpath as-path multipath-relax':
            require(policy is None and not relax, 'Duplicate or misplaced AS-path comparison setting')
            relax = True
            continue
        match = re.fullmatch(r'\s+set (local-preference|metric) (\d+)', raw)
        if match:
            require(policy is not None, 'Unscoped numeric action')
            values = actions.setdefault(policy, {})
            require(match[1] not in values and int(match[2]) <= 0xffffffff, 'Duplicate or out-of-range numeric action')
            values[match[1]] = int(match[2])
        else:
            stripped.append(raw)
    router = parse('\n'.join(stripped)+'\n')
    router.text = text
    ids = re.findall(r'^ bgp router-id (\S+)$', text, re.M)
    require(len(ids) == 1, 'Require explicit router ID for deterministic tie-breaks')
    router.router_id = int(ipaddress.IPv4Address(ids[0]))
    router.as_path_relax = relax
    for (name, sequence), values in actions.items():
        router.policies[name][sequence].update(values)
    return router


@dataclass(frozen=True)
class Attributes:
    communities: frozenset = frozenset()
    local_preference: int = 100
    metric: int = 0


@dataclass(frozen=True)
class PolicyAttributes(Attributes):
    # Transient policy effect, applied to correlated path slots between envelopes.
    # Stored routes use Attributes, so this never becomes persistent route state.
    prepend: tuple = ()


@dataclass(frozen=True)
class Route:
    attributes: Attributes = Attributes()
    as_path: tuple = ()
    via: str = ''
    originator: int = 0


@dataclass(frozen=True)
class RouteShape:
    attributes: Attributes = Attributes()
    length: int = 0
    via: str = ''
    originator: int = 0

    def rank(self):
        # Fixed native engine: weight=0, origin IGP, direct eBGP, no ECMP.
        # BgpRib.comparePreference compares MED across peers in this revision.
        return (-self.attributes.local_preference, self.length, self.attributes.metric,
                self.originator, int(ipaddress.IPv4Address(self.via)) if self.via else 0)


class MessageFlow(Flow):
    def __init__(self, configs, *, guard_limit=200000, variant_limit=2048, message_limit=1000000, boundary_store=None,
                 parser=parse_extended, symbolic_prefixes=False, symbolic_dispositions=False):
        super().__init__(configs, require_tree=False, parser=parser)
        for router in self.routers.values():
            router.symbolic_prefixes = symbolic_prefixes
            router.symbolic_dispositions = symbolic_dispositions
        self.path_actions = any('prepend' in c for r in self.routers.values() for p in r.policies.values() for c in p.values())
        self.terms = Guards(guard_limit)
        self.paths = Paths(self.terms)
        self.boundary_store = boundary_store if boundary_store is not None else BoundaryStore()
        self.boundaries = {node: self.boundary_store.get(router, guard_limit) for node, router in self.routers.items()}
        self.instantiated_guards = {}
        self.variant_limit, self.message_limit = variant_limit, message_limit
        self.selected, self.received = {}, {}
        self.updates = self.withdrawals = self.max_variants = self.message_changes = 0
        self.links = {}
        for node, router in self.routers.items():
            for other, peer in self.graph[node].items():
                remote = next(ip for ip, candidate in router.peers.items() if candidate is peer)
                self.links[node, other] = remote

    def policy_variants(self, node, name, prefix, original, output=None):
        output = original if output is None else output
        if self.path_actions:
            original = PolicyAttributes(original.communities, original.local_preference, original.metric)
            output = PolicyAttributes(output.communities, output.local_preference, output.metric)
        boundary = self.boundaries[node]
        before = boundary.evaluations
        local = boundary.evaluate(name, prefix, original, output)
        self.policy_evaluations += boundary.evaluations-before
        return {attributes: boundary.instantiate(guard, self.terms, self.cells, self.instantiated_guards)
                for attributes, guard in local.items()}

    def select(self, candidates, node):
        guards, selected, available = self.terms, {}, 1
        self.max_variants = max(self.max_variants, len(candidates))
        if len(candidates) > self.variant_limit:
            raise WorkLimit('candidate route variant budget exhausted')
        previous_rank, tied = None, 0
        previous_primary, primary_guard, primary_available = None, 0, 1
        for route, message in sorted(candidates.items(), key=lambda item: (item[0].rank(), repr(item[0]))):
            condition = message.guard
            rank = route.rank()
            primary = rank[:3]
            if primary != previous_primary:
                previous_primary, primary_guard, primary_available = primary, 0, available
            elif not self.routers[node].as_path_relax:
                # This native revision compares distinct exact AS paths as worse
                # in both directions, retaining an incumbent before router-ID ties.
                # With unique ASNs, different peers necessarily have different paths.
                require(guards.combine('and', primary_available, primary_guard, condition) == 0,
                        'Native EXACT_PATH equal-preference choice depends on incumbent/arrival order; '
                        'outside current scheduler-independent boundary')
            primary_guard = guards.combine('or', primary_guard, condition)
            if rank == previous_rank:
                require(getattr(self.routers[node], 'multipath', False) or guards.combine('and', tied, condition) == 0, 'Overlapping equal-ranked variants require extra native tie semantics')
                tied = guards.combine('or', tied, condition)
            else:
                previous_rank, tied = rank, condition
            winner = guards.combine('and', condition, primary_available if getattr(self.routers[node], 'multipath', False) else available)
            if winner: selected[route] = self.paths.mask(message, winner)
            available = guards.combine('and', available, guards.negate(condition))
        return selected

    def send(self, node, other, prefix, selected):
        result, guards = {}, self.terms
        peer = self.graph[node][other]
        for route, received in selected.items():
            self.messages += 1
            if self.messages > self.message_limit:
                raise WorkLimit('message transfer budget exhausted; convergence not established')
            # Receiver AS-path loop rejection; suppressing that delivery has the same accepted RIB effect.
            if other == self.origins[prefix]: continue
            condition = guards.combine('and', received.guard,
                                       guards.negate(self.paths.contains(received, self.routers[other].asn)))
            if not condition: continue
            # Native pre-export resets non-transitive fields and handles send-community BEFORE policy.
            output = Attributes(route.attributes.communities if peer['send'] else frozenset())
            exported = self.policy_variants(node, peer.get('out'), prefix, route.attributes, output)
            for attributes, export_guard in exported.items():
                outgoing = received
                for asn in reversed(getattr(attributes, 'prepend', ())):
                    outgoing = self.paths.prepend(outgoing, asn, condition)
                outgoing = self.paths.prepend(outgoing, self.routers[node].asn, condition)
                export_guard = guards.combine('and', export_guard,
                    guards.negate(self.paths.contains(outgoing, self.routers[other].asn)))
                imported = self.policy_variants(other, self.graph[other][node].get('in'), prefix, attributes)
                for accepted, import_guard in imported.items():
                    guard = guards.combine('and', condition, export_guard, import_guard)
                    if not guard: continue
                    message = self.paths.mask(outgoing, guard)
                    for asn in reversed(getattr(accepted, 'prepend', ())):
                        message = self.paths.prepend(message, asn, guard)
                    stored = Attributes(accepted.communities, accepted.local_preference, accepted.metric)
                    shape = RouteShape(stored, len(message.slots), self.links[other, node], self.routers[node].router_id)
                    result[shape] = self.paths.merge(result.get(shape), message)
        if len(result) > self.variant_limit: raise WorkLimit('outgoing route variant budget exhausted')
        return result

    def propagate(self):
        for prefix, origin in sorted(self.origins.items()):
            ribs = {node: {} for node in self.routers}
            ribs[origin] = {RouteShape(originator=self.routers[origin].router_id): PathMessage(1)}
            adj = {node: {} for node in self.routers}
            queue, queued = deque([origin]), {origin}
            while queue:
                node = queue.popleft(); queued.remove(node)
                self.updates += 1
                for other in sorted(self.graph[node]):
                    message = self.send(node, other, prefix, ribs[node])
                    old = adj[other].get(node, {})
                    if message == old: continue
                    self.message_changes += 1
                    self.withdrawals += sum(self.paths.withdrawn(previous, message.get(route)) for route, previous in old.items())
                    adj[other][node] = message  # Replace, including withdrawals; never append stale announcements.
                    candidates = {}
                    for incoming in adj[other].values():
                        for route, received in incoming.items():
                            candidates[route] = self.paths.merge(candidates.get(route), received)
                    selected = self.select(candidates, other)
                    if ribs[other] != selected:
                        ribs[other] = selected
                        if other not in queued: queue.append(other); queued.add(other)
            for node in self.routers:
                self.selected[node, prefix] = ribs[node]
                self.received[node, prefix] = adj[node]
                self.routes[node, prefix] = self.terms.combine('or', *(message.guard for message in ribs[node].values()))
        return self

    def obligations(self, spec):
        rows, identifiers = [], set()
        for role in ['targets', 'protect']:
            for intent in spec[role]:
                require(intent['id'] not in identifiers, 'Duplicate intent ID')
                identifiers.add(intent['id'])
                require(intent['kind'] == 'main_rib', 'Only main-RIB intents supported')
                key = intent['node'], intent['prefix']
                require(key in self.selected, 'Unknown node/prefix or missing origin')
                require('next_hop' not in intent or intent['present'], 'Absent route cannot have a next-hop requirement')
                term = self.routes[key]
                if 'next_hop' in intent:
                    term = self.terms.combine('or', *(message.guard for route, message in self.selected[key].items()
                                                    if route.via == intent['next_hop']))
                rows.append(dict(id=intent['id'], role=role, term=term, desired=intent['present']))
        require(bool(rows), 'No intents')
        return rows

    def concrete(self, assignment=None):
        values = self.baseline() if assignment is None else assignment
        return {key: [Route(shape.attributes, path, shape.via, shape.originator) for shape, message in variants.items()
                      if (path := self.paths.concrete(message, values)) is not None]
                for key, variants in self.selected.items()}


def compare_native(flow, snapshot):
    concrete = flow.concrete()
    actual = {node: defaultdict(list) for node in flow.routers}
    for node in actual:
        for route in snapshot['main_ribs'][node+'/default']: actual[node][route['prefix']].append(route)
    for (node, prefix), predicted in concrete.items():
        observed = actual[node][prefix]
        require(bool(predicted) == bool(observed), f'Native presence mismatch: {node} {prefix}')
        if predicted and node != flow.origins[prefix]:
            require(all(o['protocol'] == 'BGP' for o in observed), 'Unexpected non-BGP forwarding')
            expected_routes = {(p.via, p.attributes.local_preference, p.attributes.metric, tuple(sorted(p.attributes.communities)), p.as_path) for p in predicted}
            actual_routes = {(o['next_hop_ip'], o['local_preference'], o['metric'], tuple(sorted(o['communities'])),
                              tuple(int(x) for x in re.findall(r'\d+', o['as_path']))) for o in observed}
            require(expected_routes == actual_routes, f'Native selected attributes mismatch: {node} {prefix}; predicted={expected_routes}; actual={actual_routes}')
    expected = {(u, v) for u in flow.graph for v in flow.graph[u]}
    require(expected == {(s['source'], s['target']) for s in snapshot['sessions'] if s['ebgp']}, 'Native session mismatch')


def route_record(route):
    record = asdict(route)
    record['attributes']['communities'] = sorted(route.attributes.communities)
    return record


def run(args):
    configs = {p.stem: p.read_text() for p in sorted(args.configs.glob('*.cfg'))}
    spec = json.loads(args.intents.read_text())
    options = dict(guard_limit=getattr(args, 'guard_limit', 200000),
                   variant_limit=getattr(args, 'variant_limit', 2048), message_limit=getattr(args, 'message_limit', 1000000))
    started = time.monotonic()
    flow = MessageFlow(configs, **options).propagate()
    rows = flow.obligations(spec)
    report = dict(scope='Fixed eBGP structure/origins; correlated community, LP, MED branches; single selected best path',
                  devices=len(configs), prefixes=len(flow.origins), intents=len(rows),
                  symbolic_seconds=time.monotonic()-started, message_transfers=flow.messages,
                  message_changes=flow.message_changes, conditional_withdrawals=flow.withdrawals,
                  router_updates=flow.updates, max_candidate_variants=flow.max_variants,
                  function_cells=len(flow.cells), guard_nodes=len(flow.terms.nodes),
                  path_slot_terms=sum(len(slot) for variants in flow.selected.values() for message in variants.values() for slot in message.slots),
                  policy_evaluations=flow.policy_evaluations, source_hashes=SOURCE_HASHES,
                  input_sha256={n: hashlib.sha256(t.encode()).hexdigest() for n, t in configs.items()},
                  intents_sha256=hashlib.sha256(args.intents.read_bytes()).hexdigest(), limits=options,
                  search_budget=getattr(args, 'search_budget', 20000),
                  model_check_node_prefix_pairs=len(flow.routes))
    report['boundaries'] = flow.boundary_store.stats()
    write_json(args.output/'device-policy-boundaries.json', {node: boundary.artifact() for node, boundary in flow.boundaries.items()})
    write_json(args.output/'model.json', dict(cells=flow.cells, guard_keys=flow.terms.keys,
               guards=flow.terms.nodes, obligations=rows,
               selected=[dict(node=n, prefix=p, variants=[dict(route=route_record(route), message=asdict(message)) for route, message in variants.items()])
                         for (n, p), variants in flow.selected.items()]))
    cp = classpath(args.runtime.resolve())
    before = simulate(args.configs, args.output/'baseline', args.runtime, cp, args.timeout)
    compare_native(flow, before)
    initial = evaluate(before, spec)
    write_json(args.output/'initial.json', initial)
    report.update(native_simulations=1, initial_failures=sum(not r['passed'] for r in initial['intents']))
    started = time.monotonic()
    requirements = negotiate(flow, rows, getattr(args, 'search_budget', 20000))
    report.update(status=requirements['status'], negotiation_seconds=time.monotonic()-started,
                  search=requirements.get('stats'))
    write_json(args.output/'requirements.json', requirements)
    if requirements['status'] != 'FUNCTIONAL_REQUIREMENTS_DERIVED': return report
    candidate, implementation = realize(flow, requirements['decisions'])
    write_json(args.output/'implementation.json', implementation)
    require(candidate is not None, 'Local capability checker and compiler disagree')
    emitted = MessageFlow(candidate, **options).propagate()
    assignment = emitted.baseline()
    require(all(emitted.terms.value(row['term'], assignment) == row['desired'] for row in emitted.obligations(spec)),
            'Emitted program failed symbolic replay')
    write_configs(args.output/'candidate/configs', candidate)
    (args.output/'candidate.diff').write_text(''.join(''.join(difflib.unified_diff(configs[n].splitlines(True), candidate[n].splitlines(True),
        fromfile=f'before/{n}.cfg', tofile=f'after/{n}.cfg')) for n in sorted(configs)))
    after = simulate(args.output/'candidate/configs', args.output/'validation', args.runtime, cp, args.timeout)
    compare_native(emitted, after)
    final = evaluate(after, spec)
    write_json(args.output/'final.json', final)
    report.update(status='SATISFIED_IN_SNAPSHOT' if final['all_passed'] else 'VALIDATION_FAILED',
                  native_simulations=2, changed_objects=len(implementation['objects']),
                  baseline_simulation_seconds=before['simulation_seconds'], validation_simulation_seconds=after['simulation_seconds'],
                  baseline_process_wall_seconds=before['process_wall_seconds'], validation_process_wall_seconds=after['process_wall_seconds'])
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ['configs', 'intents', 'output']: parser.add_argument('--'+key, type=Path, required=True)
    parser.add_argument('--runtime', type=Path, default=LAB/'.runtime/fresh')
    parser.add_argument('--timeout', type=int, default=180)
    parser.add_argument('--search-budget', type=int, default=20000)
    parser.add_argument('--guard-limit', type=int, default=200000)
    parser.add_argument('--variant-limit', type=int, default=2048)
    parser.add_argument('--message-limit', type=int, default=1000000)
    args = parser.parse_args(); args.output.mkdir(parents=True, exist_ok=False)
    try:
        report = run(args)
    except (WorkLimit, RecursionError) as error:
        report = dict(status='UNKNOWN_SIMULATION_BUDGET', reason=str(error))
    except OutsideModel as error:
        report = dict(status='OUTSIDE_MODEL', reason=str(error))
    write_json(args.output/'result.json', report)
    print(json.dumps(report), flush=True)
    if report['status'] != 'SATISFIED_IN_SNAPSHOT': raise SystemExit(2)


if __name__ == '__main__': main()
