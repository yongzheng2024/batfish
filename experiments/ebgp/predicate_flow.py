#!/usr/bin/env python3
"""Restricted symbolic route-message experiment with shared predicate functions.

The initial abstraction fixes a tree of established eBGP sessions and one origin
per prefix. Named standard community lists are Boolean functions of community
sets. Paths carry conjunctions of shared function applications, not independent
per-prefix repair parameters. No SMT/CHC or target-RIB input is used.
"""
import argparse
from collections import defaultdict, deque
from dataclasses import dataclass, field
import difflib
import hashlib
import ipaddress
import json
from pathlib import Path
import re
import time

from generate import write_configs, write_json
from run import evaluate, simulate
from runtime import LAB, classpath

ENGINE_SHA256 = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()


class OutsideModel(ValueError):
    pass


def require(condition, reason):
    if not condition:
        raise OutsideModel(reason)


def check_tags(tags):
    for tag in tags:
        high, low = map(int, tag.split(':'))
        require(0 <= high < 65535 and 0 <= low <= 65535 and tag == f'{high}:{low}',
                'Require canonical standard communities outside reserved 65535:* protocol behavior')


class Terms:
    """Hash-consed Boolean provenance; no satisfiability solver."""
    def __init__(self):
        self.nodes = [('const', False), ('const', True)]
        self.index = {node: i for i, node in enumerate(self.nodes)}

    def intern(self, node):
        if node not in self.index:
            self.index[node] = len(self.nodes)
            self.nodes.append(node)
        return self.index[node]

    def var(self, key):
        return self.intern(('var', key))

    def negate(self, term):
        if term < 2:
            return 1-term
        node = self.nodes[term]
        return node[1] if node[0] == 'not' else self.intern(('not', term))

    def combine(self, kind, *terms, flatten=True):
        identity, annihilator = (1, 0) if kind == 'and' else (0, 1)
        children = set()
        for term in terms:
            if term == annihilator:
                return annihilator
            if term == identity:
                continue
            node = self.nodes[term]
            children.update(node[1] if flatten and node[0] == kind else [term])
        if any(self.negate(t) in children for t in children):
            return annihilator
        if not children:
            return identity
        if len(children) == 1:
            return next(iter(children))
        return self.intern((kind, tuple(sorted(children))))

    def value(self, term, assignment):
        node = self.nodes[term]
        kind = node[0]
        if kind == 'const':
            return node[1]
        if kind == 'var':
            return assignment[node[1]]
        if kind == 'not':
            return not self.value(node[1], assignment)
        values = (self.value(child, assignment) for child in node[1])
        return all(values) if kind == 'and' else any(values)

    def values(self, assignment):
        """Evaluate shared provenance once, in construction order, for one implementation."""
        results = []
        for kind, data in self.nodes:
            if kind == 'const':
                result = data
            elif kind == 'var':
                result = assignment[data]
            elif kind == 'not':
                result = not results[data]
            else:
                operation = all if kind == 'and' else any
                result = operation(results[child] for child in data)
            results.append(result)
        return results

    def cube(self, term):
        """None denotes false. Unsupported disjunctions are never approximated."""
        result, visited, work = {}, set(), [term]
        while work:
            current = work.pop()
            if current in visited:
                continue
            visited.add(current)
            if current == 0:
                return None
            if current == 1:
                continue
            node = self.nodes[current]
            if node[0] == 'and':
                work.extend(node[1])
                continue
            if node[0] == 'var':
                key, value = node[1], True
            elif node[0] == 'not' and self.nodes[node[1]][0] == 'var':
                key, value = self.nodes[node[1]][1], False
            else:
                raise OutsideModel('This step supports conjunctive path obligations, not general Boolean choices')
            if key in result and result[key] != value:
                return None
            result[key] = value
        return result


@dataclass
class Router:
    name: str
    asn: int
    text: str
    interfaces: dict = field(default_factory=dict)
    peers: dict = field(default_factory=dict)
    networks: set = field(default_factory=set)
    statics: set = field(default_factory=set)
    lists: dict = field(default_factory=dict)
    prefixes: dict = field(default_factory=dict)
    policies: dict = field(default_factory=dict)


def parse(text):
    """A fail-closed IOS subset parser, not a fault-pattern matcher."""
    hostname = re.findall(r'^hostname (\S+)$', text, re.M)
    asns = re.findall(r'^router bgp (\d+)$', text, re.M)
    require(len(hostname) == len(asns) == 1, 'Require one hostname and BGP process')
    router = Router(hostname[0], int(asns[0]), text)
    section, current, sequence = None, None, None
    explicit_af = ' no bgp default ipv4-unicast' in text
    for raw in text.splitlines():
        line = raw.strip()
        if not line or line.startswith('!'):
            continue
        if not raw.startswith(' '):
            section, current = None, None
            if line.startswith(('version ', 'hostname ')) or line in ['ip routing', 'end']:
                continue
            if line.startswith('interface '):
                section, current = 'interface', line.split()[1]
                continue
            if line.startswith('router bgp '):
                section = 'bgp'
                continue
            m = re.fullmatch(r'ip route (\S+) (\S+) Null0', line)
            if m:
                router.statics.add(str(ipaddress.IPv4Network(m[1]+'/'+m[2])))
                continue
            m = re.fullmatch(r'ip community-list standard (\S+) (permit|deny) (\d+:\d+)', line)
            if m:
                check_tags([m[3]])
                router.lists.setdefault(m[1], []).append((m[2] == 'permit', m[3]))
                continue
            m = re.fullmatch(r'ip prefix-list (\S+) seq (\d+) (permit|deny) (\S+)(?: ge (\d+))?(?: le (\d+))?', line)
            if m:
                net = ipaddress.IPv4Network(m[4])
                lower = int(m[5]) if m[5] else net.prefixlen
                upper = int(m[6]) if m[6] else (32 if m[5] else net.prefixlen)
                require(net.prefixlen <= lower <= upper <= 32, 'Invalid prefix-list length range')
                require(not any(entry[0] == int(m[2]) for entry in router.prefixes.get(m[1], [])),
                        'Duplicate prefix-list sequence')
                router.prefixes.setdefault(m[1], []).append((int(m[2]), m[3] == 'permit', net, lower, upper))
                continue
            m = re.fullmatch(r'route-map (\S+) (permit|deny) (\d+)', line)
            if m:
                section, current, sequence = 'policy', m[1], int(m[3])
                clauses = router.policies.setdefault(current, {})
                require(sequence not in clauses, 'Duplicate route-map clause')
                clauses[sequence] = {'permit': m[2] == 'permit', 'matches': [], 'set': None}
                continue
            raise OutsideModel('Unsupported IOS statement: '+line)
        if section == 'interface':
            m = re.fullmatch(r'ip address (\S+) (\S+)', line)
            if m:
                interface = ipaddress.IPv4Interface(m[1]+'/'+m[2])
                require(current not in router.interfaces, 'Multiple interface addresses unsupported')
                router.interfaces[current] = interface
            else:
                require(line == 'no shutdown', 'Unsupported interface behavior: '+line)
        elif section == 'bgp':
            if line.startswith('bgp router-id ') or line in ['no bgp default ipv4-unicast', 'address-family ipv4', 'exit-address-family']:
                continue
            m = re.fullmatch(r'network (\S+) mask (\S+)', line)
            if m:
                router.networks.add(str(ipaddress.IPv4Network(m[1]+'/'+m[2])))
                continue
            m = re.fullmatch(r'neighbor (\S+) (.+)', line)
            require(m is not None, 'Unsupported BGP statement: '+line)
            peer = router.peers.setdefault(m[1], {'active': not explicit_af, 'send': False})
            command = m[2]
            if command.startswith('remote-as '):
                peer['asn'] = int(command.split()[1])
            elif command == 'activate':
                peer['active'] = True
            elif command in ['send-community', 'send-community standard', 'send-community both']:
                peer['send'] = True
            elif re.fullmatch(r'route-map \S+ (in|out)', command):
                _, policy, direction = command.split()
                require(direction not in peer, 'Duplicate policy attachment')
                peer[direction] = policy
            else:
                raise OutsideModel('Unsupported neighbor command: '+command)
        elif section == 'policy':
            clause = router.policies[current][sequence]
            m = re.fullmatch(r'match (community|ip address prefix-list) (\S+)', line)
            if m:
                require(not any(kind == m[1] for kind, _ in clause['matches']), 'Repeated match type unsupported')
                clause['matches'].append((m[1], m[2]))
                continue
            m = re.fullmatch(r'set community (\d+:\d+(?: \d+:\d+)*)( additive)?', line)
            require(m is not None and clause['set'] is None, 'Unsupported policy action: '+line)
            check_tags(m[1].split())
            clause['set'] = (frozenset(m[1].split()), bool(m[2]))
        else:
            raise OutsideModel('Unscoped IOS statement: '+line)
    connected = {str(address.network) for address in router.interfaces.values()}
    require(router.networks <= router.statics | connected, 'Missing static/connected origin backing outside model')
    return router


def native_list(lines, communities):
    def accepts(tag):
        return next((permit for permit, literal in lines if literal == tag), False)
    return any(accepts(tag) for tag in communities)


class Flow:
    def __init__(self, configs, *, require_tree=True, parser=parse):
        self.routers = {name: parser(text) for name, text in configs.items()}
        require(bool(self.routers), 'No routers')
        require(all(name == router.name for name, router in self.routers.items()), 'Config stem must equal hostname')
        require(len({r.asn for r in self.routers.values()}) == len(self.routers),
                'Repeated ASNs require explicit AS-path loop modeling; deferred')
        self.terms, self.cells = Terms(), {}
        self.policy_cache = {}
        self.policy_evaluations = 0
        self.messages = 0
        self.graph = defaultdict(dict)
        addresses = {}
        for name, router in self.routers.items():
            for address in router.interfaces.values():
                require(str(address.ip) not in addresses, 'Duplicate interface IP')
                addresses[str(address.ip)] = (name, address)
        for name, router in self.routers.items():
            for ip, peer in router.peers.items():
                require(peer['active'] and ip in addresses and 'asn' in peer, 'Require existing active numbered peers')
                other, remote = addresses[ip]
                local = [a for a in router.interfaces.values() if a.network == remote.network]
                require(len(local) == 1, 'Require directly connected unambiguous peers')
                reverse = self.routers[other].peers.get(str(local[0].ip), {})
                require(peer['asn'] == self.routers[other].asn and reverse.get('asn') == router.asn
                        and reverse.get('active') and peer['asn'] != router.asn, 'Require established eBGP pairs')
                require(other not in self.graph[name], 'Parallel sessions unsupported')
                self.graph[name][other] = peer
        if require_tree:
            require(sum(map(len, self.graph.values())) == 2*(len(self.routers)-1), 'Initial model requires a session tree')
        visited, work = set(), [next(iter(self.routers))]
        while work:
            node = work.pop()
            if node not in visited:
                visited.add(node)
                work.extend(self.graph[node])
        require(visited == set(self.routers), 'Disconnected session graph')
        self.origins = {}
        for name, router in self.routers.items():
            for prefix in router.networks:
                require(prefix not in self.origins, 'Multiple origins per prefix unsupported')
                self.origins[prefix] = name
        for prefix, origin in self.origins.items():
            require(all(prefix not in r.statics or name == origin for name, r in self.routers.items()),
                    'Additional static forwarding for an originated prefix unsupported')
        self.routes = {}
        self.route_communities = {}

    def cell(self, node, name, communities):
        router = self.routers[node]
        require(name in router.lists, 'Undefined community-list: '+name)
        key = json.dumps([node, 'community-list', name, sorted(communities)], separators=(',', ':'))
        if key not in self.cells:
            self.cells[key] = {'device': node, 'kind': 'community-list', 'name': name,
                               'input': sorted(communities), 'native': native_list(router.lists[name], communities)}
        return self.terms.var(key)

    def policy(self, node, name, prefix, communities):
        if name is None:
            return 1, communities
        router, terms = self.routers[node], self.terms
        require(name in router.policies, 'Undefined route-map: '+name)
        clauses = router.policies[name]
        reads_prefix = any(kind == 'ip address prefix-list' for c in clauses.values() for kind, _ in c['matches'])
        cache_key = node, name, prefix if reads_prefix else None, communities
        if cache_key in self.policy_cache:
            return self.policy_cache[cache_key]
        self.policy_evaluations += 1
        remaining, outcomes = 1, {}
        for _, clause in sorted(clauses.items()):
            guard = 1
            for kind, obj in clause['matches']:
                if kind == 'community':
                    value = self.cell(node, obj, communities)
                else:
                    require(obj in router.prefixes, 'Undefined prefix-list: '+obj)
                    route = ipaddress.IPv4Network(prefix)
                    value = int(next((permit for _, permit, net, lo, hi in sorted(router.prefixes[obj])
                                      if route.subnet_of(net) and lo <= route.prefixlen <= hi), False))
                guard = terms.combine('and', guard, value)
            hit = terms.combine('and', remaining, guard)
            if clause['permit'] and hit != 0:
                output = communities
                if clause['set']:
                    tags, additive = clause['set']
                    output = communities | tags if additive else tags
                outcomes[output] = terms.combine('or', outcomes.get(output, 0), hit)
            remaining = terms.combine('and', remaining, terms.negate(guard))
            if remaining == 0:
                break
        require(len(outcomes) <= 1, 'Alternative accepted community outputs require correlated message variants; deferred')
        result = (0, communities) if not outcomes else (next(iter(outcomes.values())), next(iter(outcomes)))
        self.policy_cache[cache_key] = result
        return result

    def propagate(self):
        for prefix, origin in sorted(self.origins.items()):
            work = deque([(origin, None, 1, frozenset())])
            while work:
                node, parent, guard, communities = work.popleft()
                self.routes[node, prefix] = guard
                self.route_communities[node, prefix] = communities
                for other, peer in sorted(self.graph[node].items()):
                    if other == parent:
                        continue
                    self.messages += 1
                    export, sent = self.policy(node, peer.get('out'), prefix, communities)
                    if not peer['send']:
                        sent = frozenset()
                    imported, accepted = self.policy(other, self.graph[other][node].get('in'), prefix, sent)
                    # Keep the predecessor as a shared node. Flattening the full path
                    # here stores O(depth^2) child references along a simple chain.
                    combined = self.terms.combine('and', guard, export, imported, flatten=False)
                    work.append((other, node, combined, accepted))
        return self

    def baseline(self):
        return {key: data['native'] for key, data in self.cells.items()}

    def obligations(self, spec):
        rows, identifiers, cubes = [], set(), {}
        for role in ['targets', 'protect']:
            for intent in spec[role]:
                require(intent['id'] not in identifiers, 'Duplicate intent id')
                identifiers.add(intent['id'])
                require(intent['kind'] == 'main_rib' and 'next_hop' not in intent,
                        'Initial model supports exact-prefix presence/absence intents')
                key = intent['node'], intent['prefix']
                require(key in self.routes, 'Unknown node/prefix or absent origination')
                term = self.routes[key]
                if term not in cubes:
                    cubes[term] = self.terms.cube(term)
                rows.append({'id': intent['id'], 'role': role, 'term': term,
                             'desired': intent['present'], 'cube': cubes[term]})
        require(bool(rows), 'No intents')
        return rows


def derive(flow, rows):
    """Message guards induce joint function constraints. No configuration candidates."""
    forced, reasons, negatives = {}, defaultdict(list), []
    for row in rows:
        cube = row['cube']
        if row['desired']:
            if cube is None:
                return {'status': 'INCONSISTENT_FIXED_MODEL', 'conflict': [row['id']], 'reason': 'Fixed behavior blocks this path'}
            for cell, value in cube.items():
                if cell in forced and forced[cell] != value:
                    return {'status': 'INCONSISTENT_FIXED_MODEL', 'conflict': reasons[cell]+[row['id']], 'cell': cell}
                forced[cell] = value
                reasons[cell].append(row['id'])
        elif cube is not None:
            negatives.append(row)
    polarity = defaultdict(set)
    for row in negatives:
        for cell, value in row['cube'].items():
            if cell not in forced:
                polarity[cell].add(value)
    if any(len(values) > 1 for values in polarity.values()):
        return {'status': 'UNSUPPORTED_MIXED_POLARITY', 'reason': 'Negative path choices need a more general selection algorithm'}
    decisions = dict(forced)
    assignment = flow.baseline() | decisions
    blocks = []
    while True:
        evaluated = flow.terms.values(assignment)
        bad = [row for row in negatives if evaluated[row['term']]]
        if not bad:
            break
        coverage = defaultdict(list)
        for row in bad:
            eligible = [cell for cell in row['cube'] if cell not in forced]
            if not eligible:
                witnesses = sorted({x for cell in row['cube'] for x in reasons[cell]})
                return {'status': 'INCONSISTENT_FIXED_MODEL', 'conflict': witnesses+[row['id']],
                        'reason': 'All blocking choices are required by positive intents'}
            for cell in eligible:
                coverage[cell].append(row['id'])
        cell = min(coverage, key=lambda c: (-len(coverage[c]), c))
        value = not next(iter(polarity[cell]))
        assignment[cell] = decisions[cell] = value
        blocks.append({'cell': cell, 'value': value, 'intents': coverage[cell]})
    # Negative intents already true need an explicit blocking witness as well;
    # otherwise a later implementation could invalidate them via unspecified cells.
    for row in negatives:
        if any(cell in decisions and decisions[cell] != value for cell, value in row['cube'].items()):
            continue
        choices = [cell for cell, value in row['cube'].items() if assignment[cell] != value]
        cell = min(choices)
        decisions[cell] = assignment[cell]
        blocks.append({'cell': cell, 'value': assignment[cell], 'intents': [row['id']]})
    return {'status': 'FUNCTIONAL_REQUIREMENTS_DERIVED', 'decisions': decisions,
            'positive_reasons': dict(reasons), 'negative_witnesses': blocks}


def realize(flow, decisions):
    """Compile examples to standard-list literal membership, with native-value preference.

    This is synthesis in a deliberately small expression language: OR of literal
    membership tests. It is not a pattern that guesses which erroneous token to edit.
    """
    grouped = defaultdict(list)
    for key, value in decisions.items():
        cell = flow.cells[key]
        grouped[cell['device'], cell['name']].append((frozenset(cell['input']), value))
    configs = {name: router.text for name, router in flow.routers.items()}
    changed = []
    for (node, name), examples in sorted(grouped.items()):
        native = flow.routers[node].lists[name]
        if all(native_list(native, communities) == desired for communities, desired in examples):
            continue
        forbidden = set().union(*(set(s) for s, value in examples if not value))
        positives = [s for s, value in examples if value]
        if any(not (s-forbidden) for s in positives):
            return None, {'status': 'NO_IMPLEMENTATION_IN_LITERAL_LANGUAGE', 'device': node, 'object': name,
                          'reason': 'A required positive input has no literal available outside negative inputs',
                          'examples': [{'input': sorted(s), 'desired': value} for s, value in examples]}
        literals = {tag for _, tag in native if tag not in forbidden and native_list(native, {tag})}
        while True:
            uncovered = [s for s in positives if not s.intersection(literals)]
            if not uncovered:
                break
            options = set().union(*uncovered)-forbidden
            tag = min(options, key=lambda x: (-sum(x in s for s in uncovered), x))
            literals.add(tag)
        # An empty accepted set is encoded using an existing denied literal;
        # standard community-list declarations require at least one line.
        lines = [f'ip community-list standard {name} permit {tag}' for tag in sorted(literals)]
        if not lines:
            lines = [f'ip community-list standard {name} deny {native[0][1]}']
        pattern = re.compile(r'^ip community-list (?:standard )?'+re.escape(name)+r' .+\n', re.M)
        old = pattern.findall(configs[node])
        require(len(old) == len(native), 'Cannot serialize community-list body faithfully')
        if old and not old[0].startswith('ip community-list standard '):
            lines = [line.replace('ip community-list standard ', 'ip community-list ', 1) for line in lines]
        first = True
        def replace(_):
            nonlocal first
            if first:
                first = False
                return '\n'.join(lines)+'\n'
            return ''
        configs[node] = pattern.sub(replace, configs[node])
        changed.append({'device': node, 'kind': 'community-list', 'name': name,
                        'before': [line.rstrip() for line in old], 'after': lines})
    return configs, {'status': 'IMPLEMENTED', 'objects': changed}


def local_literal_conflict(flow, decisions, obj):
    """Exact feasibility for OR-of-membership on this object's finite examples."""
    examples = [(key, frozenset(flow.cells[key]['input']), value) for key, value in decisions.items()
                if (flow.cells[key]['device'], flow.cells[key]['name']) == obj]
    forbidden = set().union(*(set(s) for _, s, value in examples if not value))
    for key, communities, desired in examples:
        if desired and not communities-forbidden:
            return {'positive_cell': key, 'negative_cells': [k for k, s, v in examples if not v and s & communities],
                    'reason': 'Every literal available to this positive example is excluded by negative examples'}
    return None


def coordinate(flow, rows):
    """Choose negative witnesses with local implementation feedback, without backtracking.

    Whole negative clauses survive until a locally realizable witness is selected.
    This monotone greedy coordinator is deliberately incomplete: an earlier choice
    can make a later one impossible. Such a stall is unresolved, never global UNSAT.
    """
    abstract = derive(flow, rows)
    if abstract['status'] != 'FUNCTIONAL_REQUIREMENTS_DERIVED':
        return abstract
    decisions = {key: abstract['decisions'][key] for key in abstract['positive_reasons']}
    objects = {(flow.cells[k]['device'], flow.cells[k]['name']) for k in decisions}
    feedback = []
    checks = 0
    for obj in sorted(objects):
        checks += 1
        conflict = local_literal_conflict(flow, decisions, obj)
        if conflict:
            return {'status': 'NO_IMPLEMENTATION_IN_LITERAL_LANGUAGE', 'object': obj, 'conflict': conflict,
                    'reason': 'Positive-intent requirements already exceed this local implementation language'}
    # Group equal path clauses but keep all intent IDs as evidence.
    grouped = {}
    for row in rows:
        if not row['desired'] and row['cube'] is not None:
            group = grouped.setdefault(tuple(sorted(row['cube'].items())), {'cube': row['cube'], 'intents': []})
            group['intents'].append(row['id'])
    pending = [group for group in grouped.values() if not any(k in decisions and decisions[k] != v
                                                            for k, v in group['cube'].items())]
    witnesses = []
    while pending:
        coverage = defaultdict(list)
        for index, group in enumerate(pending):
            for key, value in group['cube'].items():
                if key not in decisions:
                    coverage[key, not value].append(index)
        feasible = []
        for (key, value), indices in sorted(coverage.items()):
            cell = flow.cells[key]
            obj = cell['device'], cell['name']
            checks += 1
            conflict = local_literal_conflict(flow, decisions | {key: value}, obj)
            if conflict:
                feedback.append({'cell': key, 'requested': value, 'conflict': conflict})
            else:
                weight = sum(len(pending[i]['intents']) for i in indices)
                feasible.append((-weight, value != cell['native'], key, value, indices))
        if not feasible:
            return {'status': 'UNRESOLVED_IMPLEMENTATION_CHOICES', 'decisions': decisions,
                    'pending': pending, 'implementation_feedback': feedback, 'local_capability_checks': checks,
                    'reason': 'No locally realizable extension of the chosen witnesses; earlier choices were not backtracked'}
        _, _, key, value, indices = min(feasible)
        decisions[key] = value
        witnesses.append({'cell': key, 'value': value,
                          'intents': [identifier for i in indices for identifier in pending[i]['intents']]})
        pending = [group for group in pending if not any(k in decisions and decisions[k] != v
                                                       for k, v in group['cube'].items())]
    return {'status': 'FUNCTIONAL_REQUIREMENTS_DERIVED', 'decisions': decisions,
            'positive_reasons': abstract['positive_reasons'], 'negative_witnesses': witnesses,
            'implementation_feedback': feedback, 'local_capability_checks': checks,
            'distinct_negative_clauses': len(grouped)}


def compare_native(flow, snapshot):
    values = flow.terms.values(flow.baseline())
    native_routes = {node: defaultdict(list) for node in flow.routers}
    for node in native_routes:
        for route in snapshot['main_ribs'][node+'/default']:
            native_routes[node][route['prefix']].append(route)
    for (node, prefix), term in flow.routes.items():
        routes = native_routes[node][prefix]
        require(bool(routes) == values[term], f'Native/model mismatch at {node}, {prefix}')
        if routes and node != flow.origins[prefix]:
            require(len(routes) == 1 and routes[0]['protocol'] == 'BGP', 'Unexpected alternative or non-BGP route')
            require(set(routes[0]['communities']) == flow.route_communities[node, prefix],
                    f'Native/model community mismatch at {node}, {prefix}')
    expected = {(u, v) for u in flow.graph for v in flow.graph[u]}
    actual = {(s['source'], s['target']) for s in snapshot['sessions'] if s['ebgp']}
    require(expected == actual, 'Session model differs from native topology')


def run(args):
    started = time.monotonic()
    configs = {p.stem: p.read_text() for p in sorted(args.configs.glob('*.cfg'))}
    require(bool(configs), 'No configurations')
    spec = json.loads(args.intents.read_text())
    flow = Flow(configs).propagate()
    rows = flow.obligations(spec)
    flow_seconds = time.monotonic()-started
    cp = classpath(args.runtime.resolve())
    native = simulate(args.configs, args.output/'baseline', args.runtime, cp, args.timeout)
    compare_native(flow, native)
    initial = evaluate(native, spec)
    write_json(args.output/'initial.json', initial)
    report = {'scope': 'Fixed existing eBGP tree, fixed origins, community-set predicate functions; one concrete environment',
              'devices': len(flow.routers), 'prefixes': len(flow.origins), 'intents': len(rows),
              'initial_failed_intents': [r['id'] for r in initial['intents'] if not r['passed']],
              'message_transfers': flow.messages, 'local_policy_evaluations': flow.policy_evaluations,
              'function_cells': len(flow.cells), 'provenance_nodes': len(flow.terms.nodes),
              'provenance_child_references': sum(len(n[1]) for n in flow.terms.nodes if n[0] in ['and', 'or']),
              'obligation_literal_occurrences': sum(len(r['cube'] or {}) for r in rows),
              'symbolic_flow_seconds': flow_seconds,
              'native_simulations': 1, 'model_check_node_prefix_pairs': len(flow.routes),
              'engine_sha256': ENGINE_SHA256,
              'intents_sha256': hashlib.sha256(args.intents.read_bytes()).hexdigest(),
              'input_sha256': {name: hashlib.sha256(text.encode()).hexdigest() for name, text in configs.items()}}
    write_json(args.output/'functional-model.json', {'cells': flow.cells, 'terms': flow.terms.nodes,
               'obligations': [{k: v for k, v in row.items() if k != 'cube'} for row in rows],
               'path_clauses': {row['term']: row['cube'] for row in rows}})
    started = time.monotonic()
    inferred = coordinate(flow, rows)
    report['derive_seconds'] = time.monotonic()-started
    write_json(args.output/'requirements.json', inferred)
    report['status'] = inferred['status']
    report['local_capability_checks'] = inferred.get('local_capability_checks', 0)
    report['implementation_feedback_count'] = len(inferred.get('implementation_feedback', []))
    if inferred['status'] != 'FUNCTIONAL_REQUIREMENTS_DERIVED':
        return report
    started = time.monotonic()
    candidate, implementation = realize(flow, inferred['decisions'])
    report['realize_seconds'] = time.monotonic()-started
    write_json(args.output/'implementation.json', implementation)
    report['status'] = implementation['status']
    if candidate is None:
        return report
    proposed = Flow(candidate).propagate()
    values = proposed.terms.values(proposed.baseline())
    # Check the emitted program, not merely the abstract function table.
    for row in proposed.obligations(spec):
        require(values[row['term']] == row['desired'], 'Implementation violates an obligation')
    write_configs(args.output/'candidate/configs', candidate)
    patch = ''.join(''.join(difflib.unified_diff(configs[n].splitlines(True), candidate[n].splitlines(True),
                                             fromfile=f'before/{n}.cfg', tofile=f'after/{n}.cfg')) for n in sorted(configs))
    (args.output/'candidate.diff').write_text(patch)
    repaired = simulate(args.output/'candidate/configs', args.output/'validation', args.runtime, cp, args.timeout)
    compare_native(proposed, repaired)
    checked = evaluate(repaired, spec)
    write_json(args.output/'final.json', checked)
    report.update(status='SATISFIED_IN_SNAPSHOT' if checked['all_passed'] else 'VALIDATION_FAILED',
                  native_simulations=2, changed_objects=len(implementation['objects']),
                  baseline_simulation_seconds=native['simulation_seconds'],
                  validation_simulation_seconds=repaired['simulation_seconds'],
                  baseline_process_wall_seconds=native['process_wall_seconds'],
                  validation_process_wall_seconds=repaired['process_wall_seconds'])
    return report


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--configs', type=Path, required=True)
    p.add_argument('--intents', type=Path, required=True)
    p.add_argument('--output', type=Path, required=True)
    p.add_argument('--runtime', type=Path, default=LAB/'.runtime/fresh')
    p.add_argument('--timeout', type=int, default=180)
    args = p.parse_args()
    args.output.mkdir(parents=True, exist_ok=False)
    try:
        report = run(args)
    except OutsideModel as error:
        report = {'status': 'OUTSIDE_MODEL', 'reason': str(error)}
    except (RuntimeError, ValueError, KeyError) as error:
        write_json(args.output/'result.json', {'status': 'ERROR_OR_UNKNOWN', 'reason': str(error)})
        raise
    write_json(args.output/'result.json', report)
    print(json.dumps(report, ensure_ascii=False), flush=True)
    if report['status'] != 'SATISFIED_IN_SNAPSHOT':
        raise SystemExit(2)


if __name__ == '__main__':
    main()
