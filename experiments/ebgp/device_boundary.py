"""Reusable device-owned policy relations, independent of upstream guard expressions.

This is the policy-execution part of a device boundary, not a full assume-guarantee
certificate. Relations are extended on demand for new inputs. Selection, session
envelopes and path-loop semantics remain explicit in the surrounding simulator.
"""
from dataclasses import asdict, replace
from copy import deepcopy
import hashlib
import ipaddress
import json

from message_guards import Guards
from predicate_flow import native_list, require


def attributes_record(attributes):
    result = asdict(attributes)
    result['communities'] = sorted(attributes.communities)
    if 'prepend' in result: result['prepend'] = list(result['prepend'])
    return result


def project(fields, prefix, original, output):
    values = {'prefix': prefix, **{'original.'+k: v for k, v in original.items()},
              **{'output.'+k: v for k, v in output.items()}}
    return {field: values[field] for field in fields}


def read_fields(clauses, symbolic_dispositions=False):
    """Conservative syntactic dependency analysis for the supported policy language."""
    matches = [kind for clause in clauses.values() for kind, _ in clause['matches']]
    fields = []
    if 'ip address prefix-list' in matches: fields.append('prefix')
    if 'community' in matches: fields.append('original.communities')
    permits = [clause for clause in clauses.values() if clause['permit'] or symbolic_dispositions]
    if any(not clause['set'] or clause['set'][1] for clause in permits): fields.append('output.communities')
    if any('local-preference' not in clause for clause in permits): fields.append('output.local_preference')
    if any('metric' not in clause for clause in permits): fields.append('output.metric')
    return fields


class DeviceBoundary:
    def __init__(self, router, guard_limit=200000):
        self.router = router
        self.fingerprint = hashlib.sha256(router.text.encode()).hexdigest()
        self.guards = Guards(guard_limit)
        self.cells, self.relations, self.inputs = {}, {}, {}
        self.evaluations = self.hits = 0

    def cell(self, name, communities):
        require(name in self.router.lists, 'Undefined community-list: '+name)
        key = json.dumps([self.router.name, 'community-list', name, sorted(communities)], separators=(',', ':'))
        if key not in self.cells:
            self.cells[key] = dict(device=self.router.name, kind='community-list', name=name,
                                   input=sorted(communities), native=native_list(self.router.lists[name], communities))
        return self.guards.var(key)

    def prefix_cell(self, name, prefix):
        require(name in self.router.prefixes, 'Undefined prefix-list: '+name)
        network = ipaddress.IPv4Network(prefix)
        native = bool(next((permit for _, permit, net, lo, hi in sorted(self.router.prefixes[name])
                           if network.subnet_of(net) and lo <= network.prefixlen <= hi), False))
        if not getattr(self.router, 'symbolic_prefixes', False): return int(native)
        key = json.dumps([self.router.name, 'prefix-list', name, prefix], separators=(',', ':'))
        self.cells[key] = dict(device=self.router.name, kind='prefix-list', name=name, input=prefix, native=native)
        return self.guards.var(key)

    def disposition(self, name, sequence, native):
        if not getattr(self.router, 'symbolic_dispositions', False): return int(native)
        # A local implementation choice shared across ALL calls to this clause.
        # Sequence is a syntax location, never advertised as semantic route input.
        parameter = dict(clause=sequence, parameter='permit')
        key = json.dumps([self.router.name, 'route-map', name, parameter], sort_keys=True, separators=(',', ':'))
        self.cells[key] = dict(device=self.router.name, kind='route-map', name=name,
                              input_kind='implementation-parameter', input=parameter, native=native)
        return self.guards.var(key)

    def evaluate(self, name, prefix, original, output):
        if name is None: return {output: 1}
        require(name in self.router.policies, 'Undefined route-map: '+name)
        clauses, guards = self.router.policies[name], self.guards
        fields = read_fields(clauses, getattr(self.router, 'symbolic_dispositions', False))
        if hasattr(output, 'prepend'): fields = fields + ['output.prepend']
        projection = project(fields, prefix, attributes_record(original), attributes_record(output))
        key = name, json.dumps(projection, sort_keys=True, separators=(',', ':'))
        if key in self.relations:
            self.hits += 1
            return self.relations[key]
        self.evaluations += 1
        remaining, outcomes = 1, {}
        for sequence, clause in sorted(clauses.items()):
            match = 1
            for kind, obj in clause['matches']:
                if kind == 'community': condition = self.cell(obj, original.communities)
                else:
                    condition = self.prefix_cell(obj, prefix)
                match = guards.combine('and', match, condition)
            hit = guards.combine('and', remaining, match)
            accept = guards.combine('and', hit, self.disposition(name, sequence, clause['permit']))
            if accept:
                attributes = output
                if clause['set']:
                    tags, additive = clause['set']
                    attributes = replace(attributes, communities=output.communities | tags if additive else tags)
                if 'local-preference' in clause: attributes = replace(attributes, local_preference=clause['local-preference'])
                if 'metric' in clause: attributes = replace(attributes, metric=clause['metric'])
                if 'prepend' in clause: attributes = replace(attributes, prepend=clause['prepend']+output.prepend)
                outcomes[attributes] = guards.combine('or', outcomes.get(attributes, 0), accept)
            remaining = guards.combine('and', remaining, guards.negate(match))
            if remaining == 0: break
        self.relations[key] = outcomes
        self.inputs[key] = dict(policy=name, read_fields=fields, input_projection=projection)
        return outcomes

    def instantiate(self, guard, target, cells, cache):
        """Translate a local guard into one composition without retaining its environment."""
        if guard < 2: return guard
        key = self.router.name, self.fingerprint, guard
        if key not in cache:
            variable, low, high = self.guards.nodes[guard]
            name = self.guards.keys[variable]
            cells[name] = self.cells[name]
            condition = target.var(name)
            cache[key] = target.combine('or',
                target.combine('and', target.negate(condition), self.instantiate(low, target, cells, cache)),
                target.combine('and', condition, self.instantiate(high, target, cells, cache)))
        return cache[key]

    def artifact(self):
        return deepcopy(dict(schema='device-policy-boundary-v1', device=self.router.name, config_sha256=self.fingerprint,
                    symbolic_prefixes=getattr(self.router, 'symbolic_prefixes', False),
                    symbolic_dispositions=getattr(self.router, 'symbolic_dispositions', False),
                    scope='Device-owned policy transducer; selection/session/path state are outside this artifact',
                    assumptions=['Supported IOS actions only', 'Original input and preprocessed output supplied separately',
                                 'Same local configuration fingerprint', 'Rows cover an input projection proved sufficient by the supported policy syntax'],
                    reuse_rule='Changed upstream guards and unread fields may reuse a row; unseen projected input requires evaluation; local config changes create a new boundary',
                    cells=self.cells, guard_keys=self.guards.keys, guards=self.guards.nodes,
                    relations=[dict(**self.inputs[key],
                                    accepted=[dict(attributes=attributes_record(attrs), guard=guard) for attrs, guard in result.items()])
                               for key, result in self.relations.items()]))


class BoundaryStore:
    def __init__(self):
        self.modules = {}
        self.module_hits = self.module_misses = 0

    def get(self, router, guard_limit=200000):
        key = (router.name, hashlib.sha256(router.text.encode()).hexdigest(),
               getattr(router, 'symbolic_prefixes', False), getattr(router, 'symbolic_dispositions', False))
        if key in self.modules: self.module_hits += 1
        else:
            self.module_misses += 1
            self.modules[key] = DeviceBoundary(router, guard_limit)
        return self.modules[key]

    def stats(self):
        return dict(modules=len(self.modules), module_hits=self.module_hits, module_misses=self.module_misses,
                    relation_evaluations=sum(m.evaluations for m in self.modules.values()),
                    relation_hits=sum(m.hits for m in self.modules.values()))


def replay_snapshot(artifact, policy, prefix, original, output, *, config_sha256, assignment=None):
    """Execute an exported finite relation without the router parser or global diagram.

    None means an unseen input (extend the owner-local relation); [] means a known
    rejection. Config identity is checked by the caller's current local hash.
    """
    require(artifact['schema'] == 'device-policy-boundary-v1', 'Unsupported boundary schema')
    require(config_sha256 == artifact['config_sha256'], 'Stale local boundary configuration fingerprint')
    matching = [row for row in artifact['relations'] if row['policy'] == policy
                and row['input_projection'] == project(row['read_fields'], prefix, original, output)]
    if not matching: return None
    require(len(matching) == 1, 'Ambiguous cached boundary input')
    values = {k: cell['native'] for k, cell in artifact['cells'].items()}
    values.update(assignment or {})
    def active(guard):
        while guard > 1:
            variable, low, high = artifact['guards'][guard]
            guard = high if values[artifact['guard_keys'][variable]] else low
        return bool(guard)
    result = [row['attributes'] for row in matching[0]['accepted'] if active(row['guard'])]
    require(len(result) <= 1, 'Overlapping local output branches')
    return result
