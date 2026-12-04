"""Finite object implementation checks and preserving prefix-list emission."""
from collections import defaultdict
import re
from types import SimpleNamespace

from predicate_flow import local_literal_conflict, realize as realize_communities, require


def object_id(cell):
    return cell['device'], cell.get('kind', 'community-list'), cell['name']


def conflict(flow, decisions, obj):
    if obj[1] in ('prefix-list', 'route-map'):
        # Arbitrary finite prefix membership is realizable with exact-match rules.
        # Congruence is enforced by the cell key, not a peer or policy identity.
        return None
    require(obj[1] == 'community-list', 'Unsupported object kind')
    local = SimpleNamespace(cells={k: v for k, v in flow.cells.items() if object_id(v) == obj})
    return local_literal_conflict(local, {k: v for k, v in decisions.items() if k in local.cells}, (obj[0], obj[2]))


def realize(flow, decisions):
    community_cells = {k: c for k, c in flow.cells.items() if c.get('kind', 'community-list') == 'community-list'}
    local = SimpleNamespace(cells=community_cells, routers=flow.routers)
    configs, report = realize_communities(local, {k: v for k, v in decisions.items() if k in community_cells})
    if configs is None: return configs, report
    route_maps = defaultdict(list)
    for key, value in decisions.items():
        cell = flow.cells[key]
        if cell.get('kind') != 'route-map' or value == cell['native']: continue
        require(cell.get('input_kind') == 'implementation-parameter' and cell['input']['parameter'] == 'permit',
                'Unsupported route-map implementation choice')
        node, name, sequence = cell['device'], cell['name'], cell['input']['clause']
        pattern = re.compile(r'^route-map '+re.escape(name)+r' (permit|deny) '+str(sequence)+r'$', re.M)
        old = [m[0] for m in pattern.finditer(configs[node])]
        require(len(old) == 1, 'Cannot serialize route-map clause')
        line = f'route-map {name} {"permit" if value else "deny"} {sequence}'
        configs[node] = pattern.sub(line, configs[node])
        route_maps[node,name].append(dict(clause=sequence,before=old[0],after=line))
    for (node,name), clauses in sorted(route_maps.items()):
        report['objects'].append(dict(device=node,kind='route-map',name=name,
                                     implementation_language='Existing clause dispositions only; matches, ordering and actions fixed',
                                     before=[c['before'] for c in clauses],after=[c['after'] for c in clauses]))
    grouped = defaultdict(list)
    for key, value in decisions.items():
        cell = flow.cells[key]
        if cell.get('kind') == 'prefix-list' and value != cell['native']:
            grouped[cell['device'], cell['name']].append((cell['input'], value))
    for (node, name), examples in sorted(grouped.items()):
        pattern = re.compile(r'^ip prefix-list '+re.escape(name)+r' seq[ \t]+\d+[ \t]+.+\n', re.M)
        old = pattern.findall(configs[node])
        require(len(old) == len(flow.routers[node].prefixes[name]), 'Cannot serialize prefix-list faithfully')
        # Preserve all unseen inputs: exact overrides followed by original rules
        # in original evaluation order. No broadening to a guessed supernet.
        bodies = [('permit ' if value else 'deny ')+prefix for prefix, value in sorted(examples)]
        bodies += [re.sub(r'^ip prefix-list \S+ seq[ \t]+\d+[ \t]+', '', line.strip()) for line in
                   sorted(old, key=lambda s: int(s.split()[4]))]
        lines = [f'ip prefix-list {name} seq {5*(i+1)} {body}' for i, body in enumerate(bodies)]
        count = 0
        def replace(_):
            nonlocal count
            count += 1
            return '\n'.join(lines)+'\n' if count == 1 else ''
        configs[node] = pattern.sub(replace, configs[node])
        report['objects'].append(dict(device=node, kind='prefix-list', name=name,
                                      before=[s.rstrip() for s in old], after=lines))
    return configs, report
