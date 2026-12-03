"""Config generators for adversarial message/repair tests, never imported by the engine."""
import ipaddress

from generate import intent
from predicate_experiments import fixture


def network(edges, prefixes=4, policies=None, attachments=None):
    policies, attachments = policies or {}, attachments or {}
    count = max(max(edge) for edge in edges)+1
    interfaces = {i: [] for i in range(count)}
    addresses = {}
    for e, (u, v) in enumerate(edges):
        base = int(ipaddress.IPv4Address('10.80.0.0'))+4*e
        a, b = str(ipaddress.IPv4Address(base+1)), str(ipaddress.IPv4Address(base+2))
        interfaces[u].append((a, v, b)); interfaces[v].append((b, u, a))
        addresses[u, v], addresses[v, u] = b, a
    nets = [str(ipaddress.IPv4Network((int(ipaddress.IPv4Address('172.20.0.0'))+256*p, 24))) for p in range(prefixes)]
    configs = {}
    for node in range(count):
        lines = ['version 15.2', f'hostname n{node:03d}', 'ip routing', '!']
        for i, (local, _, _) in enumerate(interfaces[node]):
            lines += [f'interface GigabitEthernet0/{i}', f' ip address {local} 255.255.255.252', ' no shutdown', '!']
        lines += [f'router bgp {64512+node}', f' bgp router-id {ipaddress.IPv4Address(0x0aff0001+node)}']
        for _, other, remote in interfaces[node]:
            lines += [f' neighbor {remote} remote-as {64512+other}', f' neighbor {remote} send-community both']
            for direction, name in attachments.get((node, other), {}).items():
                lines += [f' neighbor {remote} route-map {name} {direction}']
            if node == 0: lines += [f' neighbor {remote} route-map TAG out']
        if node == 0:
            lines += [f' network {p.split("/")[0]} mask 255.255.255.0' for p in nets]
            for p, net in enumerate(nets): lines += [f'ip prefix-list G{p%2} seq {10*(p+1)} permit {net}']
            for group in range(min(prefixes, 2)):
                lines += [f'route-map TAG permit {10*(group+1)}', f' match ip address prefix-list G{group}', f' set community 65000:{7+group}']
            lines += [f'ip route {p.split("/")[0]} 255.255.255.0 Null0' for p in nets]
        lines += policies.get(node, [])
        configs[f'n{node:03d}'] = '\n'.join(lines+['end', ''])
    return configs, nets, addresses


def diamond(prefixes=4, *, metric=False, long_path=False):
    if long_path:
        edges, branch, stable = [(0, 1), (0, 2), (1, 3), (2, 5), (5, 3), (3, 4)], 5, 1
    else:
        edges, branch, stable = [(0, 1), (0, 2), (1, 3), (2, 3), (3, 4)], 1, 2
    policies = {
        branch: ['ip community-list standard CHOOSE permit 65000:99',
                 'route-map BRANCH permit 10', ' match community CHOOSE', ' set community 65000:10',
                 f' set local-preference {150 if metric else 250}', ' set metric 5',
                 'route-map BRANCH permit 20', ' set community 65000:20',
                 f' set local-preference {150 if metric else 50}', ' set metric 50'],
        stable: ['route-map STABLE permit 10', ' set community 65000:30', ' set local-preference 150', ' set metric 20']}
    configs, nets, addresses = network(edges, prefixes, policies, {(branch, 3): {'out': 'BRANCH'}, (stable, 3): {'out': 'STABLE'}})
    spec = dict(targets=[], protect=[])
    for i, prefix in enumerate(nets):
        desired = branch if i%2 == 0 else stable
        role = 'targets' if i%2 == 0 else 'protect'
        spec[role].append(intent(f'path_{i}', 'n003', prefix, next_hop=addresses[3, desired]))
        spec['protect'].append(intent(f'delivered_{i}', 'n004', prefix))
    return configs, spec


def greedy_trap(prefixes=3, leaves=1):
    configs, spec = fixture(prefixes=prefixes, depth=2, leaves=leaves,
                           classes=[('65000:10', '65000:20'), ('65000:10',), ('65000:20',)],
                           desired=[True, False, False], permitted=['65000:30'])
    # The last negative class bypasses the second filter, so the first filter must block it.
    lines = []
    for p in range(2, prefixes, 3):
        network = str(ipaddress.IPv4Network((int(ipaddress.IPv4Address('172.16.0.0'))+256*p, 24)))
        lines.append(f'ip prefix-list BYPASS seq {10*(p+1)} permit {network}')
    lines += ['route-map FILTER permit 5', ' match ip address prefix-list BYPASS']
    configs['n002'] = configs['n002'].replace('end\n', '\n'.join(lines)+'\nend\n')
    return configs, spec


def branches(stages=8, additive=False, prefixes=4):
    edges = [(i, i+1) for i in range(stages+1)]
    policies, attachments = {}, {}
    for node in range(1, stages+1):
        a, b = (100+node*2, 101+node*2) if additive else (10, 20)
        suffix = ' additive' if additive else ''
        policies[node] = ['ip community-list standard CHOOSE permit 65000:99',
                          'route-map BRANCH permit 10', ' match community CHOOSE',
                          f' set community 65000:{a}{suffix}', ' set local-preference 250', ' set metric 5',
                          'route-map BRANCH permit 20', f' set community 65000:{b}{suffix}',
                          ' set local-preference 50', ' set metric 50']
        attachments[node, node+1] = {'out': 'BRANCH'}
    configs, nets, _ = network(edges, prefixes, policies, attachments)
    return configs, dict(targets=[], protect=[intent(f'p{i}', f'n{stages+1:03d}', p) for i, p in enumerate(nets)])


def diamonds(stages=4, prefixes=2):
    """Serial competing diamonds: 2**stages possible AS paths, few local attributes."""
    edges, policies, attachments = [], {}, {}
    for stage in range(stages):
        start, left, right, end = 3*stage, 3*stage+1, 3*stage+2, 3*stage+3
        edges += [(start, left), (start, right), (left, end), (right, end)]
        policies[left] = ['ip community-list standard CHOOSE permit 65000:99',
                          'route-map BRANCH permit 10', ' match community CHOOSE', ' set local-preference 250',
                          'route-map BRANCH permit 20', ' set local-preference 50']
        policies[right] = ['route-map STABLE permit 10', ' set local-preference 150']
        attachments[left, end] = {'out': 'BRANCH'}
        attachments[right, end] = {'out': 'STABLE'}
    configs, nets, addresses = network(edges, prefixes, policies, attachments)
    spec = dict(targets=[], protect=[])
    for stage in range(stages):
        left, right, end = 3*stage+1, 3*stage+2, 3*stage+3
        for i, prefix in enumerate(nets):
            role = 'targets' if i%2 == 0 else 'protect'
            spec[role].append(intent(f's{stage}_p{i}', f'n{end:03d}', prefix,
                                     next_hop=addresses[end, left if i%2 == 0 else right]))
    return configs, spec


def parallel_traps(count=16):
    edges, policies, attachments = [], {}, {}
    for group in range(count):
        a, b, sink = 3*group+1, 3*group+2, 3*group+3
        edges += [(0, a), (a, b), (b, sink)]
        for node, other in [(a, b), (b, sink)]:
            policies[node] = ['ip community-list standard SHARED permit 65000:30',
                              'route-map FILTER permit 10', ' match community SHARED']
            attachments[node, other] = {'out': 'FILTER'}
        policies[b] += ['ip prefix-list BYPASS seq 10 permit 172.20.2.0/24',
                        'route-map FILTER permit 5', ' match ip address prefix-list BYPASS']
    configs, nets, _ = network(edges, 3, policies, attachments)
    # Replace the fixed source classifier with pair / first / second inputs.
    text = configs['n000']
    text = text.replace('route-map TAG permit 10\n match ip address prefix-list G0\n set community 65000:7',
                        'route-map TAG permit 10\n match ip address prefix-list G0\n set community 65000:20')
    text = text.replace('set community 65000:8', 'set community 65000:10')
    text = text.replace('end\n', 'ip prefix-list PAIR seq 10 permit 172.20.0.0/24\nroute-map TAG permit 5\n match ip address prefix-list PAIR\n set community 65000:10 65000:20\nend\n')
    configs['n000'] = text
    spec = dict(targets=[], protect=[])
    for group in range(count):
        node = f'n{3*group+3:03d}'
        for p, prefix in enumerate(nets):
            spec['targets' if p == 0 else 'protect'].append(intent(f'g{group}_p{p}', node, prefix, present=p == 0))
    return configs, spec


def suppressed_backup():
    configs, spec = diamond(prefixes=2)
    # Preferred route exists but cannot be exported. Export filtering must NOT
    # automatically substitute the lower-ranked route from another peer.
    configs['n001'] = configs['n001'].replace('CHOOSE permit 65000:99', 'CHOOSE permit 65000:7')
    configs['n003'] = configs['n003'].replace('end\n',
        'ip community-list standard EXIT permit 65000:99\nroute-map EXIT permit 10\n match community EXIT\nend\n')
    # Existing n3 -> n4 address from the diamond generator's fifth edge.
    configs['n003'] = configs['n003'].replace(' neighbor 10.80.0.18 send-community both',
        ' neighbor 10.80.0.18 send-community both\n neighbor 10.80.0.18 route-map EXIT out')
    stable = next(i['next_hop'] for i in spec['protect'] if i['id'] == 'path_1')
    spec['targets'][0]['next_hop'] = stable
    return configs, spec
