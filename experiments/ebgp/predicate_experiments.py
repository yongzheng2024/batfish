#!/usr/bin/env python3
"""Generate controlled predicate-flow experiments; never imported by the repair engine."""
import argparse
import ipaddress
import json
from pathlib import Path

from generate import write_configs, write_json, intent


def fixture(prefixes=16, depth=2, leaves=2, classes=None, desired=None, permitted=None):
    if not 1 <= prefixes <= 4096 or not 1 <= depth <= 512 or not 1 <= leaves <= 128:
        raise ValueError('Supported fixture bounds: prefixes 1..4096, depth 1..512, leaves 1..128')
    classes = classes or [('65000:10',), ('65000:20',), ('65000:30',), ('65000:40',)]
    desired = desired if desired is not None else [True, True, False, False]
    permitted = permitted if permitted is not None else ['65000:20', '65000:30']
    if len(classes) != len(desired) or not permitted:
        raise ValueError('Specify one truth value per class and a nonempty native list')
    edges = [(i, i+1) for i in range(depth)] + [(depth, depth+1+i) for i in range(leaves)]
    size = depth+1+leaves
    interfaces = {i: [] for i in range(size)}
    for index, (a, b) in enumerate(edges):
        base = int(ipaddress.IPv4Address('10.64.0.0'))+4*index
        ia, ib = str(ipaddress.IPv4Address(base+1)), str(ipaddress.IPv4Address(base+2))
        interfaces[a].append((ia, b, ib))
        interfaces[b].append((ib, a, ia))
    networks = [str(ipaddress.IPv4Network((int(ipaddress.IPv4Address('172.16.0.0'))+256*p, 24)))
                for p in range(prefixes)]
    configs = {}
    for i in range(size):
        lines = ['version 15.2', f'hostname n{i:03d}', 'ip routing', '!']
        for j, (ip, _, _) in enumerate(interfaces[i]):
            lines += [f'interface GigabitEthernet0/{j}', f' ip address {ip} 255.255.255.252', ' no shutdown', '!']
        lines += [f'router bgp {64512+i}', f' bgp router-id {ipaddress.IPv4Address(0x0aff0001+i)}']
        for _, peer, remote in interfaces[i]:
            lines += [f' neighbor {remote} remote-as {64512+peer}', f' neighbor {remote} send-community both']
            if i <= depth:
                lines += [f' neighbor {remote} route-map '+('TAG' if i == 0 else 'FILTER')+' out']
        if i == 0:
            lines += [f' network {p.split("/")[0]} mask 255.255.255.0' for p in networks]
        lines += ['!']
        if i == 0:
            for p, network in enumerate(networks):
                lines += [f'ip prefix-list CLASS_{p % len(classes)} seq {10*(p+1)} permit {network}']
            for c, tags in enumerate(classes):
                if c < prefixes:
                    lines += [f'route-map TAG permit {10*(c+1)}', f' match ip address prefix-list CLASS_{c}',
                              ' set community '+' '.join(tags)]
            lines += [f'ip route {p.split("/")[0]} 255.255.255.0 Null0' for p in networks]
        elif i <= depth:
            lines += [f'ip community-list standard SHARED permit {tag}' for tag in permitted]
            lines += ['route-map FILTER permit 10', ' match community SHARED']
        configs[f'n{i:03d}'] = '\n'.join(lines+['end', ''])
    spec = {'targets': [], 'protect': []}
    # Roles reflect baseline truth for this fixture; the inference treats both equally.
    for p, network in enumerate(networks):
        c = p % len(classes)
        native = bool(set(classes[c]).intersection(permitted))
        role = 'protect' if native == desired[c] else 'targets'
        for node in range(depth+1, size):
            spec[role].append(intent(f'p{p}_at_{node}', f'n{node:03d}', network, present=desired[c]))
    return configs, spec


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--prefixes', type=int, default=16)
    parser.add_argument('--depth', type=int, default=2)
    parser.add_argument('--leaves', type=int, default=2)
    parser.add_argument('--case', choices=['shared', 'equal-input-conflict', 'literal-gap'], default='shared')
    parser.add_argument('--output', type=Path, required=True)
    args = parser.parse_args()
    options = {}
    if args.case == 'equal-input-conflict':
        options = dict(classes=[('65000:10',), ('65000:10',)], desired=[True, False], permitted=['65000:10'])
    elif args.case == 'literal-gap':
        options = dict(classes=[('65000:10', '65000:20'), ('65000:10',), ('65000:20',)],
                       desired=[True, False, False], permitted=['65000:30'])
    configs, spec = fixture(args.prefixes, args.depth, args.leaves, **options)
    args.output.mkdir(parents=True, exist_ok=False)
    write_configs(args.output/'configs', configs)
    write_json(args.output/'intents.json', spec)
    print(json.dumps({'devices': len(configs), 'intents': sum(map(len, spec.values())), 'output': str(args.output)}))


if __name__ == '__main__':
    main()
