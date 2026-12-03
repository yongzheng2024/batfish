#!/usr/bin/env python3
"""Structural evidence for the IOS/default-VRF lab, not a repair or ownership oracle.

Pairs explicit session endpoints using interface inventory even when BGP has no
edge. Separates configured origination from concrete exact-prefix RIB backing.
"""
import argparse
import ipaddress
import json
from pathlib import Path
import re


def inventory(configs):
    devices = {}
    for file in sorted(configs.glob('*.cfg')):
        text = file.read_text()
        hostname = re.findall(r'^hostname (\S+)$', text, re.M)
        asns = re.findall(r'^router bgp (\d+)$', text, re.M)
        if len(hostname) != 1 or len(asns) != 1 or 'vrf ' in text:
            raise ValueError(f'Only single-BGP default-VRF IOS lab configs supported: {file}')
        interfaces = []
        for name, body in re.findall(r'^interface (\S+)\n((?:[ \t]+[^\n]*\n)*)', text, re.M):
            if re.search(r'^ shutdown$', body, re.M):
                continue
            for address, mask in re.findall(r'^ ip address (\S+) (\S+)$', body, re.M):
                value = ipaddress.IPv4Interface(address+'/'+mask)
                interfaces.append({'name': name, 'address': str(value.ip), 'network': str(value.network)})
        networks = [str(ipaddress.IPv4Network(address+'/'+mask)) for address, mask in
                    re.findall(r'^\s+network (\d+\.\d+\.\d+\.\d+) mask (\S+)$', text, re.M)]
        statics = [{'prefix': str(ipaddress.IPv4Network(address+'/'+mask)), 'next_hop': hop}
                   for address, mask, hop in re.findall(r'^ip route (\S+) (\S+) (\S+)(?: .*)?$', text, re.M)]
        devices[hostname[0]] = {'asn': int(asns[0]), 'interfaces': interfaces,
                               'network_statements': networks, 'static_statements': statics,
                               'peers': {ip: int(asn) for ip, asn in re.findall(r'^\s+neighbor (\S+) remote-as (\d+)$', text, re.M)}}
    return devices


def inspect(devices, snapshot, intents):
    gaps = []
    for intent in intents['targets']:
        if intent['kind'] != 'session' or not intent['present']:
            continue
        a, b = intent['node'], intent['peer']
        if a not in devices or b not in devices:
            gaps.append({'kind': 'unknown-device', 'intent': intent['id']})
            continue
        established = all(any(s['source'] == src and s['target'] == dst and s['ebgp']
                              for s in snapshot['sessions']) for src, dst in [(a, b), (b, a)])
        if established:
            continue
        links = []
        for left in devices[a]['interfaces']:
            for right in devices[b]['interfaces']:
                if left['network'] != right['network'] or left['address'] == right['address']:
                    continue
                endpoints = []
                for local, remote, remote_if in [(a, b, right), (b, a, left)]:
                    expected = devices[remote]['asn']
                    configured = devices[local]['peers'].get(remote_if['address'])
                    endpoints.append({'device': local, 'peer_ip': remote_if['address'],
                                      'configured_remote_as': configured, 'inventory_remote_as': expected,
                                      'state': 'missing_peer_object' if configured is None else
                                      'as_mismatch' if configured != expected else 'peer_object_present'})
                links.append({'interfaces': {a: left, b: right}, 'endpoints': endpoints})
        gaps.append({'kind': 'unestablished_requested_session', 'intent': intent['id'],
                     'direct_subnet_candidates': links,
                     'status': 'EVIDENCE_ONLY',
                     'unresolved': ['Interface subnet matching is an L3 candidate, not proof of physical connectivity',
                                    'AF activation, transport and import/export attachments still require validation',
                                    'Repair obligations can use inventory; no route message is fabricated on this edge']})
    prefixes = sorted({t['prefix'] for t in intents['targets'] if t['kind'] == 'main_rib' and t['present']})
    for prefix in prefixes:
        for node, config in sorted(devices.items()):
            routes = [r for r in snapshot['main_ribs'][node+'/default'] if r['prefix'] == prefix]
            network = prefix in config['network_statements']
            static = [s for s in config['static_statements'] if s['prefix'] == prefix]
            if network and not routes:
                gaps.append({'kind': 'origination_without_active_backing', 'device': node,
                             'prefix': prefix, 'configured_static_routes': static,
                             'status': 'EVIDENCE_ONLY',
                             'unresolved': 'No exact-prefix active main-RIB route. Required forwarding action/ownership is not inferred; do not invent a Null0 route.'})
            elif static and not network:
                gaps.append({'kind': 'static_without_network_statement', 'device': node,
                             'prefix': prefix, 'static_routes': static,
                             'active_backing': bool(routes), 'status': 'HYPOTHESIS',
                             'unresolved': 'This may be intentional; origination authority and redistribution alternatives must be checked before creating a network object.'})
    return {'scope': 'Router-local structural evidence joined to supplied intents; not complete root-cause analysis',
            'gaps': gaps}


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--configs', type=Path, required=True)
    p.add_argument('--snapshot', type=Path, required=True)
    p.add_argument('--intents', type=Path, required=True)
    p.add_argument('--output', type=Path, required=True)
    args = p.parse_args()
    report = inspect(inventory(args.configs), json.loads(args.snapshot.read_text()), json.loads(args.intents.read_text()))
    with args.output.open('x') as f:
        json.dump(report, f, ensure_ascii=False, indent=2)
        f.write('\n')


if __name__ == '__main__':
    main()
