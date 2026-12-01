#!/usr/bin/env python3
"""Summarize RoutingSnapshotAuditTest exports and independently check native L2 SPF.

This checks concrete simulation against Dijkstra, not Minesweeper or SpecLens consistency.
It includes local native L1 origins upgraded on a non-overloaded L1/L2 boundary.
It does not evaluate redistribution policies or propagation across an L1 adjacency.
"""
import argparse
from collections import Counter, defaultdict
import heapq
import ipaddress
import json
from pathlib import Path

MAX_LINK = 0xFFFFFF
MAX_PATH = 0xFE000000


def distances(source, graph, overloaded):
    """Directed SPF; overload may be an endpoint, but cannot be an intermediate."""
    result = {source: 0}
    queue = [(0, source)]
    while queue:
        distance, node = heapq.heappop(queue)
        if distance != result[node] or (node != source and node in overloaded):
            continue
        for peer, cost, _ in graph.get(node, []):
            candidate = distance + cost
            if cost >= MAX_LINK or candidate >= MAX_PATH:
                continue
            if candidate < result.get(peer, MAX_PATH):
                result[peer] = candidate
                heapq.heappush(queue, (candidate, peer))
    return result


def audit(directory):
    configs = json.loads((directory / 'configurations.json').read_text())
    topology = json.loads((directory / 'isis-topology.json').read_text())
    bgp = json.loads((directory / 'bgp-topology.json').read_text())
    rows = []
    for line in (directory / '0_sim_data_plane.txt').read_text().splitlines()[2:]:
        fields = line.split()
        if len(fields) == 10:
            node, vrf, prefix, protocol, nh, interface, peer, metric, ad, tag = fields
            rows.append(dict(node=node, vrf=vrf, prefix=prefix, protocol=protocol,
                             next_hop=nh, interface=interface, peer=peer, metric=int(metric)))
    cores = {n: c for n, c in configs.items()
             if (c['vrfs'].get('default', {}).get('isisProcess') or {}).get('level2') is not None}
    default_edges = [e for e in topology.get('edges', [])
                     if all(configs[e[k]['node']]['interfaces'][e[k]['interface']]['vrf'] == 'default'
                            for k in ('node1', 'node2'))]
    graph = defaultdict(list)
    for edge in default_edges:
        if edge['circuitType'] not in ('LEVEL_2', 'LEVEL_1_2'):
            continue
        a, b = edge['node1'], edge['node2']
        ia, ib = (configs[v['node']]['interfaces'][v['interface']] for v in (a, b))
        la, lb = ia.get('isis', {}).get('level2'), ib.get('isis', {}).get('level2')
        if not la or not lb or not ia['active'] or not ib['active']:
            continue
        if la['mode'] != 'active' or lb['mode'] != 'active':
            continue
        graph[a['node']].append((b['node'], la.get('cost', 10), ib['prefix'].split('/')[0]))
    overloaded = {n for n, c in cores.items() if c['vrfs']['default']['isisProcess']['overload']}
    spf = {n: distances(n, graph, overloaded) for n in cores}
    origins = defaultdict(list)
    profile = defaultdict(list)
    for n, c in cores.items():
        process = c['vrfs']['default']['isisProcess']
        if process.get('exportPolicy'):
            profile['export_policy'].append(n)
        if process.get('level1'):
            profile['dual_level'].append(n)
            if not process['level1'].get('wideMetricsOnly'):
                profile['narrow_or_mixed_l1'].append(n)
        for name, iface in c['interfaces'].items():
            if iface['vrf'] != 'default' or not iface['active'] or not iface.get('isis'):
                continue
            settings = iface['isis']
            levels = [settings.get(k) for k in ('level1', 'level2') if settings.get(k)]
            if not levels:
                continue
            if any(l['mode'] == 'active' for l in levels) and not settings.get('pointToPoint'):
                profile['broadcast_interfaces'].append(f'{n}:{name}')
            if not iface.get('prefix'):
                profile['unnumbered_interfaces'].append(f'{n}:{name}')
            if len(iface.get('allPrefixes', [])) > 1:
                profile['secondary_addresses'].append(f'{n}:{name}')
            # With no L1 adjacency, local L1 advertisements still contribute at an L1/L2
            # boundary. A separate L1 metric can be cheaper than the interface's L2 metric.
            origin_levels = [settings.get('level2')]
            if process.get('level1') and not process.get('overload'):
                origin_levels.append(settings.get('level1'))
            for level in filter(None, origin_levels):
                cost = 0 if level['mode'] == 'passive' else level.get('cost', 10)
                for address in iface.get('allPrefixes', []):
                    prefix = str(ipaddress.ip_interface(address).network)
                    origins[prefix].append((n, cost))
    pairs = Counter(tuple(sorted((e['node1']['node'], e['node2']['node']))) for e in default_edges)
    parallel = {f'{a}--{b}': count // 2 for (a, b), count in sorted(pairs.items()) if count > 2}
    expected = {}
    for n in cores:
        for prefix, advertisements in origins.items():
            metric = min((spf[n].get(origin, MAX_PATH) + attachment
                          for origin, attachment in advertisements), default=MAX_PATH)
            if metric >= MAX_PATH:
                continue
            next_hops = set()
            for origin, attachment in advertisements:
                if origin == n or spf[n].get(origin, MAX_PATH) + attachment != metric:
                    continue
                for peer, cost, peer_ip in graph[n]:
                    if peer in overloaded and peer != origin:
                        continue
                    if cost + spf[peer].get(origin, MAX_PATH) == spf[n][origin]:
                        next_hops.add(peer_ip)
            expected[n, prefix] = (metric, next_hops)
    actual = defaultdict(list)
    for row in rows:
        if row['vrf'] == 'default':
            actual[row['node'], row['prefix']].append(row)
    missing = [dict(node=n, prefix=p) for n, p in expected if (n, p) not in actual]
    mismatches = []
    checked = 0
    for key, routes in actual.items():
        native = [r for r in routes if r['protocol'] == 'isisL2']
        if not native:
            continue
        checked += len(native)
        prediction = expected.get(key)
        hops = {r['next_hop'] for r in native}
        if (prediction is None or any(r['metric'] != prediction[0] for r in native)
                or hops != prediction[1]):
            mismatches.append(dict(node=key[0], prefix=key[1], actual=native,
                                   expected_metric=prediction[0] if prediction else None,
                                   expected_next_hops=sorted(prediction[1]) if prediction else []))
    l1_edges = sum(e['circuitType'] in ('LEVEL_1', 'LEVEL_1_2') for e in default_edges)
    parse = json.loads((directory / 'parse.json').read_text())
    conversion = json.loads((directory / 'conversion.json').read_text())
    probes = json.loads((directory / 'probes.json').read_text()) if (directory / 'probes.json').exists() else []
    return dict(
        devices=len(configs), default_vrf_l2_routers=len(cores),
        parse_status=dict(Counter(parse['parseStatus'].values())),
        conversion_status=dict(Counter(conversion['convertStatus'].values())),
        isis_directed_adjacencies=dict(Counter(e['circuitType'] for e in default_edges)),
        bgp_directed_sessions=dict(Counter(e['value']['sessionType'] for e in bgp.get('edges', []))),
        main_route_protocols=dict(Counter(r['protocol'] for r in rows if r['vrf'] == 'default')),
        feature_inventory=dict(profile), parallel_circuits=parallel,
        native_l2_spf=dict(
            checked_route_rows=checked, mismatches=mismatches, missing_native_prefixes=missing,
            l1_adjacencies_outside_reference_scope=l1_edges,
            passed=checked > 0 and not mismatches and not missing and l1_edges == 0,
            scope='Concrete native L2 metrics, ECMP next hops and prefix presence, including local L1 origins; no policy or remote L1 proof'),
        probes=[dict(description=p['description'], source=p['source'], destination=p['destination'],
                     all_paths_reach_target=p['all_paths_reach_target'],
                     traces=[dict(disposition=t['disposition'], hops=[h['node']['name'] for h in t['hops']])
                             for t in p['traces']]) for p in probes],
        symbolic_consistency='not_checked_by_this_simulation_audit')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', type=Path)
    args = parser.parse_args()
    report = audit(args.directory)
    path = args.directory / 'audit-report.json'
    path.write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps({k: v for k, v in report.items() if k not in ('feature_inventory', 'probes')}, indent=2))
    print(f'Report: {path}')
    raise SystemExit(0 if report['native_l2_spf']['passed'] else 1)


if __name__ == '__main__':
    main()
