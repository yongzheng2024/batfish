#!/usr/bin/env python3
"""Generate eBGP-only lab snapshots adapted from SpecLens user-study roles/motifs.

Reference and injected-fault records are evaluation oracles, not repair inputs.
No runtime route attributes or target concrete RIB are supplied to a repair method.
"""
import argparse
import copy
import difflib
import hashlib
import json
from pathlib import Path

LAB = Path(__file__).resolve().parent
P, Q, S = '192.0.2.0/24', '198.51.100.0/24', '203.0.113.0/24'
PRIVATE = '192.168.128.0/24'
ASNS = {'r1': 100, 'r2': 200, 'r3': 300, 'isp1': 400, 'isp2': 500, 'customer': 600}
LINKS = [
    ('r1', '192.18.1.1', 'r2', '192.18.1.2'),
    ('r1', '192.18.1.5', 'r3', '192.18.1.6'),
    ('r2', '192.18.2.1', 'r3', '192.18.2.2'),
    ('r1', '192.18.4.2', 'isp1', '192.18.4.1'),
    ('r2', '192.18.5.2', 'isp2', '192.18.5.1'),
    ('r3', '192.18.3.1', 'customer', '192.18.3.2'),
]

POLICIES = {
'r1': '''
ip prefix-list P seq 5 permit 192.0.2.0/24
ip prefix-list Q seq 5 permit 198.51.100.0/24
ip prefix-list S seq 5 permit 203.0.113.0/24
ip community-list standard P_FROM_ISP1 permit 400:110
ip community-list standard Q_FROM_ISP1 permit 400:120
route-map R1_IN_ISP1 permit 10
 match ip address prefix-list P
 set community 400:110 additive
route-map R1_IN_ISP1 permit 20
 match ip address prefix-list Q
 set community 400:120 additive
route-map R1_IN_ISP1 deny 100
route-map R1_IN_R2 permit 10
 match ip address prefix-list S
route-map R1_IN_R2 deny 100
route-map R1_OUT_R2 permit 10
 match community P_FROM_ISP1
 set community 100:210
route-map R1_OUT_R2 permit 20
 match community Q_FROM_ISP1
 set community 100:220
route-map R1_OUT_R2 deny 100
route-map R1_OUT_R3 permit 10
 match community P_FROM_ISP1
route-map R1_OUT_R3 permit 20
 match community Q_FROM_ISP1
route-map R1_OUT_R3 permit 30
 match ip address prefix-list S
route-map R1_OUT_R3 deny 100
route-map R1_OUT_ISP1 deny 100
''',
'r2': '''
ip prefix-list P seq 5 permit 192.0.2.0/24
ip prefix-list Q seq 5 permit 198.51.100.0/24
ip prefix-list S seq 5 permit 203.0.113.0/24
ip prefix-list ISP1_PUBLIC seq 5 permit 192.0.2.0/24
ip prefix-list ISP1_PUBLIC seq 10 permit 198.51.100.0/24
route-map R2_IN_R1 permit 10
 match ip address prefix-list ISP1_PUBLIC
 set local-preference 200
route-map R2_IN_R1 deny 100
route-map R2_IN_ISP2 permit 10
 match ip address prefix-list S
 set community 500:210 additive
route-map R2_IN_ISP2 deny 100
route-map R2_OUT_ISP2 deny 10
 match ip address prefix-list ISP1_PUBLIC
route-map R2_OUT_ISP2 permit 100
route-map R2_OUT_R1 permit 10
 match ip address prefix-list S
route-map R2_OUT_R1 deny 100
''',
'r3': '''
ip prefix-list PRIVATE seq 5 permit 192.168.0.0/16 ge 24 le 32
ip community-list standard P_DIRECT permit 400:110
ip community-list standard Q_DIRECT permit 400:120
ip community-list standard P_VIA_R2 permit 100:210
ip community-list standard Q_VIA_R2 permit 100:220
ip community-list standard ISP2 permit 500:210
route-map R3_IN_R1 permit 10
 match community P_DIRECT
 set local-preference 200
route-map R3_IN_R1 permit 20
 match community Q_DIRECT
 set local-preference 90
route-map R3_IN_R1 permit 30
 match community ISP2
route-map R3_IN_R1 deny 100
route-map R3_IN_R2 permit 10
 match community P_VIA_R2
 set local-preference 100
route-map R3_IN_R2 permit 20
 match community Q_VIA_R2
 set local-preference 200
route-map R3_IN_R2 permit 30
 match community ISP2
route-map R3_IN_R2 deny 100
route-map R3_IN_CUSTOMER deny 10
 match ip address prefix-list PRIVATE
route-map R3_IN_CUSTOMER permit 100
route-map R3_OUT_CORE deny 10
 match ip address prefix-list PRIVATE
route-map R3_OUT_CORE permit 100
''',
}
ATTACH = {
('r1','isp1'): ('R1_IN_ISP1','R1_OUT_ISP1'),
('r1','r2'): ('R1_IN_R2','R1_OUT_R2'),
('r1','r3'): (None,'R1_OUT_R3'),
('r2','r1'): ('R2_IN_R1','R2_OUT_R1'),
('r2','isp2'): ('R2_IN_ISP2','R2_OUT_ISP2'),
('r3','r1'): ('R3_IN_R1','R3_OUT_CORE'),
('r3','r2'): ('R3_IN_R2','R3_OUT_CORE'),
('r3','customer'): ('R3_IN_CUSTOMER',None),
}
ORIGINS = {'isp1':[P,Q], 'isp2':[S], 'customer':[PRIVATE,'192.168.129.0/24']}


def write_json(path, value):
    path.write_text(json.dumps(value, indent=2, ensure_ascii=False) + '\n')


def baseline():
    result = {}
    for index, (node, asn) in enumerate(ASNS.items(), 1):
        lines = ['! Starloom: normalized user-study-derived fixture', 'version 15.2',
                 f'hostname {node}', 'ip routing', '!']
        neighbors = []
        for a, ia, b, ib in LINKS:
            if node not in (a,b): continue
            ip, peer, remote = (ia,b,ib) if node == a else (ib,a,ia)
            lines += [f'interface GigabitEthernet0/{len(neighbors)}',
                      f' ip address {ip} 255.255.255.252', ' no shutdown', '!']
            neighbors.append((peer,remote))
        lines += [f'router bgp {asn}', f' bgp router-id 10.255.0.{index}',
                  ' no bgp default ipv4-unicast']
        for peer, remote in neighbors:
            lines += [f' neighbor {remote} remote-as {ASNS[peer]}']
        lines += [' address-family ipv4']
        for prefix in ORIGINS.get(node,[]):
            lines += [f'  network {prefix.split("/")[0]} mask 255.255.255.0']
        for peer,remote in neighbors:
            lines += [f'  neighbor {remote} activate', f'  neighbor {remote} send-community both']
            inbound,outbound = ATTACH.get((node,peer),(None,None))
            if inbound: lines += [f'  neighbor {remote} route-map {inbound} in']
            if outbound: lines += [f'  neighbor {remote} route-map {outbound} out']
        lines += [' exit-address-family','!']
        for prefix in ORIGINS.get(node,[]):
            lines += [f'ip route {prefix.split("/")[0]} 255.255.255.0 Null0']
        lines += [POLICIES.get(node,'').strip(), '!', 'end', '']
        result[node] = '\n'.join(lines)
    return result


def intent(identifier, node, prefix=None, *, present=True, next_hop=None, peer=None):
    row = {'id': identifier, 'node': node, 'kind':'session' if peer else 'main_rib',
           'present':present}
    if prefix: row['prefix'] = prefix
    if next_hop: row['next_hop'] = next_hop
    if peer: row['peer'] = peer
    return row


def mutation(node, old, new, reason):
    return {'node':node, 'old':old, 'new':new, 'reason':reason}


def definitions():
    tag = mutation('r1',' set community 400:110 additive\n',
                   ' set community 400:111 additive\n','Wrong producer tag breaks downstream consumers')
    cl = mutation('r3','P_DIRECT permit 400:110','P_DIRECT permit 400:112',
                  'Independent consumer mismatch; restoring producer alone cannot restore direct-path intent')
    leak = mutation('r3','ip prefix-list PRIVATE seq 5',
                    'ip prefix-list PRIVATE seq 1 deny 192.168.128.0/24\nip prefix-list PRIVATE seq 5',
                    'First-match deny makes shared predicate false at import and both export attachments')
    wire = mutation('r2','  neighbor 192.18.2.2 send-community both\n','',
                    'Wire removes communities needed by downstream matching')
    qcl = mutation('r3','Q_VIA_R2 permit 100:220','Q_VIA_R2 permit 100:221',
                   'Independent shared boundary mismatch')
    peer = mutation('r1',' neighbor 192.18.1.2 remote-as 200\n','',
                    'Missing eBGP peer declaration; all address-family lines removed together')
    origin = mutation('isp1','  network 192.0.2.0 mask 255.255.255.0\n','',
                      'Missing network origination while backing route remains')
    backing = mutation('isp1','ip route 192.0.2.0 255.255.255.0 Null0\n','',
                       'network statement remains but its exact backing route is absent')
    lp = mutation('r3','match community P_DIRECT\n set local-preference 200',
                  'match community P_DIRECT\n set local-preference 50','Wrong winner despite route availability')
    p = intent('p_direct','r3',P,next_hop='192.18.1.5')
    q = intent('q_via_r2','r3',Q,next_hop='192.18.2.1')
    keep = [intent('customer_q','customer',Q), intent('customer_s','customer',S),
            intent('no_transit_p','isp2',P,present=False),
            intent('no_private_129','r1','192.168.129.0/24',present=False)]
    cases = [
        ('01_two_object_barriers',[tag,cl],[p], [q]+keep, 'Tasks 1/3: tag producers and consumers across devices'),
        ('02_shared_filter_leak',[leak],
         [intent('private_filtered_r3','r3',PRIVATE,present=False),
          intent('private_filtered_r2','r2',PRIVATE,present=False)], [p,q]+keep,
         'Tasks 2/4: ordered prefix list, shared predicate, negative intent'),
        ('03_wire_and_consumer',[wire,qcl],[q],[p]+keep,
         'Tasks 1/3: community propagation and independent downstream mismatch'),
        ('04_missing_peer',[peer],[intent('r1_r2_session','r1',peer='r2'),
          intent('r2_p_direct','r2',P,next_hop='192.18.1.1')], [p]+keep,
         'Six-device topology: physical adjacency is present but one peer definition is absent'),
        ('05_missing_origination',[origin],[intent('customer_p','customer',P)], [q]+keep,
         'Provider origins from all four study tasks'),
        ('06_missing_backing_route',[backing],[intent('customer_p','customer',P)], [q]+keep,
         'Study provider network statements backed by static Null0 routes'),
        ('07_wrong_best_path',[lp],[p],[q]+keep,
         'Task 1 selection motif, deliberately single-path rather than an ECMP claim'),
        ('08_combined_structural_policy',[peer,origin,leak],
         [intent('r1_r2_session','r1',peer='r2'),intent('customer_p','customer',P),
          intent('private_filtered_r3','r3',PRIVATE,present=False)],keep,
         'Combined absence, origination and shared-filter faults; alternate paths remain'),
    ]
    return cases


def apply_fault(configs, fault):
    node, old, new = fault['node'], fault['old'], fault['new']
    if configs[node].count(old) != 1:
        raise ValueError(f'Mutation is not unique: {node}: {old!r}')
    configs[node] = configs[node].replace(old,new)
    if 'peer declaration' in fault['reason']:
        configs[node] = ''.join(line for line in configs[node].splitlines(True)
                                if 'neighbor 192.18.1.2 ' not in line)


def write_configs(path, configs):
    path.mkdir(parents=True)
    for node,text in configs.items(): (path / f'{node}.cfg').write_text(text)


def generate(output):
    output.mkdir(parents=True,exist_ok=False)
    reference = baseline()
    write_configs(output/'reference/configs',reference)
    write_json(output/'topology.json',{'scope':'IPv4, default VRF, directly connected eBGP only',
        'asns':ASNS,'links':[{'a':a,'a_ip':ia,'b':b,'b_ip':ib} for a,ia,b,ib in LINKS],
        'origins':ORIGINS,'note':'Static Null0 routes are origin prerequisites; no static path-repair search is implemented.'})
    for name,faults,targets,protect,source in definitions():
        case = output/name
        faulty = copy.deepcopy(reference)
        for fault in faults: apply_fault(faulty,fault)
        write_configs(case/'faulty/configs',faulty)
        write_json(case/'intents.json',{'schema_version':1,'targets':targets,'protect':protect,
            'semantics':'Exact-prefix main-RIB presence/absence and selected next-hop sets; session adjacency. Not packet reachability.',
            'environment':'All six modeled devices; no external route injection; interfaces up; one concrete scenario.'})
        write_json(case/'oracle.json',{'evaluation_only':True,'reference':'../reference/configs',
            'inspiration':source,'faults':faults,'expected_faulty_target_failures':[r['id'] for r in targets],
            'reference_is_one_witness_not_required_patch':True})
        delta=[]
        for node in reference:
            delta.extend(difflib.unified_diff(reference[node].splitlines(True),faulty[node].splitlines(True),
                                            fromfile=f'reference/{node}.cfg',tofile=f'faulty/{node}.cfg'))
        (case/'injected.diff').write_text(''.join(delta))
    files={str(p.relative_to(output)):hashlib.sha256(p.read_bytes()).hexdigest()
           for p in sorted(output.rglob('*')) if p.is_file()}
    write_json(output/'manifest.json',{'generator_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'files':files,'fixture_count':len(definitions()),
        'adaptation':'Retains study roles, ASNs, link addressing, prefix and policy motifs; removes add-path/dampening/ECMP and unrelated boilerplate. New fixtures, not unchanged study cases.'})


if __name__ == '__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output',type=Path,default=LAB/'cases')
    args=parser.parse_args()
    generate(args.output)
    print(args.output)
