#!/usr/bin/env python3
"""Native simulation controls for topology depth/density; not repair-search benchmarks."""
import argparse
import ipaddress
import json
from pathlib import Path
from generate import write_configs, write_json, intent
from run import simulate, evaluate
from runtime import LAB, classpath


def topology(shape, size):
    if size < 4: raise ValueError('Use at least four devices')
    if shape == 'chain': return [(i,i+1) for i in range(size-1)]
    if shape == 'ring': return [(i,i+1) for i in range(size-1)] + [(0,size-1)]
    if shape == 'mesh': return [(i,j) for i in range(size) for j in range(i+1,size)]
    if shape == 'diamonds':
        # Each complete three-node extension splits at a hub and rejoins at the next.
        edges=[]; hub=0
        while hub+3<size:
            edges += [(hub,hub+1),(hub,hub+2),(hub+1,hub+3),(hub+2,hub+3)]
            hub+=3
        edges += [(i,i+1) for i in range(hub,size-1)]
        return edges
    raise ValueError(shape)


def fixture(shape, size, prefixes):
    if not 2 <= prefixes <= 256: raise ValueError('Use 2..256 prefixes')
    edges=topology(shape,size)
    interfaces={i:[] for i in range(size)}
    for index,(a,b) in enumerate(edges):
        base=int(ipaddress.IPv4Address('10.64.0.0'))+4*index
        ia,ib=str(ipaddress.IPv4Address(base+1)),str(ipaddress.IPv4Address(base+2))
        interfaces[a].append((ia,b,ib));interfaces[b].append((ib,a,ia))
    configs={}
    for i in range(size):
        lines=['version 15.2',f'hostname n{i:03d}','ip routing','!']
        for j,(ip,peer,remote) in enumerate(interfaces[i]):
            lines += [f'interface GigabitEthernet0/{j}',f' ip address {ip} 255.255.255.252',' no shutdown','!']
        lines += [f'router bgp {64512+i}',f' bgp router-id {ipaddress.IPv4Address(0x0aff0001+i)}']
        for ip,peer,remote in interfaces[i]:
            lines += [f' neighbor {remote} remote-as {64512+peer}',
                      f' neighbor {remote} send-community both',
                      f' neighbor {remote} route-map TRANSIT_EXPORT out']
        if i==0:
            for p in range(prefixes): lines += [f' network 198.18.{p}.0 mask 255.255.255.0']
        lines+=['!','ip prefix-list ORIGIN_SPACE seq 5 permit 198.18.0.0/16 ge 24 le 24',
                'route-map TRANSIT_EXPORT permit 10',' match ip address prefix-list ORIGIN_SPACE',
                ' set community 65000:42 additive','route-map TRANSIT_EXPORT deny 100','!']
        if i==0:
            for p in range(prefixes): lines += [f'ip route 198.18.{p}.0 255.255.255.0 Null0']
        configs[f'n{i:03d}']='\n'.join(lines+['end',''])
    return configs,edges


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--shape',choices=['chain','ring','diamonds','mesh'],required=True)
    p.add_argument('--sizes',type=int,nargs='+',required=True)
    p.add_argument('--prefixes',type=int,default=2)
    p.add_argument('--output',type=Path,required=True)
    p.add_argument('--runtime',type=Path,default=LAB/'.runtime')
    p.add_argument('--timeout',type=int,default=180)
    args=p.parse_args();args.output.mkdir(parents=True,exist_ok=False)
    cp=classpath(args.runtime.resolve());results=[]
    for size in args.sizes:
        if size>1024: raise ValueError('Initial generator supports up to 1024 devices')
        configs,edges=fixture(args.shape,size,args.prefixes)
        root=args.output/f'n{size:04d}';write_configs(root/'reference/configs',configs)
        spec={'targets':[intent(f'p_at_{i}',f'n{i:03d}','198.18.0.0/24') for i in range(1,size)],
              'protect':[intent(f'q{p}_at_{i}',f'n{i:03d}',f'198.18.{p}.0/24')
                         for p in range(1,args.prefixes) for i in range(1,size)]}
        write_json(root/'intents.json',spec)
        # A controlled absent-origin fault; comparing fresh simulations does not test incremental withdrawal.
        configs['n000']=configs['n000'].replace(' network 198.18.0.0 mask 255.255.255.0\n','')
        write_configs(root/'faulty/configs',configs)
        row={'shape':args.shape,'devices':size,'physical_links':len(edges),'prefixes':args.prefixes,
             'message_count_scope':'See per-state message_observation counters','repair_candidates':None,
             'scope':'Fresh full-snapshot simulation baseline; no repair search and no incremental config update'}
        for state in ['reference','faulty']:
            snapshot=simulate(root/state/'configs',root/(state+'-simulation'),args.runtime,cp,args.timeout)
            verdict=evaluate(snapshot,spec)
            row[state]={'simulation_seconds':snapshot['simulation_seconds'],
                        'parse_seconds':snapshot['parse_seconds'],
                        'process_wall_seconds':snapshot['process_wall_seconds'],
                        'dependent_iterations':snapshot['iterations']['dependentRoutesIterations'],
                        'main_rib_route_count':sum(len(x) for x in snapshot['main_ribs'].values()),
                        'sessions':len(snapshot['sessions']),
                        'message_observation':{k:v for k,v in snapshot.get('route_message_observation',{}).items()
                                               if k!='samples'},
                        'target_failures':sum(not x['passed'] for x in verdict['intents'] if x['role']=='targets'),
                        'protected_pass':all(x['passed'] for x in verdict['intents'] if x['role']=='protect')}
            write_json(root/(state+'-simulation')/'evaluation.json',verdict)
        row['validated']=(row['reference']['target_failures']==0 and row['reference']['protected_pass']
                          and row['faulty']['target_failures']==size-1 and row['faulty']['protected_pass']
                          and row['reference']['sessions']==2*len(edges)
                          and row['faulty']['sessions']==2*len(edges))
        results.append(row);write_json(args.output/'scale.json',results)
        print(args.shape,size,'PASS' if row['validated'] else 'FAIL',flush=True)
        if not row['validated']: raise SystemExit(1)


if __name__=='__main__':main()
