#!/usr/bin/env python3
"""Native differential controls for IOS adaptation, ECMP and AS prepend envelopes."""
import argparse
import json
import os
from pathlib import Path

from device_boundary import BoundaryStore
from generate import write_configs, write_json
from ios_adapter import connected_origins, parse_ios
from message_flow import MessageFlow, compare_native
from object_implementation import realize
from run import simulate
from runtime import LAB, classpath


def controls():
    original={p.stem:p.read_text() for p in (LAB/'fixtures/userstudy_task1/original/configs').glob('*.cfg')}
    yield 'raw-original',original
    base,_=connected_origins(original)
    yield 'connected-baseline',base
    flow=MessageFlow(base,parser=parse_ios,symbolic_prefixes=True).propagate()
    cell=next(k for k,c in flow.cells.items() if c['device']=='r3' and c['kind']=='prefix-list'
              and c['name']=='private_ips' and c['input']=='192.168.129.0/24')
    yield 'exact-prefix-override',realize(flow,{cell:True})[0]
    changed=dict(base)
    changed['r3']=changed['r3'].replace('set as-path prepend 200','set as-path prepend 200 200')
    yield 'import-prepend-withdraws-ecmp',changed
    for label,asns in [('export-prepend','65001 65002'),('export-receiver-as-loop','600')]:
        changed=dict(base)
        changed['r3']=changed['r3'].replace('  neighbor as600 send-community both',
            '  neighbor as600 send-community both\n  neighbor as600 route-map CONTROL_OUT out')
        changed['r3'] += f'\nroute-map CONTROL_OUT permit 10\n set as-path prepend {asns}\n!\n'
        yield label,changed
    changed=dict(base)
    changed['r2']=changed['r2'].replace(' set community 200:100\n',' set community 200:100 additive\n')
    yield 'additive-community-correlation',changed


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--output',type=Path,required=True)
    p.add_argument('--runtime',type=Path,default=LAB/'.runtime/task1')
    args=p.parse_args();args.output.mkdir(parents=True,exist_ok=False)
    os.environ.pop('STARLOOM_FLOW_REQUESTS',None)
    cp=classpath(args.runtime.resolve());store=BoundaryStore();reports=[]
    for name,configs in controls():
        path=args.output/name
        write_configs(path/'configs',configs)
        flow=MessageFlow(configs,parser=parse_ios,symbolic_prefixes=True,symbolic_dispositions=True,boundary_store=store).propagate()
        cold=MessageFlow(configs,parser=parse_ios,symbolic_prefixes=True,symbolic_dispositions=True).propagate()
        assert flow.concrete()==cold.concrete()
        native=simulate(path/'configs',path/'native',args.runtime,cp,120)
        compare_native(flow,native)
        observed=flow.concrete()
        if name=='exact-prefix-override': assert not observed['r3','192.168.129.0/24']
        if name=='import-prepend-withdraws-ecmp': assert len(observed['r3','203.0.113.0/24'])==1
        if name=='export-prepend':
            assert all(r.as_path[:3]==(300,65001,65002) for r in observed['customer','203.0.113.0/24'])
        if name=='export-receiver-as-loop': assert not observed['customer','203.0.113.0/24']
        reports.append(dict(case=name,status='MATCHED_NATIVE',node_prefix_pairs=len(flow.selected),
                            warm_native_assignment_matches_cold=True,boundary_cache=store.stats(),
                            native_process_seconds=native['process_wall_seconds']))
        write_json(args.output/'summary.json',reports)
        print(name,'MATCHED_NATIVE',flush=True)


if __name__=='__main__':main()
