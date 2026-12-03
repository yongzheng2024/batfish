#!/usr/bin/env python3
"""Predeclared interventions, not automatic repair or candidate enumeration.

Tests masked multi-fault effects and a non-reference repair whose RIB attributes
differ from the reference while the same intents hold.
"""
import argparse
import copy
import json
from pathlib import Path
from generate import baseline, definitions, apply_fault, write_configs, write_json
from run import simulate, evaluate
from runtime import LAB, classpath


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--output',type=Path,required=True)
    p.add_argument('--runtime',type=Path,default=LAB/'.runtime')
    p.add_argument('--timeout',type=int,default=120)
    args=p.parse_args();args.output.mkdir(parents=True,exist_ok=False)
    cp=classpath(args.runtime.resolve());results=[]
    for name,faults,targets,protect,_ in definitions():
        if name not in ['01_two_object_barriers','03_wire_and_consumer']:continue
        spec={'targets':targets,'protect':protect}
        for remaining in range(len(faults)):
            configs=baseline();apply_fault(configs,faults[remaining])
            output=args.output/f'{name}-remaining-{remaining}'
            write_configs(output/'configs',configs)
            snap=simulate(output/'configs',output/'simulation',args.runtime,cp,args.timeout)
            verdict=evaluate(snap,spec)
            targets_fail=all(not r['passed'] for r in verdict['intents'] if r['role']=='targets')
            protected=all(r['passed'] for r in verdict['intents'] if r['role']=='protect')
            row={'experiment':output.name,'kind':'one fault restored, other remains',
                 'expected_targets_still_fail':targets_fail,'protected':protected,
                 'validated':targets_fail and protected,'evaluation':verdict}
            write_json(output/'result.json',row);results.append(row)
            print(output.name,row['validated'],flush=True)
    name,faults,targets,protect,_=definitions()[0]
    configs=baseline()
    for fault in faults:apply_fault(configs,fault)
    # Preserve the producer's alternative tag and adapt both downstream consumers.
    configs['r1']=configs['r1'].replace('P_FROM_ISP1 permit 400:110','P_FROM_ISP1 permit 400:111')
    configs['r3']=configs['r3'].replace('P_DIRECT permit 400:112','P_DIRECT permit 400:111')
    output=args.output/'alternative_tag_repair';write_configs(output/'configs',configs)
    snap=simulate(output/'configs',output/'simulation',args.runtime,cp,args.timeout)
    verdict=evaluate(snap,{'targets':targets,'protect':protect})
    route=[r for r in snap['main_ribs']['r3/default'] if r['prefix']=='192.0.2.0/24']
    alternative=bool(route) and all('400:111' in r['communities'] for r in route)
    row={'experiment':'alternative_tag_repair','kind':'manually predeclared implementation, not synthesis',
         'all_intents_pass':verdict['all_passed'],'different_community_from_reference':alternative,
         'validated':verdict['all_passed'] and alternative,'evaluation':verdict}
    write_json(output/'result.json',row);results.append(row)
    write_json(args.output/'counterfactuals.json',results)
    print('alternative_tag_repair',row['validated'],flush=True)
    if not all(r['validated'] for r in results):raise SystemExit(1)


if __name__=='__main__':main()
