#!/usr/bin/env python3
"""Run concrete simulation and evaluate explicit lab intents; no repair search.

suite is an evaluator and may read reference/oracle inputs. simulate accepts only
a candidate configuration directory and intents and does not read those oracles.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess
import time
from runtime import LAB, classpath


def dump(path, value):
    path.write_text(json.dumps(value,indent=2,ensure_ascii=False)+'\n')


def evaluate(snapshot, spec):
    rows=[]
    for role in ('targets','protect'):
        for intent in spec[role]:
            if intent['kind']=='session':
                forward=any(s['source']==intent['node'] and s['target']==intent['peer'] and s['ebgp']
                            for s in snapshot['sessions'])
                reverse=any(s['source']==intent['peer'] and s['target']==intent['node'] and s['ebgp']
                            for s in snapshot['sessions'])
                observed=forward and reverse
                passed=observed==intent['present']
            elif intent['kind']=='main_rib':
                routes=[r for r in snapshot['main_ribs'][intent['node']+'/default']
                        if r['prefix']==intent['prefix']]
                observed={'present':bool(routes),'next_hops':sorted({r['next_hop_ip'] for r in routes})}
                passed=bool(routes)==intent['present']
                if 'next_hop' in intent:
                    passed=passed and observed['next_hops']==[intent['next_hop']]
            else:
                raise ValueError(f'Unsupported intent kind: {intent["kind"]}')
            rows.append({'id':intent['id'],'role':role,'passed':passed,'observed':observed})
    return {'all_passed':all(r['passed'] for r in rows),'intents':rows}


def simulate(configs, output, runtime, cp, timeout):
    output.mkdir(parents=True,exist_ok=False)
    options=['-Dstarloom.trace.limit='+os.environ.get('STARLOOM_TRACE_LIMIT','512')]
    if os.environ.get('STARLOOM_TRACE_PREFIX'):
        options.append('-Dstarloom.trace.prefix='+os.environ['STARLOOM_TRACE_PREFIX'])
    if os.environ.get('STARLOOM_FLOW_REQUESTS'):
        options.append('-Dstarloom.flow.requests='+os.environ['STARLOOM_FLOW_REQUESTS'])
    command=['java','-Xmx2g',*options,'-cp',cp,'org.batfish.starloom.SimulationProbe',
             str(configs.resolve()),str((output/'snapshot.json').resolve())]
    started=time.monotonic()
    with (output/'engine.log').open('w') as log:
        try:
            result=subprocess.run(command,stdout=log,stderr=subprocess.STDOUT,timeout=timeout)
        except subprocess.TimeoutExpired:
            dump(output/'status.json',{'status':'UNKNOWN','reason':'simulation timeout','seconds':time.monotonic()-started})
            raise RuntimeError(f'Simulation timed out: {output}')
    elapsed=time.monotonic()-started
    if result.returncode:
        dump(output/'status.json',{'status':'ERROR','returncode':result.returncode,'seconds':elapsed})
        raise RuntimeError(f'Simulation failed; inspect {output / "engine.log"}')
    snapshot=json.loads((output/'snapshot.json').read_text())
    if any(not s['ebgp'] for s in snapshot['sessions']):
        raise ValueError('Fixture contains a non-eBGP established session')
    if not snapshot['parse_status'] or any(s!='PASSED' for s in snapshot['parse_status'].values()):
        raise ValueError(f'Non-clean parse: {snapshot["parse_status"]}')
    if any(snapshot['undefined_references'].values()):
        raise ValueError(f'Undefined configuration references: {output}')
    snapshot['process_wall_seconds']=elapsed
    dump(output/'provenance.json',{
        'configs_sha256':{p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(configs.glob('*.cfg'))},
        'runtime_sha256':hashlib.sha256((runtime/'runtime.json').read_bytes()).hexdigest(),
        'probe_sha256':hashlib.sha256((LAB/'java/SimulationProbe.java').read_bytes()).hexdigest(),
        'process_wall_seconds':elapsed,'timeout_seconds':timeout,
        'observer_options':options,
        'phase':'fresh full-snapshot native concrete simulation, not incremental configuration repair'})
    return snapshot


def suite(args, cp):
    args.output.mkdir(parents=True,exist_ok=False)
    manifest=json.loads((args.cases/'manifest.json').read_text())
    for name,sha in manifest['files'].items():
        if hashlib.sha256((args.cases/name).read_bytes()).hexdigest()!=sha:
            raise ValueError(f'Fixture changed: {name}; regenerate to a new directory')
    reference=simulate(args.cases/'reference/configs',args.output/'reference',args.runtime,cp,args.timeout)
    results=[]
    for case in sorted(args.cases.glob('[0-9][0-9]_*')):
        spec=json.loads((case/'intents.json').read_text())
        oracle=json.loads((case/'oracle.json').read_text())
        correct=evaluate(reference,spec)
        faulty=simulate(case/'faulty/configs',args.output/case.name,args.runtime,cp,args.timeout)
        measured=evaluate(faulty,spec)
        failures={r['id'] for r in measured['intents'] if r['role']=='targets' and not r['passed']}
        protections=all(r['passed'] for r in measured['intents'] if r['role']=='protect')
        valid=correct['all_passed'] and protections and failures==set(oracle['expected_faulty_target_failures'])
        record={'case':case.name,'fixture_validated':valid,'reference':correct,'faulty':measured,
                'faulty_target_failures':sorted(failures),'protected_intents_preserved':protections,
                'simulation_seconds':faulty['simulation_seconds'],
                'process_wall_seconds':faulty['process_wall_seconds'],
                'dependent_iterations':faulty['iterations']['dependentRoutesIterations']}
        dump(args.output/case.name/'evaluation.json',record)
        results.append(record)
        print(case.name, 'PASS' if valid else 'FAIL', sorted(failures),flush=True)
    report={'scope':'Controlled fixtures, one concrete environment; no repair algorithm or scalability claim',
            'all_fixtures_validated':all(r['fixture_validated'] for r in results),'cases':results}
    dump(args.output/'suite.json',report)
    if not report['all_fixtures_validated']: raise SystemExit(1)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('mode',choices=['suite','simulate'])
    p.add_argument('--output',type=Path,required=True)
    p.add_argument('--runtime',type=Path,default=LAB/'.runtime')
    p.add_argument('--timeout',type=int,default=120)
    p.add_argument('--cases',type=Path,default=LAB/'cases')
    p.add_argument('--configs',type=Path)
    p.add_argument('--intents',type=Path)
    args=p.parse_args()
    cp=classpath(args.runtime.resolve())
    if args.mode=='suite': suite(args,cp)
    else:
        if not args.configs: p.error('simulate requires --configs')
        result=simulate(args.configs,args.output,args.runtime,cp,args.timeout)
        if args.intents:
            evaluation=evaluate(result,json.loads(args.intents.read_text()))
            dump(args.output/'evaluation.json',evaluation)
            print(json.dumps(evaluation,ensure_ascii=False))
            if not evaluation['all_passed']: raise SystemExit(1)


if __name__=='__main__': main()
