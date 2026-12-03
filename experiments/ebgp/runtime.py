#!/usr/bin/env python3
"""Pin existing compiled Batfish jars locally; compile a small engine/probe overlay.

This bootstrap is explicit, independent of the source workspace after copying, and
does not assert that an arbitrary jar manifest matches a source commit. For fresh
engine builds use the simulation_probe Bazel target and pin its runfiles manifest.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess

LAB = Path(__file__).resolve().parent
ENGINE_SOURCES = [LAB.parents[1] / 'projects/batfish/src/main/java/org/batfish/dataplane/ibdp' / name
                  for name in ['RouteMessageObserver.java', 'BgpRoutingProcess.java']]


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def classpath(runtime):
    record = json.loads((runtime / 'runtime.json').read_text())
    for item in record['jars']:
        path = runtime / item['file']
        if digest(path) != item['sha256']:
            raise ValueError(f'Runtime jar changed: {path}')
    source = LAB / 'java/SimulationProbe.java'
    if digest(source) != record['probe_source_sha256']:
        raise ValueError('Probe source changed; recompile using runtime.py --compile')
    for path in ENGINE_SOURCES:
        if digest(path) != record.get('engine_overlay_sources', {}).get(str(path.relative_to(LAB.parents[1]))):
            raise ValueError('Engine overlay changed; recompile using runtime.py --compile')
    for name, sha in record['classes'].items():
        if digest(runtime / name) != sha:
            raise ValueError(f'Probe class changed: {name}')
    return os.pathsep.join([str(runtime / 'classes')] +
                          [str(runtime / i['file']) for i in record['jars']])


def compile_probe(runtime, record):
    classes = runtime / 'classes'
    classes.mkdir(exist_ok=True)
    source = LAB / 'java/SimulationProbe.java'
    cp = os.pathsep.join(str(runtime / i['file']) for i in record['jars'])
    subprocess.run(['javac', '--release', '11', '-cp', cp, '-d', str(classes),
                    *map(str, ENGINE_SOURCES), str(source)], check=True)
    record['probe_source_sha256'] = digest(source)
    record['engine_overlay_sources'] = {str(p.relative_to(LAB.parents[1])): digest(p) for p in ENGINE_SOURCES}
    record['engine_overlay_scope'] = 'Two source classes compiled ahead of pinned jars, not a full source rebuild'
    record['classes'] = {str(p.relative_to(runtime)): digest(p) for p in classes.rglob('*.class')}
    encoded = json.dumps(record, indent=2) + '\n'
    (runtime / 'runtime.json').write_text(encoded)
    archive = runtime / 'manifests'
    archive.mkdir(exist_ok=True)
    (archive / (hashlib.sha256(encoded.encode()).hexdigest()+'.json')).write_text(encoded)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--manifest', type=Path)
    parser.add_argument('--runtime', type=Path, default=LAB / '.runtime')
    parser.add_argument('--compile', action='store_true')
    args = parser.parse_args()
    runtime = args.runtime.resolve()
    if args.compile:
        compile_probe(runtime, json.loads((runtime / 'runtime.json').read_text()))
        return
    if args.manifest is None:
        parser.error('--manifest is required when creating a runtime')
    if runtime.exists():
        parser.error('Choose a fresh runtime directory')
    paths = []
    for line in args.manifest.read_text().splitlines():
        fields = line.split(' ', 1)
        if len(fields) == 2 and fields[1].endswith('.jar'):
            paths.append(Path(fields[1]))
    paths = sorted(set(paths))
    if not paths or any(not p.is_file() for p in paths):
        raise ValueError('Manifest is empty or references missing jars')
    (runtime / 'jars').mkdir(parents=True)
    entries = []
    for i, source in enumerate(paths):
        target = runtime / 'jars' / f'{i:03d}-{source.name}'
        shutil.copy2(source, target)
        entries.append({'file': str(target.relative_to(runtime)), 'sha256': digest(target),
                        'source': str(source)})
    record = {'manifest_sha256': digest(args.manifest), 'manifest_source': str(args.manifest.resolve()),
              'jars': entries, 'engine_provenance': 'Existing compiled artifacts pinned by hash; not a new engine build'}
    # Save provenance even if compilation fails so --compile can retry explicitly.
    (runtime / 'runtime.json').write_text(json.dumps(record, indent=2) + '\n')
    compile_probe(runtime, record)
    print(f'Pinned {len(entries)} jars and compiled concrete simulation probe: {runtime}')


if __name__ == '__main__':
    main()
