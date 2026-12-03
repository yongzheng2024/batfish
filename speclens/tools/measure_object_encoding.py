#!/usr/bin/env python3
"""Measure native versus closed programmable encodings only after proving equivalence."""
import argparse
import json
from pathlib import Path
import sys
import time

import z3

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from speclens.tools.extract_functional_subspec import Problem
from speclens.utils.functional_subspec import scalars, solve, walk


def describe(directory, problem, query):
    started = time.monotonic()
    status = solve(query)
    elapsed = time.monotonic() - started
    nodes = list(walk(problem.base))
    applications = [n for n in nodes if z3.is_app(n) and n.num_args()
                    and n.decl().kind() == z3.Z3_OP_UNINTERPRETED]
    stack, conjuncts = [problem.base], 0
    while stack:
        term = stack.pop()
        if z3.is_and(term):
            stack.extend(term.children())
        else:
            conjuncts += 1
    return {'bytes': (directory / 'network.smt2').stat().st_size,
            'scalar_variables': len(scalars(problem.base)),
            'function_declarations': len({n.decl() for n in applications}),
            'function_applications': len(applications),
            'top_level_conjuncts': conjuncts, 'unique_ast_nodes': len(nodes),
            'construction_seconds': problem.metadata['encodingConstructionSeconds'],
            'closed_query_seconds': elapsed, 'closed_query_status': str(status)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('native', type=Path)
    parser.add_argument('programmable', type=Path)
    parser.add_argument('report', type=Path)
    args = parser.parse_args()
    if args.report.exists():
        raise ValueError('Choose a new report file')
    problems = [Problem((p / 'network.smt2').read_text(), json.loads((p / 'interface.json').read_text()))
                for p in (args.native, args.programmable)]
    native, opened = problems
    hashes = [json.loads((p / 'input_sha256.json').read_text())['sourceConfigSha256']
              for p in (args.native, args.programmable)]
    if hashes[0] != hashes[1] or native.objects:
        raise ValueError('Compare the same configuration with an ordinary native baseline')
    closed = opened.modes({'modes': {name: False for name in opened.objects}})
    if solve(z3.Xor(native.base, closed)) != z3.unsat:
        raise AssertionError('Not equivalent under aligned native state; do not compare timings')
    result = {'scope': 'One equivalent closed-mode query; single construction/solver samples are not a speedup claim',
              'closed_difference': 'unsat',
              'native': describe(args.native, native, native.base),
              'programmable': describe(args.programmable, opened, closed)}
    args.report.write_text(json.dumps(result, indent=2) + '\n')
    print(json.dumps(result, indent=2))


if __name__ == '__main__':
    main()
