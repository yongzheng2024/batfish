#!/usr/bin/env python3
"""Extract object review assertions, including their native configuration bindings.

This preserves selected first-encoding ASTs without simplification. The fragment
is not a complete network or a functional subspecification.
"""
import argparse
import json
from pathlib import Path
import sys

import z3

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from speclens.tools.extract_functional_subspec import Problem
from speclens.utils.functional_subspec import scalars, walk


def select_assertions(assertions, functions, configuration_constants):
    functions = set(functions)
    configuration_constants = set(configuration_constants)
    selected = []
    for assertion in assertions:
        uses_object = any(z3.is_app(node) and node.decl() in functions
                          for node in walk(assertion))
        free = scalars(assertion)
        # Native initialization binds configuration symbols in separate assertions.
        # Object-only extraction must not silently leave those symbols unconstrained.
        binds_configuration = bool(free) and free <= configuration_constants
        if uses_object or binds_configuration:
            selected.append(assertion)
    return selected


def export(network, interface, output):
    if output.exists():
        raise ValueError('Choose a new output file')
    source = network.read_text()
    metadata = json.loads(interface.read_text())
    problem = Problem(source, metadata)
    if metadata['schemaVersion'] != 2:
        raise ValueError('Object review requires schema-2 native definitions')
    configuration = [problem.expression(x) for x in metadata['configurationConstants']]
    selected = select_assertions(z3.parse_smt2_string(source), problem.functions.values(), configuration)
    solver = z3.Solver()
    solver.add(*selected)
    text = solver.sexpr() + '\n(check-sat)\n'
    reread = z3.parse_smt2_string(text)
    # Parsing can rename quantified binders, but the AST must remain alpha-equivalent.
    from speclens.tools.extract_functional_subspec import alpha_equal
    if len(reread) != len(selected) or not all(alpha_equal(a, b) for a, b in zip(selected, reread)):
        raise AssertionError('Serialization changed the selected assertions')
    output.write_text('; First-encoding object definitions, configuration bindings, capabilities and connections.\n'
                      '; No simplifier applied. Other native network constraints are omitted.\n'
                      '; Use the full network.smt2 for network verification and subspec extraction.\n' + text)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('network', type=Path)
    parser.add_argument('interface', type=Path)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    export(args.network, args.interface, args.output)


if __name__ == '__main__':
    main()
