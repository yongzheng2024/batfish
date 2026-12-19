#!/usr/bin/env python3
"""Extract a functional subspec from a Java network export and an explicit query.

The query contains Boolean `environment` and `guarantee` SMT expressions and
`environment_variables` (an independent external context boundary). By default
all repairable objects are open. Optional `modes` must assign a Boolean to each
repairable function. Optional `candidates` maps function names to SMT
bodies using argument0, argument1, ...; no network state may be captured.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import sys
import time

import z3

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from speclens.utils.functional_subspec import (
    eliminate, extract, instantiate, scalars, solve, validate_candidate, walk,
)


from speclens.utils.native_objects import NativeObjects, is_macro_schema


class Problem:
    def __init__(self, network, metadata):
        self.source = network
        self.metadata = metadata
        if metadata.get('schemaVersion') not in (1, 2):
            raise ValueError('Unsupported semantic interface schema')
        self.base = z3.And(*z3.parse_smt2_string(network))
        declarations = {str(n.decl().name()): n.decl() for n in walk(self.base)
                        if z3.is_app(n) and n.num_args()
                        and n.decl().kind() == z3.Z3_OP_UNINTERPRETED}
        self.objects = {o['function']: o for o in metadata['objects']}
        macro_mode = is_macro_schema(self.objects)
        if macro_mode:
            repairable_names = {name for name, o in self.objects.items() if o.get('repairable', False)}
            if not (set(declarations) <= set(self.objects) and repairable_names <= set(declarations)):
                raise ValueError('Network functions and semantic metadata disagree')
        elif set(declarations) != set(self.objects):
            raise ValueError('Network functions and semantic metadata disagree')
        self.functions = declarations
        for name, function in declarations.items():
            obj = self.objects[name]
            if ([s.sexpr() for s in (function.domain(i) for i in range(function.arity()))]
                    != obj['domain'] or function.range().sexpr() != obj['range']):
                raise ValueError('Function schema mismatch: ' + name)
        self.native_objects = (NativeObjects(self.base, self.objects, self.functions, self.expression, metadata.get('configurationConstants', ()))
                               if metadata['schemaVersion'] == 2 else None)

    def expression(self, text):
        return z3.parse_smt2_string(self.source + '\n(assert (= ' + text + ' ' + text + '))')[-1].arg(0)

    def repair_modes(self, enabled):
        return {name: enabled for name, obj in self.objects.items()
                if self.native_objects is None or obj.get('repairable', False)}

    def query_modes(self, query):
        return query['modes'] if 'modes' in query else self.repair_modes(True)

    def normalize(self, formula, query):
        return (self.native_objects.normalize(formula, self.query_modes(query))
                if self.native_objects is not None else formula)

    def modes(self, query):
        modes = self.query_modes(query)
        if self.native_objects is not None:
            return self.native_objects.network_for(modes)
        if set(modes) != set(self.objects) or any(type(v) is not bool for v in modes.values()):
            raise ValueError('Explicit Boolean mode required for every selected object')
        return z3.simplify(z3.substitute(self.base, *[
            (self.expression(self.objects[name]['enabled']), z3.BoolVal(value))
            for name, value in modes.items()]))

    def external_context(self, descriptions):
        allowed = set(self.metadata['externalContext'])
        variables = set()
        for text in descriptions:
            if text not in allowed:
                raise ValueError('Environment coordinate is not an external compiler input: ' + text)
            variable = self.expression(text)
            if not z3.is_const(variable) or variable.decl().kind() != z3.Z3_OP_UNINTERPRETED:
                raise ValueError('External context coordinate is not a scalar variable')
            variables.add(variable)
        return variables

    def candidates(self, descriptions):
        candidates = {}
        for name, body in descriptions.items():
            function = self.functions[name]
            args = [z3.Const('argument' + str(i), function.domain(i)) for i in range(function.arity())]
            # Lexically bound formals avoid collisions with evolving native variable names.
            # Reverse binder order gives argument0 de Bruijn index 0, as substitute_funs expects.
            formals = ' '.join('(' + arg.sexpr() + ' ' + arg.sort().sexpr() + ')' for arg in reversed(args))
            equality = '(= ' + function(*args).sexpr() + ' ' + body + ')'
            parsed = z3.parse_smt2_string(self.source + '\n(assert (forall (' + formals + ') ' + equality + '))')[-1]
            candidates[function] = parsed.body().arg(1)
        return candidates


def alpha_equal(left, right):
    """Structural equality modulo bound variable names (indices/sorts still exact)."""
    if z3.eq(left, right):
        return True
    if z3.is_quantifier(left) and z3.is_quantifier(right):
        return (left.is_forall() == right.is_forall() and left.is_exists() == right.is_exists()
                and left.num_vars() == right.num_vars()
                and all(left.var_sort(i) == right.var_sort(i) for i in range(left.num_vars()))
                and alpha_equal(left.body(), right.body()))
    return (z3.is_app(left) and z3.is_app(right) and left.decl() == right.decl()
            and left.num_args() == right.num_args()
            and all(alpha_equal(a, b) for a, b in zip(left.children(), right.children())))


def save_smt(path, formula):
    solver = z3.Solver(); solver.add(formula)
    text = solver.sexpr() + "\n(check-sat)\n"
    # Parsing is part of the output gate, including datatype declarations.
    reread = z3.And(*z3.parse_smt2_string(text))
    difference = z3.Xor(formula, reread)
    # Identical ASTs need no quantified solver search; serialized binders may be renamed.
    if alpha_equal(z3.simplify(formula), z3.simplify(reread)):
        path.write_text(text)
        return
    if any(z3.is_quantifier(n) for n in walk(difference)):
        difference = eliminate(difference)
    if solve(difference) != z3.unsat:
        raise AssertionError('SMT serialization changed a result')
    path.write_text(text)


def save_raw_diagnostic(path, formula):
    """Write diagnostic quantified raw_projected.smt2 without invoking general QE on roundtrip."""
    solver = z3.Solver(); solver.add(formula)
    text = solver.sexpr() + "\n(check-sat)\n"
    reread = z3.And(*z3.parse_smt2_string(text))
    if alpha_equal(formula, reread) or alpha_equal(z3.simplify(formula), z3.simplify(reread)):
        status = 'alpha_equal'
    else:
        status = 'unchecked'
    path.write_text(text)
    return status


def run(network_path, interface_path, query_path, output, timeout_ms=30000, *, emit_raw=True):
    if output.exists():
        raise ValueError('Choose a new output directory')
    started = time.monotonic()
    metadata = json.loads(interface_path.read_text())
    query = json.loads(query_path.read_text())
    problem = Problem(network_path.read_text(), metadata)
    # Save the effective choices so a replay is independent of the default.
    query['modes'] = problem.query_modes(query)
    base = problem.modes(query)
    environment = problem.expression(query['environment'])
    guarantee = problem.normalize(problem.expression(query['guarantee']), query)
    external = problem.external_context(query['environment_variables'])
    if not scalars(environment) <= external:
        raise ValueError('Environment depends on undeclared or internal state')
    if not z3.is_bool(environment) or not z3.is_bool(guarantee):
        raise ValueError('Environment and guarantee must be Boolean')
    if any(z3.is_app(n) and n.num_args() and n.decl().kind() == z3.Z3_OP_UNINTERPRETED for n in walk(environment)):
        raise ValueError('Environment must not depend on a repair function')
    functions = [problem.functions[name] for name, enabled in query['modes'].items() if enabled]
    extraction_started = time.monotonic()
    contract = extract(z3.And(base, environment), guarantee, functions, external, timeout_ms)
    extraction_seconds = time.monotonic() - extraction_started
    report = {
        'scope': 'conservative pointwise contract; one candidate across all covered E is checked separately',
        'z3_version': z3.get_version_string(),
        'source_sha256': {str(p): sha256(p.read_bytes()).hexdigest() for p in (network_path, interface_path, query_path)},
        'functions': metadata['objects'],
        'native_definition_elimination': (
            'quantifier-free Active_*/Native_* macro folding verified'
            if problem.native_objects is not None and problem.native_objects.is_macro
            else ('total acyclic interpretation witnesses verified'
                  if problem.native_objects is not None else 'not applicable')
        ),
        'applications': len(contract.adapter.applications),
        'hidden_scalars': len(contract.hidden),
        'extraction_seconds': extraction_seconds,
        'contract_status': str(solve(contract.functional, timeout_ms)),
        'lowering_forward_correspondence': 'unsat',
        'lowering_reverse_correspondence': 'unsat',
        'projection_compaction_certificate': 'positive projection with no bad completion' if contract.positive_projection_certified else 'raw/compact XOR is unsat',
        'functional_simplification_difference': 'unsat',
    }
    if 'candidates' in query:
        candidates = problem.candidates(query['candidates'])
        candidate_started = time.monotonic()
        report['candidate'] = validate_candidate(base, environment, guarantee, external, candidates, timeout_ms)
        report['candidate_seconds'] = time.monotonic() - candidate_started
    report['elapsed_seconds'] = time.monotonic() - started
    output.mkdir(parents=True)
    save_smt(output / 'functional_subspec.smt2', contract.functional)
    save_smt(output / 'compact_coordinates.smt2', contract.compact)
    if emit_raw:
        report['raw_projected_roundtrip_equivalence'] = save_raw_diagnostic(
            output / 'raw_projected.smt2', contract.raw
        )
    (output / 'report.json').write_text(json.dumps(report, indent=2) + '\n')
    (output / 'query.json').write_text(json.dumps(query, indent=2) + '\n')
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--network', type=Path, required=True)
    parser.add_argument('--interface', type=Path, required=True)
    parser.add_argument('--query', type=Path, required=True)
    parser.add_argument('--output', type=Path, required=True)
    parser.add_argument('--timeout-ms', type=int, default=30000)
    args = parser.parse_args()
    print(json.dumps(run(args.network, args.interface, args.query, args.output, args.timeout_ms), indent=2))


if __name__ == '__main__':
    main()
