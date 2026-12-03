#!/usr/bin/env python3
"""Independently check the SMT exported by ConfigurationObjectEncodingTest."""
import argparse
from hashlib import sha256
import json
from pathlib import Path

import z3


def walk(expression):
    yield expression
    for child in expression.children():
        yield from walk(child)


def scalar_variables(expression):
    return {
        node.sexpr()
        for node in walk(expression)
        if z3.is_const(node) and node.decl().kind() == z3.Z3_OP_UNINTERPRETED
    }


def check_artifacts(directory, timeout_ms=30000):
    checks = {}
    hashes = {}

    def check(name, formula, expected):
        solver = z3.Solver()
        solver.set(timeout=timeout_ms)
        solver.add(formula)
        result = solver.check()
        if result != expected:
            raise AssertionError((name, str(result), solver.reason_unknown()))
        checks[name] = str(result)

    for kind in ("prefix_list", "community_list", "route_map"):
        case = directory / kind

        def parse(name):
            data = (case / name).read_bytes()
            hashes[f"{kind}/{name}"] = sha256(data).hexdigest()
            return z3.And(*z3.parse_smt2_string(data.decode()))

        original = parse("original_encoding.smt2")
        closed = parse("closed_encoding.smt2")
        check(f"{kind}/original", original, z3.sat)
        check(f"{kind}/closed", closed, z3.sat)
        check(f"{kind}/counterexample", parse("counterexample.smt2"), z3.unsat)

        # Each fixture exposes exactly one application. Native substitution is an
        # explicit witness for extending ANY original scalar state to this function.
        definitions = []
        applications = set()
        for node in walk(closed):
            if z3.is_app(node) and node.num_args() and node.decl().kind() == z3.Z3_OP_UNINTERPRETED:
                applications.add(node.sexpr())
            if z3.is_implies(node) and z3.is_eq(node.arg(1)):
                left, right = node.arg(1).children()
                if (z3.is_app(left) and left.num_args()
                        and left.decl().kind() == z3.Z3_OP_UNINTERPRETED
                        and str(left.decl().name()).startswith("Function_")):
                    definitions.append((node, left, right))
        if len(definitions) != 1 or len(applications) != 1:
            raise AssertionError(f"Expected one native-bound function application in {kind}")
        binding, application, native_result = definitions[0]
        substituted = z3.substitute(closed, (application, native_result))
        without_binding = z3.substitute(closed, (binding, z3.BoolVal(True)))
        check(f"{kind}/native_definition_elimination",
              z3.Xor(substituted, without_binding), z3.unsat)
        added = scalar_variables(closed) - scalar_variables(original)
        if added:
            raise AssertionError((kind, "Unexpected scalar variables", sorted(added)))
        checks[f"{kind}/new_scalar_variables"] = 0
        checks[f"{kind}/function"] = str(application.decl().name())
    return {
        "scope": "Native interface fixtures only; no open repair or contract extraction claimed",
        "z3_version": z3.get_version_string(),
        "checks": checks,
        "source_sha256": hashes,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("artifacts", type=Path, help="Extracted object_interfaces directory")
    parser.add_argument("--report", type=Path, help="Optional generated JSON report (do not commit)")
    args = parser.parse_args()
    report = check_artifacts(args.artifacts)
    if args.report:
        args.report.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({k: v for k, v in report.items() if k != "source_sha256"}, indent=2))


if __name__ == "__main__":
    main()
