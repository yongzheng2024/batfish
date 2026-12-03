#!/usr/bin/env python3
"""Independently check the SMT exported by ConfigurationObjectEncodingTest."""
import argparse
from hashlib import sha256
import json
from pathlib import Path

import z3
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from speclens.tools.extract_functional_subspec import Problem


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
        solver.set(timeout=timeout_ms, macro_finder=True)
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
    # Additional fixtures are generated after compiler integration of selected predicates.
    for kind in ("prefix_list", "community_list", "route_map", "route_map_communities"):
        case = directory / (kind + "_programmable")
        if not case.exists():
            continue
        info = json.loads((case / "interface.json").read_text())
        enabled = z3.Bool(info["enabled"])
        def parse_extra(name):
            data = (case / name).read_bytes()
            hashes[f"{case.name}/{name}"] = sha256(data).hexdigest()
            return z3.And(*z3.parse_smt2_string(data.decode()))
        original = parse_extra("original_encoding.smt2")
        modified = parse_extra("modified_encoding.smt2")
        metadata = json.loads((case / 'semantic_interface.json').read_text())
        problem = Problem((case / 'modified_encoding.smt2').read_text(), metadata)
        closed = problem.modes({'modes': problem.repair_modes(False)})
        check(f"{kind}/closed_native_equivalence", z3.Xor(original, closed), z3.unsat)
        check(f"{kind}/open_repair_witness", parse_extra("open_seed.smt2"), z3.sat)
        check(f"{kind}/closed_repair_counterexample", parse_extra("closed_counterexample.smt2"), z3.unsat)
        if kind == "community_list":
            check(f"{kind}/empty_set_counterexample", parse_extra("empty_counterexample.smt2"), z3.unsat)
        added = scalar_variables(modified) - scalar_variables(original)
        if added != {enabled.sexpr()}:
            raise AssertionError((kind, "Only the object mode may add scalar state", sorted(added)))
        checks[f"{kind}/added_scalars"] = sorted(added)
        for scenario, expected in (("shared", z3.unsat), ("devices", z3.sat)):
            path = directory / (kind + "_" + scenario) / "query.smt2"
            if path.exists():
                data = path.read_bytes()
                hashes[str(path.relative_to(directory))] = sha256(data).hexdigest()
                check(f"{kind}/{scenario}", z3.And(*z3.parse_smt2_string(data.decode())), expected)
    for kind in ("prefix_list", "community_list"):
        for parent in (False, True):
            for child in (False, True):
                path = directory / (kind + "_composition") / f"mode_{str(parent).lower()}_{str(child).lower()}.smt2"
                if path.exists():
                    check(str(path.relative_to(directory)), z3.And(*z3.parse_smt2_file(str(path))),
                          z3.sat if parent or child else z3.unsat)
        path = directory / (kind + "_composition") / "unavailable.smt2"
        if path.exists():
            check(str(path.relative_to(directory)), z3.And(*z3.parse_smt2_file(str(path))), z3.unsat)
    mixed = directory / "route_map_import_export"
    if (mixed / "original_encoding.smt2").exists():
        original = z3.And(*z3.parse_smt2_file(str(mixed / "original_encoding.smt2")))
        modified = z3.And(*z3.parse_smt2_file(str(mixed / "modified_encoding.smt2")))
        metadata = json.loads((mixed / 'semantic_interface.json').read_text())
        problem = Problem((mixed / 'modified_encoding.smt2').read_text(), metadata)
        closed = problem.modes({'modes': problem.repair_modes(False)})
        check("route_map/import_export_closed_equivalence", z3.Xor(original, closed), z3.unsat)
    for overflow in ('false', 'true'):
        fixture = directory / ('route_map_symbolic_connection_' + overflow)
        if fixture.exists():
            for name, expected in (('connection', z3.sat), ('equivalence', z3.unsat)):
                formula = z3.And(*z3.parse_smt2_file(str(fixture / (name + '.smt2'))))
                check(f'symbolic_connection/{overflow}/{name}', formula, expected)
    for name, expected in (("single_increment", z3.sat), ("too_short", z3.unsat)):
        path = directory / "route_map_import_export" / (name + ".smt2")
        if path.exists():
            check(str(path.relative_to(directory)), z3.And(*z3.parse_smt2_file(str(path))), expected)
    for scenario in ("link", "node"):
        for suffix, expected in (("feasible", z3.sat), ("accepted", z3.unsat)):
            path = directory / "route_map_failures" / f"{scenario}_{suffix}.smt2"
            if path.exists():
                check(str(path.relative_to(directory)), z3.And(*z3.parse_smt2_file(str(path))), expected)
    for suffix, expected in (("feasible", z3.sat), ("wrong_argument", z3.unsat)):
        path = directory / "community_list_current_state" / (suffix + ".smt2")
        if path.exists():
            check(str(path.relative_to(directory)), z3.And(*z3.parse_smt2_file(str(path))), expected)
    return {
        "scope": "Native interfaces and available object compiler fixtures; contract extraction is not checked here",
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
