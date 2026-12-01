#!/usr/bin/env python3
"""Extract one shared-module contract from normal SpecLens RIB/slice files."""
import argparse
from hashlib import sha256
import importlib.util
import ipaddress
import json
from pathlib import Path
import sys

import z3

SPECLENS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SPECLENS))
from utils.util_file import router_local_encoding_file_name
from utils import util_keyword
from utils.util_symbolic_contract import (
    ContractError,
    call_consistency,
    check_candidate,
    compact_by_values,
    derive,
)
from utils.util_symbolic_contract_io import load_problem


def save(path, expression):
    solver = z3.Solver()
    solver.add(expression)
    path.write_text(solver.sexpr() + "\n(check-sat)\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("work_dir", type=Path)
    parser.add_argument(
        "manifest",
        type=Path,
        help="trusted module interface and optional candidate JSON",
    )
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--timeout-ms", type=int, default=30000)
    parser.add_argument(
        "--compact-prefix",
        help="retained canonical IPv4 prefix coordinate for optional proved finite-domain regrouping",
    )
    args = parser.parse_args()
    manifest = json.loads(args.manifest.read_text())
    spec = importlib.util.spec_from_file_location(
        "contract_rib_analysis", SPECLENS / "1_router_level_subspec.py"
    )
    stage1 = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(stage1)
    analyzer = stage1.RouterLevelSubspecAnalyzer(str(args.work_dir))
    analyzer.load_inputs()
    interface = analyzer.build_interfaces()[manifest["router"]]
    native_path = args.work_dir / manifest.get(
        "network",
        "2_router_local_encoding/"
        + router_local_encoding_file_name(manifest["router"]),
    )
    problem, candidate, metadata = load_problem(native_path, interface, manifest)
    result = derive(problem, args.timeout_ms)
    before_partition = result.compact
    if args.compact_prefix:
        coordinates = [
            v for v in problem.keep if str(v) == args.compact_prefix.strip("|")
        ]
        if (
            len(coordinates) != 1
            or not z3.is_bv(coordinates[0])
            or coordinates[0].size() != 32
        ):
            raise ContractError(
                "--compact-prefix must name one retained 32-bit prefix coordinate"
            )
        result.compact, metadata["finite_compaction"] = compact_by_values(
            result.compact,
            coordinates[0],
            [
                int(ipaddress.ip_network(prefix).network_address)
                for prefix in analyzer.inputs.target_prefixes
            ],
            args.timeout_ms,
        )
    verdict = (
        check_candidate(problem, candidate, args.timeout_ms)
        if candidate is not None
        else None
    )
    # Compute and verify before publishing outputs; a failure does not overwrite a
    # previous successful contract with a truncated result.
    args.output.mkdir(parents=True, exist_ok=True)
    (args.output / "original_encoding.smt2").write_text(native_path.read_text())
    base = z3.And(problem.base, problem.coverage, call_consistency(problem.calls))
    save(args.output / "base_encoding.smt2", base)
    save(args.output / "coverage.smt2", problem.coverage)
    save(args.output / "guarantee.smt2", problem.guarantee)
    save(args.output / "modified_encoding.smt2", z3.And(base, problem.guarantee))
    save(args.output / "positive_projection.smt2", result.positive)
    save(args.output / "positive_safety_query.smt2", result.safety_query)
    save(args.output / "functional_subspec_raw.smt2", result.raw)
    save(args.output / "functional_subspec.smt2", result.compact)
    if args.compact_prefix:
        save(args.output / "functional_subspec_before_partition.smt2", before_partition)
    else:
        (args.output / "functional_subspec_before_partition.smt2").unlink(missing_ok=True)
    metadata.update(
        stats=result.stats,
        candidate=verdict,
        native_sha256=sha256(native_path.read_bytes()).hexdigest(),
        manifest_sha256=sha256(args.manifest.read_bytes()).hexdigest(),
        rib_input_sha256={
            name: sha256((args.work_dir / name).read_bytes()).hexdigest()
            for name in util_keyword.ROUTER_LEVEL_SUBSPEC_REQUIRED_FILES
        },
        contract_definition="exists hidden.(base) AND NOT exists hidden.(base AND NOT guarantee)",
        seed_definition="modified_encoding is base AND guarantee; its positive projection is sufficient only when the safety certificate is UNSAT",
        note="Contract SAT is pointwise; only a checked shared candidate covers all declared contexts.",
    )
    (args.output / "verification.json").write_text(
        json.dumps(metadata, indent=2) + "\n"
    )
    print(json.dumps(metadata, indent=2))
    if verdict is not None and not verdict["valid"]:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
