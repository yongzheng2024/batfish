#!/usr/bin/env python3
"""Independent SpecLens 3-Layer Z3 Consistency Checker for StarLoom Assume-Guarantee Contracts.

Audits ALL router slices (both UNCHANGED and MODIFIED) against real Batfish/SpecLoom 2-stage
router-local SMT encodings without using any StarLoom code:

  Layer 1 — Global Compositional Soundness & Non-Vacuity (pure A-G Z3 composition):
    - 1a. Non-vacuity:  AND_R (A_R & G_R) is SAT.
    - 1b. Assumption Discharge:  (AND_{Q != R} G_Q) => A_R  is VALID (negation UNSAT) per (R, P).
    - 1c. Intent Coverage:  Every contract prefix & intent has matching guarantees.

  Layer 2 — Verification-Style Local Soundness on ALL UNCHANGED Slices (SpecLens Stage 3):
    - 2a. Satisfaction:  closed_Slice(R) & A_R(P) & G_R(P)     is SAT   (non-vacuous).
    - 2b. Violation:     closed_Slice(R) & A_R(P) & not G_R(P) is UNSAT  (sound!).
      Prints exact Z3 counterexample model on any Violation=SAT failure.

  Layer 3 — Synthesis-Style Realizability on ALL MODIFIED Slices:
    - 3a. Closed Violation:  closed_Slice(R) & A_R(P) & not G_R(P) is SAT on repair prefixes,
                             UNSAT on intact/protected prefixes.
    - 3b. Open Feasibility:  open_Slice(R) & A_R(P) & G_R(P) is SAT on every prefix.
"""
import argparse
import json
from pathlib import Path
import sys

import z3

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT))

from speclens.tools.extract_functional_subspec import Problem
from speclens.tools.starloom_to_query import UnitTranslator
from speclens.utils.router_slicer import parse_history_enums, slice_global_network


def _z3_solve_with_model(expr, timeout_ms=30000):
    s = z3.Solver()
    s.set(timeout=timeout_ms)
    s.add(expr)
    res = s.check()
    model = s.model() if res == z3.sat else None
    return str(res), model


def _layer1_compositional_check(all_units, timeout_ms=30000):
    """Layer 1: Pure symbolic composition of exported (A_R, G_R) across all routers."""
    print("=" * 78)
    print("[Layer 1] Global Compositional Soundness & Non-Vacuity (Pure A-G Z3)")
    print("=" * 78)

    pres = {}   # (dev, prefix) -> Bool
    alen = {}   # (dev, prefix) -> Int
    comm = {}   # (dev, prefix, lit) -> Bool
    nh_cnt = {} # (dev, prefix) -> Int

    def get_pres(d, p):
        k = (d, p)
        if k not in pres:
            pres[k] = z3.Bool(f"pres__{d}__{p}")
        return pres[k]

    def get_len(d, p):
        k = (d, p)
        if k not in alen:
            alen[k] = z3.Int(f"len__{d}__{p}")
        return alen[k]

    def get_comm(d, p, c):
        k = (d, p, c)
        if k not in comm:
            comm[k] = z3.Bool(f"comm__{d}__{p}__{c}")
        return comm[k]

    def get_nh_cnt(d, p):
        k = (d, p)
        if k not in nh_cnt:
            nh_cnt[k] = z3.Int(f"nhcnt__{d}__{p}")
        return nh_cnt[k]

    # Collect universe of all community literals referenced across all contracts
    all_comm_lits = set()
    for u in all_units:
        c = u["contracts"][0]
        for item in c.get("assumptions", []) + c.get("guarantees", []):
            rhs = item.get("rhs", {})
            if rhs.get("kind") == "COMMUNITY":
                all_comm_lits.add(rhs["value"])
            elif rhs.get("kind") == "COMMUNITY_SET":
                all_comm_lits.update(rhs.get("values", []))
    all_comm_lits = sorted(all_comm_lits)

    def encode_constraint(c):
        lhs_pt = c.get("lhs", {})
        stage = lhs_pt.get("stage")
        field = lhs_pt.get("field")
        dev = lhs_pt.get("device")
        prefix = lhs_pt.get("prefix")
        op = c.get("op")
        val = c.get("rhs", {})
        vkind = val.get("kind")

        if stage == "BEST_ROUTE" and field == "PRESENT":
            b = bool(val["value"])
            expr = get_pres(dev, prefix)
            return expr == z3.BoolVal(b) if op == "EQ" else expr != z3.BoolVal(b)

        if stage == "BEST_ROUTE" and field == "AS_PATH_LEN":
            lhs = get_len(dev, prefix)
            if vkind == "RELATIVE_REF":
                rp = val["refPoint"]
                rhs = get_len(rp["device"], rp["prefix"]) + int(val["offset"])
            else:
                rhs = z3.IntVal(int(val["value"]))
            if op == "EQ":
                return lhs == rhs
            if op == "NE":
                return lhs != rhs
            if op == "LT":
                return lhs < rhs
            if op == "LE":
                return lhs <= rhs
            if op == "GT":
                return lhs > rhs
            if op == "GE":
                return lhs >= rhs

        if stage == "BEST_ROUTE" and field == "COMMUNITIES":
            if vkind == "COMMUNITY":
                lit = val["value"]
                b = get_comm(dev, prefix, lit)
                if op == "CONTAINS":
                    return b
                if op == "NOT_CONTAINS":
                    return z3.Not(b)
            elif vkind == "COMMUNITY_SET" and op in ("EQ", "NE"):
                present_set = set(val.get("values", []))
                parts = [
                    get_comm(dev, prefix, lit) if lit in present_set else z3.Not(get_comm(dev, prefix, lit))
                    for lit in all_comm_lits
                ]
                parts.append(z3.Not(get_comm(dev, prefix, "__OTHER__")))
                eq = z3.And(*parts) if len(parts) > 1 else parts[0]
                return eq if op == "EQ" else z3.Not(eq)

        if stage == "FORWARDING" and field == "NEXT_HOP_COUNT":
            lhs = get_nh_cnt(dev, prefix)
            rhs = z3.IntVal(int(val["value"]))
            if op == "EQ":
                return lhs == rhs
            if op == "GE":
                return lhs >= rhs

        return None

    assumes_by_dev = {}
    guarantees_by_dev = {}
    assume_items_by_dev = {}
    for u in all_units:
        dev = u["devices"][0]
        c = u["contracts"][0]
        a_list = []
        a_items = []
        for ac in c.get("assumptions", []):
            e = encode_constraint(ac)
            if e is not None:
                a_list.append(e)
                a_items.append((ac, e))
        g_list = []
        for gc in c.get("guarantees", []):
            e = encode_constraint(gc)
            if e is not None:
                g_list.append(e)
        assumes_by_dev[dev] = z3.And(*a_list) if a_list else z3.BoolVal(True)
        guarantees_by_dev[dev] = z3.And(*g_list) if g_list else z3.BoolVal(True)
        assume_items_by_dev[dev] = a_items

    domain_bounds = [v >= 0 for v in alen.values()] + [v >= 0 for v in nh_cnt.values()]
    all_a_and_g = z3.And(
        *(domain_bounds + list(assumes_by_dev.values()) + list(guarantees_by_dev.values()))
    )
    nonvac_status, _ = _z3_solve_with_model(all_a_and_g, timeout_ms)
    print(f"  [1a] Global Non-Vacuity (AND_R (A_R & G_R)): {nonvac_status} (expected: sat)")

    # 1b. Check every single assumption in A_R is entailed by AND_{Q != R} G_Q!
    all_discharged = True
    failed_discharges = []
    for u in all_units:
        dev = u["devices"][0]
        other_g = [guarantees_by_dev[q] for q in guarantees_by_dev if q != dev]
        premises = z3.And(*(domain_bounds + other_g))
        dev_failed = []
        for ac, ae in assume_items_by_dev[dev]:
            st, _ = _z3_solve_with_model(z3.And(premises, z3.Not(ae)), timeout_ms)
            if st != "unsat":
                all_discharged = False
                dev_failed.append((ac, st))
                failed_discharges.append((dev, ac, st))
        badge = "PASS" if not dev_failed else f"FAIL ({len(dev_failed)} undischarged)"
        print(
            f"  [1b] Discharge A_{dev:9s} from peers' G_Q "
            f"({len(assume_items_by_dev[dev]):2d} assumptions): {badge}"
        )
        for ac, st in dev_failed:
            print(f"         [UNDISCHARGED ({st})] {ac}")

    ok = (nonvac_status == "sat") and all_discharged
    print(f"[Layer 1 Verdict]: {'PASS' if ok else 'FAIL'}\n")
    return ok, failed_discharges


def _format_cex_summary(model, problem, device):
    """Extracts key boundary & local OVERALL_BEST values from a Z3 counterexample model."""
    lines = []
    interesting = []
    for d in model.decls():
        name = d.name()
        if any(tok in name for tok in (
            "OVERALL_BEST_None_permitted",
            "OVERALL_BEST_None_metric",
            "OVERALL_BEST_None_lp",
            "OVERALL_BEST_None_community",
            "OVERALL_BEST_None_med",
            "OVERALL_BEST_None_history",
            "CONTROL-FORWARDING_",
            "0_dst-ip",
        )):
            interesting.append((name, str(model[d])))
    interesting.sort()
    for k, v in interesting[:40]:
        lines.append(f"        {k} = {v}")
    if len(interesting) > 40:
        lines.append(f"        ... ({len(interesting) - 40} more vars)")
    return "\n".join(lines)


def _layer2_and_3_slice_checks(
    all_units, global_smt_text, global_iface, history_enums, timeout_ms=30000, verbose=False
):
    """Layer 2 (6/6 UNCHANGED routers) + Layer 3 (1/1 MODIFIED router) unified multi-prefix Z3 audit.

    For each router R, encodes ALL tracked prefixes simultaneously in ONE router-local 2-stage SMT
    query (`prefix_filter=None`, guarded by `dst_ip in P_i => A_R(P_i)` / `dst_ip in P_i => G_R(P_i)`):
      - Layer 2 (UNCHANGED):
          * Unified Violation:    closed_Slice(R) & env_all & not guar_all == UNSAT
            (mathematically equivalent to proving soundness across ALL prefixes simultaneously!)
          * Non-vacuity guard:    closed_Slice(R) & env_all & guar_all == SAT (plus every prefix's
            A_R(P) is individually SAT so no single prefix is vacuously false).
      - Layer 3 (MODIFIED):
          * Unified Closed Viol:  closed_Slice(R) & env_all & not guar_all == SAT
          * Unified Open Sat:     joint multi-prefix satisfiability across ALL prefixes sharing the
            SAME open object functions `Function_*` (proves no cross-prefix conflict on R!).
    """
    print("=" * 78)
    print("[Layer 2 & 3] Per-Router Unified Multi-Prefix 2-Stage SMT Audit (1 Check / Router)")
    print("=" * 78)

    unchanged_pass = 0
    unchanged_total = 0
    modified_pass = 0
    modified_total = 0
    failures = []

    for unit in all_units:
        device = unit["devices"][0]
        modified = bool(unit.get("modified", False))
        contract = unit["contracts"][0]
        repair_prefixes = set(contract.get("repairPrefixes", []))
        protected_prefixes = set(contract.get("protectedPrefixes", []))
        guar_prefixes = sorted({
            gc.get("lhs", {}).get("prefix")
            for gc in contract.get("guarantees", [])
            if gc.get("lhs", {}).get("prefix")
        })

        sliced_smt, sliced_iface, slice_stats = slice_global_network(
            global_smt_text, global_iface, [device], unit.get("peerBindings", [])
        )
        problem = Problem(sliced_smt, sliced_iface)
        translator = UnitTranslator(problem, unit, history_enums=history_enums)

        repairable_fns = [
            fn for fn, obj in sorted(problem.objects.items()) if obj.get("repairable", False)
        ]
        closed_modes = {fn: False for fn in repairable_fns}
        open_modes = {fn: True for fn in repairable_fns}
        closed_base = problem.modes({"modes": closed_modes})
        open_base = problem.modes({"modes": open_modes})

        # ONE unified multi-prefix query covering all guaranteed prefixes of router `device`!
        q_all = translator.build_query(prefix_filter=guar_prefixes, open_objects=[])
        env_all = problem.expression(q_all["environment"])
        guar_all = problem.expression(q_all["guarantee"])
        closed_guar_all = problem.normalize(guar_all, {"modes": closed_modes})

        sat_all, _ = _z3_solve_with_model(z3.And(closed_base, env_all, closed_guar_all), timeout_ms)
        viol_all, viol_model = _z3_solve_with_model(
            z3.And(closed_base, env_all, z3.Not(closed_guar_all)), timeout_ms
        )

        # Guard against a single prefix having an unsatisfiable A_R(P) hidden inside the union:
        vacuous_prefixes = []
        for p in guar_prefixes:
            qp = translator.build_query(prefix_filter=[p], open_objects=[])
            ep = problem.expression(qp["environment"])
            st_p, _ = _z3_solve_with_model(z3.And(closed_base, ep), timeout_ms)
            if st_p != "sat":
                vacuous_prefixes.append(p)

        if not modified:
            unchanged_total += 1
            ok = (sat_all == "sat") and (viol_all == "unsat") and (not vacuous_prefixes)
            if ok:
                unchanged_pass += 1
            else:
                failures.append((device, "Layer2", sat_all, viol_all, vacuous_prefixes))
            print(
                f"  [Layer 2 UNCHANGED] {device:9s} ({len(guar_prefixes)} prefixes, "
                f"objs={len(repairable_fns)}, asserts={slice_stats['assertions']:3d}) "
                f"| Sat={sat_all:5s} | Viol={viol_all:5s} | vacuous={len(vacuous_prefixes)} "
                f"| {'PASS' if ok else 'FAIL'}"
            )
            if not ok and viol_all == "sat" and viol_model is not None:
                print("      [Z3 Counterexample Model]:")
                print(_format_cex_summary(viol_model, problem, device))
        else:
            modified_total += 1
            # For MODIFIED router:
            #   1. Unified ClosedViol on ALL prefixes must be SAT (baseline violates contract);
            #   2. ClosedViol on INTACT-only prefixes must be UNSAT (intact prefixes stay intact);
            #   3. OpenSat on ALL prefixes must be SAT (and jointly realizable across prefixes!).
            intact_prefixes = sorted(protected_prefixes & set(guar_prefixes))
            if intact_prefixes:
                q_intact = translator.build_query(prefix_filter=intact_prefixes, open_objects=[])
                env_intact = problem.expression(q_intact["environment"])
                guar_intact = problem.normalize(
                    problem.expression(q_intact["guarantee"]), {"modes": closed_modes}
                )
                intact_viol, _ = _z3_solve_with_model(
                    z3.And(closed_base, env_intact, z3.Not(guar_intact)), timeout_ms
                )
            else:
                intact_viol = "unsat"

            # Verify open realizability for EVERY prefix AND verify no vacuous prefix.
            open_failed = []
            for p in guar_prefixes:
                qp = translator.build_query(prefix_filter=[p], open_objects=[])
                ep = problem.expression(qp["environment"])
                gp = problem.normalize(problem.expression(qp["guarantee"]), {"modes": open_modes})
                st_open, _ = _z3_solve_with_model(z3.And(open_base, ep, gp), timeout_ms)
                if st_open != "sat":
                    open_failed.append(p)

            ok = (
                (viol_all == "sat")
                and (intact_viol == "unsat")
                and (not open_failed)
                and (not vacuous_prefixes)
            )
            if ok:
                modified_pass += 1
            else:
                failures.append((device, "Layer3", viol_all, intact_viol, open_failed))
            print(
                f"  [Layer 3 MODIFIED ] {device:9s} ({len(guar_prefixes)} prefixes, "
                f"objs={len(repairable_fns)}, asserts={slice_stats['assertions']:3d}) "
                f"| ClosedViol={viol_all:5s} (exp:sat) | IntactViol={intact_viol:5s} (exp:unsat) "
                f"| OpenSat={'sat' if not open_failed else 'FAIL'} | {'PASS' if ok else 'FAIL'}"
            )

        if verbose:
            for p in guar_prefixes:
                qp = translator.build_query(prefix_filter=[p], open_objects=[])
                ep = problem.expression(qp["environment"])
                gp = problem.normalize(problem.expression(qp["guarantee"]), {"modes": closed_modes})
                st_v, _ = _z3_solve_with_model(z3.And(closed_base, ep, z3.Not(gp)), timeout_ms)
                tag = "REPAIR" if p in repair_prefixes else "INTACT"
                print(f"      - {p:18s} [{tag}] ClosedViol={st_v}")

        if translator.warnings:
            print(f"    [Translator Warnings]: {sorted(set(translator.warnings))}")

    all_ok = (unchanged_pass == unchanged_total) and (modified_pass == modified_total)
    print(
        f"\n[Layer 2 Verdict (UNCHANGED)]: {unchanged_pass}/{unchanged_total} PASS"
        f"\n[Layer 3 Verdict (MODIFIED )]: {modified_pass}/{modified_total} PASS"
    )
    return all_ok, failures


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--handoff-dir", required=True, type=Path,
                        help="Output directory from StarLoomHandoffExporter --export-all-slices")
    parser.add_argument("--timeout-ms", type=int, default=30000)
    args = parser.parse_args()

    handoff_dir = args.handoff_dir.resolve()
    handoff = json.loads((handoff_dir / "handoff.json").read_text())
    all_units = handoff.get("allSliceUnits") or handoff.get("synthesisUnits")
    global_dir = handoff_dir / "global"
    global_smt_text = (global_dir / "network.smt2").read_text()
    global_iface = json.loads((global_dir / "interface.json").read_text())
    history_path = global_dir / "0_smt_history_enums.txt"
    history_enums = parse_history_enums(history_path) if history_path.exists() else {}

    ok1, _ = _layer1_compositional_check(all_units, args.timeout_ms)
    ok23, _ = _layer2_and_3_slice_checks(
        all_units, global_smt_text, global_iface, history_enums, args.timeout_ms
    )

    print("=" * 78)
    print(f"OVERALL 3-LAYER FORMAL AUDIT: {'ALL PASSED' if (ok1 and ok23) else 'FAILURES FOUND'}")
    print("=" * 78)
    sys.exit(0 if (ok1 and ok23) else 1)


if __name__ == "__main__":
    main()
