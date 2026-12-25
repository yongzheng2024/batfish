#!/usr/bin/env python3
"""Step-by-step StarLoom -> SpecLoom -> Multi-Prefix Functional Subspec pipeline.

Writes transparent, inspectable intermediate artifacts mirroring SpecLens's staged layout:
  1_starloom_assume_guarantee/   SpecLens-style multi-prefix & per-prefix A_R => G_R contracts
  2_device_local_slice/<dev>/    Zero-forall 2-stage router_local_encoding_<dev>.smt2 + slices
  3_consistency_check/<dev>/     Closed baseline Z3 checks per prefix
  4_functional_subspec/<dev>/    Per-object single-target extraction (EMPTY / FREE / CONSTRAINED /
                                 UNKNOWN), minimal Joint fallback + CC decomposition, and
                                 coverage accounting.
"""
import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import time
from collections import deque
from pathlib import Path

import z3

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT))

from speclens.tools.extract_functional_subspec import Problem, run, save_smt
from speclens.tools.starloom_to_query import (
    UnitTranslator,
    parse_open_objects,
    prefix_match_expr,
    unit_prefixes_with_roles,
)
from speclens.utils.functional_subspec import Inconclusive, scalars, solve, walk
from speclens.utils.partition_joint import discover_partition_minimal_joint_sets
from speclens.utils.prefix_batching import (
    build_symbolic_context_batches,
    group_semantic_contracts,
)
from speclens.utils.reference_sites import (
    discover_shared_reference_sites,
    extract_shared_object_by_call_sites,
)
from speclens.utils.router_slicer import (
    parse_history_enums,
    slice_global_network,
)


def flatten_and(expr):
    if z3.is_and(expr):
        out = []
        for child in expr.children():
            out.extend(flatten_and(child))
        return out
    return [expr]


def _extract_bgp_export_substitutions(clauses):
    """Extract deterministic (= |0_<peer>_BGP_EXPORT_...| rhs) equalities from raw_func."""
    subs = []
    seen_lhs = set()
    for c in clauses:
        if not (z3.is_eq(c) and c.num_args() == 2):
            continue
        lhs, rhs = c.arg(0), c.arg(1)
        for a, b in ((lhs, rhs), (rhs, lhs)):
            if (z3.is_const(a) and a.decl().kind() == z3.Z3_OP_UNINTERPRETED
                    and '_BGP_EXPORT_' in a.decl().name()
                    and '_BGP_EXPORT_' not in str(b)
                    and 'Function_' not in str(b)
                    and a.get_id() not in seen_lhs):
                seen_lhs.add(a.get_id())
                subs.append((a, b))
                break
    return subs


def _clause_touches_owned(clause, owned_fn_names, owned_scalar_names):
    """AST-based ownership check over both Function_* declarations and repair scalar parameters."""
    for node in walk(clause):
        if z3.is_app(node):
            name = node.decl().name()
            if node.num_args() > 0 and name in owned_fn_names:
                return True
            if node.num_args() == 0 and name in owned_scalar_names:
                return True
    return False


def clean_subspec_under_env(
    env,
    functional,
    *,
    owned_fn_names,
    owned_scalar_names=(),
    context_base=None,
    timeout_ms=30000,
):
    """Strip env-only boilerplate and redundant clauses under A_R (and peer export transfer).

    Uses AST-based ownership over `(owned_fn_names U owned_scalar_names)` and ALWAYS certifies
    exact equivalence `(context_base AND env) => (functional <=> cleaned)` — including when the
    proposed cleaned formula is `True` (so literal `False` or scalar-only obligations are never
    dropped). On verification failure, falls back to the complete raw `functional` formula.
    """
    fn_set = set(owned_fn_names)
    scalar_set = set(owned_scalar_names)
    clauses = flatten_and(functional)
    export_subs = _extract_bgp_export_substitutions(clauses)
    owned_clauses = [c for c in clauses if _clause_touches_owned(c, fn_set, scalar_set)]

    if export_subs and owned_clauses:
        owned_clauses = [z3.simplify(z3.substitute(c, *export_subs)) for c in owned_clauses]

    # Certified simplification of out-of-domain pure-dst_ip sub-conditions inside kept clauses
    # (e.g., closed prefix-list branches for prefixes disjoint from this symbolic batch domain).
    dst_ip_consts = [v for v in scalars(env) if v.decl().name().endswith('dst-ip')]
    if dst_ip_consts and owned_clauses:
        dst_set = set(dst_ip_consts)
        env_atom_subs = []
        seen_atoms = set()
        for cl in owned_clauses:
            for node in walk(cl):
                if (z3.is_bool(node) and z3.is_app(node)
                        and not (z3.is_and(node) or z3.is_or(node) or z3.is_not(node) or z3.is_implies(node))
                        and scalars(node) == dst_set):
                    nid = node.get_id()
                    if nid in seen_atoms:
                        continue
                    seen_atoms.add(nid)
                    if solve(z3.And(env, node), min(timeout_ms, 5000)) == z3.unsat:
                        env_atom_subs.append((node, z3.BoolVal(False)))
                    elif solve(z3.And(env, z3.Not(node)), min(timeout_ms, 5000)) == z3.unsat:
                        env_atom_subs.append((node, z3.BoolVal(True)))
        if env_atom_subs:
            owned_clauses = [z3.simplify(z3.substitute(c, *env_atom_subs)) for c in owned_clauses]
            owned_clauses = [c for c in owned_clauses if not z3.is_true(c)]

    guard_ctx = z3.And(context_base, env) if context_base is not None else env

    # Iteratively drop any clause implied by (guard_ctx AND remaining_clauses)
    kept = list(owned_clauses)
    i = 0
    while i < len(kept):
        candidate = kept[i]
        others = kept[:i] + kept[i + 1:]
        check = z3.And(guard_ctx, *others, z3.Not(candidate))
        if solve(check, timeout_ms) == z3.unsat:
            kept.pop(i)
        else:
            i += 1

    cleaned = kept[0] if len(kept) == 1 else (z3.And(*kept) if kept else z3.BoolVal(True))
    # ALWAYS verify exact semantic equivalence — even when `kept` is empty (`cleaned == True`)!
    diff = z3.And(guard_ctx, z3.Xor(functional, cleaned))
    verified = (solve(diff, timeout_ms) == z3.unsat)
    if not verified:
        return functional, False, clauses

    return cleaned, True, kept


def _referenced_functions(expr, known_fn_names):
    found = set()
    for node in walk(expr):
        if z3.is_app(node) and node.num_args() > 0:
            name = node.decl().name()
            if name in known_fn_names:
                found.add(name)
    return found


def decompose_by_object_connectivity(kept_clauses, opened_fn_names):
    """Partition opened Function_* objects into connected components based on clause co-occurrence.

    Used strictly for presentation after verified cleaning:
      - |CC| == 1 -> SEPARABLE (independent single-object functional subspec)
      - |CC| >= 2 -> INSEPARABLE (coupled joint functional subspec: unary + coupling clauses)
    """
    fn_set = set(opened_fn_names)
    adj = {fn: set() for fn in opened_fn_names}
    clause_fns = []

    for cl in kept_clauses:
        touched = sorted(_referenced_functions(cl, fn_set))
        clause_fns.append((cl, touched))
        for i in range(len(touched)):
            for j in range(i + 1, len(touched)):
                adj[touched[i]].add(touched[j])
                adj[touched[j]].add(touched[i])

    visited = set()
    components = []
    for fn in sorted(opened_fn_names):
        if fn in visited:
            continue
        comp = []
        q = deque([fn])
        visited.add(fn)
        while q:
            cur = q.popleft()
            comp.append(cur)
            for nxt in sorted(adj[cur]):
                if nxt not in visited:
                    visited.add(nxt)
                    q.append(nxt)
        comp.sort()
        comp_set = set(comp)
        comp_clauses = [cl for cl, touched in clause_fns if touched and set(touched) <= comp_set]
        if not comp_clauses:
            components.append({
                'functions': comp,
                'separable': True,
                'status': 'FREE',
                'clauses': [],
                'unary_by_fn': {f: [] for f in comp},
                'coupling_clauses': [],
            })
            continue
        unary_by_fn = {f: [] for f in comp}
        coupling = []
        for cl, touched in clause_fns:
            if not touched or not (set(touched) <= comp_set):
                continue
            if len(touched) == 1:
                unary_by_fn[touched[0]].append(cl)
            else:
                coupling.append(cl)
        components.append({
            'functions': comp,
            'separable': (len(comp) == 1),
            'status': 'INDEPENDENT' if len(comp) == 1 else 'COUPLED_JOINT',
            'clauses': comp_clauses,
            'unary_by_fn': unary_by_fn,
            'coupling_clauses': coupling,
        })
    return components


def short_fn_label(fn_name):
    return re.sub(r'^Function_([A-Za-z0-9_-]+)_(prefix_list|route_map|community_list)_', r'\1:\2:', fn_name)


def summarize_readable_clause(clause):
    text = ' '.join(str(clause).split())
    text = re.sub(r'0_([A-Za-z0-9_-]+)_OVERALL_BEST_None_', r'\1.best.', text)
    text = re.sub(r'0_([A-Za-z0-9_-]+)_BGP_EXPORT_ENV-', r'\1.ENV_', text)
    text = re.sub(r'__at__[A-Za-z0-9_-]+?_(?:prefix_list|route_map|community_list)_', '@', text)
    text = re.sub(r'Function_([A-Za-z0-9_-]+?)_(prefix_list|route_map|community_list)_', r'\1:\2:', text)
    return text


def safe_obj_dirname(obj_tuple):
    return f'{obj_tuple[0]}_{obj_tuple[1]}_{obj_tuple[2]}'.replace('/', '_')


def obj_key_str(obj_tuple):
    return f'{obj_tuple[0]}:{obj_tuple[1]}:{obj_tuple[2]}'


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--configs', required=True, type=Path)
    parser.add_argument('--specs', required=True, type=Path)
    parser.add_argument('--output', required=True, type=Path)
    parser.add_argument('--scenario', default=None)
    parser.add_argument('--engine', default='clean', choices=['slice', 'clean', 'legacy'],
                        help='StarLoom engine backend (slice, clean, or legacy)')
    parser.add_argument('--open-objects', default=None,
                        help='Optional comma-separated device:kind:name list to restrict evaluated objects')
    parser.add_argument('--max-cost', type=int, default=10)
    parser.add_argument('--timeout-ms', type=int, default=60000)
    parser.add_argument('--emit-raw', action='store_true',
                        help='Also write diagnostic quantified raw_projected.smt2 files')
    parser.add_argument('--exporter-bin', type=Path,
                        default=REPO_ROOT / 'bazel-bin/projects/specloom/starloom_handoff_exporter')
    args = parser.parse_args()

    out = args.output.resolve()
    out.mkdir(parents=True, exist_ok=True)
    scenario = args.scenario or args.configs.resolve().parent.name

    stage1_dir = out / '1_starloom_assume_guarantee'
    stage2_dir = out / '2_device_local_slice'
    stage3_dir = out / '3_consistency_check'
    stage4_dir = out / '4_functional_subspec'
    for d in (stage1_dir, stage1_dir / 'per_prefix', stage2_dir, stage3_dir, stage4_dir):
        d.mkdir(parents=True, exist_ok=True)

    # ------------------------------------------------------------------
    # Stage 1 + Stage 2a: Run StarLoomHandoffExporter (A-G + Global Export)
    # ------------------------------------------------------------------
    print(f"[Stage 1] Running StarLoom Assume-Guarantee + zero-forall SpecLoom export on {scenario}...")
    raw_handoff_tmp = out / '_raw_handoff_export'
    if raw_handoff_tmp.exists():
        shutil.rmtree(raw_handoff_tmp)
    env_vars = os.environ.copy()
    env_vars['SMT_DIRECTORY_PREFIX'] = str(raw_handoff_tmp / '_smt_scratch')
    t0 = time.monotonic()
    cmd = [
        str(args.exporter_bin),
        '--configs', str(args.configs.resolve()),
        '--specs', str(args.specs.resolve()),
        '--scenario', scenario,
        '--engine', args.engine,
        '--max-cost', str(args.max_cost),
        '--output', str(raw_handoff_tmp),
    ]
    subprocess.run(cmd, env=env_vars, check=True)
    stage12_s = time.monotonic() - t0

    handoff_path = stage1_dir / 'handoff.json'
    shutil.copy2(raw_handoff_tmp / 'handoff.json', handoff_path)
    handoff = json.loads(handoff_path.read_text())

    all_starloom_repaired = []
    seen_rep = set()
    for u in handoff['synthesisUnits']:
        for c in u['contracts']:
            for obj in c.get('repairedObjects', []):
                key = (obj['device'], obj['kind'], obj['name'])
                if key not in seen_rep:
                    seen_rep.add(key)
                    all_starloom_repaired.append(key)

    raw_global_dir = raw_handoff_tmp / 'global'
    global_out_dir = stage2_dir / 'global'
    global_out_dir.mkdir(parents=True, exist_ok=True)
    global_smt_text = None
    global_iface = None
    history_enums = {}
    if (raw_global_dir / 'network.smt2').exists() and (raw_global_dir / 'interface.json').exists():
        shutil.copy2(raw_global_dir / 'network.smt2', global_out_dir / 'network.smt2')
        shutil.copy2(raw_global_dir / 'interface.json', global_out_dir / 'interface.json')
        if (raw_global_dir / '0_smt_history_enums.txt').exists():
            shutil.copy2(
                raw_global_dir / '0_smt_history_enums.txt',
                global_out_dir / '0_smt_history_enums.txt',
            )
            history_enums = parse_history_enums(global_out_dir / '0_smt_history_enums.txt')
        global_smt_text = (global_out_dir / 'network.smt2').read_text()
        global_iface = json.loads((global_out_dir / 'interface.json').read_text())

    explicit_open_objects = parse_open_objects(args.open_objects)
    pipeline_summary = {
        'scenario': scenario,
        'stage1_2_seconds': round(stage12_s, 3),
        'boundary_mode': 'peer_overall_best' if global_smt_text is not None else 'bgp_export_env',
        'starloom_repaired_objects': [obj_key_str(k) for k in all_starloom_repaired],
        'uncovered_consumer_slices': handoff.get('uncoveredConsumerSlices', []),
        'units': [],
    }

    for unit in handoff['synthesisUnits']:
        device = unit['devices'][0]
        unit_id = unit['unitId']
        src_unit_dir = raw_handoff_tmp / 'units' / device
        dev_s2 = stage2_dir / device
        dev_s3 = stage3_dir / device
        dev_s4 = stage4_dir / device
        for d in (
            dev_s2, dev_s2 / 'per_prefix',
            dev_s3, dev_s3 / 'per_prefix',
            dev_s4, dev_s4 / 'by_object',
        ):
            d.mkdir(parents=True, exist_ok=True)

        shutil.copy2(src_unit_dir / 'contract_summary.txt', stage1_dir / f'{device}_assume_guarantee.txt')

        # ------------------------------------------------------------------
        # Stage 2: 2-Stage Router-Local Zero-Forall Slice
        # ------------------------------------------------------------------
        iface_path = dev_s2 / 'interface.json'
        if global_smt_text is not None:
            net_path = dev_s2 / f'router_local_encoding_{device}.smt2'
            sliced_smt, sliced_iface, slice_stats = slice_global_network(
                global_smt_text, global_iface, unit['devices'], unit.get('peerBindings', [])
            )
            net_path.write_text(sliced_smt)
            iface_path.write_text(json.dumps(sliced_iface, indent=2) + '\n')
            print(
                f"[Stage 2] Sliced 2-stage router_local_encoding_{device}.smt2: "
                f"decls={slice_stats['declarations']}, define_funs={slice_stats['define_funs']}, "
                f"asserts={slice_stats['assertions']}, objects={slice_stats['objects']}, "
                f"ext_vars={slice_stats['external_context_vars']}"
            )
        else:
            net_path = dev_s2 / 'network.smt2'
            shutil.copy2(src_unit_dir / 'network.smt2', net_path)
            shutil.copy2(src_unit_dir / 'interface.json', iface_path)
            sliced_smt = net_path.read_text()
            sliced_iface = json.loads(iface_path.read_text())

        problem = Problem(sliced_smt, sliced_iface)
        translator = UnitTranslator(problem, unit, history_enums=history_enums)
        prefix_roles = unit_prefixes_with_roles(unit)
        prefix_roles_map = dict(prefix_roles)

        # Stage 1: SpecLens-style Assume-Guarantee files (combined + per-prefix for small units)
        (stage1_dir / f'satisfaction_assume_guarantee_{device}.smt2').write_text(
            translator.render_assume_guarantee_smt2(prefix_roles_map=prefix_roles_map)
        )
        if len(prefix_roles) <= 50:
            for p, _role in prefix_roles:
                safe = p.replace('/', '_')
                (stage1_dir / 'per_prefix' / f'satisfaction_assume_guarantee_{device}_{safe}.smt2').write_text(
                    translator.render_assume_guarantee_smt2(
                        prefix_filter=[p], prefix_roles_map=prefix_roles_map
                    )
                )

        slice_repairable = []
        slice_obj_to_fn = {}
        for fn_name, obj in sorted(problem.objects.items()):
            if obj.get('repairable', False):
                key = (obj['device'], obj['kind'], obj['name'])
                slice_repairable.append(key)
                slice_obj_to_fn[key] = fn_name
        repair_scalar_names = set(sliced_iface.get('repairParameters', []))

        unit_repaired = [
            (o['device'], o['kind'], o['name'])
            for c in unit['contracts']
            for o in c.get('repairedObjects', [])
        ]
        if (explicit_open_objects is None and global_smt_text is not None
                and unit_repaired
                and not any(k in slice_obj_to_fn for k in unit_repaired)):
            print(
                f"[Stage 2] Skipping {unit_id}: its repaired objects {[obj_key_str(k) for k in unit_repaired]} "
                f"are outbound export policies owned by a downstream peer's 2-stage slice."
            )
            pipeline_summary['units'].append({
                'unitId': unit_id,
                'skipped_reason': 'outbound_only_covered_by_downstream_2stage_slice',
                'repaired_objects': [obj_key_str(k) for k in unit_repaired],
            })
            continue

        if explicit_open_objects is not None:
            candidate_objects = [k for k in explicit_open_objects if k in slice_obj_to_fn]
            joint_fallback_objects = list(candidate_objects)
        else:
            candidate_objects = list(slice_repairable)
            joint_fallback_objects = [k for k in all_starloom_repaired if k in slice_obj_to_fn]
            if not joint_fallback_objects:
                joint_fallback_objects = list(slice_repairable)

        # ------------------------------------------------------------------
        # Stage 3: Independent Repair Partitions (StarLoom C3) + Per-Partition PEC Batching
        # ------------------------------------------------------------------
        t_batch = time.monotonic()
        raw_partitions = unit.get('repairPartitions') or []
        skipped_intact_partitions = []
        partition_plans = []
        if raw_partitions and explicit_open_objects is None:
            part_idx = 0
            for raw_part in raw_partitions:
                if not raw_part.get('hasRepair', True):
                    skipped_intact_partitions.append({
                        'partitionId': raw_part.get('partitionId', 'intact'),
                        'protectedPrefixes': raw_part.get('protectedPrefixes', []),
                        'activeEdges': raw_part.get('activeEdges', []),
                        'objects': [
                            f"{o['device']}:{o['kind']}:{o['name']}"
                            for o in raw_part.get('objects', [])
                        ],
                    })
                    continue
                part_idx += 1
                part_id = raw_part.get('partitionId', f'{device}#partition_{part_idx}')
                part_prefix_set = set(raw_part.get('allPrefixes', []))
                part_prefix_roles = [(p, r) for p, r in prefix_roles if p in part_prefix_set]
                if not part_prefix_roles:
                    continue
                part_objs = []
                for o in raw_part.get('objects', []):
                    key = (o['device'], o['kind'], o['name'])
                    if key in slice_obj_to_fn and key not in part_objs:
                        part_objs.append(key)
                if not part_objs:
                    part_objs = list(candidate_objects)
                part_aff_objs = []
                for o in raw_part.get('affectedEdgeObjects', []):
                    key = (o['device'], o['kind'], o['name'])
                    if key in slice_obj_to_fn and key not in part_aff_objs:
                        part_aff_objs.append(key)
                part_batches = build_symbolic_context_batches(
                    translator,
                    prefix_roles_map=prefix_roles_map,
                    prefix_filter=[p for p, _ in part_prefix_roles],
                    batch_prefix=f'P{part_idx}C',
                )
                partition_plans.append({
                    'partitionId': part_id,
                    'activeEdges': raw_part.get('activeEdges', []),
                    'affectedEdges': raw_part.get('affectedEdges', []),
                    'objects': part_objs,
                    'affectedEdgeObjects': part_aff_objs,
                    'prefix_roles': part_prefix_roles,
                    'batches': part_batches,
                    'repairPrefixes': raw_part.get('repairPrefixes', []),
                    'protectedPrefixes': raw_part.get('protectedPrefixes', []),
                })

        if not partition_plans:
            default_batches = build_symbolic_context_batches(
                translator, prefix_roles_map=prefix_roles_map
            )
            partition_plans = [{
                'partitionId': f'{device}#all',
                'activeEdges': [],
                'affectedEdges': [],
                'objects': list(candidate_objects),
                'affectedEdgeObjects': [],
                'prefix_roles': list(prefix_roles),
                'batches': default_batches,
                'repairPrefixes': [p for p, r in prefix_roles if r == 'REPAIR'],
                'protectedPrefixes': [p for p, r in prefix_roles if r != 'REPAIR'],
            }]

        batches = []
        obj_to_partition_batches = {}
        batch_to_partition_objects = {}
        active_candidate_objects = []
        for plan in partition_plans:
            for b in plan['batches']:
                b['partition_id'] = plan['partitionId']
                batches.append(b)
                batch_to_partition_objects[b['batch_id']] = list(plan['objects'])
            for obj_tuple in plan['objects']:
                if obj_tuple not in active_candidate_objects:
                    active_candidate_objects.append(obj_tuple)
                obj_to_partition_batches.setdefault(obj_tuple, [])
                for b in plan['batches']:
                    if b not in obj_to_partition_batches[obj_tuple]:
                        obj_to_partition_batches[obj_tuple].append(b)

        candidate_objects = active_candidate_objects
        batch_s = time.monotonic() - t_batch
        print(
            f"[Stage 3] Independent Repair Partitions for {unit_id}: "
            f"{len(partition_plans)} active partition(s), {len(skipped_intact_partitions)} skipped intact partition(s) | "
            f"{sum(len(p['prefix_roles']) for p in partition_plans)} active prefix(es) -> "
            f"{len(batches)} symbolic batch(es) ({batch_s * 1000:.1f}ms)"
        )
        for plan in partition_plans:
            print(
                f"  [{plan['partitionId']}] edges={plan['activeEdges']} | "
                f"objects={[obj_key_str(k) for k in plan['objects']]} | "
                f"prefixes={[p for p, _ in plan['prefix_roles']]} -> {[b['batch_id'] for b in plan['batches']]}"
            )
        for sk in skipped_intact_partitions:
            print(
                f"  [{sk['partitionId']}] INTACT_ONLY (skipped): "
                f"prefixes={sk['protectedPrefixes']} objects={sk['objects']}"
            )

        closed_modes = {fn: False for fn in slice_obj_to_fn.values()}
        closed_base = problem.modes({'modes': closed_modes})
        baseline_status_by_prefix = {}
        closed_res_by_prefix = {}
        batch_by_id = {}

        for b in batches:
            bid = b['batch_id']
            batch_by_id[bid] = b
            base_q = translator.build_query_from_batch(b, open_objects=[])
            (dev_s2 / 'per_prefix' / f'{bid}_base_query.json').write_text(json.dumps(base_q, indent=2) + '\n')

            env_expr = b['env_expr']
            closed_guar = problem.normalize(b['guar_expr'], {'modes': closed_modes})
            closed_violation = z3.And(closed_base, env_expr, z3.Not(closed_guar))
            save_smt(dev_s3 / 'per_prefix' / f'{bid}_closed_check.smt2', closed_violation)
            closed_res = str(solve(closed_violation, args.timeout_ms))
            bstatus = 'BROKEN' if closed_res == 'sat' else 'INTACT'
            b['closed_violation_check'] = closed_res
            b['baseline_status'] = bstatus
            for p in b['prefixes']:
                closed_res_by_prefix[p] = closed_res
                baseline_status_by_prefix[p] = bstatus

        total_cells = sum(len(plan['objects']) * len(plan['prefix_roles']) for plan in partition_plans)
        total_batch_cells = sum(len(plan['objects']) * len(plan['batches']) for plan in partition_plans)
        consistency_rows = []
        consistency_txt = [
            f"Consistency Check Report for {unit_id}",
            f"Independent Repair Partitions: {len(partition_plans)} active, {len(skipped_intact_partitions)} skipped intact-only",
            f"Symbolic prefix batching: {sum(len(p['prefix_roles']) for p in partition_plans)} active prefix(es) -> {len(batches)} batch(es)",
            f"Active module objects ({len(candidate_objects)}): "
            f"{[obj_key_str(k) for k in candidate_objects]}",
            "",
        ]
        for b in batches:
            consistency_txt.append(
                f"  [{b['partition_id']} / {b['batch_id']}] {len(b['prefixes'])} prefix(es) cover={b['cover_cidrs']} "
                f"| closed_violation={b['closed_violation_check']:5s} ({b['baseline_status']:6s})"
            )
            for p, role in zip(b['prefixes'], b['roles']):
                consistency_rows.append({
                    'partition_id': b['partition_id'],
                    'batch_id': b['batch_id'],
                    'prefix': p,
                    'role': role,
                    'closed_violation_check': b['closed_violation_check'],
                    'baseline_status': b['baseline_status'],
                })

        translator_warnings = sorted(set(translator.warnings))
        if translator_warnings:
            consistency_txt.extend(["", "Coverage Warnings (skipped / unencoded constraints):"])
            for w in translator_warnings:
                consistency_txt.append(f"  [WARN] {w}")

        (dev_s3 / 'consistency_report.json').write_text(json.dumps(consistency_rows, indent=2) + '\n')
        (dev_s3 / 'consistency_check.txt').write_text('\n'.join(consistency_txt) + '\n')

        # ------------------------------------------------------------------
        # Stage 4.1: Per-Object Single-Target Extraction (per Repair Partition)
        # ------------------------------------------------------------------
        print(
            f"[Stage 4.1] Per-object functional subspec for {unit_id} "
            f"({total_batch_cells} partition-local batch-cells across {len(partition_plans)} partition(s); "
            f"{total_cells} prefix-cells)..."
        )
        t_s4 = time.monotonic()
        matrix = {}
        per_object_reports = []
        single_object_solvable_batches = set()
        total_extract_s = 0.0
        dst_ip_name = translator.dst_ip.decl().name()

        for obj_tuple in candidate_objects:
            obj_str = obj_key_str(obj_tuple)
            fn_name = slice_obj_to_fn[obj_tuple]
            obj_dir = dev_s4 / 'by_object' / safe_obj_dirname(obj_tuple)
            obj_dir.mkdir(parents=True, exist_ok=True)
            matrix[obj_str] = {}

            single_modes = {fn: (fn == fn_name) for fn in slice_obj_to_fn.values()}
            open_base = problem.modes({'modes': single_modes})

            obj_readable = [
                "========================================================================",
                f"Single-Object Functional Subspec: {obj_str}  (unit={unit_id})",
                "========================================================================",
                "",
            ]
            obj_prefix_reports = []
            guarded_nonempty = []
            constrained_batch_entries = []
            repaired_broken_prefixes = []
            empty_prefixes = []

            ordered_batches = sorted(
                obj_to_partition_batches[obj_tuple],
                key=lambda b: (not b.get('has_repair', False), b['batch_id']),
            )

            # Partition-wide Gate 1 pre-check on REPAIR batches (~5ms each):
            # If opening `obj_tuple` alone cannot satisfy ANY REPAIR batch in its partition,
            # short-circuit immediately (no wasted QE on PROTECTED batches; every emitted
            # singleton functional subspec is guaranteed to satisfy A -> G on ALL partition prefixes!).
            part_repair_infeasible = False
            if explicit_open_objects is None:
                for b in ordered_batches:
                    if not b.get('has_repair', False):
                        continue
                    bid = b['batch_id']
                    b_prefixes = b['prefixes']
                    b_roles = b['roles']
                    b_label = f"{bid} {b['cover_cidrs']}"
                    p_query = translator.build_query_from_batch(b, open_objects=[obj_tuple])
                    guar_expr = problem.normalize(b['guar_expr'], p_query)
                    feas = solve(z3.And(open_base, b['env_expr'], guar_expr), args.timeout_ms)
                    if feas == z3.unsat:
                        part_repair_infeasible = True
                        for p, role in zip(b_prefixes, b_roles):
                            empty_prefixes.append(p)
                            rec = {
                                'batch_id': bid,
                                'prefix': p,
                                'role': role,
                                'status': 'EMPTY',
                                'clauses': [],
                                'extraction_seconds': 0.0,
                            }
                            matrix[obj_str][p] = rec
                            obj_prefix_reports.append(rec)
                        obj_readable.append(f"[{b_label}] -> EMPTY (cannot satisfy partition REPAIR prefix)")

            if part_repair_infeasible:
                for b in ordered_batches:
                    bid = b['batch_id']
                    for p, role in zip(b['prefixes'], b['roles']):
                        if p in matrix[obj_str]:
                            continue
                        rec = {
                            'batch_id': bid,
                            'prefix': p,
                            'role': role,
                            'status': 'SKIPPED',
                            'clauses': [],
                            'extraction_seconds': 0.0,
                        }
                        matrix[obj_str][p] = rec
                        obj_prefix_reports.append(rec)
                obj_readable.append("(Remaining partition batches skipped: object cannot satisfy all partition REPAIR prefixes alone.)")
                (obj_dir / 'readable.txt').write_text('\n'.join(obj_readable) + '\n')
                per_object_reports.append({
                    'object': obj_str,
                    'function': fn_name,
                    'repairs_broken_prefixes': [],
                    'empty_prefixes': empty_prefixes,
                    'grouped_contracts': [],
                    'per_prefix': obj_prefix_reports,
                })
                continue

            for b in ordered_batches:
                bid = b['batch_id']
                b_prefixes = b['prefixes']
                b_roles = b['roles']
                b_label = f"{bid} {b['cover_cidrs']}"
                p_query = translator.build_query_from_batch(b, open_objects=[obj_tuple])
                env_expr = b['env_expr']
                guar_expr = problem.normalize(b['guar_expr'], p_query)

                # Gate 1: open_feasible (~10ms) -> EMPTY if UNSAT
                feas = solve(z3.And(open_base, env_expr, guar_expr), args.timeout_ms)
                if feas == z3.unsat:
                    for p, role in zip(b_prefixes, b_roles):
                        empty_prefixes.append(p)
                        rec = {
                            'batch_id': bid,
                            'prefix': p,
                            'role': role,
                            'status': 'EMPTY',
                            'clauses': [],
                            'extraction_seconds': 0.0,
                        }
                        matrix[obj_str][p] = rec
                        obj_prefix_reports.append(rec)
                    obj_readable.append(f"[{b_label}] -> EMPTY")
                    continue
                if feas != z3.sat:
                    for p, role in zip(b_prefixes, b_roles):
                        rec = {
                            'batch_id': bid,
                            'prefix': p,
                            'role': role,
                            'status': 'UNKNOWN',
                            'clauses': [],
                            'error': f'open_feasible returned {feas}',
                            'extraction_seconds': 0.0,
                        }
                        matrix[obj_str][p] = rec
                        obj_prefix_reports.append(rec)
                    obj_readable.append(f"[{b_label}] -> UNKNOWN (open_feasible={feas})")
                    continue

                # Gate 2: has_impact (~10ms) -> FREE (True) if ¬guar is UNSAT
                impact = solve(z3.And(open_base, env_expr, z3.Not(guar_expr)), args.timeout_ms)
                if impact == z3.unsat:
                    single_object_solvable_batches.add(bid)
                    for p, role in zip(b_prefixes, b_roles):
                        if role == 'REPAIR':
                            repaired_broken_prefixes.append(p)
                        rec = {
                            'batch_id': bid,
                            'prefix': p,
                            'role': role,
                            'status': 'FREE',
                            'clauses': [],
                            'extraction_seconds': 0.0,
                        }
                        matrix[obj_str][p] = rec
                        obj_prefix_reports.append(rec)
                    obj_readable.append(f"[{b_label}] -> FREE (no impact)")
                    continue

                # Gate 3: CONSTRAINED -> extract once for entire symbolic batch + AST-safe verified cleaning
                q_path = obj_dir / f'{bid}_query.json'
                q_path.write_text(json.dumps(p_query, indent=2) + '\n')
                p_out_dir = obj_dir / 'per_batch' / bid
                p_out_dir.parent.mkdir(parents=True, exist_ok=True)
                try:
                    rep = run(
                        net_path, iface_path, q_path, p_out_dir,
                        args.timeout_ms, emit_raw=args.emit_raw,
                    )
                except Inconclusive as exc:
                    for p, role in zip(b_prefixes, b_roles):
                        rec = {
                            'batch_id': bid,
                            'prefix': p,
                            'role': role,
                            'status': 'UNKNOWN',
                            'clauses': [],
                            'error': str(exc),
                            'extraction_seconds': round(args.timeout_ms / 1000.0, 3),
                        }
                        matrix[obj_str][p] = rec
                        obj_prefix_reports.append(rec)
                    obj_readable.append(f"[{b_label}] -> UNKNOWN ({exc})")
                    continue

                total_extract_s += rep['extraction_seconds']
                if rep['contract_status'] == 'sat':
                    single_object_solvable_batches.add(bid)
                    for p, role in zip(b_prefixes, b_roles):
                        if role == 'REPAIR':
                            repaired_broken_prefixes.append(p)
                else:
                    empty_prefixes.extend(b_prefixes)

                raw_func = z3.And(*z3.parse_smt2_string((p_out_dir / 'functional_subspec.smt2').read_text()))
                cleaned_expr, clean_verified, kept_clauses = clean_subspec_under_env(
                    env_expr,
                    raw_func,
                    owned_fn_names={fn_name},
                    owned_scalar_names=repair_scalar_names,
                    context_base=open_base,
                    timeout_ms=args.timeout_ms,
                )
                save_smt(p_out_dir / 'clean_subspec.smt2', cleaned_expr)
                if rep['contract_status'] == 'sat':
                    guarded_nonempty.append(z3.Implies(b['domain_expr'], cleaned_expr))
                    constrained_batch_entries.append((b_prefixes, cleaned_expr))

                readable_clauses = [summarize_readable_clause(cl) for cl in kept_clauses]
                cell_status = 'CONSTRAINED' if rep['contract_status'] == 'sat' else 'EMPTY'
                pos_cert = 'positive projection' in rep['projection_compaction_certificate']
                for p, role in zip(b_prefixes, b_roles):
                    rec = {
                        'batch_id': bid,
                        'prefix': p,
                        'role': role,
                        'status': cell_status,
                        'contract_status': rep['contract_status'],
                        'positive_projection_certified': pos_cert,
                        'clean_equivalence_verified': clean_verified,
                        'clauses': readable_clauses,
                        'extraction_seconds': round(rep['extraction_seconds'], 3),
                    }
                    matrix[obj_str][p] = rec
                    obj_prefix_reports.append(rec)
                obj_readable.append(
                    f"[{b_label}] -> {cell_status} "
                    f"(pos_cert={'YES' if pos_cert else 'NO'}, "
                    f"clean_eq={'VERIFIED' if clean_verified else 'RAW'}, "
                    f"{rep['extraction_seconds']:.2f}s)"
                )
                for idx, rtext in enumerate(readable_clauses, 1):
                    obj_readable.append(f"  ({idx}) {rtext}")

            # Step 2: Post-Extraction Semantic Grouping across CONSTRAINED batches
            grouped_contracts = group_semantic_contracts(
                constrained_batch_entries,
                dst_ip_name=dst_ip_name,
                timeout_ms=args.timeout_ms,
            )
            grouped_json = []
            if grouped_contracts:
                obj_readable.extend(["", "Grouped Multi-Prefix Functional Subspecs:"])
                for g_idx, g in enumerate(grouped_contracts, 1):
                    g_clauses = [
                        summarize_readable_clause(cl)
                        for cl in flatten_and(g['template_expr'])
                    ]
                    grouped_json.append({
                        'prefixes': g['prefixes'],
                        'cover_cidrs': g['cover_cidrs'],
                        'normalized_prefix_len': g['normalized_prefix_len'],
                        'clauses': g_clauses,
                    })
                    obj_readable.append(
                        f"  Group {g_idx} | prefixes={g['prefixes']} (cover={g['cover_cidrs']}):"
                    )
                    for idx, rtext in enumerate(g_clauses, 1):
                        obj_readable.append(f"    ({idx}) {rtext}")

            if guarded_nonempty:
                save_smt(obj_dir / 'multi_prefix_subspec.smt2', z3.And(*guarded_nonempty))
            (obj_dir / 'readable.txt').write_text('\n'.join(obj_readable) + '\n')

            per_object_reports.append({
                'object': obj_str,
                'function': fn_name,
                'repairs_broken_prefixes': repaired_broken_prefixes,
                'empty_prefixes': empty_prefixes,
                'grouped_contracts': grouped_json,
                'per_prefix': obj_prefix_reports,
            })

        # ------------------------------------------------------------------
        # Stage 4.1b: Shared-Object Per-Reference-Site Decomposition
        #             (only when Stage 4.1 produced a non-empty CONSTRAINED subspec)
        # ------------------------------------------------------------------
        shared_sites_map = discover_shared_reference_sites(sliced_smt, sliced_iface)
        shared_ref_reports = []
        for obj_tuple in candidate_objects:
            fn_name = slice_obj_to_fn[obj_tuple]
            if fn_name not in shared_sites_map:
                continue
            obj_str = obj_key_str(obj_tuple)
            nonempty_batches = [
                b for b in obj_to_partition_batches[obj_tuple]
                if any(matrix[obj_str][p]['status'] == 'CONSTRAINED' for p in b['prefixes'])
            ]
            if not nonempty_batches:
                continue
            parent_objs = shared_sites_map[fn_name]
            print(
                f"[Stage 4.1b] Per-reference-site extraction for non-empty shared object "
                f"{obj_str} on {len(nonempty_batches)} constrained batch(es) across "
                f"{len(parent_objs)} call site(s): {[p['name'] for p in parent_objs]}..."
            )
            ref_res = extract_shared_object_by_call_sites(
                sliced_smt,
                sliced_iface,
                fn_name,
                parent_objs,
                nonempty_batches,
                clean_subspec_under_env,
                repair_scalar_names,
                timeout_ms=args.timeout_ms,
            )

            sites_json = []
            ref_lines = [
                "========================================================================",
                f"Per-Reference-Site Functional Subspecs: {obj_str}",
                "========================================================================",
                "",
            ]
            for s in ref_res['sites']:
                lbl = s['site_label']
                grouped_site = group_semantic_contracts(
                    ref_res['per_site_constrained'][lbl],
                    dst_ip_name=dst_ip_name,
                    timeout_ms=args.timeout_ms,
                )
                g_json = []
                site_repair_prefixes = sorted({
                    p
                    for br in ref_res['batches']
                    if br['per_site'][lbl]['status'] == 'CONSTRAINED'
                    for p, role in zip(br['prefixes'], br['roles'])
                    if role == 'REPAIR'
                })
                site_protected_prefixes = sorted({
                    p
                    for br in ref_res['batches']
                    if br['per_site'][lbl]['status'] == 'CONSTRAINED'
                    for p, role in zip(br['prefixes'], br['roles'])
                    if role != 'REPAIR'
                })
                site_role_tag = (
                    f"REPAIR={site_repair_prefixes}"
                    if site_repair_prefixes
                    else "INTACT / PROTECTED only"
                )
                ref_lines.append(f"### Call Site: {lbl}  ({site_role_tag})")
                for g in grouped_site:
                    g_clauses = [summarize_readable_clause(cl) for cl in flatten_and(g['template_expr'])]
                    g_json.append({
                        'prefixes': g['prefixes'],
                        'cover_cidrs': g['cover_cidrs'],
                        'clauses': g_clauses,
                    })
                    cover_note = f" (CIDR cover: {g['cover_cidrs']})" if g['cover_cidrs'] != g['prefixes'] else ""
                    ref_lines.append(f"  prefixes={g['prefixes']}{cover_note}:")
                    for idx, cl in enumerate(g_clauses, 1):
                        ref_lines.append(f"    ({idx}) {cl}")
                if not g_json:
                    ref_lines.append("  (FREE — no obligations at this call site)")
                ref_lines.append("")
                sites_json.append({
                    'site': lbl,
                    'site_function': s['site_fn'],
                    'repair_prefixes': site_repair_prefixes,
                    'protected_prefixes': site_protected_prefixes,
                    'grouped_contracts': g_json,
                })

            obj_dir = dev_s4 / 'by_object' / safe_obj_dirname(obj_tuple)
            obj_dir.mkdir(parents=True, exist_ok=True)
            (obj_dir / 'reference_sites.txt').write_text('\n'.join(ref_lines))
            ref_entry = {
                'object': obj_str,
                'function': fn_name,
                'overall_shared_status': ref_res['overall_shared_status'],
                'sites': sites_json,
            }
            (obj_dir / 'reference_sites.json').write_text(json.dumps(ref_entry, indent=2) + '\n')
            shared_ref_reports.append(ref_entry)

        # ------------------------------------------------------------------
        # Stage 4.2 & 4.3: Partition-Wide Repair Options (Singleton + MCS Minimal Joint + CC)
        # ------------------------------------------------------------------
        shared_status_by_obj = {
            sr['object']: sr['overall_shared_status'] for sr in shared_ref_reports
        }
        fn_to_obj_tuple = {fn: obj for obj, fn in slice_obj_to_fn.items()}
        joint_needed_batches = []
        joint_reports = []
        joint_readable = [
            "========================================================================",
            f"Partition-Wide Minimal Joint Functional Subspecs + CC Decomposition — {unit_id}",
            "Triggered per partition when no single object satisfies A -> G across all prefixes",
            "========================================================================",
            "",
        ]
        joint_dir = dev_s4 / 'joint'

        for plan in partition_plans:
            part_id = plan['partitionId']
            part_prefixes = [p for p, _ in plan['prefix_roles']]
            aff_set = set(plan.get('affectedEdgeObjects', []))
            singleton_sols = []
            for obj_tuple in plan['objects']:
                obj_str = obj_key_str(obj_tuple)
                if shared_status_by_obj.get(obj_str) == 'SPLIT_REQUIRED':
                    continue
                if all(
                    matrix[obj_str][p]['status'] in ('CONSTRAINED', 'FREE')
                    for p in part_prefixes
                ):
                    singleton_sols.append({
                        'object': obj_str,
                        'function': slice_obj_to_fn[obj_tuple],
                        'on_affected_edge': obj_tuple in aff_set,
                        'shared_status': shared_status_by_obj.get(obj_str),
                    })
            singleton_sols.sort(key=lambda s: (not s['on_affected_edge'], s['object']))
            plan['singleton_solutions'] = singleton_sols
            plan['joint_solutions'] = []

            if singleton_sols:
                continue

            # No single object solves the entire partition -> discover minimal joint sets via
            # StarLoom witness seed + DAG root pruning + multi-batch Enabled_O MCS + child narrowing!
            part_obj_fns = [slice_obj_to_fn[k] for k in plan['objects']]
            aff_fns = [slice_obj_to_fn[k] for k in plan.get('affectedEdgeObjects', [])]
            minimal_joint_sets = discover_partition_minimal_joint_sets(
                problem,
                sliced_smt,
                sliced_iface,
                part_obj_fns,
                plan['batches'],
                singleton_solution_fns=[],
                affected_edge_fns=aff_fns,
                max_joint_sets=3,
                timeout_ms=args.timeout_ms,
            )
            if not minimal_joint_sets:
                continue

            joint_dir.mkdir(parents=True, exist_ok=True)
            print(
                f"[Stage 4.2 & 4.3] Partition {part_id}: no singleton covers all {len(part_prefixes)} prefix(es) "
                f"-> discovered {len(minimal_joint_sets)} minimal joint set(s) via MCS"
            )
            for opt_idx, jset in enumerate(minimal_joint_sets, 1):
                p_joint_fns = list(jset['target_fns'])
                p_joint_objs = [fn_to_obj_tuple[fn] for fn in p_joint_fns if fn in fn_to_obj_tuple]
                p_joint_labels = [obj_key_str(k) for k in p_joint_objs]
                p_joint_modes = {fn: (fn in p_joint_fns) for fn in slice_obj_to_fn.values()}
                joint_open_base = problem.modes({'modes': p_joint_modes})
                opt_tag = f"{part_id.replace('#', '_')}_opt{opt_idx}"
                joint_readable.append(
                    f"=== Partition {part_id} | Joint Option #{opt_idx} ({jset['source']}) "
                    f"targets={p_joint_labels} ==="
                )
                opt_batches_json = []

                for b in plan['batches']:
                    bid = b['batch_id']
                    if b not in joint_needed_batches:
                        joint_needed_batches.append(b)
                    b_label = f"{part_id} / {bid} {b['cover_cidrs']}"
                    p_query = translator.build_query_from_batch(b, open_objects=p_joint_objs)
                    env_expr = b['env_expr']
                    guar_expr = problem.normalize(b['guar_expr'], p_query)

                    feas = solve(z3.And(joint_open_base, env_expr, guar_expr), args.timeout_ms)
                    if feas != z3.sat:
                        b_rep = {
                            'partition_id': part_id,
                            'option_index': opt_idx,
                            'source': jset['source'],
                            'batch_id': bid,
                            'prefixes': b['prefixes'],
                            'status': 'EMPTY' if feas == z3.unsat else 'UNKNOWN',
                            'objects': p_joint_labels,
                            'components': [],
                        }
                        opt_batches_json.append(b_rep)
                        joint_reports.append(b_rep)
                        joint_readable.append(f"  [{b_label}] -> JOINT {feas}")
                        continue

                    impact = solve(z3.And(joint_open_base, env_expr, z3.Not(guar_expr)), args.timeout_ms)
                    if impact == z3.unsat:
                        b_rep = {
                            'partition_id': part_id,
                            'option_index': opt_idx,
                            'source': jset['source'],
                            'batch_id': bid,
                            'prefixes': b['prefixes'],
                            'status': 'FREE',
                            'objects': p_joint_labels,
                            'components': [],
                        }
                        opt_batches_json.append(b_rep)
                        joint_reports.append(b_rep)
                        joint_readable.append(f"  [{b_label}] -> FREE (no impact)")
                        continue

                    q_path = joint_dir / f'{opt_tag}_{bid}_query.json'
                    q_path.write_text(json.dumps(p_query, indent=2) + '\n')
                    p_out_dir = joint_dir / 'per_batch' / f'{opt_tag}_{bid}'
                    p_out_dir.parent.mkdir(parents=True, exist_ok=True)
                    try:
                        rep = run(
                            net_path, iface_path, q_path, p_out_dir,
                            args.timeout_ms, emit_raw=args.emit_raw,
                        )
                    except Inconclusive as exc:
                        b_rep = {
                            'partition_id': part_id,
                            'option_index': opt_idx,
                            'source': jset['source'],
                            'batch_id': bid,
                            'prefixes': b['prefixes'],
                            'status': 'UNKNOWN',
                            'objects': p_joint_labels,
                            'error': str(exc),
                            'components': [],
                        }
                        opt_batches_json.append(b_rep)
                        joint_reports.append(b_rep)
                        joint_readable.append(f"  [{b_label}] -> JOINT UNKNOWN ({exc})")
                        continue
                    total_extract_s += rep['extraction_seconds']

                    raw_func = z3.And(*z3.parse_smt2_string((p_out_dir / 'functional_subspec.smt2').read_text()))
                    cleaned_expr, clean_verified, kept_clauses = clean_subspec_under_env(
                        env_expr,
                        raw_func,
                        owned_fn_names=set(p_joint_fns),
                        owned_scalar_names=repair_scalar_names,
                        context_base=joint_open_base,
                        timeout_ms=args.timeout_ms,
                    )
                    save_smt(p_out_dir / 'clean_subspec.smt2', cleaned_expr)

                    comp_json = []
                    if clean_verified:
                        components = decompose_by_object_connectivity(kept_clauses, p_joint_fns)
                        joint_readable.append(
                            f"  [{b_label}]  (pos_cert={'YES' if 'positive projection' in rep['projection_compaction_certificate'] else 'NO'}, "
                            f"clean_eq=VERIFIED, {rep['extraction_seconds']:.2f}s) "
                            f"-> {len(components)} connected component(s):"
                        )
                        for c_idx, comp in enumerate(components, 1):
                            labels = [short_fn_label(fn) for fn in comp['functions']]
                            if comp['clauses']:
                                save_smt(
                                    p_out_dir / f'component_{c_idx}_{comp["status"].lower()}.smt2',
                                    z3.And(*comp['clauses']) if len(comp['clauses']) > 1 else comp['clauses'][0],
                                )
                            c_entry = {
                                'objects': labels,
                                'separable': comp['separable'],
                                'status': comp['status'],
                                'unary': {
                                    short_fn_label(fn): [summarize_readable_clause(cl) for cl in clist]
                                    for fn, clist in comp['unary_by_fn'].items()
                                },
                                'coupling': [summarize_readable_clause(cl) for cl in comp['coupling_clauses']],
                            }
                            comp_json.append(c_entry)
                            if comp['status'] == 'FREE':
                                joint_readable.append(f"    Component {c_idx} [SEPARABLE / FREE]: {labels[0]}")
                            elif comp['separable']:
                                joint_readable.append(f"    Component {c_idx} [SEPARABLE -> INDEPENDENT]: {labels[0]}")
                                for idx, rtext in enumerate(c_entry['unary'][labels[0]], 1):
                                    joint_readable.append(f"      ({idx}) {rtext}")
                            else:
                                joint_readable.append(
                                    f"    Component {c_idx} [INSEPARABLE COUPLED JOINT]: {' <-> '.join(labels)}"
                                )
                                for lbl, ulist in c_entry['unary'].items():
                                    if ulist:
                                        joint_readable.append(f"      Unary obligations on {lbl}:")
                                        for rtext in ulist:
                                            joint_readable.append(f"        - {rtext}")
                                if c_entry['coupling']:
                                    joint_readable.append("      Cross-object coupling constraints:")
                                    for rtext in c_entry['coupling']:
                                        joint_readable.append(f"        * {rtext}")
                    else:
                        joint_readable.append(
                            f"  [{b_label}]  (clean_eq=RAW; bypassed CC decomposition, kept raw functional_subspec.smt2)"
                        )
                    joint_readable.append("")

                    b_rep = {
                        'partition_id': part_id,
                        'option_index': opt_idx,
                        'source': jset['source'],
                        'batch_id': bid,
                        'prefixes': b['prefixes'],
                        'status': rep['contract_status'],
                        'objects': p_joint_labels,
                        'positive_projection_certified': 'positive projection' in rep['projection_compaction_certificate'],
                        'clean_equivalence_verified': clean_verified,
                        'extraction_seconds': round(rep['extraction_seconds'], 3),
                        'components': comp_json,
                    }
                    opt_batches_json.append(b_rep)
                    joint_reports.append(b_rep)

                plan['joint_solutions'].append({
                    'option_index': opt_idx,
                    'source': jset['source'],
                    'root_objects': [
                        obj_key_str(fn_to_obj_tuple[fn]) for fn in jset['root_fns'] if fn in fn_to_obj_tuple
                    ],
                    'target_objects': p_joint_labels,
                    'batches': opt_batches_json,
                })

        if joint_reports:
            (joint_dir / 'joint_decomposed_readable.txt').write_text('\n'.join(joint_readable) + '\n')

        joint_needed_prefixes = [
            (p, role)
            for b in joint_needed_batches
            for p, role in zip(b['prefixes'], b['roles'])
        ]

        # ------------------------------------------------------------------
        # Stage 4 Summary Matrix (Per Independent Repair Partition + Grouped Contracts)
        # ------------------------------------------------------------------
        stage4_wall_s = time.monotonic() - t_s4
        total_grouped_templates = sum(len(r['grouped_contracts']) for r in per_object_reports)
        col_w = 18
        matrix_lines = [
            "========================================================================",
            f"SpecLoom Per-Object Functional Subspec Matrix — {unit_id}",
            f"  Independent Repair Partitions: {len(partition_plans)} active, {len(skipped_intact_partitions)} skipped intact-only",
            f"  Symbolic batching: {sum(len(p['prefix_roles']) for p in partition_plans)} active prefix(es) -> {len(batches)} batch(es) "
            f"| Partition-local cells: {total_batch_cells} | Grouped templates: {total_grouped_templates}",
            "  Statuses: CONSTRAINED(k)=k clauses | FREE=no impact | EMPTY=unsat | SKIPPED=failed partition [R] | UNKNOWN=timeout",
            "========================================================================",
            "",
        ]
        for plan in partition_plans:
            part_pr = plan['prefix_roles']
            aff_note = f"  affectedEdges={plan['affectedEdges']}" if plan.get('affectedEdges') else ""
            matrix_lines.append(
                f"### Partition {plan['partitionId']}  edges={plan['activeEdges']}{aff_note}  "
                f"repair={plan['repairPrefixes']}  protected={plan['protectedPrefixes']}"
            )
            header = f"{'Module Object':40s} | " + " | ".join(
                f"{p} [{r[0]}]".ljust(col_w) for p, r in part_pr
            )
            matrix_lines.append(header)
            matrix_lines.append("-" * len(header))
            for obj_tuple in plan['objects']:
                obj_str = obj_key_str(obj_tuple)
                cells = []
                for p, _role in part_pr:
                    st = matrix[obj_str][p]
                    if st['status'] == 'CONSTRAINED':
                        cell = f"CONSTRAINED ({len(st['clauses'])})"
                    else:
                        cell = st['status']
                    cells.append(cell.ljust(col_w))
                matrix_lines.append(f"{obj_str:40s} | " + " | ".join(cells))
            if plan.get('singleton_solutions'):
                sol_descs = []
                for s in plan['singleton_solutions']:
                    tags = []
                    if s['on_affected_edge']:
                        tags.append('StarLoom witness')
                    if s.get('shared_status'):
                        tags.append(s['shared_status'])
                    tag_str = f" [{', '.join(tags)}]" if tags else ""
                    sol_descs.append(f"{s['object']}{tag_str}")
                matrix_lines.append(
                    f"  => Partition-Wide Single-Object Repair Options (satisfy ALL {len(part_pr)} prefix(es)): "
                    + " | ".join(sol_descs)
                )
            elif plan.get('joint_solutions'):
                j_descs = [
                    f"Option #{js['option_index']} ({js['source']}): {js['target_objects']}"
                    for js in plan['joint_solutions']
                ]
                matrix_lines.append(
                    f"  => Partition-Wide Minimal Joint Repair Options (satisfy ALL {len(part_pr)} prefix(es)): "
                    + " | ".join(j_descs)
                )
            else:
                matrix_lines.append(
                    f"  => Partition-Wide Repair Options: NONE found in current object set"
                )
            matrix_lines.append("")

        if skipped_intact_partitions:
            matrix_lines.append("Skipped INTACT_ONLY Partitions (provably disjoint from all repairs):")
            for sk in skipped_intact_partitions:
                matrix_lines.append(
                    f"  - {sk['partitionId']}: prefixes={sk['protectedPrefixes']} objects={sk['objects']}"
                )
            matrix_lines.append("")

        if joint_reports:
            matrix_lines.extend([
                "",
                "Joint Fallback + CC Decomposition:",
            ])
            for jr in joint_reports:
                comp_desc = ", ".join(
                    f"{'SEPARABLE' if c['separable'] else 'COUPLED'}({'+'.join(c['objects'])})"
                    for c in jr.get('components', [])
                )
                matrix_lines.append(f"  [{jr['batch_id']}] {jr['prefixes']} -> {jr['status']} | {comp_desc}")

        # Coverage accounting block (fail-closed!)
        matrix_lines.extend(["", "Coverage Accounting:"])
        matrix_lines.append(f"  Uncovered consumer slices: {handoff.get('uncoveredConsumerSlices', [])}")
        if translator_warnings:
            matrix_lines.append(f"  Skipped/unencoded constraints ({len(translator_warnings)}):")
            for w in translator_warnings:
                matrix_lines.append(f"    - {w}")
        else:
            matrix_lines.append("  Skipped/unencoded constraints: none")

        matrix_lines.extend(["", "Grouped Multi-Prefix Functional Subspecs:", ""])
        for obj_rep in per_object_reports:
            g_list = obj_rep['grouped_contracts']
            if not g_list:
                continue
            fixes_tag = (
                f"fixes REPAIR={obj_rep['repairs_broken_prefixes']}"
                if obj_rep['repairs_broken_prefixes']
                else "preserves PROTECTED only"
            )
            matrix_lines.append(
                f"### {obj_rep['object']}  ({fixes_tag})"
            )
            for g in g_list:
                cover_note = f" (CIDR cover: {g['cover_cidrs']})" if g['cover_cidrs'] != g['prefixes'] else ""
                matrix_lines.append(
                    f"  prefixes={g['prefixes']}{cover_note}:"
                )
                for idx, cl in enumerate(g['clauses'], 1):
                    matrix_lines.append(f"    ({idx}) {cl}")
            matrix_lines.append("")

        if shared_ref_reports:
            matrix_lines.extend([
                "Shared-Object Per-Reference-Site Functional Subspecs:",
                "",
            ])
            for sr in shared_ref_reports:
                matrix_lines.append(f"### {sr['object']} (by reference site)")
                for s in sr['sites']:
                    tag = (
                        f"fixes REPAIR={s['repair_prefixes']}"
                        if s['repair_prefixes']
                        else "INTACT / PROTECTED only"
                    )
                    matrix_lines.append(f"  @ {s['site']}  ({tag}):")
                    for g in s['grouped_contracts']:
                        cover_note = f" (CIDR cover: {g['cover_cidrs']})" if g['cover_cidrs'] != g['prefixes'] else ""
                        matrix_lines.append(f"    prefixes={g['prefixes']}{cover_note}:")
                        for idx, cl in enumerate(g['clauses'], 1):
                            matrix_lines.append(f"      ({idx}) {cl}")
                matrix_lines.append("")

        (dev_s4 / 'summary_matrix.txt').write_text('\n'.join(matrix_lines) + '\n')

        unit_report = {
            'unitId': unit_id,
            'prefix_count': len(prefix_roles),
            'active_partition_count': len(partition_plans),
            'skipped_intact_partitions': skipped_intact_partitions,
            'repair_partitions': [
                {
                    'partitionId': p['partitionId'],
                    'activeEdges': p['activeEdges'],
                    'affectedEdges': p.get('affectedEdges', []),
                    'objects': [obj_key_str(k) for k in p['objects']],
                    'affectedEdgeObjects': [obj_key_str(k) for k in p.get('affectedEdgeObjects', [])],
                    'repairPrefixes': p['repairPrefixes'],
                    'protectedPrefixes': p['protectedPrefixes'],
                    'batches': [b['batch_id'] for b in p['batches']],
                    'singleton_solutions': p.get('singleton_solutions', []),
                    'joint_solutions': p.get('joint_solutions', []),
                }
                for p in partition_plans
            ],
            'batch_count': len(batches),
            'evaluated_objects': len(candidate_objects),
            'total_cells': total_cells,
            'total_batch_cells': total_batch_cells,
            'grouped_contract_templates': total_grouped_templates,
            'total_extraction_seconds': round(total_extract_s, 3),
            'stage4_wall_seconds': round(stage4_wall_s, 3),
            'batches': [
                {
                    'batch_id': b['batch_id'],
                    'prefixes': b['prefixes'],
                    'cover_cidrs': b['cover_cidrs'],
                    'baseline_status': b['baseline_status'],
                }
                for b in batches
            ],
            'joint_fallback_prefixes': [p for p, _ in joint_needed_prefixes],
            'coverage_warnings': translator_warnings,
            'per_object': per_object_reports,
            'shared_reference_sites': shared_ref_reports,
            'joint': joint_reports,
        }
        (dev_s4 / 'multi_prefix_report.json').write_text(json.dumps(unit_report, indent=2) + '\n')
        pipeline_summary['units'].append(unit_report)

    shutil.rmtree(raw_handoff_tmp, ignore_errors=True)
    (out / 'pipeline_summary.json').write_text(json.dumps(pipeline_summary, indent=2) + '\n')
    print(f"[✓] Staged pipeline complete -> {out}")


if __name__ == '__main__':
    main()
