"""Partition-wide Minimal Joint Repair Set Discovery (DAG Root Pruning + Enabled_O MCS + Narrowing).

Given a decoupled RepairPartition P = (O_P, Prefixes_P) where no single object in O_P satisfies
A_R => G_R across ALL prefixes/batches in Prefixes_P simultaneously:
  1. DAG Root Pruning: Using the programmable macro invariant Feasible({RM, child}) == Feasible({RM}),
     restricts joint search to top-level policy roots R_P within the partition.
  2. StarLoom Witness Seed (#0): Immediately tests roots(partition.affectedEdges) if >= 2 roots.
  3. Multi-Batch Shared-Enabled_O MCS (Z3 Optimize + Blocking Clauses): Finds provably
     minimum-cardinality joint subsets S* <= R_P (|S*| >= 2) simultaneously satisfying ALL
     broken batches in P (covering both coupled single-prefix repairs and multi-prefix
     same-partition additive repairs without 2^n enumeration).
  4. Top-Down Child Narrowing: Checks if any root RM in S* can be narrowed to a finer-grained
     child object (prefix_list / community_list) while remaining feasible across all batches in P.
"""
import re

import z3

from speclens.utils.functional_subspec import scalars, solve
from speclens.utils.router_slicer import split_top_level_sexprs


def extract_partition_policy_dag(sliced_smt_text, sliced_iface, partition_obj_fns):
    """Build the policy call DAG within `partition_obj_fns` from `Native_*` define-funs.

    Returns dict with:
      - parent_to_children: {parent_fn: [child_fn, ...]}
      - child_to_parents:   {child_fn: [parent_fn, ...]}
      - root_fns:           [fn, ...] with no parent inside `partition_obj_fns`
    """
    part_set = set(partition_obj_fns)
    active_to_fn = {}
    native_to_fn = {}
    for obj in sliced_iface.get('objects', []):
        fn = obj.get('function')
        if fn in part_set:
            if obj.get('activeFunction'):
                active_to_fn[obj['activeFunction']] = fn
            if obj.get('nativeFunction'):
                native_to_fn[obj['nativeFunction']] = fn

    parent_to_children = {fn: [] for fn in partition_obj_fns}
    child_to_parents = {fn: [] for fn in partition_obj_fns}

    if active_to_fn and native_to_fn:
        active_pat = re.compile(
            r'\b(' + '|'.join(re.escape(a) for a in sorted(active_to_fn, key=len, reverse=True)) + r')\b'
        )
        for form in split_top_level_sexprs(sliced_smt_text):
            m = re.match(r'^\(\s*define-fun\s+(\S+)\s', form)
            if not m:
                continue
            def_name = m.group(1)
            if def_name not in native_to_fn:
                continue
            parent_fn = native_to_fn[def_name]
            for hit in sorted(set(active_pat.findall(form))):
                child_fn = active_to_fn[hit]
                if child_fn != parent_fn:
                    if child_fn not in parent_to_children[parent_fn]:
                        parent_to_children[parent_fn].append(child_fn)
                    if parent_fn not in child_to_parents[child_fn]:
                        child_to_parents[child_fn].append(parent_fn)

    root_fns = [fn for fn in partition_obj_fns if not child_to_parents[fn]]
    if not root_fns:
        root_fns = list(partition_obj_fns)

    return {
        'parent_to_children': parent_to_children,
        'child_to_parents': child_to_parents,
        'root_fns': root_fns,
    }


def is_subset_feasible_across_batches(
    problem, all_repairable_fns, subset_fns, batches, timeout_ms=15000
):
    """Return True iff opening `subset_fns` (closing all others) satisfies EVERY batch in `batches`."""
    subset_set = set(subset_fns)
    modes = {fn: (fn in subset_set) for fn in all_repairable_fns}
    open_base = problem.modes({'modes': modes})
    for b in batches:
        guar = problem.normalize(b['guar_expr'], {'modes': modes})
        res = solve(z3.And(open_base, b['env_expr'], guar), timeout_ms)
        if res != z3.sat:
            return False
    return True


def _rename_batch_scalars(expr, batch_suffix, keep_names):
    """Rename all 0-ary scalar constants in `expr` except those in `keep_names`."""
    subs = []
    for v in scalars(expr):
        name = v.decl().name()
        if name in keep_names or name.startswith('Config_') or name.startswith('Enabled_'):
            continue
        subs.append((v, z3.Const(f'{name}__{batch_suffix}', v.sort())))
    return z3.substitute(expr, *subs) if subs else expr


def _minimize_feasible_subset(
    problem, all_repairable_fns, candidate_fns, batches, timeout_ms
):
    """Greedily drop redundant elements from a feasible subset to guarantee inclusion-minimality."""
    cur = list(candidate_fns)
    i = 0
    while i < len(cur) and len(cur) > 1:
        trial = cur[:i] + cur[i + 1:]
        if is_subset_feasible_across_batches(
            problem, all_repairable_fns, trial, batches, timeout_ms
        ):
            cur = trial
        else:
            i += 1
    return cur


def _narrow_roots_to_children(
    problem, all_repairable_fns, root_subset, parent_to_children, batches, timeout_ms
):
    """Try replacing each root RM in `root_subset` with a finer-grained child object if still feasible."""
    narrowed = list(root_subset)
    for idx, fn in enumerate(list(narrowed)):
        children = parent_to_children.get(fn, [])
        if not children:
            continue
        for ch in children:
            if ch in narrowed:
                continue
            trial = narrowed[:idx] + [ch] + narrowed[idx + 1:]
            if is_subset_feasible_across_batches(
                problem, all_repairable_fns, trial, batches, timeout_ms
            ):
                narrowed = trial
                break
    return narrowed


def discover_partition_minimal_joint_sets(
    problem,
    sliced_smt_text,
    sliced_iface,
    partition_obj_fns,
    partition_batches,
    singleton_solution_fns=(),
    *,
    affected_edge_fns=(),
    max_joint_sets=3,
    max_cardinality=4,
    timeout_ms=15000,
):
    """Discover minimal joint object sets S* (|S*| >= 2) solving EVERY batch in `partition_batches`.

    Returns a list of dicts:
      {
        'root_fns': [...],       # minimal top-level root object functions
        'target_fns': [...],     # narrowed target functions (root or finer child)
        'source': 'starloom_seed' | 'mcs',
        'cardinality': int,
      }
    """
    all_repairable_fns = [
        fn for fn, obj in sorted(problem.objects.items()) if obj.get('repairable', False)
    ]
    dag = extract_partition_policy_dag(sliced_smt_text, sliced_iface, partition_obj_fns)
    root_fns = dag['root_fns']
    parent_to_children = dag['parent_to_children']

    if len(root_fns) < 2 or not partition_batches:
        return []

    singleton_set = set(singleton_solution_fns)
    found_root_sets = []
    results = []

    def _is_superset_of_existing(cand_set):
        if any(s in cand_set for s in singleton_set):
            return True
        return any(prev <= cand_set for prev in found_root_sets)

    # 1. Seed #0: StarLoom per-partition affectedEdges witness roots (instant hit when multi-edge!)
    affected_set = set(affected_edge_fns or ())
    seed_roots = [fn for fn in root_fns if fn in affected_set]
    if len(seed_roots) >= 2 and not _is_superset_of_existing(set(seed_roots)):
        if is_subset_feasible_across_batches(
            problem, all_repairable_fns, seed_roots, partition_batches, timeout_ms
        ):
            minimal = _minimize_feasible_subset(
                problem, all_repairable_fns, seed_roots, partition_batches, timeout_ms
            )
            if len(minimal) >= 2 and not _is_superset_of_existing(set(minimal)):
                found_root_sets.append(set(minimal))
                target_fns = _narrow_roots_to_children(
                    problem, all_repairable_fns, minimal, parent_to_children, partition_batches, timeout_ms
                )
                results.append({
                    'root_fns': minimal,
                    'target_fns': target_fns,
                    'source': 'starloom_seed',
                    'cardinality': len(target_fns),
                })

    if len(results) >= max_joint_sets:
        return results

    # 2. Multi-batch shared-Enabled_O MCS using Z3 Optimize + blocking clauses!
    broken_batches = [
        b for b in partition_batches
        if b.get('baseline_status') == 'BROKEN' or b.get('has_repair')
    ]
    if not broken_batches:
        broken_batches = list(partition_batches)

    fn_to_enabled_var = {}
    keep_names = set()
    for fn in all_repairable_fns:
        en_name = problem.objects[fn]['enabled']
        keep_names.add(en_name)
        if fn in root_fns:
            fn_to_enabled_var[fn] = z3.Bool(en_name)

    non_root_closed = [
        z3.Not(z3.Bool(problem.objects[fn]['enabled']))
        for fn in all_repairable_fns
        if fn not in fn_to_enabled_var
    ]

    opt = z3.Optimize()
    opt.set('timeout', timeout_ms)
    for cl in non_root_closed:
        opt.add(cl)

    for b_idx, b in enumerate(broken_batches):
        suffix = f'mcsb{b_idx}'
        b_base = _rename_batch_scalars(problem.base, suffix, keep_names)
        b_env = _rename_batch_scalars(b['env_expr'], suffix, keep_names)
        b_guar = _rename_batch_scalars(b['guar_expr'], suffix, keep_names)
        opt.add(b_base, b_env, b_guar)

    root_vars = [fn_to_enabled_var[fn] for fn in root_fns]
    opt.add(z3.PbGe([(v, 1) for v in root_vars], 2))
    if max_cardinality < len(root_vars):
        opt.add(z3.PbLe([(v, 1) for v in root_vars], max_cardinality))

    for s_fn in singleton_set:
        if s_fn in fn_to_enabled_var:
            opt.add(z3.Not(fn_to_enabled_var[s_fn]))
    for prev in found_root_sets:
        opt.add(z3.Or(*[z3.Not(fn_to_enabled_var[fn]) for fn in prev if fn in fn_to_enabled_var]))

    for v in root_vars:
        opt.add_soft(z3.Not(v), weight=1)

    max_iters = max_joint_sets * 3
    for _ in range(max_iters):
        if len(results) >= max_joint_sets:
            break
        if opt.check() != z3.sat:
            break
        model = opt.model()
        chosen = [
            fn for fn in root_fns
            if z3.is_true(model.evaluate(fn_to_enabled_var[fn], model_completion=True))
        ]
        if len(chosen) < 2:
            break
        opt.add(z3.Or(*[z3.Not(fn_to_enabled_var[fn]) for fn in chosen]))

        if _is_superset_of_existing(set(chosen)):
            continue
        if not is_subset_feasible_across_batches(
            problem, all_repairable_fns, chosen, partition_batches, timeout_ms
        ):
            continue
        minimal = _minimize_feasible_subset(
            problem, all_repairable_fns, chosen, partition_batches, timeout_ms
        )
        if len(minimal) < 2 or _is_superset_of_existing(set(minimal)):
            continue
        found_root_sets.append(set(minimal))
        if set(minimal) != set(chosen):
            opt.add(z3.Or(*[z3.Not(fn_to_enabled_var[fn]) for fn in minimal]))
        target_fns = _narrow_roots_to_children(
            problem, all_repairable_fns, minimal, parent_to_children, partition_batches, timeout_ms
        )
        results.append({
            'root_fns': minimal,
            'target_fns': target_fns,
            'source': 'mcs',
            'cardinality': len(target_fns),
        })

    return results
