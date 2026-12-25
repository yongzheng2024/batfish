"""Exact call-site (reference-site) modular functional subspec extraction for shared objects.

Given a zero-forall macro-mode 2-stage router-local SMT encoding where a child configuration
object `C` (e.g., `r3:prefix_list:private_ips`) is referenced by multiple parent objects
`P_1, ..., P_k` (e.g., `r3:route_map:R3_IN_FROM_C1` and `r3:route_map:R3_IN_FROM_C2`):

  1. Discovers all parent call sites of every repairable object by inspecting `Native_*` macros.
  2. Builds a call-site-split SMT encoding replacing each call to `Active_<C>` inside
     `Native_<P_i>` with a distinct site macro `Active_<C>__at__<P_i>` backed by fresh
     `Function_<C>__at__<P_i>` and `Enabled_<C>__at__<P_i>`.
  3. Extracts the joint call-site functional subspec `Psi(f_1, ..., f_k)` per symbolic batch:
       - Factorizes independent per-site subspecs `Phi_i(f_i)` for every reference site `P_i`
         (so intact sites like `R3_IN_FROM_C1` see ONLY their own obligations, never leaking
         unrelated prefixes from sibling sites like `R3_IN_FROM_C2`!).
       - Synthesizes the shared-object subspec `Phi_shared(f) := Psi(f, ..., f)` by pure
         substitution (zero extra QE calls!).
       - Classifies shared consistency:
           * `SHARED_COMPATIBLE`: `Psi(f, ..., f)` is SAT across all batches (single shared edit).
           * `SPLIT_REQUIRED`:    `Psi(f_1, ..., f_k)` is SAT, but `Psi(f, ..., f)` is UNSAT
             (proves the shared object MUST be detached into per-site copies, and hands back
             both detached functional subspecs!).
           * `INFEASIBLE`:        even `Psi(f_1, ..., f_k)` is UNSAT.
"""
import copy
import re
import z3

from speclens.tools.extract_functional_subspec import Problem
from speclens.utils.functional_subspec import Inconclusive, extract, scalars, solve, walk
from speclens.utils.router_slicer import extract_form_name, extract_symbols, split_top_level_sexprs


def discover_shared_reference_sites(sliced_smt_text, sliced_iface):
    """Map child object fn_name -> sorted list of parent object dicts calling Active_<child>.

    Only returns objects with >= 2 distinct parent call sites inside the 2-stage slice.
    """
    objects_by_fn = {o['function']: o for o in sliced_iface.get('objects', [])}
    active_to_fn = {
        o['activeFunction']: o['function']
        for o in sliced_iface.get('objects', [])
        if o.get('activeFunction') and o.get('repairable', False)
    }
    native_to_obj = {
        o['nativeFunction']: o
        for o in sliced_iface.get('objects', [])
        if o.get('nativeFunction')
    }

    call_sites = {}  # child_fn -> list of parent object dicts
    for form in split_top_level_sexprs(sliced_smt_text):
        if not form.lstrip().startswith('(define-fun'):
            continue
        name = extract_form_name(form)
        if name not in native_to_obj:
            continue
        parent_obj = native_to_obj[name]
        syms = extract_symbols(form)
        for active_sym, child_fn in active_to_fn.items():
            if active_sym in syms and parent_obj['function'] != child_fn:
                call_sites.setdefault(child_fn, []).append(parent_obj)

    shared = {}
    for child_fn, parents in call_sites.items():
        # Deduplicate and sort deterministically by (device, kind, name)
        unique = {p['function']: p for p in parents}
        if len(unique) >= 2:
            shared[child_fn] = sorted(
                unique.values(),
                key=lambda p: (p['device'], p['kind'], p['name']),
            )
    return shared


def _sanitize_site_suffix(parent_obj):
    raw = f"{parent_obj['device']}_{parent_obj['kind']}_{parent_obj['name']}"
    return re.sub(r'[^A-Za-z0-9_]', '_', raw)


def _rewrite_active_calls(form, old_active, new_active):
    """Replace exact SMT symbol `old_active` with `new_active` inside a define-fun S-expr."""
    pattern = re.compile(r'(?<![A-Za-z0-9_.:/-])' + re.escape(old_active) + r'(?![A-Za-z0-9_.:/-])')
    return pattern.sub(new_active, form)


def build_call_site_split_problem(sliced_smt_text, sliced_iface, child_fn, parent_objs):
    """Clone (sliced_smt_text, sliced_iface) splitting `child_fn` into one symbol per parent site.

    Returns (split_problem, site_specs) where each item in `site_specs` is:
      {'parent': parent_obj, 'site_fn': str, 'site_enabled': str, 'site_active': str, 'site_label': str}
    """
    child_obj = next(o for o in sliced_iface['objects'] if o['function'] == child_fn)
    old_active = child_obj['activeFunction']
    old_native = child_obj['nativeFunction']
    old_enabled = child_obj['enabled']
    domain = child_obj['domain']
    rng = child_obj['range']

    parent_native_to_site = {}
    site_specs = []
    extra_decls = []
    extra_defines = []
    new_objects = copy.deepcopy(sliced_iface['objects'])

    # Parameter list matching child's Active_* define-fun signature
    arg_decls = ' '.join(f'(arg{i} {sort})' for i, sort in enumerate(domain))
    arg_uses = ' '.join(f'arg{i}' for i in range(len(domain)))
    domain_smt = ' '.join(domain)

    for parent_obj in parent_objs:
        suffix = _sanitize_site_suffix(parent_obj)
        site_fn = f"{child_fn}__at__{suffix}"
        site_enabled = f"{old_enabled}__at__{suffix}"
        site_active = f"{old_active}__at__{suffix}"
        site_label = f"{parent_obj['device']}:{parent_obj['kind']}:{parent_obj['name']}"

        extra_decls.append(f"(declare-fun {site_fn} ({domain_smt}) {rng})")
        extra_decls.append(f"(declare-fun {site_enabled} () Bool)")
        site_active_def = (
            f"(define-fun {site_active} ({arg_decls}) {rng}\n"
            f"  (ite {site_enabled}\n"
            f"       ({site_fn} {arg_uses})\n"
            f"       ({old_native} {arg_uses})))"
        )
        extra_defines.append(site_active_def)

        site_obj = copy.deepcopy(child_obj)
        site_obj['function'] = site_fn
        site_obj['enabled'] = site_enabled
        site_obj['activeFunction'] = site_active
        site_obj['activeDefinition'] = site_active_def
        site_obj['name'] = f"{child_obj['name']}@{parent_obj['name']}"
        site_obj['repairable'] = True
        site_obj['referenceSite'] = site_label
        new_objects.append(site_obj)

        spec = {
            'parent': parent_obj,
            'site_fn': site_fn,
            'site_enabled': site_enabled,
            'site_active': site_active,
            'site_label': site_label,
        }
        site_specs.append(spec)
        parent_native_to_site[parent_obj['nativeFunction']] = site_active

    # Rebuild SMT text: insert extra declarations right after original child declaration,
    # extra Active_*__at__* right after original Active_<child>, and rewrite parent Native_* bodies.
    out_forms = []
    inserted_decls = False
    inserted_defines = False
    for form in split_top_level_sexprs(sliced_smt_text):
        stripped = form.lstrip()
        if stripped.startswith('(declare-fun') or stripped.startswith('(declare-const'):
            name = extract_form_name(form)
            out_forms.append(form)
            if name == child_fn and not inserted_decls:
                out_forms.extend(extra_decls)
                inserted_decls = True
        elif stripped.startswith('(define-fun'):
            name = extract_form_name(form)
            if name in parent_native_to_site:
                form = _rewrite_active_calls(form, old_active, parent_native_to_site[name])
            out_forms.append(form)
            if name == old_active and not inserted_defines:
                out_forms.extend(extra_defines)
                inserted_defines = True
        else:
            out_forms.append(form)

    if not inserted_decls:
        out_forms = extra_decls + out_forms
    if not inserted_defines:
        out_forms.extend(extra_defines)

    # If every call to old_active in the network was rewritten to per-site macros, the original
    # child_fn is no longer invoked in `base`, so mark it non-repairable in split_iface to keep
    # Problem's repairable-function invariant satisfied!
    still_referenced = any(
        old_active in extract_symbols(f)
        for f in out_forms
        if f.lstrip().startswith('(assert')
        or (f.lstrip().startswith('(define-fun') and extract_form_name(f) != old_active)
    )
    if not still_referenced:
        for obj in new_objects:
            if obj['function'] == child_fn:
                obj['repairable'] = False
                obj['enabled'] = 'false'
                break

    split_smt = '\n'.join(out_forms) + '\n'
    split_iface = copy.deepcopy(sliced_iface)
    split_iface['objects'] = new_objects
    return Problem(split_smt, split_iface), site_specs


def _flatten_and(expr):
    if z3.is_and(expr):
        out = []
        for ch in expr.children():
            out.extend(_flatten_and(ch))
        return out
    return [expr]


def _referenced_fn_names(expr, candidate_names):
    used = set()
    for node in walk(expr):
        if z3.is_app(node) and node.num_args():
            nm = node.decl().name()
            if nm in candidate_names:
                used.add(nm)
    return used


def extract_shared_object_by_call_sites(
    sliced_smt_text,
    sliced_iface,
    child_fn,
    parent_objs,
    batches,
    clean_fn,
    repair_scalar_names,
    timeout_ms=30000,
):
    """Exact bottom-up per-call-site extraction for one shared object across all batches.

    For each batch `b`:
      - Opens ALL call-site symbols `{f_1, ..., f_k}` simultaneously (all other objects closed).
      - Extracts joint call-site subspec `Psi_b(f_1, ..., f_k)` and cleans it under `env_expr`.
      - Factorizes clauses referencing a single `f_i` into per-site obligations `Phi_{b,i}(f_i)`
        (plus any truly coupled multi-site clauses kept separately).
      - Checks shared compatibility by substituting `f_1 = ... = f_k = f_shared` into `Psi_b`
        (zero extra QE calls!).
    """
    split_problem, site_specs = build_call_site_split_problem(
        sliced_smt_text, sliced_iface, child_fn, parent_objs
    )
    site_fn_names = [s['site_fn'] for s in site_specs]
    site_fn_set = set(site_fn_names)
    site_decls = [split_problem.functions[nm] for nm in site_fn_names]
    ref_decl = site_decls[0]
    shared_decl = split_problem.functions.get(child_fn) or z3.Function(
        child_fn,
        *[ref_decl.domain(i) for i in range(ref_decl.arity())],
        ref_decl.range(),
    )

    # Open ONLY the k site functions; keep original child_fn and every other object closed!
    all_repairable = [
        fn for fn, obj in split_problem.objects.items() if obj.get('repairable', False)
    ]
    joint_site_modes = {fn: (fn in site_fn_set) for fn in all_repairable}
    joint_site_base = split_problem.modes({'modes': joint_site_modes})

    batch_results = []
    per_site_constrained = {s['site_label']: [] for s in site_specs}
    shared_merged_exprs = []
    any_split_required = False
    any_infeasible = False
    any_unknown = False

    # Prepare substitution arguments once: f_i(v_0, ..., v_{n-1}) -> f_shared(v_0, ..., v_{n-1})
    arity = shared_decl.arity()
    formal_vars = [z3.Var(i, shared_decl.domain(i)) for i in range(arity)]
    shared_app = shared_decl(*formal_vars)
    merge_subs = [(d, shared_app) for d in site_decls]

    for b in batches:
        bid = b['batch_id']
        env_expr = split_problem.expression(b['env_expr'].sexpr())
        guar_raw = split_problem.expression(b['guar_expr'].sexpr())
        guar_expr = split_problem.normalize(guar_raw, {'modes': joint_site_modes})

        # Gate 1: Joint call-site feasibility
        feas = solve(z3.And(joint_site_base, env_expr, guar_expr), timeout_ms)
        if feas == z3.unsat:
            any_infeasible = True
            batch_results.append({
                'batch_id': bid,
                'prefixes': b['prefixes'],
                'roles': b['roles'],
                'status': 'EMPTY',
                'shared_status': 'EMPTY',
                'per_site': {s['site_label']: {'status': 'EMPTY', 'clauses': []} for s in site_specs},
                'coupled_clauses': [],
            })
            continue
        if feas != z3.sat:
            any_unknown = True
            batch_results.append({
                'batch_id': bid,
                'prefixes': b['prefixes'],
                'roles': b['roles'],
                'status': 'UNKNOWN',
                'shared_status': 'UNKNOWN',
                'per_site': {s['site_label']: {'status': 'UNKNOWN', 'clauses': []} for s in site_specs},
                'coupled_clauses': [],
            })
            continue

        # Gate 2: Impact check (are all sites jointly FREE on this batch?)
        impact = solve(z3.And(joint_site_base, env_expr, z3.Not(guar_expr)), timeout_ms)
        if impact == z3.unsat:
            batch_results.append({
                'batch_id': bid,
                'prefixes': b['prefixes'],
                'roles': b['roles'],
                'status': 'FREE',
                'shared_status': 'FREE',
                'per_site': {s['site_label']: {'status': 'FREE', 'clauses': []} for s in site_specs},
                'coupled_clauses': [],
            })
            continue

        # Gate 3: Extract joint call-site functional subspec Psi(f_1, ..., f_k)
        ext_vars = scalars(env_expr)
        try:
            res = extract(
                z3.And(joint_site_base, env_expr),
                guar_expr,
                site_decls,
                ext_vars,
                timeout_ms,
            )
        except Inconclusive as exc:
            any_unknown = True
            batch_results.append({
                'batch_id': bid,
                'prefixes': b['prefixes'],
                'roles': b['roles'],
                'status': 'UNKNOWN',
                'shared_status': 'UNKNOWN',
                'error': str(exc),
                'per_site': {s['site_label']: {'status': 'UNKNOWN', 'clauses': []} for s in site_specs},
                'coupled_clauses': [],
            })
            continue

        cleaned_expr, clean_verified, kept_clauses = clean_fn(
            env_expr,
            res.functional,
            owned_fn_names=site_fn_set,
            owned_scalar_names=repair_scalar_names,
            context_base=joint_site_base,
            timeout_ms=timeout_ms,
        )

        # Bottom-up merge: Psi(f_shared, ..., f_shared) (zero extra QE calls!)
        merged_shared = z3.simplify(z3.substitute_funs(cleaned_expr, *merge_subs))
        # Check satisfiability of the merged shared-object contract under env_expr!
        merged_sat = solve(z3.And(env_expr, merged_shared), timeout_ms)
        if merged_sat == z3.unsat:
            shared_status = 'SPLIT_REQUIRED'
            any_split_required = True
        elif merged_sat == z3.sat:
            shared_status = 'SHARED_COMPATIBLE'
            shared_merged_exprs.append((b['prefixes'], merged_shared))
        else:
            shared_status = 'UNKNOWN'
            any_unknown = True

        # Factorize clauses by referenced call site!
        per_site_clauses = {s['site_label']: [] for s in site_specs}
        coupled_clauses = []
        fn_to_label = {s['site_fn']: s['site_label'] for s in site_specs}
        for cl in kept_clauses:
            refs = _referenced_fn_names(cl, site_fn_set)
            if len(refs) == 1:
                only_fn = next(iter(refs))
                per_site_clauses[fn_to_label[only_fn]].append(cl)
            elif len(refs) > 1:
                coupled_clauses.append(cl)

        per_site_summary = {}
        for s in site_specs:
            lbl = s['site_label']
            cls = per_site_clauses[lbl]
            if cls:
                site_expr = z3.And(*cls) if len(cls) > 1 else cls[0]
                per_site_constrained[lbl].append((b['prefixes'], site_expr))
                per_site_summary[lbl] = {'status': 'CONSTRAINED', 'clauses': cls}
            elif any(s['site_fn'] in _referenced_fn_names(c, site_fn_set) for c in coupled_clauses):
                per_site_summary[lbl] = {'status': 'COUPLED', 'clauses': []}
            else:
                per_site_summary[lbl] = {'status': 'FREE', 'clauses': []}

        batch_results.append({
            'batch_id': bid,
            'prefixes': b['prefixes'],
            'roles': b['roles'],
            'status': 'CONSTRAINED',
            'shared_status': shared_status,
            'clean_verified': clean_verified,
            'per_site': per_site_summary,
            'coupled_clauses': coupled_clauses,
            'merged_shared_expr': merged_shared,
        })

    # Determine overall shared compatibility status across active (feasible) batches.
    # Unrelated EMPTY batches (e.g., broken prefixes owned by a different object)
    # do NOT downgrade a compatible shared object into PARTIAL_EMPTY.
    if any_split_required:
        overall_shared_status = 'SPLIT_REQUIRED'
    elif any_unknown:
        overall_shared_status = 'UNKNOWN'
    elif shared_merged_exprs:
        overall_shared_status = 'SHARED_COMPATIBLE'
    elif any_infeasible:
        overall_shared_status = 'EMPTY'
    else:
        overall_shared_status = 'FREE'

    return {
        'child_fn': child_fn,
        'sites': site_specs,
        'overall_shared_status': overall_shared_status,
        'batches': batch_results,
        'per_site_constrained': per_site_constrained,
        'shared_merged_exprs': shared_merged_exprs,
    }
