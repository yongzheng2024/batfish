"""Two-step device-level prefix optimization for SpecLoom functional subspecs.

Step 1 (Pre-Extraction): Symbolic Prefix Batching
  Groups prefixes sharing identical unguarded assumption/guarantee bodies
  (A_p^o, G_p^o) AND identical closed-configuration prefix-atom truth vectors
  into non-overlapping symbolic destination batches with exact minimal CIDR
  covers, preserving |0_dst-ip| symbolically so extraction runs once per
  context class instead of once per prefix.

Step 2 (Post-Extraction): Semantic Contract Grouping & Shared Validation
  Merges cleaned CONSTRAINED functional subspecs with equivalent ASTs across
  batches (with argument-position-safe prefix-length normalization for concise
  display), and validates one globally shared repair implementation across all
  batches simultaneously.
"""
from collections import defaultdict
from ipaddress import collapse_addresses, ip_network

import z3

from speclens.utils.functional_subspec import (
    Inconclusive,
    scalars,
    solve,
    validate_candidate,
    walk,
)


def _collapse_cidrs(prefixes):
    """Return exact minimal sorted CIDR strings covering `prefixes`."""
    nets = [ip_network(p, strict=False) for p in prefixes]
    return [str(net) for net in collapse_addresses(nets)]


def _split_non_overlapping(prefixes):
    """Partition `prefixes` into minimal non-overlapping buckets (greedy first-fit).

    Equal-length distinct prefixes never overlap, so this runs in one bucket
    for normal workloads while defensively preventing inconsistent nested
    prefix domains (e.g. /23 + /24) from sharing a single flat membership guard.
    """
    buckets = []  # list of (list[str], list[IPv4Network])
    for p in prefixes:
        net = ip_network(p, strict=False)
        placed = False
        for p_list, net_list in buckets:
            if not any(net.overlaps(existing) for existing in net_list):
                p_list.append(p)
                net_list.append(net)
                placed = True
                break
        if not placed:
            buckets.append(([p], [net]))
    return [p_list for p_list, _ in buckets]


def _dst_domain_expr(dst_ip, cidrs, prefix_match_fn):
    if len(cidrs) == 1:
        return prefix_match_fn(dst_ip, cidrs[0])
    return z3.Or(*[prefix_match_fn(dst_ip, c) for c in cidrs])


def _parse_dst_bitmask_atom(atom, dst_ip):
    """Parse common pure-dst_ip equality atoms into `(mask_int, target_int)` for O(1) eval.

    Handles:
      - (= (bvand |0_dst-ip| M) V)
      - (= ((_ extract 31 lo) |0_dst-ip|) V)
      - (= |0_dst-ip| V)
    Returns `(mask_int, target_int)` or `None` if exotic (handled by Z3 fallback).
    """
    if not (z3.is_eq(atom) and atom.num_args() == 2):
        return None
    lhs, rhs = atom.arg(0), atom.arg(1)
    for a, b in ((lhs, rhs), (rhs, lhs)):
        if not z3.is_bv_value(b):
            continue
        val = b.as_long()
        if z3.eq(a, dst_ip):
            return (0xFFFFFFFF, val)
        if z3.is_app_of(a, z3.Z3_OP_BAND) and a.num_args() == 2:
            x, y = a.arg(0), a.arg(1)
            for u, v in ((x, y), (y, x)):
                if z3.eq(u, dst_ip) and z3.is_bv_value(v):
                    return (v.as_long(), val)
        if z3.is_app_of(a, z3.Z3_OP_EXTRACT) and a.num_args() == 1 and z3.eq(a.arg(0), dst_ip):
            hi, lo = a.params()
            if hi == 31 and 0 <= lo <= 31:
                width = hi - lo + 1
                mask = ((1 << width) - 1) << lo
                return (mask, (val << lo) & 0xFFFFFFFF)
    return None


def _extract_closed_dst_atoms(problem, dst_ip):
    """Extract pure-dst_ip predicates from closed-mode router behavior (excluding global domain)."""
    closed_modes = problem.repair_modes(False)
    closed_base = problem.modes({'modes': closed_modes}) if closed_modes else problem.base

    # Collect Config_* constant bindings so closed Native_* expressions fold to concrete bitvectors
    config_subs = []
    top_asserts = list(closed_base.children()) if z3.is_and(closed_base) else [closed_base]
    for a in top_asserts:
        if z3.is_eq(a) and a.num_args() == 2:
            lhs, rhs = a.arg(0), a.arg(1)
            if (z3.is_const(lhs) and lhs.decl().name().startswith('Config_')
                    and (z3.is_bv_value(rhs) or z3.is_int_value(rhs) or z3.is_bool(rhs) and (z3.is_true(rhs) or z3.is_false(rhs)))):
                config_subs.append((lhs, rhs))

    seen = set()
    atoms = []
    dst_set = {dst_ip}
    for a in top_asserts:
        sc = scalars(a)
        # Skip global destination-domain assertions that ONLY mention dst_ip
        if not (dst_ip in sc and len(sc) > 1):
            continue
        folded = z3.simplify(z3.substitute(a, *config_subs)) if config_subs else a
        for node in walk(folded):
            if not (z3.is_bool(node) and z3.is_app(node)):
                continue
            if z3.is_and(node) or z3.is_or(node) or z3.is_not(node) or z3.is_implies(node):
                continue
            nsc = scalars(node)
            if nsc == dst_set:
                key = node.sexpr()
                if key not in seen:
                    seen.add(key)
                    atoms.append((node, _parse_dst_bitmask_atom(node, dst_ip)))
    return atoms


def _eval_closed_dst_sig(prefix_str, dst_ip, atoms, prefix_match_fn):
    """Evaluate all closed-config dst_ip atoms over prefix `prefix_str` in O(len(atoms))."""
    if not atoms:
        return ()
    net = ip_network(prefix_str, strict=False)
    net_int = int(net.network_address)
    net_mask = int(net.netmask)
    sig = []
    p_match = None
    for node, parsed in atoms:
        if parsed is not None:
            mask, target = parsed
            # If the atom only tests bits fixed across every host in `net` (mask <= net_mask),
            # its truth value is constant across all IPs in `net`.
            if (mask & ~net_mask) == 0:
                sig.append((net_int & mask) == (target & mask))
            elif ((net_int & mask & net_mask) != (target & mask & net_mask)):
                sig.append(False)
            else:
                sig.append('PARTIAL')
        else:
            if p_match is None:
                p_match = prefix_match_fn(dst_ip, prefix_str)
            can_t = (solve(z3.And(p_match, node), 2000) == z3.sat)
            can_f = (solve(z3.And(p_match, z3.Not(node)), 2000) == z3.sat)
            if can_t and not can_f:
                sig.append(True)
            elif can_f and not can_t:
                sig.append(False)
            elif can_t and can_f:
                sig.append('PARTIAL')
            else:
                sig.append('EMPTY')
    return tuple(sig)


def build_symbolic_context_batches(
    translator,
    prefix_roles_map=None,
    *,
    prefix_match_fn=None,
    prefix_filter=None,
    batch_prefix='C',
):
    """Group a UnitTranslator's prefixes into exact symbolic context batches.

    Two prefixes share a batch iff they have:
      1. Identical simplified unguarded assumption body A_p^o,
      2. Identical simplified unguarded guarantee body G_p^o,
      3. Identical closed-configuration dst_ip atom truth vector (guaranteeing
         uniform baseline status and Gate 1/2 feasibility across the batch), and
      4. Non-overlapping destination IP ranges.
    """
    if prefix_match_fn is None:
        from speclens.tools.starloom_to_query import prefix_match_expr
        prefix_match_fn = prefix_match_expr

    ag = translator._build_structured_ag()
    all_prefixes = ag['all_prefixes']
    if prefix_filter is not None:
        allowed = set(prefix_filter)
        all_prefixes = [p for p in all_prefixes if p in allowed]
    roles_map = prefix_roles_map or {}
    closed_atoms = _extract_closed_dst_atoms(translator.problem, translator.dst_ip)

    env_terms_by_prefix = {p: list(ag['failure_clauses']) for p in all_prefixes}
    for ps in ag['peer_sections']:
        for p, _note, clist in ps['per_prefix']:
            if p in env_terms_by_prefix:
                env_terms_by_prefix[p].extend(clist)
    for p in all_prefixes:
        env_terms_by_prefix[p].extend(ag['relational_assumps'].get(p, []))

    grouped = defaultdict(list)
    key_exprs = {}
    for p in all_prefixes:
        goals = ag['guarantees_by_prefix'].get(p, [])
        if not goals:
            raise ValueError(f'Prefix {p} has no translated guarantee in SynthesisUnit')
        terms = env_terms_by_prefix[p]
        a_body = z3.simplify(z3.And(*terms)) if len(terms) > 1 else (
            z3.simplify(terms[0]) if terms else z3.BoolVal(True)
        )
        g_body = z3.simplify(z3.And(*goals)) if len(goals) > 1 else z3.simplify(goals[0])
        atom_sig = _eval_closed_dst_sig(p, translator.dst_ip, closed_atoms, prefix_match_fn)
        sig = (a_body.sexpr(), g_body.sexpr(), atom_sig)
        if sig not in key_exprs:
            key_exprs[sig] = (a_body, g_body)
        grouped[sig].append(p)

    batches = []
    idx = 0
    for sig, plist in grouped.items():
        a_body, g_body = key_exprs[sig]
        for sub_prefixes in _split_non_overlapping(plist):
            idx += 1
            cover_cidrs = _collapse_cidrs(sub_prefixes)
            domain_expr = _dst_domain_expr(translator.dst_ip, cover_cidrs, prefix_match_fn)
            env_expr = (
                z3.And(domain_expr, a_body)
                if not z3.is_true(a_body)
                else domain_expr
            )
            roles = [roles_map.get(p, 'PROTECTED') for p in sub_prefixes]
            batches.append({
                'batch_id': f'{batch_prefix}{idx}',
                'prefixes': list(sub_prefixes),
                'cover_cidrs': cover_cidrs,
                'roles': roles,
                'has_repair': any(r == 'REPAIR' for r in roles),
                'domain_expr': domain_expr,
                'env_body': a_body,
                'env_expr': env_expr,
                'guar_expr': g_body,
            })
    return batches


def _normalize_prefix_len_arg(expr, prefixes, dst_ip_name='0_dst-ip'):
    """Replace concrete prefixLength argument (arg 1) in `(Function_* |0_dst-ip| plen ...)`
    with a symbolic `Int('prefix_len')` when all `prefixes` share one length `plen`.

    Strictly targets argument position 1 of uninterpreted `Function_*` calls whose
    argument 0 is `dst_ip_name`, so unrelated integer literals (e.g., metric == 24)
    are never modified.
    """
    lengths = {ip_network(p, strict=False).prefixlen for p in prefixes}
    if len(lengths) != 1:
        return expr
    plen = next(iter(lengths))
    sym_len = z3.Int('prefix_len')
    memo = {}

    def rewrite(node):
        nid = node.get_id()
        if nid in memo:
            return memo[nid]
        if not z3.is_app(node) or node.num_args() == 0:
            memo[nid] = node
            return node
        decl = node.decl()
        new_args = [rewrite(node.arg(i)) for i in range(node.num_args())]
        if (decl.kind() == z3.Z3_OP_UNINTERPRETED
                and decl.name().startswith('Function_')
                and node.num_args() >= 2
                and z3.is_const(new_args[0])
                and new_args[0].decl().name() == dst_ip_name
                and z3.is_int_value(new_args[1])
                and new_args[1].as_long() == plen):
            new_args[1] = sym_len
        rebuilt = (
            decl(*new_args)
            if any(not z3.eq(new_args[i], node.arg(i)) for i in range(node.num_args()))
            else node
        )
        memo[nid] = rebuilt
        return rebuilt

    return rewrite(expr)


def group_semantic_contracts(
    entries,
    *,
    dst_ip_name='0_dst-ip',
    normalize_prefix_len=True,
    timeout_ms=5000,
):
    """Merge CONSTRAINED `(prefixes, expr)` entries whose functional contracts are equivalent.

    Returns a list of grouped contract dicts:
      - prefixes: combined list of covered prefixes (order-preserving, deduplicated)
      - cover_cidrs: exact minimal CIDR cover strings
      - template_expr: normalized Z3 expression shared by all entries in the group
      - normalized_prefix_len: True if entries had mixed lengths merged via `prefix_len`
      - exact_entries: list of original `(prefixes, expr)` pairs preserved verbatim
    """
    groups = []
    for prefixes, expr in entries:
        norm_expr = (
            _normalize_prefix_len_arg(expr, prefixes, dst_ip_name=dst_ip_name)
            if normalize_prefix_len
            else expr
        )
        matched = None
        for g in groups:
            tmpl = g['norm_expr']
            if z3.eq(norm_expr, tmpl):
                matched = g
                break
            try:
                if solve(z3.Xor(norm_expr, tmpl), timeout_ms) == z3.unsat:
                    matched = g
                    break
            except (z3.Z3Exception, Inconclusive):
                pass
        if matched is not None:
            for p in prefixes:
                if p not in matched['prefix_set']:
                    matched['prefix_set'].add(p)
                    matched['prefixes'].append(p)
            matched['exact_entries'].append((list(prefixes), expr))
        else:
            groups.append({
                'norm_expr': norm_expr,
                'prefixes': list(prefixes),
                'prefix_set': set(prefixes),
                'exact_entries': [(list(prefixes), expr)],
            })

    out = []
    for g in groups:
        lengths = {ip_network(p, strict=False).prefixlen for p in g['prefixes']}
        mixed_lens = len(lengths) > 1
        template_expr = g['norm_expr'] if mixed_lens else g['exact_entries'][0][1]
        out.append({
            'prefixes': g['prefixes'],
            'cover_cidrs': _collapse_cidrs(g['prefixes']),
            'template_expr': template_expr,
            'normalized_prefix_len': mixed_lens,
            'exact_entries': g['exact_entries'],
        })
    return out


def validate_shared_candidate_across_batches(
    problem,
    batches,
    modes,
    candidate_definitions,
    *,
    environment_variables=None,
    timeout_ms=30000,
):
    """Validate ONE globally shared repair implementation across all symbolic batches.

    `candidate_definitions` maps opened function name -> SMT body string (using
    argument0, argument1, ...), or an already-compiled `{z3.FuncDeclRef: z3.ExprRef}`
    mapping from `problem.candidates(...)`.
    Enforces simultaneous realizability (exists Theta . forall batches), catching
    cross-prefix conflicts on non-prefix-keyed UFs (e.g. community-list) and
    shared bounded scalar slots (e.g. MISSING_STATIC).
    """
    if not batches:
        raise ValueError('batches must be non-empty')

    base = problem.modes({'modes': modes})
    env_var_names = (
        environment_variables
        if environment_variables is not None
        else problem.metadata.get('externalContext', [])
    )
    env_vars = problem.external_context(env_var_names)

    if not candidate_definitions:
        cand_map = {}
    elif all(isinstance(k, str) and isinstance(v, str) for k, v in candidate_definitions.items()):
        cand_map = problem.candidates(candidate_definitions)
    elif all(isinstance(k, z3.FuncDeclRef) for k in candidate_definitions.keys()):
        cand_map = candidate_definitions
    else:
        raise TypeError(
            'candidate_definitions must map function names to SMT body strings '
            'or FuncDeclRef to compiled Z3 candidate expressions'
        )

    per_batch = []
    all_valid = True
    for b in batches:
        guar = problem.normalize(b['guar_expr'], {'modes': modes})
        res = validate_candidate(
            base,
            b['env_expr'],
            guar,
            env_vars,
            cand_map,
            timeout_ms,
        )
        per_batch.append({
            'batch_id': b['batch_id'],
            'prefixes': list(b['prefixes']),
            'valid': res['valid'],
            'bad_completion': res.get('bad_completion'),
            'infeasible_context': res.get('infeasible_context'),
            'reason': res.get('reason'),
        })
        if not res['valid']:
            all_valid = False

    return {
        'all_valid': all_valid,
        'batches': per_batch,
    }
