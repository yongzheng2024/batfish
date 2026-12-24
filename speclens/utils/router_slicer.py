"""AST-based 2-stage router-local slicer for zero-forall SpecLoom SMT2 exports.

Slices a full-network zero-forall `network.smt2` (with `define-fun Native_*` /
`Active_*`) + `interface.json` down to a SpecLens-style 2-stage router-local
encoding for a synthesis unit `U` and its direct external peers:

  Boundary inputs (externalContext):
    - `|0_dst-ip|` (plus any referenced packet header variables)
    - `|0_FAILED-NODE_<u>|` and `|0_FAILED-EDGE_...|` touching `U`
    - `|0_<peer>_OVERALL_BEST_None_*|` (direct peers' best routes)
    - `|0_CONTROL-FORWARDING_<peer>_<peerInterface>|` (boundary loop prevention)

  Included 2-stage transfer logic:
    Stage A: Direct external peers' `OVERALL_BEST -> BGP_EXPORT_<peerInterface>`
             (including peer outbound `Active_*` / `Native_*` policies)
    Stage B: Local unit devices' `IMPORT -> BEST -> OVERALL_BEST -> FORWARDING`
             (including local `Active_*` / `Native_*` policies and internal edges)

All other routers, outbound exports leaving `U`, and unreferenced `define-fun` /
`Config_*` / `declare-fun` entries are pruned cleanly.
"""
import re
from pathlib import Path

SYMBOL_RE = re.compile(r'\|[^|]+\||[A-Za-z_][A-Za-z0-9_.:/-]*')
RUNTIME_VAR_RE = re.compile(r'^\|?\d+_')
PEER_OVERALL_BEST_RE = re.compile(r'^\|?\d+_(?P<device>[^_]+)_OVERALL_BEST_None_(?P<field>[A-Za-z0-9]+)\|?$')
CTRL_FWD_RE = re.compile(r'^\|?\d+_CONTROL-FORWARDING_(?P<device>[^_]+)_(?P<iface>.+?)\|?$')
FAILED_NODE_RE = re.compile(r'^\|?\d+_FAILED-NODE_(?P<device>[^_]+)\|?$')
FAILED_EDGE_RE = re.compile(r'^\|?\d+_FAILED-EDGE_(?P<a>[^_]+)_(?P<b>.+)\|?$')


def split_top_level_sexprs(text):
    """Split an SMT-LIB2 document into top-level parenthesized S-expressions."""
    forms = []
    n = len(text)
    i = 0
    depth = 0
    start = None
    in_bar = False
    in_str = False
    while i < n:
        ch = text[i]
        if in_str:
            if ch == '"':
                if i + 1 < n and text[i + 1] == '"':
                    i += 2
                    continue
                in_str = False
        elif in_bar:
            if ch == '|':
                in_bar = False
        else:
            if ch == ';':
                # Line comment
                nl = text.find('\n', i)
                if nl == -1:
                    break
                i = nl + 1
                continue
            elif ch == '"':
                in_str = True
            elif ch == '|':
                in_bar = True
            elif ch == '(':
                if depth == 0:
                    start = i
                depth += 1
            elif ch == ')':
                depth -= 1
                if depth == 0 and start is not None:
                    forms.append(text[start:i + 1])
                    start = None
        i += 1
    return forms


def extract_form_name(form):
    """Return the declared/defined symbol name for declare-fun/declare-const/define-fun."""
    rest = form[1:].lstrip()
    # Skip head keyword (declare-fun, declare-const, define-fun)
    sp = re.search(r'\s+', rest)
    if not sp:
        return None
    after = rest[sp.end():].lstrip()
    if after.startswith('|'):
        end = after.find('|', 1)
        return after[:end + 1] if end != -1 else None
    m = re.match(r'[^\s()]+', after)
    return m.group(0) if m else None


def extract_symbols(form):
    """Return all identifier tokens (including |...| quoted symbols) occurring in form."""
    return set(SYMBOL_RE.findall(form))


def parse_history_enums(path):
    """Parse `0_smt_history_enums.txt` into {device: {'bits': int, 'protocols': {PROTO: int}}}."""
    result = {}
    if path is None or not Path(path).exists():
        return result
    current_dev = None
    header_re = re.compile(r'^\|?\d+_(?P<dev>[^_]+)_OVERALL_BEST_None_history\|?\s*\((?P<bits>\d+)\)')
    for raw_line in Path(path).read_text().splitlines():
        line = raw_line.strip()
        if not line:
            continue
        hm = header_re.match(line)
        if hm:
            current_dev = hm.group('dev')
            result[current_dev] = {'bits': int(hm.group('bits')), 'protocols': {}}
        elif current_dev and ':' in line:
            proto, val = [tok.strip() for tok in line.split(':', 1)]
            if val != 'null':
                result[current_dev]['protocols'][proto.upper()] = int(val)
    return result


def _is_packet_header_var(bare):
    return bare in {
        '0_dst-ip', '0_src-ip', '0_dst-port', '0_src-port',
        '0_ip-protocol', '0_icmp-code', '0_icmp-type',
        '0_tcp-ack', '0_tcp-cwr', '0_tcp-ece', '0_tcp-fin',
        '0_tcp-psh', '0_tcp-rst', '0_tcp-syn', '0_tcp-urg',
    }


def _classify_runtime_var(sym, unit_devices, ext_peer_edges, internal_edges, all_devices=None):
    """Classify a `|0_...|` runtime variable into:
      'header'       : packet header variable (e.g. |0_dst-ip|)
      'local_owned'  : unit device's local routing/forwarding/failure or internal edge
      'peer_export'  : direct peer's BGP_EXPORT_<peerIface>_* feeding into unit
      'peer_boundary': direct peer's OVERALL_BEST_None_* or CONTROL-FORWARDING_<peer>_<peerIface>
      'outside'      : belongs to an unrelated device or outbound export leaving unit
    """
    bare = sym.strip('|')
    if _is_packet_header_var(bare):
        return 'header'

    m_fn = FAILED_NODE_RE.match(bare)
    if m_fn:
        return 'local_owned' if m_fn.group('device') in unit_devices else 'outside'

    m_fe = FAILED_EDGE_RE.match(bare)
    if m_fe:
        a, b = m_fe.group('a'), m_fe.group('b')
        if (a in unit_devices and b in unit_devices):
            return 'local_owned'
        for p, _pi, loc, _li in ext_peer_edges:
            if (a == p and b == loc) or (a == loc and b == p):
                return 'local_owned'
        # Local non-peer interfaces on a unit device (e.g. null_interface, Loopback0, Loopback100)
        if a in unit_devices and (all_devices is None or b not in all_devices):
            return 'local_owned'
        return 'outside'

    m_cf = CTRL_FWD_RE.match(bare)
    if m_cf:
        dev, iface = m_cf.group('device'), m_cf.group('iface')
        if dev in unit_devices:
            return 'local_owned'
        for p, pi, _loc, _li in ext_peer_edges:
            if dev == p and iface == pi:
                return 'peer_boundary'
        return 'outside'

    if bare.startswith('0_DATA-FORWARDING_'):
        rest = bare[len('0_DATA-FORWARDING_'):]
        for dev in unit_devices:
            if rest.startswith(dev + '_'):
                return 'local_owned'
        return 'outside'

    m_ob = PEER_OVERALL_BEST_RE.match(bare)
    if m_ob:
        dev = m_ob.group('device')
        if dev in unit_devices:
            return 'local_owned'
        if any(dev == p for p, _pi, _loc, _li in ext_peer_edges):
            return 'peer_boundary'
        return 'outside'

    # Local device routing states (excluding outbound exports leaving U)
    for dev in unit_devices:
        prefix = f'0_{dev}_'
        if bare.startswith(prefix):
            tail = bare[len(prefix):]
            if (tail.startswith('BGP_EXPORT_')
                    or tail.startswith('BGP_SINGLE-EXPORT_')
                    or tail.startswith('OSPF_EXPORT_')
                    or tail.startswith('OSPF_SINGLE-EXPORT_')):
                # Keep only if this export edge targets another device inside U
                for u_src, u_iface in internal_edges:
                    if u_src == dev and (
                        tail.startswith(f'BGP_EXPORT_{u_iface}_')
                        or tail.startswith(f'BGP_SINGLE-EXPORT_{u_iface}_')
                    ):
                        return 'local_owned'
                return 'outside'
            return 'local_owned'

    # Direct external peer's export edge into U
    for peer, peer_iface, _loc, _li in ext_peer_edges:
        if (bare.startswith(f'0_{peer}_BGP_EXPORT_{peer_iface}_')
                or bare.startswith(f'0_{peer}_BGP_SINGLE-EXPORT_{peer_iface}_')):
            return 'peer_export'

    return 'outside'


def slice_global_network(global_smt_text, global_iface, unit_devices, peer_bindings):
    """Slice global zero-forall network.smt2 + interface.json to a 2-stage router-local slice.

    Returns (sliced_smt_text, sliced_iface_dict, slice_stats_dict).
    """
    unit_set = set(unit_devices)
    all_devices = {row['device'] for row in global_iface.get('routing', [])}
    ext_peer_edges = []
    internal_edges = set()
    for b in peer_bindings:
        local_dev = b['localDevice']
        local_iface = b['localInterface']
        peer_dev = b['peerDevice']
        peer_iface = b.get('peerInterface')
        if local_dev in unit_set and peer_dev in unit_set:
            internal_edges.add((local_dev, local_iface))
            if peer_iface:
                internal_edges.add((peer_dev, peer_iface))
        elif local_dev in unit_set and peer_dev not in unit_set:
            if not peer_iface:
                raise ValueError(f'Missing peerInterface in peerBinding for {peer_dev} -> {local_dev}')
            ext_peer_edges.append((peer_dev, peer_iface, local_dev, local_iface))

    forms = split_top_level_sexprs(global_smt_text)

    datatypes = []
    decls = {}           # sym -> form
    decl_order = []
    define_funs = {}     # sym -> (form, syms)
    define_order = []
    assert_forms = []

    for form in forms:
        stripped = form.lstrip()
        if stripped.startswith('(declare-datatypes'):
            datatypes.append(form)
        elif stripped.startswith('(declare-fun') or stripped.startswith('(declare-const'):
            name = extract_form_name(form)
            if name:
                decls[name] = form
                decl_order.append(name)
        elif stripped.startswith('(define-fun'):
            name = extract_form_name(form)
            if name:
                define_funs[name] = (form, extract_symbols(form))
                define_order.append(name)
        elif stripped.startswith('(assert'):
            assert_forms.append((form, extract_symbols(form)))
        # Ignore trailing (check-sat)

    # Partition assertions into:
    #   - owned_cfg_asserts_by_sym: configuration-only assertions (no |0_...| runtime vars),
    #     indexed by their owned symbols (Config_*, Enabled_*, Function_*, Active_*, Native_*,
    #     or explicit repairParameters in interface.json) so legality guards like
    #     `(=> Enabled_..._community_list_... (not (Function_... #b000000)))` are preserved!
    #   - unconditional_cfg_asserts: configuration-only assertions with no owned symbols (e.g. false)
    #   - policy_guard_asserts: runtime assertions mentioning Enabled_* without BGP_IMPORT/BGP_EXPORT
    #   - core_asserts: assertions whose runtime vars are all allowed and touch local_owned/peer_export
    explicit_repair_params = set(global_iface.get('repairParameters', []))

    def _owned_cfg_symbols(syms):
        return {
            s for s in syms
            if (s.startswith('Config_')
                or s.startswith('Enabled_')
                or s.startswith('Function_')
                or s.startswith('Active_')
                or s.startswith('Native_')
                or s in explicit_repair_params)
        }

    kept_core_asserts = []
    owned_cfg_asserts_by_sym = {}
    unconditional_cfg_asserts = []
    policy_guard_asserts = []
    dst_ip_domain_asserts = []

    for form, syms in assert_forms:
        runtime_vars = [s for s in syms if RUNTIME_VAR_RE.match(s)]
        if not runtime_vars:
            owned = _owned_cfg_symbols(syms)
            if owned:
                for osym in owned:
                    owned_cfg_asserts_by_sym.setdefault(osym, []).append((form, syms))
            else:
                # Never silently drop a symbol-free assertion (e.g. `(assert false)`)
                unconditional_cfg_asserts.append((form, syms))
            continue

        classes = {
            _classify_runtime_var(v, unit_set, ext_peer_edges, internal_edges, all_devices)
            for v in runtime_vars
        }
        if 'outside' in classes:
            continue

        if (any(s.startswith('Enabled_') for s in syms)
                and not any('_BGP_IMPORT_' in v or '_BGP_EXPORT_' in v for v in runtime_vars)):
            # Prepend-only / semantic guard on an export Active_* (mentions OVERALL_BEST + Enabled_*
            # without referencing BGP_IMPORT / BGP_EXPORT); pull in ONLY if that Active_* is kept.
            policy_guard_asserts.append((form, syms))
        elif 'local_owned' in classes or 'peer_export' in classes:
            kept_core_asserts.append((form, syms))
        elif classes == {'header'} and '|0_dst-ip|' in syms:
            # Keep dst-ip prefix domain assertion; skip unrelated L4 port/icmp domain bounds
            dst_ip_domain_asserts.append((form, syms))
        # Else: peer_boundary-only assertions (e.g. r1_OVERALL_BEST_None domain bounds / defaults)
        # are intentionally excluded because peer OVERALL_BEST is an external Stage-1 boundary.

    # Transitive closure over define-fun macros, policy guard assertions, and configuration-only
    # assertions (Config_* bindings + Enabled_*/Function_* legality guards + scalar slot bounds).
    needed_syms = set()
    for _form, syms in kept_core_asserts:
        needed_syms.update(syms)
    for _form, syms in dst_ip_domain_asserts:
        needed_syms.update(syms)
    for _form, syms in unconditional_cfg_asserts:
        needed_syms.update(syms)

    kept_guard_asserts = []
    used_guard_indices = set()
    kept_config_asserts = [f for f, _ in unconditional_cfg_asserts]
    seen_cfg_forms = set(kept_config_asserts)
    changed = True
    while changed:
        changed = False
        # Expand referenced define-funs
        for dname in list(needed_syms):
            if dname in define_funs:
                _, dsyms = define_funs[dname]
                before = len(needed_syms)
                needed_syms.update(dsyms)
                if len(needed_syms) > before:
                    changed = True
        # Pull in policy guard assertions for any Enabled_* or Active_* now in needed_syms
        for idx, (gform, gsyms) in enumerate(policy_guard_asserts):
            if idx in used_guard_indices:
                continue
            active_or_enabled = {
                s for s in gsyms if s.startswith('Enabled_') or s.startswith('Active_')
            }
            if active_or_enabled & needed_syms:
                used_guard_indices.add(idx)
                kept_guard_asserts.append((gform, gsyms))
                before = len(needed_syms)
                needed_syms.update(gsyms)
                if len(needed_syms) > before:
                    changed = True
        # Pull in configuration-only assertions (Config_* bindings + legality guards) transitively
        for sym in list(needed_syms):
            entries = owned_cfg_asserts_by_sym.get(sym)
            if not entries:
                continue
            for cform, csyms in entries:
                if cform not in seen_cfg_forms:
                    seen_cfg_forms.add(cform)
                    kept_config_asserts.append(cform)
                    before = len(needed_syms)
                    needed_syms.update(csyms)
                    if len(needed_syms) > before:
                        changed = True

    # Assemble sliced SMT2 in clean topological order:
    #   datatypes -> declarations -> define-fun macros -> assertions
    kept_decls = [decls[name] for name in decl_order if name in needed_syms]
    kept_defines = [define_funs[name][0] for name in define_order if name in needed_syms]
    kept_asserts = (
        [f for f, _ in dst_ip_domain_asserts]
        + [f for f, _ in kept_core_asserts]
        + [f for f, _ in kept_guard_asserts]
        + kept_config_asserts
    )

    out_lines = []
    if datatypes and ('Result_route' in needed_syms or any('Result_route' in d for d in kept_decls + kept_defines)):
        out_lines.append('; ---- Datatypes ----')
        out_lines.extend(datatypes)
        out_lines.append('')
    out_lines.append('; ---- Declarations ----')
    out_lines.extend(kept_decls)
    out_lines.append('')
    if kept_defines:
        out_lines.append('; ---- Modular Configuration Objects (Zero-Forall Macros) ----')
        out_lines.extend(kept_defines)
        out_lines.append('')
    out_lines.append('; ---- Assertions ----')
    out_lines.extend(kept_asserts)
    out_lines.append('')
    sliced_smt = '\n'.join(out_lines)

    # Build matching sliced interface.json
    declared_names = {name for name in decl_order if name in needed_syms}
    external_context = []
    for name in decl_order:
        if name not in needed_syms:
            continue
        if not RUNTIME_VAR_RE.match(name):
            continue
        cls = _classify_runtime_var(name, unit_set, ext_peer_edges, internal_edges, all_devices)
        bare = name.strip('|')
        if cls in ('header', 'peer_boundary') or FAILED_NODE_RE.match(bare) or FAILED_EDGE_RE.match(bare):
            external_context.append(name)

    ext_peer_edge_pairs = {(p, pi) for p, pi, _loc, _li in ext_peer_edges}

    sliced_objects = [
        obj for obj in global_iface.get('objects', [])
        if obj.get('function') in declared_names
        or obj.get('activeFunction') in needed_syms
    ]
    sliced_connections = []
    for conn in global_iface.get('connections', []):
        cdev = conn.get('device')
        ciface = conn.get('interface')
        cdir = conn.get('direction')
        if cdev in unit_set:
            if cdir == 'IMPORT' or (cdev, ciface) in internal_edges:
                sliced_connections.append(conn)
        elif cdir == 'EXPORT' and (cdev, ciface) in ext_peer_edge_pairs:
            sliced_connections.append(conn)

    sliced_routing = [r for r in global_iface.get('routing', []) if r.get('device') in unit_set]
    sliced_forwarding = [f for f in global_iface.get('forwarding', []) if f.get('device') in unit_set]
    sliced_cfg_consts = [
        c for c in global_iface.get('configurationConstants', [])
        if c in declared_names
    ]
    sliced_repair_params = [
        p for p in global_iface.get('repairParameters', [])
        if p in declared_names
    ]

    sliced_iface = {
        'schemaVersion': global_iface.get('schemaVersion', 2),
        'communityDictionary': global_iface.get('communityDictionary', []),
        'externalContext': sorted(external_context),
        'configurationConstants': sliced_cfg_consts,
        'repairParameters': sliced_repair_params,
        'objects': sliced_objects,
        'connections': sliced_connections,
        'routing': sliced_routing,
        'forwarding': sliced_forwarding,
        'sliceBoundaryMode': 'peer_overall_best',
    }
    stats = {
        'declarations': len(kept_decls),
        'define_funs': len(kept_defines),
        'assertions': len(kept_asserts),
        'objects': len(sliced_objects),
        'external_context_vars': len(external_context),
    }
    return sliced_smt, sliced_iface, stats
