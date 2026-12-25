#!/usr/bin/env python3
"""Translate a StarLoom DeviceContract handoff JSON + Schema v2 interface.json into a
SpecLens/ProgrammableRepair query.json, optionally running extract_functional_subspec.py
and validating candidate implementations.

Supports both:
  - Single-device isolated units (peers modeled via BGP_EXPORT_ENV-<peerIp> in externalContext),
  - Multi-device / 2-stage slice units (internal edges encoded natively, outer boundary peers via
    BGP_EXPORT_ENV-<peerIp>).
"""
import argparse
import ipaddress
import json
from pathlib import Path
import re
import sys

import z3

sys.path.insert(0, str(Path(__file__).resolve().parents[2]))
from speclens.tools.extract_functional_subspec import Problem, run, save_smt
from speclens.utils.functional_subspec import scalars, validate_candidate


ENV_VAR_RE = re.compile(
    r'^\|?\d+_(?:SLICE-[A-Za-z0-9_-]+_)?(?P<device>[^_]+)_BGP_EXPORT_ENV-(?P<peer_ip>[^_]+)_(?P<field>[A-Za-z0-9]+)\|?$'
)
PEER_OVERALL_BEST_RE = re.compile(
    r'^\|?\d+_(?P<device>[^_]+)_OVERALL_BEST_None_(?P<field>[A-Za-z0-9]+)\|?$'
)
PEER_CTRL_FWD_RE = re.compile(
    r'^\|?\d+_CONTROL-FORWARDING_(?P<device>[^_]+)_(?P<iface>.+?)\|?$'
)


def parse_prefix(prefix_text):
    net = ipaddress.IPv4Network(prefix_text, strict=True)
    return int(net.network_address), net.prefixlen


def prefix_match_expr(dst_ip, prefix_text):
    addr_int, plen = parse_prefix(prefix_text)
    if plen == 0:
        return z3.BoolVal(True)
    shift = 32 - plen
    return z3.Extract(31, shift, dst_ip) == z3.BitVecVal(addr_int >> shift, plen)


def index_env_records(problem):
    """Map (local_device, peer_ip) -> {field: z3_expr} from interface.json externalContext."""
    records = {}
    for raw_name in problem.metadata.get('externalContext', []):
        m = ENV_VAR_RE.match(raw_name)
        if not m:
            continue
        key = (m.group('device'), m.group('peer_ip'))
        records.setdefault(key, {})[m.group('field')] = problem.expression(raw_name)
    return records


def index_peer_overall_best_records(problem):
    """Map peer_device -> {field: z3_expr} for 2-stage peer OVERALL_BEST externalContext."""
    records = {}
    for raw_name in problem.metadata.get('externalContext', []):
        m = PEER_OVERALL_BEST_RE.match(raw_name)
        if not m:
            continue
        records.setdefault(m.group('device'), {})[m.group('field')] = problem.expression(raw_name)
    return records


def index_peer_ctrl_forwarding(problem):
    """Map (peer_device, peer_iface) -> z3_expr for boundary CONTROL-FORWARDING variables."""
    out = {}
    for raw_name in problem.metadata.get('externalContext', []):
        m = PEER_CTRL_FWD_RE.match(raw_name)
        if not m:
            continue
        out[(m.group('device'), m.group('iface'))] = problem.expression(raw_name)
    return out


def index_routing(problem):
    """Map device -> {field: z3_expr} from interface.json routing."""
    out = {}
    for row in problem.metadata.get('routing', []):
        best = {k: problem.expression(v) for k, v in row['best'].items() if k != 'record'}
        out[row['device']] = best
    return out


def index_forwarding(problem):
    """Map device -> {interface: {'control': z3_expr, 'data': z3_expr?}}."""
    out = {}
    for row in problem.metadata.get('forwarding', []):
        entry = {'control': problem.expression(row['control'])}
        if 'data' in row and row['data'] is not None:
            entry['data'] = problem.expression(row['data'])
        out.setdefault(row['device'], {})[row['interface']] = entry
    return out


def index_export_connections(problem):
    """Map (device, interface) -> connection dict for EXPORT calls."""
    out = {}
    for conn in problem.metadata.get('connections', []):
        if conn.get('direction') == 'EXPORT':
            out[(conn['device'], conn['interface'])] = conn
    return out


def community_bit_map(problem):
    """Map standard community literal string (e.g. '500:200') -> bit index, plus optional OTHER bit."""
    bits = {}
    other_bit = None
    for entry in problem.metadata.get('communityDictionary', []):
        if entry.get('type') == 'EXACT' and entry.get('literal'):
            bits[entry['literal']] = int(entry['bit'])
        elif entry.get('type') == 'OTHER' and other_bit is None:
            other_bit = int(entry['bit'])
    return bits, other_bit, len(problem.metadata.get('communityDictionary', []))


def lookup_community_mask(communities, bit_map, width, *, other_bit=None, allow_missing=False, warnings=None):
    mask = 0
    missing = []
    for c in communities:
        if c in bit_map:
            mask |= 1 << bit_map[c]
        elif allow_missing and other_bit is not None:
            mask |= 1 << other_bit
            if warnings is not None:
                warnings.append(f'Mapped non-local community {c} to OTHER bit {other_bit}')
        elif allow_missing:
            if warnings is not None:
                warnings.append(f'Ignored non-local community {c} absent from device communityDictionary')
        else:
            missing.append(c)
    if missing:
        raise ValueError(
            f'Communities {missing} referenced in StarLoom contract are absent from '
            f'interface.json communityDictionary ({sorted(bit_map.keys())})'
        )
    return z3.BitVecVal(mask, width)


def exact_bits_mask(bit_map, width):
    mask = 0
    for bit in bit_map.values():
        mask |= 1 << bit
    return z3.BitVecVal(mask, width)


def compare_int(lhs, op, rhs):
    if op == 'EQ':
        return lhs == rhs
    if op == 'NE':
        return lhs != rhs
    if op == 'LT':
        return lhs < rhs
    if op == 'LE':
        return lhs <= rhs
    if op == 'GT':
        return lhs > rhs
    if op == 'GE':
        return lhs >= rhs
    raise ValueError(f'Unsupported integer operator: {op}')


def translate_community_constraint(comm_expr, op, rhs, bit_map, width, *, other_bit=None, warnings=None):
    if width == 0:
        raise ValueError('Contract constrains COMMUNITIES but interface.json has empty communityDictionary')
    zero = z3.BitVecVal(0, width)
    kind = rhs['kind']
    if op == 'CONTAINS':
        val = rhs['value'] if kind == 'COMMUNITY' else rhs['values'][0]
        mask = lookup_community_mask(
            [val], bit_map, width, other_bit=other_bit, allow_missing=True, warnings=warnings
        )
        return (comm_expr & mask) == mask
    if op == 'NOT_CONTAINS':
        val = rhs['value'] if kind == 'COMMUNITY' else rhs['values'][0]
        if val not in bit_map:
            if warnings is not None:
                warnings.append(f'Skipping NOT_CONTAINS for non-local community {val}')
            return z3.BoolVal(True)
        mask = lookup_community_mask([val], bit_map, width)
        return (comm_expr & mask) == zero
    if op == 'CONTAINS_ALL':
        vals = rhs.get('values', [])
        if not vals:
            return z3.BoolVal(True)
        mask = lookup_community_mask(
            vals, bit_map, width, other_bit=other_bit, allow_missing=True, warnings=warnings
        )
        return (comm_expr & mask) == mask
    if op == 'DISJOINT_FROM':
        vals = [v for v in rhs.get('values', []) if v in bit_map]
        if not vals:
            return z3.BoolVal(True)
        mask = lookup_community_mask(vals, bit_map, width)
        return (comm_expr & mask) == zero
    if op in ('EQ', 'NE'):
        raw_vals = rhs.get('values', [])
        vals = [v for v in raw_vals if v in bit_map]
        mask = lookup_community_mask(vals, bit_map, width)
        if len(vals) == len(raw_vals):
            # Exact known community set (including empty set {} -> all bits 0, incl. OTHER bits)
            eq = (comm_expr == mask)
        else:
            emask = exact_bits_mask(bit_map, width)
            eq = (comm_expr & emask) == mask
        return eq if op == 'EQ' else z3.Not(eq)
    raise ValueError(f'Unsupported community operator: {op}')


class UnitTranslator:
    """Translates one StarLoom SynthesisUnit onto a Schema v2 ProgrammableRepair Problem."""

    def __init__(self, problem, unit, closed_world_absent_peers=True, pin_router_ids=True,
                 keep_all_env_vars=False, default_ebgp_med_zero=True, history_enums=None):
        self.problem = problem
        self.unit = unit
        self.closed_world_absent_peers = closed_world_absent_peers
        self.pin_router_ids = pin_router_ids
        self.keep_all_env_vars = keep_all_env_vars
        self.default_ebgp_med_zero = default_ebgp_med_zero
        self.history_enums = history_enums or {}

        self.unit_devices = set(unit['devices'])
        self.env_records = index_env_records(problem)
        self.peer_overall_records = index_peer_overall_best_records(problem)
        self.peer_ctrl_fwd = index_peer_ctrl_forwarding(problem)
        self.peer_boundary_mode = (
            'peer_overall_best'
            if (self.peer_overall_records
                or problem.metadata.get('sliceBoundaryMode') == 'peer_overall_best')
            else 'bgp_export_env'
        )
        self.routing = index_routing(problem)
        self.forwarding = index_forwarding(problem)
        self.export_conns = index_export_connections(problem)
        self.bit_map, self.other_bit, self.comm_width = community_bit_map(problem)
        self.dst_ip = self._find_dst_ip()

        # Peer binding indices:
        #   by_local_and_peer[(local_device, peer_device)] = binding
        #   by_peer[peer_device] = [binding, ...]
        self.by_local_and_peer = {}
        self.by_peer = {}
        self._isolated_prefixes = set()
        for c in self.unit['contracts']:
            for g in c.get('guarantees', []):
                lhs = g['lhs']
                if lhs['field'] == 'PRESENT' and lhs['stage'] in ('BEST_ROUTE', 'FORWARDING'):
                    val = bool(g['rhs']['value'])
                    if (g['op'] == 'EQ' and not val) or (g['op'] == 'NE' and val):
                        self._isolated_prefixes.add(lhs['prefix'])
        for b in unit.get('peerBindings', []):
            self.by_local_and_peer[(b['localDevice'], b['peerDevice'])] = b
            self.by_peer.setdefault(b['peerDevice'], []).append(b)

        self.warnings = []

    def _find_dst_ip(self):
        for raw_name in self.problem.metadata.get('externalContext', []):
            if raw_name.strip('|').endswith('_dst-ip'):
                return self.problem.expression(raw_name)
        raise ValueError('Could not locate dst-ip in interface.json externalContext')

    def _resolve_peer_env(self, peer_device, consumer_device=None):
        """Return (binding, env_record_dict) for an external peer observed by consumer_device."""
        if self.peer_boundary_mode == 'peer_overall_best':
            rec = self.peer_overall_records.get(peer_device)
            if rec is None:
                return None, None
            if consumer_device and (consumer_device, peer_device) in self.by_local_and_peer:
                return self.by_local_and_peer[(consumer_device, peer_device)], rec
            bindings = self.by_peer.get(peer_device, [])
            return (bindings[0] if bindings else None), rec
        if consumer_device and (consumer_device, peer_device) in self.by_local_and_peer:
            b = self.by_local_and_peer[(consumer_device, peer_device)]
            rec = self.env_records.get((b['localDevice'], b['peerIp']))
            if rec is not None:
                return b, rec
        for b in self.by_peer.get(peer_device, []):
            rec = self.env_records.get((b['localDevice'], b['peerIp']))
            if rec is not None:
                return b, rec
        return None, None

    def _as_path_delta(self, binding):
        if self.peer_boundary_mode == 'peer_overall_best':
            return 0
        return int(binding.get('asPathDelta', 1))

    def _env_field_expr(self, rec, field):
        mapping = {
            'PRESENT': 'permitted',
            'AS_PATH_LEN': 'metric',
            'METRIC': 'metric',
            'LOCAL_PREF': 'localPref',
            'MED': 'med',
            'ADMIN_DISTANCE': 'adminDist',
            'COMMUNITIES': 'community',
        }
        key = mapping.get(field)
        return rec.get(key) if key else None

    def _best_field_expr(self, best, field):
        mapping = {
            'PRESENT': 'accepted',
            'AS_PATH_LEN': 'asPathLength',
            'METRIC': 'asPathLength',
            'LOCAL_PREF': 'localPreference',
            'MED': 'med',
            'ADMIN_DISTANCE': 'adminDistance',
            'COMMUNITIES': 'communities',
        }
        key = mapping.get(field)
        return best.get(key) if key else None

    def _translate_assumption(self, contract_device, constraint):
        """Translate one StarLoom assumption SymbolicConstraint into (z3_expr, used_env) or None."""
        lhs = constraint['lhs']
        op = constraint['op']
        rhs = constraint['rhs']
        dev = lhs['device']
        stage = lhs['stage']
        field = lhs['field']
        prefix = lhs['prefix']

        if stage != 'BEST_ROUTE':
            self.warnings.append(f'Skipping non-BEST_ROUTE assumption on {dev}: {constraint}')
            return None

        # If peer is INSIDE this multi-device unit, its route is internal, not an external assumption.
        if dev in self.unit_devices:
            self.warnings.append(
                f'Skipping internal-device assumption on {dev} (already encoded natively in unit)'
            )
            return None

        binding, rec = self._resolve_peer_env(dev, contract_device)
        if rec is None:
            self.warnings.append(
                f'No BGP_EXPORT_ENV found for peer {dev} (consumer {contract_device}); skipping {field}'
            )
            return None

        # Check eBGP reset fields: on eBGP import, Minesweeper resets LP=100 and MED=0 before import policy,
        # so peer-internal LOCAL_PREF is not carried on the wire.
        if not binding.get('isIbgp', False) and field == 'LOCAL_PREF':
            self.warnings.append(
                f'Skipping eBGP neighbor internal LOCAL_PREF assumption on {dev} (not propagated over eBGP)'
            )
            return None

        if field in ('PROTOCOL', 'NEXT_HOP_IP', 'LEARNED_FROM_IBGP', 'ROUTE_SUBTYPE', 'TAG'):
            self.warnings.append(f'Skipping non-wire metadata field {field} on peer {dev}')
            return None

        expr = self._env_field_expr(rec, field)
        if expr is None:
            self.warnings.append(f'Field {field} absent in BGP_EXPORT_ENV for {dev} ({binding["peerIp"]})')
            return None

        guard = prefix_match_expr(self.dst_ip, prefix)

        if field == 'PRESENT':
            val = bool(rhs['value'])
            if op == 'EQ':
                body = expr if val else z3.Not(expr)
            elif op == 'NE':
                body = z3.Not(expr) if val else expr
            else:
                raise ValueError(f'Unsupported PRESENT op: {op}')
            return z3.Implies(guard, body)

        # Non-PRESENT attribute constraints imply the peer route is present when evaluated on wire,
        # or guarded by permitted. Wait: in StarLoom, absent routes fail attribute constraints,
        # so in A_R an attribute assumption on a peer means "permitted AND attr satisfies op".
        permitted = rec['permitted']

        if field == 'COMMUNITIES':
            comm_cond = translate_community_constraint(
                expr, op, rhs, self.bit_map, self.comm_width,
                other_bit=self.other_bit, warnings=self.warnings,
            )
            return z3.Implies(guard, z3.And(permitted, comm_cond))

        # Integer attributes (AS_PATH_LEN, MED, METRIC, ADMIN_DISTANCE, LOCAL_PREF on iBGP)
        lhs_delta = self._as_path_delta(binding) if field == 'AS_PATH_LEN' else 0
        if rhs['kind'] == 'LONG':
            target_val = int(rhs['value']) + lhs_delta
            cmp_expr = compare_int(expr, op, z3.IntVal(target_val))
            return z3.Implies(guard, z3.And(permitted, cmp_expr))

        if rhs['kind'] == 'RELATIVE_REF':
            ref = rhs['refPoint']
            ref_dev = ref['device']
            ref_field = ref['field']
            offset = int(rhs.get('offset', 0))
            if ref_dev in self.unit_devices:
                self.warnings.append(
                    f'Skipping RELATIVE_REF assumption referencing internal device {ref_dev}: {constraint}'
                )
                return None
            ref_binding, ref_rec = self._resolve_peer_env(ref_dev, contract_device)
            if ref_rec is None:
                self.warnings.append(
                    f'No peer env record for RELATIVE_REF peer {ref_dev}; skipping {constraint}'
                )
                return None
            ref_expr = self._env_field_expr(ref_rec, ref_field)
            if ref_expr is None:
                self.warnings.append(f'Field {ref_field} absent for RELATIVE_REF peer {ref_dev}')
                return None
            ref_delta = self._as_path_delta(ref_binding) if ref_field == 'AS_PATH_LEN' else 0
            # u.best + lhs_delta = ENV_u, v.best + ref_delta = ENV_v
            # u.best <op> v.best + offset  <==>  ENV_u <op> ENV_v + (offset + lhs_delta - ref_delta)
            wire_offset = offset + lhs_delta - ref_delta
            rhs_expr = ref_expr if wire_offset == 0 else (ref_expr + z3.IntVal(wire_offset))
            cmp_expr = compare_int(expr, op, rhs_expr)
            return z3.Implies(guard, z3.And(permitted, ref_rec['permitted'], cmp_expr))

        raise ValueError(f'Unsupported assumption RHS kind: {rhs}')

    def _translate_guarantee(self, contract_device, constraint):
        """Translate one StarLoom guarantee SymbolicConstraint into a z3_expr."""
        lhs = constraint['lhs']
        op = constraint['op']
        rhs = constraint['rhs']
        dev = lhs['device']
        stage = lhs['stage']
        field = lhs['field']
        prefix = lhs['prefix']
        qualifier = lhs.get('qualifier')
        guard = prefix_match_expr(self.dst_ip, prefix)

        if dev not in self.unit_devices:
            raise ValueError(f'Guarantee references device {dev} outside unit {sorted(self.unit_devices)}')

        if stage == 'BEST_ROUTE':
            best = self.routing.get(dev)
            if best is None:
                raise ValueError(f'Device {dev} missing from interface.json routing')
            if field in ('PROTOCOL', 'NEXT_HOP_IP', 'LEARNED_FROM_IBGP', 'ROUTE_SUBTYPE', 'TAG'):
                self.warnings.append(f'Skipping unencoded BEST_ROUTE guarantee metadata field {field} on {dev}')
                return None
            expr = self._best_field_expr(best, field)
            if expr is None:
                self.warnings.append(f'Field {field} absent in routing[{dev}].best')
                return None
            if field == 'PRESENT':
                val = bool(rhs['value'])
                body = expr if (val if op == 'EQ' else not val) else z3.Not(expr)
                return z3.Implies(guard, body)
            accepted = best['accepted']
            if field == 'COMMUNITIES':
                comm_cond = translate_community_constraint(
                    expr, op, rhs, self.bit_map, self.comm_width,
                    other_bit=self.other_bit, warnings=self.warnings,
                )
                return z3.Implies(guard, z3.And(accepted, comm_cond))
            if rhs['kind'] == 'LONG':
                return z3.Implies(guard, z3.And(accepted, compare_int(expr, op, z3.IntVal(int(rhs['value'])))))
            if rhs['kind'] == 'RELATIVE_REF':
                ref = rhs['refPoint']
                ref_dev = ref['device']
                ref_field = ref['field']
                offset = int(rhs.get('offset', 0))
                if ref_dev in self.unit_devices:
                    ref_best = self.routing[ref_dev]
                    ref_expr = self._best_field_expr(ref_best, ref_field)
                    ref_ok = ref_best['accepted']
                    adj_offset = offset
                else:
                    ref_binding, ref_rec = self._resolve_peer_env(ref_dev, dev)
                    if ref_rec is None:
                        self.warnings.append(f'Guarantee RELATIVE_REF peer {ref_dev} has no BGP_EXPORT_ENV')
                        return None
                    ref_expr = self._env_field_expr(ref_rec, ref_field)
                    ref_ok = ref_rec['permitted']
                    ref_delta = self._as_path_delta(ref_binding) if ref_field == 'AS_PATH_LEN' else 0
                    # dev.best <op> ref.best + offset  <==>  dev.best <op> (ENV_ref - ref_delta) + offset
                    adj_offset = offset - ref_delta
                rhs_expr = ref_expr if adj_offset == 0 else (ref_expr + z3.IntVal(adj_offset))
                return z3.Implies(guard, z3.And(accepted, ref_ok, compare_int(expr, op, rhs_expr)))
            raise ValueError(f'Unsupported BEST_ROUTE guarantee RHS: {rhs}')

        if stage == 'FORWARDING':
            fwd_ifaces = self.forwarding.get(dev, {})
            if not fwd_ifaces:
                raise ValueError(f'Device {dev} missing from interface.json forwarding')

            # Map peerDevice -> localInterface on dev
            peer_to_iface = {}
            for b in self.unit.get('peerBindings', []):
                if b['localDevice'] == dev:
                    peer_to_iface[b['peerDevice']] = b['localInterface']

            all_ctrls = [v['control'] for _, v in sorted(fwd_ifaces.items())]

            if field == 'PRESENT':
                val = bool(rhs['value'])
                any_fwd = z3.Or(*all_ctrls) if all_ctrls else z3.BoolVal(False)
                body = any_fwd if (val if op == 'EQ' else not val) else z3.Not(any_fwd)
                return z3.Implies(guard, body)

            if field == 'NEXT_HOPS':
                if op == 'EQ':
                    wanted_peers = set(rhs.get('values', []))
                    wanted_ifaces = set()
                    for p in wanted_peers:
                        if p in peer_to_iface:
                            wanted_ifaces.add(peer_to_iface[p])
                        elif p in fwd_ifaces:
                            wanted_ifaces.add(p)
                        else:
                            raise ValueError(f'Unknown next-hop peer/iface {p} on {dev}')
                    clauses = []
                    for iface, entry in sorted(fwd_ifaces.items()):
                        clauses.append(entry['control'] if iface in wanted_ifaces else z3.Not(entry['control']))
                    return z3.Implies(guard, z3.And(*clauses))
                if op in ('CONTAINS', 'NOT_CONTAINS'):
                    peer = rhs['value'] if rhs['kind'] == 'STRING' else rhs['values'][0]
                    iface = peer_to_iface.get(peer, peer)
                    if iface not in fwd_ifaces:
                        raise ValueError(f'Unknown next-hop peer/iface {peer} on {dev}')
                    c = fwd_ifaces[iface]['control']
                    return z3.Implies(guard, c if op == 'CONTAINS' else z3.Not(c))
                if op in ('CONTAINS_ALL', 'DISJOINT_FROM'):
                    clauses = []
                    for peer in rhs.get('values', []):
                        iface = peer_to_iface.get(peer, peer)
                        if iface not in fwd_ifaces:
                            raise ValueError(f'Unknown next-hop peer/iface {peer} on {dev}')
                        c = fwd_ifaces[iface]['control']
                        clauses.append(c if op == 'CONTAINS_ALL' else z3.Not(c))
                    return z3.Implies(guard, z3.And(*clauses) if clauses else z3.BoolVal(True))
                raise ValueError(f'Unsupported NEXT_HOPS op: {op}')

            if field == 'NEXT_HOP_COUNT':
                count_expr = z3.Sum(*[z3.If(c, z3.IntVal(1), z3.IntVal(0)) for c in all_ctrls])
                return z3.Implies(guard, compare_int(count_expr, op, z3.IntVal(int(rhs['value']))))

            if field == 'LOCALLY_ACCEPTED':
                # Local sink acceptance is natively encoded via CONNECTED/LOCAL routing on dev.
                self.warnings.append(
                    f'Skipping FORWARDING/LOCALLY_ACCEPTED on {dev} (covered natively by local routing)'
                )
                return None

            if field == 'LOAD_BALANCING_MATCH':
                k = int(qualifier)
                val = bool(rhs['value'])
                count_expr = z3.Sum(*[z3.If(c, z3.IntVal(1), z3.IntVal(0)) for c in all_ctrls])
                eq_k = count_expr == z3.IntVal(k)
                body = eq_k if (val if op == 'EQ' else not val) else z3.Not(eq_k)
                return z3.Implies(guard, body)

            if field == 'DATA_PLANE_PERMITTED':
                val = bool(rhs['value'])
                if qualifier:
                    iface = peer_to_iface.get(qualifier, qualifier)
                    entry = fwd_ifaces[iface]
                    data_expr = entry.get('data', entry['control'])
                    body = data_expr if (val if op == 'EQ' else not val) else z3.Not(data_expr)
                else:
                    checks = [z3.Implies(e['control'], e.get('data', e['control'])) for e in fwd_ifaces.values()]
                    all_ok = z3.And(*checks) if checks else z3.BoolVal(True)
                    body = all_ok if (val if op == 'EQ' else not val) else z3.Not(all_ok)
                return z3.Implies(guard, body)

            if field == 'WAYPOINT_ALL_PATHS':
                # WAYPOINT_ALL_PATHS(q) is a multi-hop path property (even when q is also a direct
                # peer, traffic may reach q via another neighbor such as r3 -> r1 -> r2). Local
                # single-hop next-hop obligations belong in NEXT_HOPS / LOAD_BALANCING_MATCH.
                self.warnings.append(
                    f'Skipping multi-hop WAYPOINT_ALL_PATHS({qualifier}) on {dev}; covered by local NEXT_HOPS/ECMP'
                )
                return None

        raise ValueError(f'Unsupported guarantee stage/field: {stage}/{field}')

    def _translate_export_guarantee(self, eg):
        """Optional explicit EXPORT edge guarantee (for isolated export-policy repair tests)."""
        dev = eg['device']
        iface = eg['interface']
        prefix = eg['prefix']
        conn = self.export_conns.get((dev, iface))
        if conn is None:
            raise ValueError(f'No EXPORT connection found for ({dev}, {iface}) in interface.json')
        out = {k: self.problem.expression(v) for k, v in conn['output'].items() if k != 'record'}
        guard = prefix_match_expr(self.dst_ip, prefix)
        clauses = []
        if 'accepted' in eg:
            clauses.append(out['accepted'] if eg['accepted'] else z3.Not(out['accepted']))
        if 'asPathLength' in eg:
            clauses.append(out['asPathLength'] == z3.IntVal(int(eg['asPathLength'])))
        if 'communitiesContains' in eg:
            mask = lookup_community_mask(eg['communitiesContains'], self.bit_map, self.comm_width)
            clauses.append((out['communities'] & mask) == mask)
        if 'communitiesNotContains' in eg:
            mask = lookup_community_mask(eg['communitiesNotContains'], self.bit_map, self.comm_width)
            clauses.append((out['communities'] & mask) == z3.BitVecVal(0, self.comm_width))
        return z3.Implies(guard, z3.And(*clauses))

    def _is_isolated_prefix(self, prefix):
        """Return True if G_R requires local device to have NO route / NO forwarding for prefix."""
        return prefix in self._isolated_prefixes

    def _translate_assumption_body(self, contract_device, constraint):
        """Translate one StarLoom assumption into (peer_key, is_relational, body_expr) without prefix guard."""
        lhs = constraint['lhs']
        op = constraint['op']
        rhs = constraint['rhs']
        dev = lhs['device']
        stage = lhs['stage']
        field = lhs['field']

        if stage != 'BEST_ROUTE':
            self.warnings.append(f'Skipping non-BEST_ROUTE assumption on {dev}: {constraint}')
            return None
        if dev in self.unit_devices:
            self.warnings.append(
                f'Skipping internal-device assumption on {dev} (already encoded natively in unit)'
            )
            return None

        binding, rec = self._resolve_peer_env(dev, contract_device)
        if rec is None:
            self.warnings.append(
                f'No peer boundary record found for peer {dev} (consumer {contract_device}); skipping {field}'
            )
            return None
        if not binding.get('isIbgp', False) and field == 'LOCAL_PREF':
            self.warnings.append(
                f'Skipping eBGP neighbor internal LOCAL_PREF assumption on {dev} (not propagated over eBGP)'
            )
            return None
        if field in ('PROTOCOL', 'NEXT_HOP_IP', 'LEARNED_FROM_IBGP', 'ROUTE_SUBTYPE', 'TAG'):
            self.warnings.append(f'Skipping non-wire metadata field {field} on peer {dev}')
            return None

        expr = self._env_field_expr(rec, field)
        if expr is None:
            self.warnings.append(f'Field {field} absent in boundary record for {dev}')
            return None

        if field == 'PRESENT':
            val = bool(rhs['value'])
            if op == 'EQ':
                body = expr if val else z3.Not(expr)
            elif op == 'NE':
                body = z3.Not(expr) if val else expr
            else:
                raise ValueError(f'Unsupported PRESENT op: {op}')
            return dev, False, body

        permitted = rec['permitted']
        if field == 'COMMUNITIES':
            comm_cond = translate_community_constraint(
                expr, op, rhs, self.bit_map, self.comm_width,
                other_bit=self.other_bit, warnings=self.warnings,
            )
            return dev, False, z3.And(permitted, comm_cond)

        lhs_delta = self._as_path_delta(binding) if field == 'AS_PATH_LEN' else 0
        if rhs['kind'] == 'LONG':
            target_val = int(rhs['value']) + lhs_delta
            cmp_expr = compare_int(expr, op, z3.IntVal(target_val))
            return dev, False, z3.And(permitted, cmp_expr)

        if rhs['kind'] == 'RELATIVE_REF':
            ref = rhs['refPoint']
            ref_dev = ref['device']
            ref_field = ref['field']
            offset = int(rhs.get('offset', 0))
            if ref_dev in self.unit_devices:
                self.warnings.append(
                    f'Skipping RELATIVE_REF assumption referencing internal device {ref_dev}: {constraint}'
                )
                return None
            ref_binding, ref_rec = self._resolve_peer_env(ref_dev, contract_device)
            if ref_rec is None:
                self.warnings.append(
                    f'No peer boundary record for RELATIVE_REF peer {ref_dev}; skipping {constraint}'
                )
                return None
            ref_expr = self._env_field_expr(ref_rec, ref_field)
            if ref_expr is None:
                self.warnings.append(f'Field {ref_field} absent for RELATIVE_REF peer {ref_dev}')
                return None
            ref_delta = self._as_path_delta(ref_binding) if ref_field == 'AS_PATH_LEN' else 0
            wire_offset = offset + lhs_delta - ref_delta
            rhs_expr = ref_expr if wire_offset == 0 else (ref_expr + z3.IntVal(wire_offset))
            cmp_expr = compare_int(expr, op, rhs_expr)
            return dev, True, z3.And(permitted, ref_rec['permitted'], cmp_expr)

        raise ValueError(f'Unsupported assumption RHS kind: {rhs}')

    def _translate_guarantee_body(self, contract_device, constraint):
        """Translate one StarLoom guarantee into body_expr without prefix guard."""
        guarded = self._translate_guarantee(contract_device, constraint)
        if guarded is None:
            return None
        # _translate_guarantee wraps in Implies(guard, body)
        if z3.is_implies(guarded):
            return guarded.arg(1)
        return guarded

    def _build_structured_ag(self, prefix_filter=None):
        """Build structured A-G sections shared by build_query() and render_assume_guarantee_smt2()."""
        all_prefixes = []
        seen_prefixes = set()
        allowed_prefixes = set(prefix_filter) if prefix_filter is not None else None
        for c in self.unit['contracts']:
            for p in list(c.get('repairPrefixes', [])) + list(c.get('protectedPrefixes', [])):
                if allowed_prefixes is not None and p not in allowed_prefixes:
                    continue
                if p not in seen_prefixes:
                    seen_prefixes.add(p)
                    all_prefixes.append(p)
        if not all_prefixes:
            raise ValueError('SynthesisUnit has no target prefixes matching filter')

        single_prefix = (len(all_prefixes) == 1)

        def maybe_guard(p, expr):
            if single_prefix:
                return expr
            return z3.Implies(prefix_match_expr(self.dst_ip, p), expr)

        # 1. Explicit packet destination prefix domain
        domain_expr = (
            prefix_match_expr(self.dst_ip, all_prefixes[0])
            if single_prefix
            else z3.Or(*[prefix_match_expr(self.dst_ip, p) for p in all_prefixes])
        )

        # 2. Zero node/link failures in the baseline symbolic environment
        failure_clauses = []
        for raw_name in self.problem.metadata.get('externalContext', []):
            bare = raw_name.strip('|')
            if '_FAILED-NODE_' in bare or '_FAILED-EDGE_' in bare or '_FAILED-INTERNAL_' in bare:
                expr = self.problem.expression(raw_name)
                if z3.is_bool(expr):
                    failure_clauses.append(z3.Not(expr))
                else:
                    failure_clauses.append(expr == z3.IntVal(0))

        # Collect StarLoom symbolic assumptions grouped by (peer, prefix) and relational by prefix
        peer_starloom_assumps = {}   # (peer, prefix) -> [expr]
        relational_assumps = {}      # prefix -> [expr]
        med_constrained_peers = set()
        for c in self.unit['contracts']:
            dev = c['device']
            for a in c.get('assumptions', []):
                p = a['lhs']['prefix']
                if p not in seen_prefixes:
                    continue
                if a['lhs']['field'] == 'MED':
                    med_constrained_peers.add(a['lhs']['device'])
                res = self._translate_assumption_body(dev, a)
                if res is None:
                    continue
                peer_dev, is_rel, body = res
                if is_rel:
                    relational_assumps.setdefault(p, []).append(body)
                else:
                    peer_starloom_assumps.setdefault((peer_dev, p), []).append(body)

        # 3. Per-peer boundary sections
        peer_sections = []  # list of {'peer', 'peerInterface', 'localDevice', 'localInterface', 'per_prefix': [(p, role_note, clauses)]}
        if self.peer_boundary_mode == 'peer_overall_best':
            for b in self.unit.get('peerBindings', []):
                peer = b['peerDevice']
                if peer in self.unit_devices:
                    continue
                rec = self.peer_overall_records.get(peer)
                if rec is None:
                    continue
                peer_iface = b.get('peerInterface', '')
                ctrl_fwd = self.peer_ctrl_fwd.get((peer, peer_iface))
                advertised = set(b.get('advertisedPrefixes', []))
                fwd_map = b.get('peerForwardsToLocalByPrefix', {})
                proto_map = b.get('peerProtocolByPrefix', {})
                hist_info = self.history_enums.get(peer, {})
                hist_bits = int(hist_info.get('bits', 0))
                hist_protos = hist_info.get('protocols', {})

                per_p_entries = []
                for p in all_prefixes:
                    _, plen = parse_prefix(p)
                    isolated = self._is_isolated_prefix(p)
                    clauses = []
                    extra_assumps = peer_starloom_assumps.get((peer, p), [])

                    if p in advertised:
                        proto = proto_map.get(p, 'BGP').upper()
                        role_note = f'advertises ({proto})'
                        clauses.append(rec['permitted'] == z3.BoolVal(True))
                        if 'prefixLength' in rec:
                            clauses.append(rec['prefixLength'] == z3.IntVal(plen))
                        if 'adminDist' in rec:
                            clauses.append(rec['adminDist'] >= z3.IntVal(0))
                            clauses.append(rec['adminDist'] < z3.IntVal(256))
                        if 'metric' in rec:
                            if proto in ('CONNECTED', 'STATIC'):
                                clauses.append(rec['metric'] == z3.IntVal(0))
                            else:
                                clauses.append(rec['metric'] >= z3.IntVal(0))
                                clauses.append(rec['metric'] < z3.IntVal(256))
                        if 'community' in rec and self.comm_width > 0 and proto in ('CONNECTED', 'STATIC'):
                            clauses.append(rec['community'] == z3.BitVecVal(0, self.comm_width))
                        if 'history' in rec and hist_bits > 0 and proto in hist_protos:
                            clauses.append(
                                rec['history'] == z3.BitVecVal(hist_protos[proto], hist_bits)
                            )
                        # Add StarLoom symbolic assumptions (e.g., COMMUNITIES, AS_PATH_LEN)
                        for ea in extra_assumps:
                            # Strip redundant top-level permitted when already asserted true
                            if z3.is_and(ea) and len(ea.children()) == 2 and z3.eq(ea.arg(0), rec['permitted']):
                                clauses.append(ea.arg(1))
                            elif not z3.eq(ea, rec['permitted']):
                                clauses.append(ea)
                        if ctrl_fwd is not None:
                            clauses.append(ctrl_fwd == z3.BoolVal(False))
                    elif fwd_map.get(p, False) and not isolated:
                        role_note = 'forwards to local (loop-blocked)'
                        if ctrl_fwd is not None:
                            clauses.append(ctrl_fwd == z3.BoolVal(True))
                        # Well-formed bounds so peer BGP_EXPORT remains satisfiable
                        if 'prefixLength' in rec:
                            clauses.append(
                                z3.Implies(rec['permitted'], rec['prefixLength'] == z3.IntVal(plen))
                            )
                        if 'adminDist' in rec:
                            clauses.append(
                                z3.Implies(rec['permitted'], z3.And(rec['adminDist'] >= 0, rec['adminDist'] < 256))
                            )
                        if 'metric' in rec:
                            clauses.append(
                                z3.Implies(rec['permitted'], z3.And(rec['metric'] >= 0, rec['metric'] < 256))
                            )
                        for ea in extra_assumps:
                            clauses.append(ea)
                    else:
                        role_note = 'no route'
                        clauses.append(rec['permitted'] == z3.BoolVal(False))
                        if 'community' in rec and self.comm_width > 0:
                            clauses.append(rec['community'] == z3.BitVecVal(0, self.comm_width))
                        if ctrl_fwd is not None:
                            clauses.append(ctrl_fwd == z3.BoolVal(False))
                        for ea in extra_assumps:
                            clauses.append(ea)

                    per_p_entries.append((p, role_note, clauses))

                peer_sections.append({
                    'peer': peer,
                    'peerInterface': peer_iface,
                    'localDevice': b['localDevice'],
                    'localInterface': b.get('localInterface', ''),
                    'per_prefix': per_p_entries,
                })
        else:
            # Legacy isolated single-device BGP_EXPORT_ENV mode
            for b in self.unit.get('peerBindings', []):
                peer = b['peerDevice']
                if peer in self.unit_devices:
                    continue
                rec = self.env_records.get((b['localDevice'], b['peerIp']))
                if rec is None:
                    continue
                advertised = set(b.get('advertisedPrefixes', []))
                permitted = rec['permitted']
                per_p_entries = []
                for p in all_prefixes:
                    _, plen = parse_prefix(p)
                    clauses = []
                    if 'prefixLength' in rec:
                        clauses.append(
                            z3.Implies(permitted, rec['prefixLength'] == z3.IntVal(plen))
                        )
                    if self.closed_world_absent_peers and 'advertisedPrefixes' in b and p not in advertised:
                        clauses.append(z3.Not(permitted))
                    if self.pin_router_ids and 'routerId' in rec and b.get('peerRouterId') is not None:
                        clauses.append(
                            z3.Implies(permitted, rec['routerId'] == z3.IntVal(int(b['peerRouterId'])))
                        )
                    if 'metric' in rec:
                        min_as = 1 if not b.get('isIbgp', False) else 0
                        clauses.append(
                            z3.Implies(permitted, z3.And(rec['metric'] >= z3.IntVal(min_as), rec['metric'] < z3.IntVal(256)))
                        )
                        clauses.append(z3.Implies(z3.Not(permitted), rec['metric'] == z3.IntVal(0)))
                    if 'med' in rec:
                        if (self.default_ebgp_med_zero and not b.get('isIbgp', False)
                                and peer not in med_constrained_peers):
                            clauses.append(rec['med'] == z3.IntVal(0))
                        else:
                            clauses.append(
                                z3.Implies(permitted, z3.And(rec['med'] >= z3.IntVal(0), rec['med'] < z3.IntVal(1 << 32)))
                            )
                            clauses.append(z3.Implies(z3.Not(permitted), rec['med'] == z3.IntVal(0)))
                    if 'prefixLength' in rec:
                        clauses.append(
                            z3.Implies(permitted, z3.And(rec['prefixLength'] >= z3.IntVal(0), rec['prefixLength'] <= z3.IntVal(32)))
                        )
                        clauses.append(z3.Implies(z3.Not(permitted), rec['prefixLength'] == z3.IntVal(0)))
                    if 'localPref' in rec:
                        clauses.append(
                            z3.Implies(permitted, z3.And(rec['localPref'] >= z3.IntVal(0), rec['localPref'] < z3.IntVal(1 << 32)))
                        )
                        clauses.append(z3.Implies(z3.Not(permitted), rec['localPref'] == z3.IntVal(0)))
                    if 'adminDist' in rec:
                        clauses.append(
                            z3.Implies(permitted, z3.And(rec['adminDist'] >= z3.IntVal(0), rec['adminDist'] < z3.IntVal(256)))
                        )
                        clauses.append(z3.Implies(z3.Not(permitted), rec['adminDist'] == z3.IntVal(0)))
                    if 'routerId' in rec:
                        clauses.append(z3.Implies(permitted, rec['routerId'] >= z3.IntVal(0)))
                        clauses.append(z3.Implies(z3.Not(permitted), rec['routerId'] == z3.IntVal(0)))
                    if 'community' in rec and self.comm_width > 0:
                        clauses.append(
                            z3.Implies(z3.Not(permitted), rec['community'] == z3.BitVecVal(0, self.comm_width))
                        )
                    clauses.extend(peer_starloom_assumps.get((peer, p), []))
                    per_p_entries.append((p, 'env', clauses))

                peer_sections.append({
                    'peer': peer,
                    'peerInterface': b.get('peerInterface', ''),
                    'localDevice': b['localDevice'],
                    'localInterface': b.get('localInterface', ''),
                    'per_prefix': per_p_entries,
                })

        # 4. Local guarantees grouped by prefix
        guarantees_by_prefix = {p: [] for p in all_prefixes}
        for c in self.unit['contracts']:
            dev = c['device']
            for g in c.get('guarantees', []):
                p = g['lhs']['prefix']
                if p not in seen_prefixes:
                    continue
                body = self._translate_guarantee_body(dev, g)
                if body is not None:
                    guarantees_by_prefix[p].append(body)
        for eg in self.unit.get('exportGuarantees', []):
            p = eg['prefix']
            if p not in seen_prefixes:
                continue
            guarded = self._translate_export_guarantee(eg)
            body = guarded.arg(1) if z3.is_implies(guarded) else guarded
            guarantees_by_prefix[p].append(body)

        # Assemble flat env_clauses & guarantee_clauses
        env_clauses = [domain_expr] + list(failure_clauses)
        for ps in peer_sections:
            for p, _note, clist in ps['per_prefix']:
                if clist:
                    env_clauses.append(maybe_guard(p, z3.And(*clist) if len(clist) > 1 else clist[0]))
        for p in all_prefixes:
            for rclause in relational_assumps.get(p, []):
                env_clauses.append(maybe_guard(p, rclause))

        guarantee_clauses = []
        for p in all_prefixes:
            glist = guarantees_by_prefix.get(p, [])
            for gexpr in glist:
                guarantee_clauses.append(maybe_guard(p, gexpr))

        if not guarantee_clauses:
            raise ValueError('Translated guarantee is empty')

        return {
            'all_prefixes': all_prefixes,
            'single_prefix': single_prefix,
            'domain_expr': domain_expr,
            'failure_clauses': failure_clauses,
            'peer_sections': peer_sections,
            'relational_assumps': relational_assumps,
            'guarantees_by_prefix': guarantees_by_prefix,
            'env_clauses': env_clauses,
            'guarantee_clauses': guarantee_clauses,
        }

    def render_assume_guarantee_smt2(self, prefix_filter=None, prefix_roles_map=None):
        """Render a clean SpecLens-style satisfaction_assume_guarantee_<dev>.smt2 document."""
        ag = self._build_structured_ag(prefix_filter=prefix_filter)
        single = ag['single_prefix']
        roles = prefix_roles_map or {}

        def _fmt(expr):
            return ' '.join(expr.sexpr().split())

        def _guard_line(p, expr):
            if single:
                return f'(assert {_fmt(expr)})'
            return f'(assert (=> {_fmt(prefix_match_expr(self.dst_ip, p))} {_fmt(expr)}))'

        lines = [
            f'; Satisfaction assume-guarantee (StarLoom -> SpecLoom, boundary={self.peer_boundary_mode})',
            f'; Unit: {self.unit["unitId"]}',
            f'; Prefixes: ' + ', '.join(
                f'{p} [{roles[p]}]' if p in roles else p for p in ag['all_prefixes']
            ),
            '; Boundary control-forwarding decisions are coupled with peer route cases',
            '',
            '; ********************************************************************',
            '; Prefix Domain & Baseline No-Failure Environment',
            '; ********************************************************************',
            f'(assert {_fmt(ag["domain_expr"])})',
        ]
        if ag['failure_clauses']:
            lines.append(f'(assert {_fmt(z3.And(*ag["failure_clauses"]))})')

        lines.extend([
            '',
            '; ********************************************************************',
            '; Assume: Peer Best Routes',
            '; ********************************************************************',
        ])
        for ps in ag['peer_sections']:
            peer = ps['peer']
            p_if = ps['peerInterface']
            l_dev = ps['localDevice']
            l_if = ps['localInterface']
            edge_info = f' ({p_if} -> {l_dev}:{l_if})' if p_if else f' (-> {l_dev}:{l_if})'
            lines.append('')
            lines.append(f'; Peer: {peer}{edge_info}')
            for p, note, clist in ps['per_prefix']:
                if not clist:
                    continue
                conj = z3.And(*clist) if len(clist) > 1 else clist[0]
                if not single:
                    lines.append(f';   prefix {p}: {note}')
                else:
                    lines.append(f';   status: {note}')
                lines.append(_guard_line(p, conj))

        has_rel = any(ag['relational_assumps'].get(p) for p in ag['all_prefixes'])
        if has_rel:
            lines.extend([
                '',
                '; Cross-Peer Symbolic Relational Assumptions (StarLoom A_R)',
            ])
            for p in ag['all_prefixes']:
                for rclause in ag['relational_assumps'].get(p, []):
                    lines.append(_guard_line(p, rclause))

        lines.extend([
            '',
            '; ********************************************************************',
            '; Guarantee: Local Best Route & Local Control-Forwarding Decisions',
            '; ********************************************************************',
        ])
        for p in ag['all_prefixes']:
            glist = ag['guarantees_by_prefix'].get(p, [])
            if not glist:
                continue
            tag = f' [{roles[p]}]' if p in roles else ''
            lines.append('')
            lines.append(f'; Prefix: {p}{tag}')
            for gexpr in glist:
                lines.append(_guard_line(p, gexpr))
        lines.append('')
        return '\n'.join(lines)

    def _build_query_payload(self, environment, guarantee, open_objects=None, extra_candidates=None):
        """Assemble a Schema v2 query dict from prebuilt Z3 environment & guarantee expressions."""
        if open_objects is not None:
            wanted_targets = set(open_objects)
        else:
            wanted_targets = set()
            for c in self.unit['contracts']:
                for obj in c.get('repairedObjects', []):
                    wanted_targets.add((obj['device'], obj['kind'], obj['name']))

        modes = {}
        matched_targets = set()
        for fn_name, obj in self.problem.objects.items():
            if not obj.get('repairable', False):
                continue
            key = (obj['device'], obj['kind'], obj['name'])
            if key in wanted_targets:
                modes[fn_name] = True
                matched_targets.add(key)
            else:
                modes[fn_name] = False

        unmatched = wanted_targets - matched_targets
        if unmatched:
            # StarLoom concrete witnesses may create fresh helper objects (e.g., SL_DENY_*)
            # referenced inside an already-opened parent route-map; skip those with a warning.
            if open_objects is None and matched_targets:
                for u in sorted(unmatched):
                    self.warnings.append(
                        f'Skipping newly-synthesized witness object {u} not present in baseline interface.json'
                    )
            else:
                raise ValueError(
                    f'Repaired targets {sorted(unmatched)} are not repairable objects in interface.json '
                    f'(available repairable: '
                    f'{[(o["device"], o["kind"], o["name"]) for o in self.problem.objects.values() if o.get("repairable")]})'
                )

        if self.keep_all_env_vars or self.peer_boundary_mode == 'peer_overall_best':
            env_vars = sorted(
                self.problem.expression(v).sexpr()
                for v in self.problem.metadata.get('externalContext', [])
            )
        else:
            env_vars = sorted(v.sexpr() for v in scalars(environment))

        query = {
            'modes': modes,
            'environment': environment.sexpr(),
            'environment_variables': env_vars,
            'guarantee': guarantee.sexpr(),
        }
        if extra_candidates:
            query['candidates'] = extra_candidates
        return query

    def build_query_from_batch(self, batch, open_objects=None, extra_candidates=None):
        """Build a query dict directly from a symbolic context batch without rescanning the unit."""
        return self._build_query_payload(
            batch['env_expr'],
            batch['guar_expr'],
            open_objects=open_objects,
            extra_candidates=extra_candidates,
        )

    def build_query(self, extra_candidates=None, prefix_filter=None, open_objects=None):
        ag = self._build_structured_ag(prefix_filter=prefix_filter)
        environment = z3.And(*ag['env_clauses'])
        guarantee = z3.And(*ag['guarantee_clauses'])
        return self._build_query_payload(
            environment,
            guarantee,
            open_objects=open_objects,
            extra_candidates=extra_candidates,
        )


def parse_open_objects(spec):
    if not spec:
        return None
    out = []
    for tok in spec.split(','):
        tok = tok.strip()
        if not tok:
            continue
        parts = tok.split(':', 2)
        if len(parts) != 3:
            raise ValueError(f'Invalid --open-objects entry (expected device:kind:name): {tok}')
        out.append((parts[0], parts[1], parts[2]))
    return out


def unit_prefixes_with_roles(unit):
    items = []
    role_by_prefix = {}
    order = []
    for c in unit['contracts']:
        for p in c.get('repairPrefixes', []):
            if p not in role_by_prefix:
                order.append(p)
            role_by_prefix[p] = 'REPAIR'
        for p in c.get('protectedPrefixes', []):
            if p not in role_by_prefix:
                order.append(p)
                role_by_prefix[p] = 'PROTECTED'
    for p in order:
        items.append((p, role_by_prefix[p]))
    return items


def run_per_prefix_extraction(
    network_path, interface_path, problem, translator, unit, extract_out,
    *, open_objects=None, candidates=None, timeout_ms=60000
):
    if extract_out.exists():
        raise ValueError('Choose a new output directory: ' + str(extract_out))
    extract_out.mkdir(parents=True)
    per_prefix_dir = extract_out / 'per_prefix'
    per_prefix_dir.mkdir()

    prefix_roles = unit_prefixes_with_roles(unit)
    per_prefix_reports = []
    guarded_subspecs = []
    all_sat = True
    total_extract_s = 0.0
    summary_lines = [
        f"Unit: {unit['unitId']}  (mode=per-prefix factored multi-prefix extraction)",
        f"Prefixes ({len(prefix_roles)}): " + ", ".join(f"{p} [{r}]" for p, r in prefix_roles),
        "",
    ]

    for p, role in prefix_roles:
        safe = p.replace('/', '_')
        p_dir = per_prefix_dir / safe
        q_path = per_prefix_dir / f'{safe}_query.json'
        p_query = translator.build_query(prefix_filter=[p], open_objects=open_objects)
        q_path.write_text(json.dumps(p_query, indent=2) + '\n')
        rep = run(network_path, interface_path, q_path, p_dir, timeout_ms)
        total_extract_s += rep['extraction_seconds']
        status = rep['contract_status']
        if status != 'sat':
            all_sat = False
        subspec_expr = z3.And(*z3.parse_smt2_string((p_dir / 'functional_subspec.smt2').read_text()))
        guarded_subspecs.append(z3.Implies(prefix_match_expr(translator.dst_ip, p), subspec_expr))
        per_prefix_reports.append({
            'prefix': p,
            'role': role,
            'contract_status': status,
            'positive_projection_certified': 'positive projection' in rep['projection_compaction_certificate'],
            'applications': rep['applications'],
            'hidden_scalars': rep['hidden_scalars'],
            'extraction_seconds': round(rep['extraction_seconds'], 3),
            'subspec_path': str(p_dir / 'functional_subspec.smt2'),
        })
        summary_lines.append(
            f"=== [{role}] {p} | status={status} | "
            f"cert={'pos' if 'positive projection' in rep['projection_compaction_certificate'] else 'xor'} | "
            f"apps={rep['applications']} hidden={rep['hidden_scalars']} | {rep['extraction_seconds']:.2f}s ==="
        )
        summary_lines.append(str(subspec_expr))
        summary_lines.append("")

    combined_expr = z3.And(*guarded_subspecs)
    combined_path = extract_out / 'combined_functional_subspec.smt2'
    save_smt(combined_path, combined_expr)

    joint_candidate_report = None
    if candidates:
        # Validate the SINGLE fixed candidate implementation across every prefix partition P_i
        # (mathematically equivalent to validating over the union of disjoint prefixes, while
        # avoiding disjunctive QE blowup in the feasibility projection check).
        cand_map = problem.candidates(candidates)
        per_prefix_val = {}
        all_valid = True
        for p, _ in prefix_roles:
            p_query = translator.build_query(
                extra_candidates=candidates, prefix_filter=[p], open_objects=open_objects
            )
            p_base = problem.modes(p_query)
            p_env = problem.expression(p_query['environment'])
            p_guar = problem.normalize(problem.expression(p_query['guarantee']), p_query)
            p_ext = problem.external_context(p_query['environment_variables'])
            res = validate_candidate(p_base, p_env, p_guar, p_ext, cand_map, timeout_ms)
            per_prefix_val[p] = res
            if not res.get('valid', False):
                all_valid = False
        joint_candidate_report = {
            'valid': all_valid,
            'same_candidate_for_all_prefixes': True,
            'per_prefix': per_prefix_val,
        }
        summary_lines.append("=== MULTI-PREFIX CANDIDATE VALIDATION (ONE FIXED CANDIDATE) ===")
        summary_lines.append(json.dumps(joint_candidate_report, indent=2))

    report = {
        'unitId': unit['unitId'],
        'prefix_mode': 'per-prefix',
        'all_prefixes_sat': all_sat,
        'prefix_count': len(prefix_roles),
        'total_extraction_seconds': round(total_extract_s, 3),
        'combined_functional_subspec': str(combined_path),
        'per_prefix': per_prefix_reports,
    }
    if joint_candidate_report is not None:
        report['joint_candidate_validation'] = joint_candidate_report
    (extract_out / 'multi_prefix_report.json').write_text(json.dumps(report, indent=2) + '\n')
    (extract_out / 'summary.txt').write_text('\n'.join(summary_lines) + '\n')
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--handoff', required=True, type=Path, help='StarLoom handoff.json')
    parser.add_argument('--unit', default=None, help='SynthesisUnit unitId (defaults to first unit)')
    parser.add_argument('--network', required=True, type=Path, help='ProgrammableRepair network.smt2')
    parser.add_argument('--interface', required=True, type=Path, help='Schema v2 interface.json')
    parser.add_argument('--query-out', required=True, type=Path, help='Output query.json path')
    parser.add_argument('--extract-out', default=None, type=Path,
                        help='Optional output dir to run extract_functional_subspec.py immediately')
    parser.add_argument('--prefix-mode', choices=('per-prefix', 'joint'), default='per-prefix',
                        help='Multi-prefix extraction strategy (default: per-prefix factored + combined)')
    parser.add_argument('--open-objects', default=None,
                        help='Optional comma-separated device:kind:name override for opened repair objects')
    parser.add_argument('--candidates', default=None, type=Path,
                        help='Optional JSON file mapping Function_* -> SMT2 candidate body')
    parser.add_argument('--no-closed-world-absent-peers', action='store_true',
                        help='Do NOT add (not ENV_peer.permitted) for peers absent from advertisedPrefixes')
    parser.add_argument('--timeout', type=int, default=60000)
    args = parser.parse_args()

    handoff = json.loads(args.handoff.read_text())
    units = handoff['synthesisUnits']
    if args.unit is None:
        unit = units[0]
    else:
        unit = next((u for u in units if u['unitId'] == args.unit), None)
        if unit is None:
            raise SystemExit(f'Unit {args.unit} not found in {[u["unitId"] for u in units]}')

    problem = Problem(args.network.read_text(), json.loads(args.interface.read_text()))
    candidates = json.loads(args.candidates.read_text()) if args.candidates else None
    open_objects = parse_open_objects(args.open_objects)

    translator = UnitTranslator(
        problem,
        unit,
        closed_world_absent_peers=not args.no_closed_world_absent_peers,
    )
    query = translator.build_query(extra_candidates=candidates, open_objects=open_objects)
    args.query_out.parent.mkdir(parents=True, exist_ok=True)
    args.query_out.write_text(json.dumps(query, indent=2) + '\n')

    summary = {
        'unitId': unit['unitId'],
        'modes': query['modes'],
        'environment_variable_count': len(query['environment_variables']),
        'warnings': translator.warnings,
        'query_path': str(args.query_out),
    }

    if args.extract_out is not None:
        if args.prefix_mode == 'per-prefix':
            report = run_per_prefix_extraction(
                args.network, args.interface, problem, translator, unit, args.extract_out,
                open_objects=open_objects, candidates=candidates, timeout_ms=args.timeout,
            )
        else:
            report = run(args.network, args.interface, args.query_out, args.extract_out, args.timeout)
        summary['extraction_report'] = report

    print(json.dumps(summary, indent=2))


if __name__ == '__main__':
    main()
