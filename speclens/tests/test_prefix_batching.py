import time
import unittest
from pathlib import Path

import z3

from speclens.tools.extract_functional_subspec import Problem
from speclens.tools.run_specloom_pipeline import clean_subspec_under_env
from speclens.tools.starloom_to_query import (
    UnitTranslator,
    prefix_match_expr,
    unit_prefixes_with_roles,
)
from speclens.utils.functional_subspec import extract, solve
from speclens.utils.prefix_batching import (
    build_symbolic_context_batches,
    group_semantic_contracts,
    validate_shared_candidate_across_batches,
)


def _mk_guarantee(prefix, value=True, device='r', field='PRESENT', stage='BEST_ROUTE', op='EQ'):
    return {
        'lhs': {'prefix': prefix, 'device': device, 'field': field, 'stage': stage},
        'op': op,
        'rhs': {'kind': 'BOOLEAN', 'value': value},
    }


def _make_prefix_list_problem(closed_match_cidr=None):
    """Build a minimal zero-forall macro-mode Problem with openable child & closed/open sibling."""
    if closed_match_cidr is not None:
        d = z3.BitVec('0_dst-ip', 32)
        m_sexpr = prefix_match_expr(d, closed_match_cidr).sexpr()
        native_closed = f'(define-fun Native_Closed ((dst (_ BitVec 32)) (plen Int)) Bool (and (= plen 24) {m_sexpr}))'
    else:
        native_closed = '(define-fun Native_Closed ((dst (_ BitVec 32)) (plen Int)) Bool false)'
    active_closed = '(define-fun Active_Closed ((dst (_ BitVec 32)) (plen Int)) Bool (ite Enabled_Closed (Function_Closed dst plen) (Native_Closed dst plen)))'
    native_open = '(define-fun Native_Open ((dst (_ BitVec 32)) (plen Int)) Bool true)'
    active_open = '(define-fun Active_Open ((dst (_ BitVec 32)) (plen Int)) Bool (ite Enabled_Open (Function_Open dst plen) (Native_Open dst plen)))'

    source = '\n'.join([
        '(declare-const |0_dst-ip| (_ BitVec 32))',
        '(declare-const y Bool)',
        '(declare-const Enabled_Closed Bool)',
        '(declare-const Enabled_Open Bool)',
        '(declare-fun Function_Closed ((_ BitVec 32) Int) Bool)',
        '(declare-fun Function_Open ((_ BitVec 32) Int) Bool)',
        native_closed,
        active_closed,
        native_open,
        active_open,
        # Route is accepted iff NOT Active_Closed AND Active_Open
        '(assert (= y (and (not (Active_Closed |0_dst-ip| 24)) (Active_Open |0_dst-ip| 24))))',
    ])
    meta = {
        'schemaVersion': 2,
        'objects': [
            {
                'function': 'Function_Closed',
                'domain': ['(_ BitVec 32)', 'Int'],
                'range': 'Bool',
                'enabled': 'Enabled_Closed',
                'repairable': True,
                'device': 'r',
                'kind': 'prefix_list',
                'name': 'Closed',
                'activeDefinition': active_closed,
                'nativeDefinition': native_closed,
            },
            {
                'function': 'Function_Open',
                'domain': ['(_ BitVec 32)', 'Int'],
                'range': 'Bool',
                'enabled': 'Enabled_Open',
                'repairable': True,
                'device': 'r',
                'kind': 'prefix_list',
                'name': 'Open',
                'activeDefinition': active_open,
                'nativeDefinition': native_open,
            },
        ],
        'externalContext': ['|0_dst-ip|'],
        'routing': [{'device': 'r', 'best': {'accepted': 'y'}}],
    }
    return Problem(source, meta)


def _make_community_list_problem():
    """Build a minimal zero-forall Problem with a non-prefix-keyed community-list UF."""
    macro = '(define-fun Active_F ((c (_ BitVec 6))) Bool (ite Enabled_F (Function_F c) false))'
    source = '\n'.join([
        '(declare-const |0_dst-ip| (_ BitVec 32))',
        '(declare-const y Bool)',
        '(declare-const Enabled_F Bool)',
        '(declare-fun Function_F ((_ BitVec 6)) Bool)',
        macro,
        '(assert (= y (Active_F #b000010)))',
    ])
    meta = {
        'schemaVersion': 2,
        'objects': [{
            'function': 'Function_F',
            'domain': ['(_ BitVec 6)'],
            'range': 'Bool',
            'enabled': 'Enabled_F',
            'repairable': True,
            'device': 'r',
            'kind': 'community_list',
            'name': 'F',
            'activeDefinition': macro,
        }],
        'externalContext': ['|0_dst-ip|'],
        'routing': [{'device': 'r', 'best': {'accepted': 'y'}}],
    }
    return Problem(source, meta)


class PrefixBatchingTest(unittest.TestCase):
    def equivalent(self, left, right):
        self.assertEqual(solve(z3.Xor(left, right)), z3.unsat)

    def test_theorem2_exact_batching_equivalence(self):
        pr = _make_prefix_list_problem(closed_match_cidr=None)
        p1, p2 = '192.0.2.0/24', '198.51.100.0/24'
        unit = {
            'unitId': 'r|default',
            'devices': ['r'],
            'contracts': [{
                'device': 'r',
                'repairPrefixes': [p1, p2],
                'protectedPrefixes': [],
                'assumptions': [],
                'guarantees': [_mk_guarantee(p1, False), _mk_guarantee(p2, False)],
                'repairedObjects': [{'device': 'r', 'kind': 'prefix_list', 'name': 'Open'}],
            }],
            'peerBindings': [],
        }
        tr = UnitTranslator(pr, unit)
        batches = build_symbolic_context_batches(tr, dict(unit_prefixes_with_roles(unit)))
        self.assertEqual(len(batches), 1)
        self.assertEqual(batches[0]['prefixes'], [p1, p2])

        modes = {'Function_Closed': False, 'Function_Open': True}
        open_base = pr.modes({'modes': modes})
        opened = [pr.functions['Function_Open']]
        ext = pr.external_context(['|0_dst-ip|'])

        batch_contract = extract(
            z3.And(open_base, batches[0]['env_expr']),
            batches[0]['guar_expr'],
            opened,
            retained=ext,
        ).functional
        ind1 = extract(
            z3.And(open_base, prefix_match_expr(tr.dst_ip, p1)),
            batches[0]['guar_expr'],
            opened,
            retained=ext,
        ).functional
        ind2 = extract(
            z3.And(open_base, prefix_match_expr(tr.dst_ip, p2)),
            batches[0]['guar_expr'],
            opened,
            retained=ext,
        ).functional
        self.equivalent(batch_contract, z3.Or(ind1, ind2))

    def test_closed_prefix_atom_prevents_mixed_feasibility_batch(self):
        # Closed matches p1 (192.168.128.0/24 -> route already blocked -> FREE for Open),
        # misses p2 (192.168.129.0/24 -> route depends on Open -> CONSTRAINED).
        # Even with identical (A^o, G^o), closed prefix-atom signature MUST separate them!
        pr = _make_prefix_list_problem(closed_match_cidr='192.168.128.0/24')
        p1, p2 = '192.168.128.0/24', '192.168.129.0/24'
        unit = {
            'unitId': 'r|default',
            'devices': ['r'],
            'contracts': [{
                'device': 'r',
                'repairPrefixes': [p2],
                'protectedPrefixes': [p1],
                'assumptions': [],
                'guarantees': [_mk_guarantee(p1, False), _mk_guarantee(p2, False)],
                'repairedObjects': [{'device': 'r', 'kind': 'prefix_list', 'name': 'Open'}],
            }],
            'peerBindings': [],
        }
        tr = UnitTranslator(pr, unit)
        batches = build_symbolic_context_batches(tr, dict(unit_prefixes_with_roles(unit)))
        self.assertEqual(len(batches), 2)
        self.assertEqual({tuple(b['prefixes']) for b in batches}, {(p1,), (p2,)})

        # Verify Gate 2 classifies p1 as FREE and p2 as CONSTRAINED without cross-contamination
        modes = {'Function_Closed': False, 'Function_Open': True}
        open_base = pr.modes({'modes': modes})
        by_p = {b['prefixes'][0]: b for b in batches}
        self.assertEqual(solve(z3.And(open_base, by_p[p1]['env_expr'], z3.Not(by_p[p1]['guar_expr']))), z3.unsat)
        self.assertEqual(solve(z3.And(open_base, by_p[p2]['env_expr'], z3.Not(by_p[p2]['guar_expr']))), z3.sat)

    def test_non_overlapping_defensive_split_for_nested_prefixes(self):
        pr = _make_prefix_list_problem(closed_match_cidr=None)
        p_super, p_sub = '10.0.0.0/23', '10.0.1.0/24'
        unit = {
            'unitId': 'r|default',
            'devices': ['r'],
            'contracts': [{
                'device': 'r',
                'repairPrefixes': [p_super, p_sub],
                'protectedPrefixes': [],
                'assumptions': [],
                'guarantees': [_mk_guarantee(p_super, False), _mk_guarantee(p_sub, False)],
                'repairedObjects': [{'device': 'r', 'kind': 'prefix_list', 'name': 'Open'}],
            }],
            'peerBindings': [],
        }
        tr = UnitTranslator(pr, unit)
        batches = build_symbolic_context_batches(tr, dict(unit_prefixes_with_roles(unit)))
        self.assertEqual(len(batches), 2)
        self.assertEqual({tuple(b['prefixes']) for b in batches}, {(p_super,), (p_sub,)})

    def test_semantic_grouping_merges_equivalent_and_collapses_cidr(self):
        d = z3.BitVec('0_dst-ip', 32)
        f = z3.Function('Function_r3_prefix_list_private_ips', z3.BitVecSort(32), z3.IntSort(), z3.BoolSort())
        g = group_semantic_contracts([
            (['192.168.129.0/24'], f(d, 24)),
            (['192.168.128.0/24'], f(d, 24)),
        ])
        self.assertEqual(len(g), 1)
        self.assertEqual(g[0]['prefixes'], ['192.168.129.0/24', '192.168.128.0/24'])
        self.assertEqual(g[0]['cover_cidrs'], ['192.168.128.0/23'])
        self.assertFalse(g[0]['normalized_prefix_len'])

    def test_mixed_prefix_length_normalization_preserves_unrelated_int(self):
        d = z3.BitVec('0_dst-ip', 32)
        f = z3.Function('Function_r3_prefix_list_private_ips', z3.BitVecSort(32), z3.IntSort(), z3.BoolSort())
        g = group_semantic_contracts([
            (['10.0.0.0/8'], f(d, 8)),
            (['172.16.0.0/12'], f(d, 12)),
            (['192.168.0.0/16'], f(d, 16)),
        ])
        self.assertEqual(len(g), 1)
        self.assertTrue(g[0]['normalized_prefix_len'])
        self.assertEqual(g[0]['prefixes'], ['10.0.0.0/8', '172.16.0.0/12', '192.168.0.0/16'])
        self.assertIn('prefix_len', str(g[0]['template_expr']))

        # Unrelated integer constant `24` (e.g., metric == 24) MUST NOT be rewritten to `prefix_len`!
        rm = z3.Function(
            'Function_r3_route_map_RM',
            z3.BitVecSort(32), z3.IntSort(), z3.IntSort(), z3.BoolSort(),
        )
        g_rm = group_semantic_contracts([
            (['10.0.0.0/8'], rm(d, 8, 24)),
            (['192.168.0.0/24'], rm(d, 24, 24)),
        ])
        self.assertEqual(len(g_rm), 1)
        # Arg 1 becomes prefix_len, while arg 2 stays concrete 24!
        expected = rm(d, z3.Int('prefix_len'), 24)
        self.equivalent(g_rm[0]['template_expr'], expected)

        # Different metric (8 vs 24) MUST NOT falsely merge even though 8 == /8 and 24 == /24!
        g_diff = group_semantic_contracts([
            (['10.0.0.0/8'], rm(d, 8, 8)),
            (['192.168.0.0/24'], rm(d, 24, 24)),
        ])
        self.assertEqual(len(g_diff), 2)

    def test_community_list_cross_prefix_conflict_caught_by_shared_validation(self):
        pr = _make_community_list_problem()
        p1, p2 = '192.0.2.0/24', '198.51.100.0/24'
        unit = {
            'unitId': 'r|default',
            'devices': ['r'],
            'contracts': [{
                'device': 'r',
                'repairPrefixes': [p1],
                'protectedPrefixes': [p2],
                'assumptions': [],
                'guarantees': [_mk_guarantee(p1, True), _mk_guarantee(p2, False)],
                'repairedObjects': [{'device': 'r', 'kind': 'community_list', 'name': 'F'}],
            }],
            'peerBindings': [],
        }
        tr = UnitTranslator(pr, unit)
        batches = build_symbolic_context_batches(tr, dict(unit_prefixes_with_roles(unit)))
        self.assertEqual(len(batches), 2)

        modes = {'Function_F': True}
        # Test both SMT body string dict and precompiled candidate dict
        res_true = validate_shared_candidate_across_batches(pr, batches, modes, {'Function_F': 'true'})
        self.assertFalse(res_true['all_valid'])
        self.assertEqual([b['valid'] for b in res_true['batches']], [True, False])

        compiled_false = pr.candidates({'Function_F': 'false'})
        res_false = validate_shared_candidate_across_batches(pr, batches, modes, compiled_false)
        self.assertFalse(res_false['all_valid'])
        self.assertEqual([b['valid'] for b in res_false['batches']], [False, True])

        with self.assertRaises(ValueError):
            validate_shared_candidate_across_batches(pr, [], modes, {'Function_F': 'true'})
        with self.assertRaises(TypeError):
            validate_shared_candidate_across_batches(pr, batches, modes, {'Function_F': z3.BoolVal(True)})

    def test_shared_bounded_scalar_slot_conflict(self):
        # Models a single bounded MISSING_STATIC next-hop scalar shared across 2 batches:
        # batch 1 needs nh == 1, batch 2 needs nh == 2 -> each individually SAT, jointly UNSAT.
        d = z3.BitVec('0_dst-ip', 32)
        nh = z3.Int('StaticNextHop')
        p1, p2 = '192.0.2.0/24', '198.51.100.0/24'
        c1 = z3.Implies(prefix_match_expr(d, p1), nh == 1)
        c2 = z3.Implies(prefix_match_expr(d, p2), nh == 2)
        # Individually SAT
        self.assertEqual(solve(z3.And(prefix_match_expr(d, p1), nh == 1)), z3.sat)
        self.assertEqual(solve(z3.And(prefix_match_expr(d, p2), nh == 2)), z3.sat)
        # Caution: naive single-free-d check is SAT (exists d, nh)!
        self.assertEqual(solve(z3.And(z3.Or(prefix_match_expr(d, p1), prefix_match_expr(d, p2)), c1, c2)), z3.sat)
        # True simultaneous realizability (exists nh . forall d) is UNSAT!
        self.assertEqual(solve(z3.And(nh == 1, nh == 2)), z3.unsat)

    def test_unit_prefixes_with_roles_repair_precedence(self):
        unit = {
            'contracts': [
                {'protectedPrefixes': ['192.0.2.0/24', '198.51.100.0/24'], 'repairPrefixes': []},
                {'protectedPrefixes': [], 'repairPrefixes': ['192.0.2.0/24']},
            ]
        }
        roles = dict(unit_prefixes_with_roles(unit))
        self.assertEqual(roles['192.0.2.0/24'], 'REPAIR')
        self.assertEqual(roles['198.51.100.0/24'], 'PROTECTED')

    def test_clean_subspec_folds_out_of_domain_closed_prefix_branch(self):
        # Reproduces the scenario-305 pattern: batch domain is {203.0.113/24, 203.0.114/24},
        # while a closed prefix-list left an If(Extract(31,8,dst)==203.0.115, 1+m, 2+m) branch.
        d = z3.BitVec('0_dst-ip', 32)
        m = z3.Int('r2_metric')
        f = z3.Function('Function_r1_route_map_RM', z3.BitVecSort(32), z3.IntSort(), z3.IntSort())
        env = z3.Or(prefix_match_expr(d, '203.0.113.0/24'), prefix_match_expr(d, '203.0.114.0/24'))
        dead_cond = (z3.Extract(31, 8, d) == z3.BitVecVal((203 << 16) | 115, 24))
        raw = z3.And(
            env,
            f(d, 24) <= z3.If(dead_cond, 1 + m, 2 + m),
        )
        cleaned, verified, kept = clean_subspec_under_env(
            env, raw, owned_fn_names={'Function_r1_route_map_RM'}
        )
        self.assertTrue(verified)
        self.assertEqual(len(kept), 1)
        self.assertNotIn('13303923', str(cleaned))
        self.equivalent(cleaned, f(d, 24) <= 2 + m)

    def test_large_scale_2000_prefix_batching_performance(self):
        pr = _make_prefix_list_problem(closed_match_cidr='10.0.0.0/24')
        prefixes = [f'10.{i // 256}.{i % 256}.0/24' for i in range(2000)]
        guarantees = []
        for idx, p in enumerate(prefixes):
            guarantees.append(_mk_guarantee(p, value=(idx % 2 == 0)))
        unit = {
            'unitId': 'r|default',
            'devices': ['r'],
            'contracts': [{
                'device': 'r',
                'repairPrefixes': prefixes[:1000],
                'protectedPrefixes': prefixes[1000:],
                'assumptions': [],
                'guarantees': guarantees,
                'repairedObjects': [{'device': 'r', 'kind': 'prefix_list', 'name': 'Open'}],
            }],
            'peerBindings': [],
        }
        t0 = time.monotonic()
        tr = UnitTranslator(pr, unit)
        batches = build_symbolic_context_batches(tr, dict(unit_prefixes_with_roles(unit)))
        elapsed = time.monotonic() - t0
        # 10.0.0.0/24 is split by the closed atom; remaining 1999 prefixes collapse into 2 batches (True / False) -> 3 batches total!
        self.assertEqual(len(batches), 3)
        self.assertEqual(sum(len(b['prefixes']) for b in batches), 2000)
        self.assertLess(elapsed, 3.0)

    def test_example1_demo_batch_equivalence_if_present(self):
        demo = Path('smts/run_pipeline_example1_demo')
        smt_path = demo / '2_device_local_slice/r3/router_local_encoding_r3.smt2'
        iface_path = demo / '2_device_local_slice/r3/interface.json'
        handoff_path = demo / '1_starloom_assume_guarantee/handoff.json'
        if not (smt_path.exists() and iface_path.exists() and handoff_path.exists()):
            self.skipTest('example1 demo artifacts not present')
        import json
        pr = Problem(smt_path.read_text(), json.loads(iface_path.read_text()))
        handoff = json.loads(handoff_path.read_text())
        unit = handoff['synthesisUnits'][0]
        tr = UnitTranslator(pr, unit)
        batches = build_symbolic_context_batches(tr, dict(unit_prefixes_with_roles(unit)))
        self.assertEqual(len(batches), 4)
        c3 = next(b for b in batches if '192.0.2.0/24' in b['prefixes'])
        self.assertEqual(set(c3['prefixes']), {'192.0.2.0/24', '198.51.100.0/24'})


if __name__ == '__main__':
    unittest.main()
