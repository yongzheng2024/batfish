#!/usr/bin/env python3
"""Unit tests for bottom-up per-reference-site modular functional subspec extraction.

Tests both:
  1. SHARED_COMPATIBLE (updated example2: private_ips shared by R3_IN_FROM_C1 [intact]
     and R3_IN_FROM_C2 [broken] — verifies exact per-site separation AND Z3 equivalence
     of bottom-up merge Psi(f, f) with direct full-object subspec Phi_full(f)).
  2. SPLIT_REQUIRED (conflicting shared prefix-list where Parent1 needs True and Parent2
     needs False on the same prefix — verifies automatic conflict detection + exact detached
     per-site functional subspecs).
"""
import json
from pathlib import Path
import sys
import unittest

import z3

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT))

from speclens.tools.extract_functional_subspec import Problem
from speclens.tools.run_specloom_pipeline import clean_subspec_under_env, summarize_readable_clause
from speclens.utils.functional_subspec import extract, scalars, solve
from speclens.utils.reference_sites import (
    discover_shared_reference_sites,
    extract_shared_object_by_call_sites,
)


class ReferenceSitesTest(unittest.TestCase):
    def test_conflicting_shared_object_detects_split_required(self):
        smt = """
(declare-fun |0_dst-ip| () (_ BitVec 32))
(declare-fun |0_out_c1| () Bool)
(declare-fun |0_out_c2| () Bool)
(declare-fun Function_r3_prefix_list_shared_pl ((_ BitVec 32) Int) Bool)
(declare-fun Enabled_r3_prefix_list_shared_pl () Bool)
(declare-fun Function_r3_route_map_P1 ((_ BitVec 32) Int) Bool)
(declare-fun Enabled_r3_route_map_P1 () Bool)
(declare-fun Function_r3_route_map_P2 ((_ BitVec 32) Int) Bool)
(declare-fun Enabled_r3_route_map_P2 () Bool)
(define-fun Native_r3_prefix_list_shared_pl ((ip (_ BitVec 32)) (plen Int)) Bool false)
(define-fun Active_r3_prefix_list_shared_pl ((ip (_ BitVec 32)) (plen Int)) Bool
  (ite Enabled_r3_prefix_list_shared_pl
       (Function_r3_prefix_list_shared_pl ip plen)
       (Native_r3_prefix_list_shared_pl ip plen)))
(define-fun Native_r3_route_map_P1 ((ip (_ BitVec 32)) (plen Int)) Bool
  (Active_r3_prefix_list_shared_pl ip plen))
(define-fun Active_r3_route_map_P1 ((ip (_ BitVec 32)) (plen Int)) Bool
  (ite Enabled_r3_route_map_P1
       (Function_r3_route_map_P1 ip plen)
       (Native_r3_route_map_P1 ip plen)))
(define-fun Native_r3_route_map_P2 ((ip (_ BitVec 32)) (plen Int)) Bool
  (Active_r3_prefix_list_shared_pl ip plen))
(define-fun Active_r3_route_map_P2 ((ip (_ BitVec 32)) (plen Int)) Bool
  (ite Enabled_r3_route_map_P2
       (Function_r3_route_map_P2 ip plen)
       (Native_r3_route_map_P2 ip plen)))
(assert (= |0_out_c1| (Active_r3_route_map_P1 |0_dst-ip| 24)))
(assert (= |0_out_c2| (Active_r3_route_map_P2 |0_dst-ip| 24)))
"""
        iface = {
            "schemaVersion": 2,
            "externalContext": ["|0_dst-ip|"],
            "objects": [
                {
                    "device": "r3",
                    "kind": "prefix_list",
                    "name": "shared_pl",
                    "function": "Function_r3_prefix_list_shared_pl",
                    "enabled": "Enabled_r3_prefix_list_shared_pl",
                    "nativeFunction": "Native_r3_prefix_list_shared_pl",
                    "activeFunction": "Active_r3_prefix_list_shared_pl",
                    "activeDefinition": "(define-fun Active_r3_prefix_list_shared_pl ((ip (_ BitVec 32)) (plen Int)) Bool false)",
                    "domain": ["(_ BitVec 32)", "Int"],
                    "range": "Bool",
                    "repairable": True,
                },
                {
                    "device": "r3",
                    "kind": "route_map",
                    "name": "P1",
                    "function": "Function_r3_route_map_P1",
                    "enabled": "Enabled_r3_route_map_P1",
                    "nativeFunction": "Native_r3_route_map_P1",
                    "activeFunction": "Active_r3_route_map_P1",
                    "activeDefinition": "(define-fun Active_r3_route_map_P1 ((ip (_ BitVec 32)) (plen Int)) Bool false)",
                    "domain": ["(_ BitVec 32)", "Int"],
                    "range": "Bool",
                    "repairable": True,
                },
                {
                    "device": "r3",
                    "kind": "route_map",
                    "name": "P2",
                    "function": "Function_r3_route_map_P2",
                    "enabled": "Enabled_r3_route_map_P2",
                    "nativeFunction": "Native_r3_route_map_P2",
                    "activeFunction": "Active_r3_route_map_P2",
                    "activeDefinition": "(define-fun Active_r3_route_map_P2 ((ip (_ BitVec 32)) (plen Int)) Bool false)",
                    "domain": ["(_ BitVec 32)", "Int"],
                    "range": "Bool",
                    "repairable": True,
                },
            ],
        }
        shared = discover_shared_reference_sites(smt, iface)
        self.assertIn("Function_r3_prefix_list_shared_pl", shared)
        parents = shared["Function_r3_prefix_list_shared_pl"]
        self.assertEqual([p["name"] for p in parents], ["P1", "P2"])

        prob = Problem(smt, iface)
        dst_ip = prob.expression("|0_dst-ip|")
        out_c1 = prob.expression("|0_out_c1|")
        out_c2 = prob.expression("|0_out_c2|")
        # Same prefix 192.168.128.0/24: P1 wants True, P2 wants False -> conflict!
        env = z3.Extract(31, 8, dst_ip) == z3.BitVecVal(0xC0A880, 24)
        guar = z3.And(out_c1, z3.Not(out_c2))
        batches = [{
            "batch_id": "B1",
            "prefixes": ["192.168.128.0/24"],
            "roles": ["REPAIR"],
            "env_expr": env,
            "guar_expr": guar,
        }]

        res = extract_shared_object_by_call_sites(
            smt,
            iface,
            "Function_r3_prefix_list_shared_pl",
            parents,
            batches,
            clean_subspec_under_env,
            set(),
            timeout_ms=15000,
        )
        self.assertEqual(res["overall_shared_status"], "SPLIT_REQUIRED")
        b0 = res["batches"][0]
        self.assertEqual(b0["shared_status"], "SPLIT_REQUIRED")
        self.assertEqual(b0["per_site"]["r3:route_map:P1"]["status"], "CONSTRAINED")
        self.assertEqual(b0["per_site"]["r3:route_map:P2"]["status"], "CONSTRAINED")
        # P1 site must be positive, P2 site must be negated!
        p1_str = str(b0["per_site"]["r3:route_map:P1"]["clauses"][0])
        p2_str = str(b0["per_site"]["r3:route_map:P2"]["clauses"][0])
        self.assertNotIn("Not(", p1_str)
        self.assertIn("Not(", p2_str)

    def test_compatible_shared_object_bottom_up_matches_direct(self):
        """Mimics updated example2: R3_IN_FROM_C1 (intact) & R3_IN_FROM_C2 (broken) share private_ips.

        - 192.168.128.0/24: both C1 and C2 receive route -> both sites require private_ips(ip, 24) == True
        - 192.168.129.0/24: only C2 receives route -> ONLY @C2 requires private_ips(ip, 24) == True; @C1 is FREE!
        - 203.0.113.0/24: unrelated broken prefix (fixed by R3_IN_FROM_R2, not private_ips) -> EMPTY batch,
          must NOT downgrade overall_shared_status from SHARED_COMPATIBLE!
        - Bottom-up merged Psi(f, f) must be Z3-equivalent to direct single-object Phi_full(f) on every
          constrained batch.
        """
        smt = """
(declare-fun |0_dst-ip| () (_ BitVec 32))
(declare-fun |0_c1_present| () Bool)
(declare-fun |0_c2_present| () Bool)
(declare-fun |0_r2_fixed| () Bool)
(declare-fun |0_r3_c1_denied| () Bool)
(declare-fun |0_r3_c2_denied| () Bool)
(declare-fun Function_r3_prefix_list_private_ips ((_ BitVec 32) Int) Bool)
(declare-fun Enabled_r3_prefix_list_private_ips () Bool)
(declare-fun Function_r3_route_map_R3_IN_FROM_C1 ((_ BitVec 32) Int) Bool)
(declare-fun Enabled_r3_route_map_R3_IN_FROM_C1 () Bool)
(declare-fun Function_r3_route_map_R3_IN_FROM_C2 ((_ BitVec 32) Int) Bool)
(declare-fun Enabled_r3_route_map_R3_IN_FROM_C2 () Bool)
(define-fun Native_r3_prefix_list_private_ips ((ip (_ BitVec 32)) (plen Int)) Bool
  (= ((_ extract 31 8) ip) #xc0a880))
(define-fun Active_r3_prefix_list_private_ips ((ip (_ BitVec 32)) (plen Int)) Bool
  (ite Enabled_r3_prefix_list_private_ips
       (Function_r3_prefix_list_private_ips ip plen)
       (Native_r3_prefix_list_private_ips ip plen)))
(define-fun Native_r3_route_map_R3_IN_FROM_C1 ((ip (_ BitVec 32)) (plen Int)) Bool
  (Active_r3_prefix_list_private_ips ip plen))
(define-fun Active_r3_route_map_R3_IN_FROM_C1 ((ip (_ BitVec 32)) (plen Int)) Bool
  (ite Enabled_r3_route_map_R3_IN_FROM_C1
       (Function_r3_route_map_R3_IN_FROM_C1 ip plen)
       (Native_r3_route_map_R3_IN_FROM_C1 ip plen)))
(define-fun Native_r3_route_map_R3_IN_FROM_C2 ((ip (_ BitVec 32)) (plen Int)) Bool
  (Active_r3_prefix_list_private_ips ip plen))
(define-fun Active_r3_route_map_R3_IN_FROM_C2 ((ip (_ BitVec 32)) (plen Int)) Bool
  (ite Enabled_r3_route_map_R3_IN_FROM_C2
       (Function_r3_route_map_R3_IN_FROM_C2 ip plen)
       (Native_r3_route_map_R3_IN_FROM_C2 ip plen)))
(assert (= |0_r3_c1_denied| (or (not |0_c1_present|) (Active_r3_route_map_R3_IN_FROM_C1 |0_dst-ip| 24))))
(assert (= |0_r3_c2_denied| (or (not |0_c2_present|) (Active_r3_route_map_R3_IN_FROM_C2 |0_dst-ip| 24))))
"""
        iface = {
            "schemaVersion": 2,
            "externalContext": ["|0_dst-ip|", "|0_c1_present|", "|0_c2_present|", "|0_r2_fixed|"],
            "objects": [
                {
                    "device": "r3",
                    "kind": "prefix_list",
                    "name": "private_ips",
                    "function": "Function_r3_prefix_list_private_ips",
                    "enabled": "Enabled_r3_prefix_list_private_ips",
                    "nativeFunction": "Native_r3_prefix_list_private_ips",
                    "activeFunction": "Active_r3_prefix_list_private_ips",
                    "activeDefinition": "(define-fun Active_r3_prefix_list_private_ips ((ip (_ BitVec 32)) (plen Int)) Bool false)",
                    "domain": ["(_ BitVec 32)", "Int"],
                    "range": "Bool",
                    "repairable": True,
                },
                {
                    "device": "r3",
                    "kind": "route_map",
                    "name": "R3_IN_FROM_C1",
                    "function": "Function_r3_route_map_R3_IN_FROM_C1",
                    "enabled": "Enabled_r3_route_map_R3_IN_FROM_C1",
                    "nativeFunction": "Native_r3_route_map_R3_IN_FROM_C1",
                    "activeFunction": "Active_r3_route_map_R3_IN_FROM_C1",
                    "activeDefinition": "(define-fun Active_r3_route_map_R3_IN_FROM_C1 ((ip (_ BitVec 32)) (plen Int)) Bool false)",
                    "domain": ["(_ BitVec 32)", "Int"],
                    "range": "Bool",
                    "repairable": True,
                },
                {
                    "device": "r3",
                    "kind": "route_map",
                    "name": "R3_IN_FROM_C2",
                    "function": "Function_r3_route_map_R3_IN_FROM_C2",
                    "enabled": "Enabled_r3_route_map_R3_IN_FROM_C2",
                    "nativeFunction": "Native_r3_route_map_R3_IN_FROM_C2",
                    "activeFunction": "Active_r3_route_map_R3_IN_FROM_C2",
                    "activeDefinition": "(define-fun Active_r3_route_map_R3_IN_FROM_C2 ((ip (_ BitVec 32)) (plen Int)) Bool false)",
                    "domain": ["(_ BitVec 32)", "Int"],
                    "range": "Bool",
                    "repairable": True,
                },
            ],
        }
        shared = discover_shared_reference_sites(smt, iface)
        parents = shared["Function_r3_prefix_list_private_ips"]
        self.assertEqual([p["name"] for p in parents], ["R3_IN_FROM_C1", "R3_IN_FROM_C2"])

        prob = Problem(smt, iface)
        dst_ip = prob.expression("|0_dst-ip|")
        c1_p = prob.expression("|0_c1_present|")
        c2_p = prob.expression("|0_c2_present|")
        r2_f = prob.expression("|0_r2_fixed|")
        c1_den = prob.expression("|0_r3_c1_denied|")
        c2_den = prob.expression("|0_r3_c2_denied|")

        # Batch 1: 192.168.128.0/24 [PROTECTED] — both C1 and C2 advertise it
        env_128 = z3.And(z3.Extract(31, 8, dst_ip) == z3.BitVecVal(0xC0A880, 24), c1_p, c2_p)
        guar_128 = z3.And(c1_den, c2_den)
        # Batch 2: 192.168.129.0/24 [REPAIR] — ONLY C2 advertises it (C1 does not)
        env_129 = z3.And(z3.Extract(31, 8, dst_ip) == z3.BitVecVal(0xC0A881, 24), z3.Not(c1_p), c2_p)
        guar_129 = z3.And(c1_den, c2_den)
        # Batch 3: 203.0.113.0/24 [REPAIR] — unrelated broken prefix (r2_fixed == False) -> EMPTY
        env_203 = z3.And(z3.Extract(31, 8, dst_ip) == z3.BitVecVal(0xCB0071, 24), z3.Not(c1_p), z3.Not(c2_p), z3.Not(r2_f))
        guar_203 = r2_f

        batches = [
            {"batch_id": "B_128", "prefixes": ["192.168.128.0/24"], "roles": ["PROTECTED"], "env_expr": env_128, "guar_expr": guar_128},
            {"batch_id": "B_129", "prefixes": ["192.168.129.0/24"], "roles": ["REPAIR"], "env_expr": env_129, "guar_expr": guar_129},
            {"batch_id": "B_203", "prefixes": ["203.0.113.0/24"], "roles": ["REPAIR"], "env_expr": env_203, "guar_expr": guar_203},
        ]

        res = extract_shared_object_by_call_sites(
            smt,
            iface,
            "Function_r3_prefix_list_private_ips",
            parents,
            batches,
            clean_subspec_under_env,
            set(),
            timeout_ms=15000,
        )

        # 1. Overall status must be SHARED_COMPATIBLE (not downgraded by unrelated EMPTY batch B_203)
        self.assertEqual(res["overall_shared_status"], "SHARED_COMPATIBLE")

        # 2. Exact per-site separation:
        #    @R3_IN_FROM_C1 constrained ONLY on 192.168.128.0/24
        #    @R3_IN_FROM_C2 constrained on BOTH 192.168.128.0/24 and 192.168.129.0/24
        c1_prefixes = [p for plist, _ in res["per_site_constrained"]["r3:route_map:R3_IN_FROM_C1"] for p in plist]
        c2_prefixes = [p for plist, _ in res["per_site_constrained"]["r3:route_map:R3_IN_FROM_C2"] for p in plist]
        self.assertEqual(c1_prefixes, ["192.168.128.0/24"])
        self.assertEqual(c2_prefixes, ["192.168.128.0/24", "192.168.129.0/24"])

        # Check readable clause formatting renders clean @R3_IN_FROM_C1 / @R3_IN_FROM_C2
        c1_readable = summarize_readable_clause(res["per_site_constrained"]["r3:route_map:R3_IN_FROM_C1"][0][1])
        self.assertEqual(c1_readable, "r3:prefix_list:private_ips@R3_IN_FROM_C1(0_dst-ip, 24)")

        # 3. Formal Z3 equivalence: bottom-up merged Psi(f, f) <==> direct single-object Phi_full(f)
        direct_modes = {
            "Function_r3_prefix_list_private_ips": True,
            "Function_r3_route_map_R3_IN_FROM_C1": False,
            "Function_r3_route_map_R3_IN_FROM_C2": False,
        }
        direct_base = prob.modes({"modes": direct_modes})
        direct_decl = prob.functions["Function_r3_prefix_list_private_ips"]

        for b_info, b_res in zip(batches[:2], res["batches"][:2]):
            direct_guar = prob.normalize(b_info["guar_expr"], {"modes": direct_modes})
            direct_ext = extract(
                z3.And(direct_base, b_info["env_expr"]),
                direct_guar,
                [direct_decl],
                scalars(b_info["env_expr"]),
                15000,
            )
            direct_clean, _, _ = clean_subspec_under_env(
                b_info["env_expr"],
                direct_ext.functional,
                owned_fn_names={"Function_r3_prefix_list_private_ips"},
                owned_scalar_names=set(),
                context_base=direct_base,
                timeout_ms=15000,
            )
            merged_expr = prob.expression(b_res["merged_shared_expr"].sexpr())
            eq_check = solve(z3.And(b_info["env_expr"], z3.Xor(merged_expr, direct_clean)), 15000)
            self.assertEqual(
                eq_check,
                z3.unsat,
                f"Bottom-up Psi(f, f) disagreed with direct Phi_full(f) on {b_info['batch_id']}",
            )


if __name__ == "__main__":
    unittest.main()
