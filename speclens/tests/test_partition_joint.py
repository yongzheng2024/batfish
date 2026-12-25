#!/usr/bin/env python3
"""Unit tests for Partition-wide Minimal Joint Repair Set Discovery (MCS + DAG Pruning + Narrowing)."""
from pathlib import Path
import sys
import unittest

import z3

REPO_ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO_ROOT))

from speclens.tools.extract_functional_subspec import Problem
from speclens.utils.partition_joint import (
    discover_partition_minimal_joint_sets,
    extract_partition_policy_dag,
)


def _three_edge_smt_and_iface():
    """Three route-maps (RM1, RM2, RM3) where RM2 calls child prefix-list PL2.
    All three default to Native = false (deny).
    """
    smt = """
(declare-fun |0_dst-ip| () (_ BitVec 32))
(declare-fun |0_out1| () Bool)
(declare-fun |0_out2| () Bool)
(declare-fun |0_out3| () Bool)
(declare-fun Function_r3_route_map_RM1 ((_ BitVec 32) Int) Bool)
(declare-fun Enabled_r3_route_map_RM1 () Bool)
(declare-fun Function_r3_prefix_list_PL2 ((_ BitVec 32) Int) Bool)
(declare-fun Enabled_r3_prefix_list_PL2 () Bool)
(declare-fun Function_r3_route_map_RM2 ((_ BitVec 32) Int) Bool)
(declare-fun Enabled_r3_route_map_RM2 () Bool)
(declare-fun Function_r3_route_map_RM3 ((_ BitVec 32) Int) Bool)
(declare-fun Enabled_r3_route_map_RM3 () Bool)
(define-fun Native_r3_route_map_RM1 ((ip (_ BitVec 32)) (plen Int)) Bool false)
(define-fun Active_r3_route_map_RM1 ((ip (_ BitVec 32)) (plen Int)) Bool
  (ite Enabled_r3_route_map_RM1
       (Function_r3_route_map_RM1 ip plen)
       (Native_r3_route_map_RM1 ip plen)))
(define-fun Native_r3_prefix_list_PL2 ((ip (_ BitVec 32)) (plen Int)) Bool false)
(define-fun Active_r3_prefix_list_PL2 ((ip (_ BitVec 32)) (plen Int)) Bool
  (ite Enabled_r3_prefix_list_PL2
       (Function_r3_prefix_list_PL2 ip plen)
       (Native_r3_prefix_list_PL2 ip plen)))
(define-fun Native_r3_route_map_RM2 ((ip (_ BitVec 32)) (plen Int)) Bool
  (Active_r3_prefix_list_PL2 ip plen))
(define-fun Active_r3_route_map_RM2 ((ip (_ BitVec 32)) (plen Int)) Bool
  (ite Enabled_r3_route_map_RM2
       (Function_r3_route_map_RM2 ip plen)
       (Native_r3_route_map_RM2 ip plen)))
(define-fun Native_r3_route_map_RM3 ((ip (_ BitVec 32)) (plen Int)) Bool false)
(define-fun Active_r3_route_map_RM3 ((ip (_ BitVec 32)) (plen Int)) Bool
  (ite Enabled_r3_route_map_RM3
       (Function_r3_route_map_RM3 ip plen)
       (Native_r3_route_map_RM3 ip plen)))
(assert (= |0_out1| (Active_r3_route_map_RM1 |0_dst-ip| 24)))
(assert (= |0_out2| (Active_r3_route_map_RM2 |0_dst-ip| 24)))
(assert (= |0_out3| (Active_r3_route_map_RM3 |0_dst-ip| 24)))
"""
    iface = {
        "schemaVersion": 2,
        "externalContext": ["|0_dst-ip|"],
        "objects": [
            {
                "device": "r3", "kind": "route_map", "name": "RM1",
                "function": "Function_r3_route_map_RM1",
                "enabled": "Enabled_r3_route_map_RM1",
                "nativeFunction": "Native_r3_route_map_RM1",
                "activeFunction": "Active_r3_route_map_RM1",
                "activeDefinition": "(define-fun Active_r3_route_map_RM1 ((ip (_ BitVec 32)) (plen Int)) Bool false)",
                "domain": ["(_ BitVec 32)", "Int"], "range": "Bool", "repairable": True,
            },
            {
                "device": "r3", "kind": "prefix_list", "name": "PL2",
                "function": "Function_r3_prefix_list_PL2",
                "enabled": "Enabled_r3_prefix_list_PL2",
                "nativeFunction": "Native_r3_prefix_list_PL2",
                "activeFunction": "Active_r3_prefix_list_PL2",
                "activeDefinition": "(define-fun Active_r3_prefix_list_PL2 ((ip (_ BitVec 32)) (plen Int)) Bool false)",
                "domain": ["(_ BitVec 32)", "Int"], "range": "Bool", "repairable": True,
            },
            {
                "device": "r3", "kind": "route_map", "name": "RM2",
                "function": "Function_r3_route_map_RM2",
                "enabled": "Enabled_r3_route_map_RM2",
                "nativeFunction": "Native_r3_route_map_RM2",
                "activeFunction": "Active_r3_route_map_RM2",
                "activeDefinition": "(define-fun Active_r3_route_map_RM2 ((ip (_ BitVec 32)) (plen Int)) Bool false)",
                "domain": ["(_ BitVec 32)", "Int"], "range": "Bool", "repairable": True,
            },
            {
                "device": "r3", "kind": "route_map", "name": "RM3",
                "function": "Function_r3_route_map_RM3",
                "enabled": "Enabled_r3_route_map_RM3",
                "nativeFunction": "Native_r3_route_map_RM3",
                "activeFunction": "Active_r3_route_map_RM3",
                "activeDefinition": "(define-fun Active_r3_route_map_RM3 ((ip (_ BitVec 32)) (plen Int)) Bool false)",
                "domain": ["(_ BitVec 32)", "Int"], "range": "Bool", "repairable": True,
            },
        ],
    }
    return smt, iface


class PartitionJointTest(unittest.TestCase):
    def test_dag_root_pruning_and_coupled_single_prefix_mcs_with_child_narrowing(self):
        smt, iface = _three_edge_smt_and_iface()
        all_fns = [
            "Function_r3_route_map_RM1",
            "Function_r3_prefix_list_PL2",
            "Function_r3_route_map_RM2",
            "Function_r3_route_map_RM3",
        ]
        dag = extract_partition_policy_dag(smt, iface, all_fns)
        self.assertEqual(
            dag["root_fns"],
            ["Function_r3_route_map_RM1", "Function_r3_route_map_RM2", "Function_r3_route_map_RM3"],
        )
        self.assertEqual(dag["parent_to_children"]["Function_r3_route_map_RM2"], ["Function_r3_prefix_list_PL2"])

        prob = Problem(smt, iface)
        dst_ip = prob.expression("|0_dst-ip|")
        out1 = prob.expression("|0_out1|")
        out2 = prob.expression("|0_out2|")
        out3 = prob.expression("|0_out3|")

        env = z3.Extract(31, 8, dst_ip) == z3.BitVecVal(0xCB0071, 24)
        guar = z3.Or(z3.And(out1, out2), z3.And(out1, out3), z3.And(out2, out3))
        batches = [{
            "batch_id": "P1C1",
            "prefixes": ["203.0.113.0/24"],
            "roles": ["REPAIR"],
            "has_repair": True,
            "baseline_status": "BROKEN",
            "env_expr": env,
            "guar_expr": guar,
        }]

        sets = discover_partition_minimal_joint_sets(
            prob,
            smt,
            iface,
            all_fns,
            batches,
            singleton_solution_fns=[],
            affected_edge_fns=["Function_r3_route_map_RM1", "Function_r3_route_map_RM2"],
            max_joint_sets=3,
            timeout_ms=15000,
        )
        self.assertEqual(len(sets), 3)
        self.assertEqual(sets[0]["source"], "starloom_seed")
        self.assertEqual(sets[0]["root_fns"], ["Function_r3_route_map_RM1", "Function_r3_route_map_RM2"])
        self.assertEqual(sets[0]["target_fns"], ["Function_r3_route_map_RM1", "Function_r3_prefix_list_PL2"])
        root_tuples = {tuple(sorted(s["root_fns"])) for s in sets}
        self.assertEqual(
            root_tuples,
            {
                ("Function_r3_route_map_RM1", "Function_r3_route_map_RM2"),
                ("Function_r3_route_map_RM1", "Function_r3_route_map_RM3"),
                ("Function_r3_route_map_RM2", "Function_r3_route_map_RM3"),
            },
        )

    def test_multi_prefix_same_partition_additive_joint_mcs(self):
        """P1 needs RM1 (out1=True), P2 needs RM2 (out2=True) in the SAME partition ->
        neither singleton solves the whole partition; multi-batch MCS discovers {RM1, RM2} in one shot!
        """
        smt, iface = _three_edge_smt_and_iface()
        all_fns = [
            "Function_r3_route_map_RM1",
            "Function_r3_prefix_list_PL2",
            "Function_r3_route_map_RM2",
            "Function_r3_route_map_RM3",
        ]
        prob = Problem(smt, iface)
        dst_ip = prob.expression("|0_dst-ip|")
        out1 = prob.expression("|0_out1|")
        out2 = prob.expression("|0_out2|")

        b1 = {
            "batch_id": "P1C1",
            "prefixes": ["192.0.2.0/24"],
            "roles": ["REPAIR"],
            "has_repair": True,
            "baseline_status": "BROKEN",
            "env_expr": z3.Extract(31, 8, dst_ip) == z3.BitVecVal(0xC00002, 24),
            "guar_expr": out1,
        }
        b2 = {
            "batch_id": "P1C2",
            "prefixes": ["198.51.100.0/24"],
            "roles": ["REPAIR"],
            "has_repair": True,
            "baseline_status": "BROKEN",
            "env_expr": z3.Extract(31, 8, dst_ip) == z3.BitVecVal(0xC63364, 24),
            "guar_expr": out2,
        }

        sets = discover_partition_minimal_joint_sets(
            prob,
            smt,
            iface,
            all_fns,
            [b1, b2],
            singleton_solution_fns=[],
            max_joint_sets=3,
            timeout_ms=15000,
        )
        self.assertEqual(len(sets), 1)
        self.assertEqual(sets[0]["root_fns"], ["Function_r3_route_map_RM1", "Function_r3_route_map_RM2"])
        self.assertEqual(sets[0]["target_fns"], ["Function_r3_route_map_RM1", "Function_r3_prefix_list_PL2"])


if __name__ == "__main__":
    unittest.main()
