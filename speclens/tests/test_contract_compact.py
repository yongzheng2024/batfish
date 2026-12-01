"""Structural compaction must preserve every value, including prefix host bits."""

from pathlib import Path
import sys
import unittest
from unittest.mock import patch

import z3

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from utils.util_contract_compact import compact_boolean
from utils.util_symbolic_contract import ContractError, compact_by_values, equivalent


class ContractCompactTest(unittest.TestCase):
    def test_discrete_network_addresses_do_not_become_all_host_addresses(self):
        p = z3.BitVec("prefix", 32)
        formula = z3.Or(*[p == (0x0AC80000 + i * 512) for i in range(100)])
        compact = compact_boolean(formula)
        equivalent(formula, compact)
        self.assertLess(len(compact.sexpr()), len(formula.sexpr()) // 4)
        s = z3.Solver()
        s.add(compact, (p & 255) != 0)
        self.assertEqual(s.check(), z3.unsat)

    def test_misaligned_and_disjoint_runs_keep_exact_membership(self):
        p = z3.BitVec("prefix", 8)
        for values in (
            [1, 3, 5, 7, 33, 34, 35, 255],
            [0, 4, 8, 12, 13, 14, 15],
            [0, 255],
            [252, 253, 254, 255],
            [0, 1, 2, 3],
        ):
            with self.subTest(values=values):
                formula = z3.Or(*[p == v for v in values])
                equivalent(formula, compact_boolean(formula))

    def test_shared_guards_and_conjunctions_are_factored(self):
        a, b, c, d = z3.Bools("a b c d")
        for formula in (
            z3.And(z3.Implies(a, c), z3.Implies(b, c), d),
            z3.Or(z3.And(a, b), z3.And(a, c)),
        ):
            equivalent(formula, compact_boolean(formula))

    def test_swapped_equalities_and_unrelated_branches(self):
        x, y = z3.BitVecs("x y", 8)
        formula = z3.Or(*[z3.BitVecVal(i, 8) == x for i in range(10)], y == 7)
        equivalent(formula, compact_boolean(formula))

    def test_finite_regrouping_keeps_all_other_coordinates_free(self):
        p = z3.BitVec("prefix", 16)
        env, output = z3.Ints("environment output")
        values = [0x8000 + i * 16 for i in range(40)]
        formula = z3.Or(
            *[z3.And(p == v, output == env + (i % 2)) for i, v in enumerate(values)]
        )
        compact, stats = compact_by_values(formula, p, values)
        equivalent(formula, compact)
        self.assertEqual(stats["groups"], 2)
        self.assertTrue(stats["accepted"])
        solver = z3.Solver()
        solver.add(compact, p == values[1], env == 100, output == 100)
        self.assertEqual(solver.check(), z3.unsat)

    def test_finite_regrouping_rejects_incomplete_or_noncanonical_domain(self):
        p = z3.BitVec("prefix", 8)
        for formula, values in ((z3.Or(p == 1, p == 2), [1]), (z3.ULE(p, 15), [0])):
            with self.assertRaises(ContractError):
                compact_by_values(formula, p, values)

    def test_finite_regrouping_validates_values_and_preserves_empty_relation(self):
        p = z3.BitVec("prefix", 8)
        for values in ([], [-1], [256], [True], [1.0]):
            with self.assertRaises(ContractError):
                compact_by_values(p == 1, p, values)
        with self.assertRaises(ContractError):
            compact_by_values(p == 1, p + 1, [1])
        compact, stats = compact_by_values(z3.BoolVal(False), p, [1, 1, 255])
        equivalent(z3.BoolVal(False), compact)
        self.assertEqual(stats["values"], [1, 255])

    def test_finite_groups_use_ast_identity_not_printed_names(self):
        p = z3.BitVec("prefix", 8)
        int_x, int_y = z3.Ints("x y")
        bv_x, bv_y = z3.BitVecs("x y", 8)
        self.assertEqual((int_x == int_y).sexpr(), (bv_x == bv_y).sexpr())
        formula = z3.Or(z3.And(p == 0, int_x == int_y), z3.And(p == 1, bv_x == bv_y))
        compact, stats = compact_by_values(formula, p, [0, 1])
        self.assertEqual(stats["groups"], 2)
        equivalent(formula, compact)

    def test_finite_certificate_rejects_a_compactor_that_broadens_the_domain(self):
        p = z3.BitVec("prefix", 8)
        # The proof partition must remain exact even when its candidate-producing
        # transformation is faulty. Testing only listed values would miss this.
        with patch(
            "utils.util_symbolic_contract.compact_boolean",
            return_value=z3.BoolVal(True),
        ):
            with self.assertRaises(ContractError):
                compact_by_values(z3.Or(p == 0, p == 1), p, [0, 1])


if __name__ == "__main__":
    unittest.main()
