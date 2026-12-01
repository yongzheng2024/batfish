"""Structural compaction must preserve every value, including prefix host bits."""

from pathlib import Path
import sys
import unittest

import z3

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from utils.util_contract_compact import compact_boolean
from utils.util_symbolic_contract import equivalent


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


if __name__ == "__main__":
    unittest.main()
