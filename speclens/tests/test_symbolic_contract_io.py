"""Explicit manifests open only selected registered flags and preserve RIB goals."""

from pathlib import Path
import sys
import tempfile
import unittest

import z3

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from utils.util_data import RouterLevelInterface, SmtConstraint
from utils.util_symbolic_contract import ContractError, check_candidate, derive
from utils.util_symbolic_contract_io import load_problem


class SymbolicContractIOTest(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.path = Path(self.temp.name) / "native.smt2"
        self.path.write_text(
            """
(declare-fun dst () (_ BitVec 32))
(declare-fun selected_programmable_enabled () Bool)
(declare-fun untouched_programmable_enabled () Bool)
(declare-fun matches () Bool)
(assert (not selected_programmable_enabled))
(assert (not untouched_programmable_enabled))
(assert (=> (not selected_programmable_enabled) (not matches)))
"""
        )
        self.interface = RouterLevelInterface(
            "r0",
            "dst",
            ("192.0.2.0/24",),
            SmtConstraint("(= (bvand dst #xffffff00) #xc0000200)"),
            (),
            (SmtConstraint("matches"),),
        )
        self.manifest = {
            "aliases": {
                "prefix": {
                    "sort": "(_ BitVec 32)",
                    "expression": "(bvand dst #xffffff00)",
                }
            },
            "keep": ["prefix", "matches"],
            "open_flags": ["selected_programmable_enabled"],
            "calls": [
                {
                    "object": "P",
                    "inputs": [{"expression": "prefix", "sort": "(_ BitVec 32)"}],
                    "outputs": ["matches"],
                }
            ],
            "candidate": {"matches": "true"},
        }

    def test_selected_mode_open_native_mode_untouched(self):
        before = self.path.read_bytes()
        problem, candidate, info = load_problem(
            self.path, self.interface, self.manifest
        )
        result = derive(problem)
        self.assertTrue(check_candidate(problem, candidate)["valid"])
        self.assertEqual(
            info["opened_flags_removed_assertions"],
            {"selected_programmable_enabled": 1},
        )
        solver = z3.Solver()
        solver.add(problem.base, z3.Bool("untouched_programmable_enabled"))
        self.assertEqual(solver.check(), z3.unsat)
        solver = z3.Solver()
        solver.add(result.compact, z3.Not(z3.Bool("matches")))
        self.assertEqual(solver.check(), z3.unsat)
        self.assertEqual(before, self.path.read_bytes())

    def test_closed_mode_cannot_be_repaired_by_appending_true_output(self):
        self.manifest["open_flags"] = []
        problem, candidate, _ = load_problem(self.path, self.interface, self.manifest)
        self.assertTrue(z3.is_false(derive(problem).compact))
        self.assertFalse(check_candidate(problem, candidate)["valid"])

    def test_non_registered_symbol_and_alias_collision_rejected(self):
        self.manifest["open_flags"] = ["matches"]
        with self.assertRaises(ContractError):
            load_problem(self.path, self.interface, self.manifest)

    def test_circular_and_output_dependent_observations_rejected(self):
        self.manifest["aliases"]["prefix"]["expression"] = "prefix"
        with self.assertRaisesRegex(ContractError, "Cyclic"):
            load_problem(self.path, self.interface, self.manifest)
        self.manifest["aliases"]["prefix"][
            "expression"
        ] = "(ite matches #x00000000 #x00000001)"
        with self.assertRaisesRegex(ContractError, "repair outputs"):
            load_problem(self.path, self.interface, self.manifest)
        self.manifest["aliases"] = {
            "dst": {"sort": "(_ BitVec 32)", "expression": "dst"}
        }
        with self.assertRaises(ContractError):
            load_problem(self.path, self.interface, self.manifest)


if __name__ == "__main__":
    unittest.main()
