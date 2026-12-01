"""Production-API regressions, independent of saved SMT fixtures/artifacts."""

import unittest
from pathlib import Path
import sys

import z3

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from utils.util_symbolic_contract import (
    SymbolicProblem,
    SharedCall,
    derive,
    check_candidate,
    equivalent,
    project,
    compact_contract,
)
from utils.util_contract_compact import compact_boolean


class CommunityObservationTest(unittest.TestCase):
    def test_swapped_observations_need_cross_context_consistency(self):
        context = z3.Bool("community_swap_context")
        x, y = z3.BitVecs("community_swap_x community_swap_y", 3)
        mx, my = z3.Bools("community_swap_mx community_swap_my")
        one, two = z3.BitVecVal(1, 3), z3.BitVecVal(2, 3)
        coverage = z3.And(x == z3.If(context, two, one), y == z3.If(context, one, two))
        problem = SymbolicProblem(
            coverage,
            z3.And(mx, z3.Not(my)),
            (x, y, mx, my),
            coverage,
            calls=(SharedCall("NEW", (x,), (mx,)), SharedCall("NEW", (y,), (my,))),
        )
        contract = derive(problem)
        possible, _ = project(contract.compact, (x, y))
        solver = z3.Solver()
        solver.add(coverage, z3.Not(possible))
        self.assertEqual(solver.check(), z3.unsat)
        checked = check_candidate(
            problem, {mx: z3.BoolVal(True), my: z3.BoolVal(False)}
        )
        self.assertFalse(checked["valid"])
        self.assertIn("unobserved context", checked["reason"])

    def test_one_shared_program_uses_each_calls_own_set(self):
        x, y = z3.BitVecs("community_independent_x community_independent_y", 3)
        mx, my = z3.Bools("community_independent_mx community_independent_my")
        coverage = z3.And((x & 4) == 0, (y & 4) == 0)
        problem = SymbolicProblem(
            coverage,
            z3.And(mx == (x != 0), my == (y != 0)),
            (x, y, mx, my),
            coverage,
            calls=(SharedCall("NEW", (x,), (mx,)), SharedCall("NEW", (y,), (my,))),
        )
        self.assertTrue(check_candidate(problem, {mx: x != 0, my: y != 0})["valid"])

    def test_hidden_context_conflict_has_empty_robust_contract(self):
        hidden = z3.Bool("community_unobserved_context")
        value = z3.BitVec("community_fixed_set", 3)
        matches = z3.Bool("community_fixed_matches")
        coverage = z3.And(value == 1, z3.Or(hidden, z3.Not(hidden)))
        problem = SymbolicProblem(
            coverage,
            matches == hidden,
            (value, matches),
            coverage,
            calls=(SharedCall("NEW", (value,), (matches,)),),
        )
        contract = derive(problem)
        self.assertTrue(contract.stats["robust_fallback"])
        equivalent(contract.compact, z3.BoolVal(False))
        checked = check_candidate(problem, {matches: hidden})
        self.assertFalse(checked["valid"])
        self.assertIn("unobserved context", checked["reason"])

    def test_congruence_must_not_filter_away_candidate_hidden_behavior(self):
        x = z3.Int("community_same_observation")
        hidden = z3.Bool("community_native_hidden")
        first, second = z3.Bools("community_first_result community_second_result")
        problem = SymbolicProblem(
            z3.Or(hidden, z3.Not(hidden)),
            hidden,
            (x, hidden, first, second),
            x == 1,
            calls=(
                SharedCall("NEW", (x,), (first,)),
                SharedCall("NEW", (x,), (second,)),
            ),
        )
        checked = check_candidate(problem, {first: hidden, second: z3.BoolVal(True)})
        self.assertFalse(checked["valid"])


class ContractBoundaryReviewTest(unittest.TestCase):
    def test_rejected_route_fields_cannot_constrain_hidden_native_state(self):
        x, hidden, metric = z3.Ints("reject_input reject_hidden reject_metric")
        accept = z3.Bool("reject_accept")
        base = z3.And(
            z3.Or(hidden == 0, hidden == 1), z3.Implies(z3.Not(accept), metric == 0)
        )
        problem = SymbolicProblem(
            base,
            hidden == 0,
            (x, hidden, accept, metric),
            x == 1,
            calls=(SharedCall("F", (x,), (accept, metric), accept_index=0),),
        )
        checked = check_candidate(problem, {accept: z3.BoolVal(False), metric: hidden})
        self.assertFalse(checked["valid"])

    def test_inactive_call_outputs_cannot_constrain_hidden_native_state(self):
        x = z3.Int("inactive_input")
        hidden, matches = z3.Bools("inactive_hidden inactive_matches")
        base = z3.And(z3.Or(hidden, z3.Not(hidden)), z3.Not(matches))
        problem = SymbolicProblem(
            base,
            z3.Not(hidden),
            (x, hidden, matches),
            x == 1,
            calls=(SharedCall("F", (x,), (matches,), active=z3.BoolVal(False)),),
        )
        checked = check_candidate(problem, {matches: hidden})
        self.assertFalse(checked["valid"])


class ContractCompactionReviewTest(unittest.TestCase):
    def test_only_proven_constants_are_restored_and_unused_fields_stay_free(self):
        choice, left, right, unused = z3.Ints(
            "constant_choice alias_left alias_right unused_field"
        )
        source = z3.And(
            choice >= 0, choice < 3, choice != 0, choice != 1, left == right
        )
        compact, fixed = compact_contract(source, (choice, left, right, unused))
        self.assertEqual(fixed, {str(choice): "2"})
        equivalent(source, compact)
        # The model used to propose constants must not freeze aliases or unused fields.
        solver = z3.Solver()
        solver.add(compact, left == 17, right == 17, unused == -5)
        self.assertEqual(solver.check(), z3.sat)

    def test_unsatisfiable_interface_is_false_not_a_constant_assignment(self):
        value = z3.Int("unsat_interface_field")
        compact, fixed = compact_contract(z3.And(value == 1, value == 2), (value,))
        self.assertTrue(z3.is_false(compact))
        self.assertEqual(fixed, {})

    def test_unsigned_and_unaligned_stride_sets_remain_exact(self):
        x = z3.BitVec("compact_unsigned_input", 8)
        for values in (
            (1, 5, 9, 13, 17),
            (128, 160, 192, 224),
            (0, 64, 128, 192, 255),
            (250, 251, 252, 253, 254, 255),
        ):
            source = z3.Or(*[x == value for value in values])
            equivalent(source, compact_boolean(source))
        # Apply set compression to an expression, not only a bare variable.
        source = z3.Or(*[(x + 7) == value for value in (1, 5, 9, 13, 17)])
        equivalent(source, compact_boolean(source))

    def test_masked_network_addresses_do_not_admit_host_bits(self):
        address = z3.BitVec("compact_network_address", 32)
        source = z3.Or(*[address == 0x0A000000 + i * 256 for i in range(10)])
        compact = compact_boolean(source)
        equivalent(source, compact)
        solver = z3.Solver()
        solver.add(compact, address == 0x0A000001)
        self.assertEqual(solver.check(), z3.unsat)

    def test_common_guards_and_branches_preserve_the_full_relation(self):
        a, b, c, d = z3.Bools("factor_a factor_b factor_c factor_d")
        source = z3.And(
            z3.Implies(a, c), z3.Implies(b, c), z3.Or(z3.And(a, b, d), z3.And(a, c, d))
        )
        equivalent(source, compact_boolean(source))


class ManifestBoundaryReviewTest(unittest.TestCase):
    def test_transitive_alias_cannot_hide_output_dependent_observation_or_activation(
        self,
    ):
        import tempfile
        from types import SimpleNamespace
        from utils.util_symbolic_contract import ContractError
        from utils.util_symbolic_contract_io import load_problem

        with tempfile.TemporaryDirectory() as directory:
            native = Path(directory) / "native.smt2"
            native.write_text(
                "(declare-fun observed () Bool)\n(declare-fun output () Bool)\n"
            )
            interface = SimpleNamespace(
                domain=SimpleNamespace(expression="true"), assumptions=(), guarantees=()
            )
            for role in ("observation", "activation"):
                manifest = {
                    "aliases": {
                        "first": {"sort": "Bool", "expression": "second"},
                        "second": {"sort": "Bool", "expression": "(not output)"},
                    },
                    "keep": ["first", "observed", "output"],
                    "calls": [
                        {
                            "object": "P",
                            "inputs": [
                                {
                                    "sort": "Bool",
                                    "expression": (
                                        "first" if role == "observation" else "observed"
                                    ),
                                }
                            ],
                            "outputs": ["output"],
                            "active": "first" if role == "activation" else "true",
                        }
                    ],
                }
                with self.subTest(role=role), self.assertRaisesRegex(
                    ContractError, "repair outputs"
                ):
                    load_problem(native, interface, manifest)

    def test_mutual_alias_cycle_is_rejected_before_contract_extraction(self):
        import tempfile
        from types import SimpleNamespace
        from utils.util_symbolic_contract import ContractError
        from utils.util_symbolic_contract_io import load_problem

        with tempfile.TemporaryDirectory() as directory:
            native = Path(directory) / "native.smt2"
            native.write_text("(declare-fun output () Bool)\n")
            interface = SimpleNamespace(
                domain=SimpleNamespace(expression="true"), assumptions=(), guarantees=()
            )
            manifest = {
                "aliases": {
                    "first": {"sort": "Bool", "expression": "(not second)"},
                    "second": {"sort": "Bool", "expression": "(not first)"},
                },
                "keep": ["first", "output"],
                "calls": [
                    {
                        "object": "P",
                        "inputs": [{"sort": "Bool", "expression": "first"}],
                        "outputs": ["output"],
                    }
                ],
            }
            with self.assertRaisesRegex(ContractError, "Cyclic"):
                load_problem(native, interface, manifest)


if __name__ == "__main__":
    unittest.main()
