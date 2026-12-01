"""Counterexamples for hidden context, non-total repairs and lost interface equalities."""

import sys
from pathlib import Path
import unittest

import z3

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from utils.util_symbolic_contract import (
    ContractError,
    SharedCall,
    SymbolicProblem,
    check_candidate,
    derive,
    equivalent,
    project,
)


class SymbolicContractTest(unittest.TestCase):
    def test_fixed_values_and_aliases_survive_simplification(self):
        hidden, value, other = z3.Ints("hidden value other")
        projected, _ = project(
            z3.And(hidden == 3, value == hidden, other == value), (value, other)
        )
        equivalent(projected, z3.And(value == 3, other == 3))
        projected, _ = project(value == hidden, (value,))
        equivalent(projected, z3.BoolVal(True))

    def test_robust_contract_excludes_favorable_hidden_state(self):
        choice, state = z3.Bools("choice state")
        problem = SymbolicProblem(
            z3.BoolVal(True),
            z3.Or(choice, state),
            (choice,),
            z3.BoolVal(True),
            (choice,),
        )
        result = derive(problem)
        self.assertTrue(result.stats["robust_fallback"])
        equivalent(result.compact, choice)
        self.assertFalse(check_candidate(problem, {choice: z3.BoolVal(False)})["valid"])
        self.assertTrue(check_candidate(problem, {choice: z3.BoolVal(True)})["valid"])

    def test_same_community_different_prefixes_are_not_existential_alternatives(self):
        dst, community = z3.Ints("dst community")
        match = z3.Bool("match")
        coverage = z3.And(dst >= 0, dst < 2, community == 1)
        problem = SymbolicProblem(
            z3.BoolVal(True),
            match == (dst == 0),
            (community, match),
            coverage,
            calls=(SharedCall("C", (community,), (match,)),),
        )
        result = derive(problem)
        equivalent(result.compact, z3.BoolVal(False))
        # A program looking at dst can satisfy the native goal but is not a community list.
        self.assertFalse(check_candidate(problem, {match: dst == 0})["valid"])

    def test_prefix_predicate_can_vary_with_its_observed_prefix(self):
        dst = z3.Int("dst")
        match = z3.Bool("match")
        coverage = z3.And(dst >= 0, dst < 2)
        problem = SymbolicProblem(
            z3.BoolVal(True),
            match == (dst == 0),
            (dst, match),
            coverage,
            calls=(SharedCall("P", (dst,), (match,)),),
        )
        self.assertTrue(check_candidate(problem, {match: dst == 0})["valid"])
        self.assertFalse(check_candidate(problem, {match: z3.BoolVal(True)})["valid"])

    def test_swapped_call_inputs_need_cross_context_sharing(self):
        dst = z3.Int("dst")
        a, b = z3.Bools("a b")
        coverage = z3.And(dst >= 0, dst < 2)
        problem = SymbolicProblem(
            z3.BoolVal(True),
            z3.And(a, z3.Not(b)),
            (dst, a, b),
            coverage,
            calls=(SharedCall("C", (dst,), (a,)), SharedCall("C", (1 - dst,), (b,))),
        )
        result = derive(problem)
        self.assertNotEqual(
            str(result.compact), "False"
        )  # Pointwise relation can be nonempty.
        verdict = check_candidate(problem, {a: z3.BoolVal(True), b: z3.BoolVal(False)})
        self.assertFalse(verdict["valid"])
        self.assertIn("unobserved", verdict["reason"])

    def test_missing_native_completion_is_not_vacuous_safety(self):
        dst = z3.Int("dst")
        choice = z3.Bool("choice")
        coverage = z3.And(dst >= 0, dst < 2)
        problem = SymbolicProblem(
            z3.Or(choice, dst == 0),
            z3.BoolVal(True),
            (dst, choice),
            coverage,
            (choice,),
        )
        verdict = check_candidate(problem, {choice: z3.BoolVal(False)})
        self.assertFalse(verdict["valid"])
        self.assertIn("no native completion", verdict["reason"])

    def test_route_map_rejection_hides_fields_but_acceptance_does_not(self):
        dst = z3.Int("dst")
        accept = z3.Bool("accept")
        metric = z3.Int("metric")
        problem = SymbolicProblem(
            z3.BoolVal(True),
            z3.Not(accept),
            (dst, accept, metric),
            z3.And(dst >= 0, dst < 2),
            calls=(SharedCall("R", (z3.IntVal(0),), (accept, metric), 0),),
        )
        self.assertTrue(
            check_candidate(problem, {accept: z3.BoolVal(False), metric: dst})["valid"]
        )
        self.assertFalse(
            check_candidate(problem, {accept: z3.BoolVal(True), metric: dst})["valid"]
        )

    def test_masked_input_cannot_observe_host_bits(self):
        dst = z3.BitVec("dst", 8)
        match = z3.Bool("match")
        coverage = z3.ULE(dst, 15)
        problem = SymbolicProblem(
            z3.BoolVal(True),
            z3.BoolVal(True),
            (dst, match),
            coverage,
            calls=(SharedCall("P", (dst & 0xF0,), (match,)),),
        )
        self.assertFalse(check_candidate(problem, {match: (dst & 1) == 0})["valid"])

    def test_retained_interface_and_domain_are_checked(self):
        x = z3.Int("x")
        match = z3.Bool("match")
        with self.assertRaises(ContractError):
            derive(
                SymbolicProblem(
                    z3.BoolVal(True),
                    match,
                    (match,),
                    x >= 0,
                    calls=(SharedCall("P", (x,), (match,)),),
                )
            )
        with self.assertRaises(ContractError):
            derive(
                SymbolicProblem(
                    z3.BoolVal(True),
                    match,
                    (x, match),
                    match,
                    calls=(SharedCall("P", (x,), (match,)),),
                )
            )

    def test_derived_native_observation_is_not_required_to_be_exogenous(self):
        context, native_input = z3.Ints("context native_input")
        match = z3.Bool("match")
        problem = SymbolicProblem(
            native_input == context + 1,
            match == (context == 0),
            (native_input, match),
            z3.And(context >= 0, context < 2),
            calls=(SharedCall("P", (native_input,), (match,)),),
        )
        self.assertTrue(check_candidate(problem, {match: native_input == 1})["valid"])

    def test_same_input_call_conflict_is_in_the_contract_itself(self):
        x = z3.Int("x")
        a, b = z3.Bools("a b")
        problem = SymbolicProblem(
            z3.BoolVal(True),
            z3.And(a, z3.Not(b)),
            (x, a, b),
            x == 0,
            calls=(SharedCall("P", (x,), (a,)), SharedCall("P", (x,), (b,))),
        )
        equivalent(derive(problem).compact, z3.BoolVal(False))

    def test_masked_alias_projection_is_exact_and_requires_invariance(self):
        dst, prefix = z3.BitVecs("dst prefix", 8)
        expression = z3.And(
            prefix == (dst & 0xF0), z3.Or(dst & 0xF0 == 0x10, dst & 0xF0 == 0x20)
        )
        result, stats = project(expression, (prefix,))
        equivalent(result, z3.Or(prefix == 0x10, prefix == 0x20))
        self.assertEqual(stats["canonicalized_hidden"], ["dst"])
        sensitive = z3.And(expression, (dst & 1) == 1)
        result, stats = project(sensitive, (prefix,))
        equivalent(result, z3.Exists([dst], sensitive))
        self.assertEqual(stats["canonicalized_hidden"], [])


if __name__ == "__main__":
    unittest.main()
