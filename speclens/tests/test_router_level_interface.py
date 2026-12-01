"""Guarded interfaces use one destination and preserve peer route alternatives."""

from dataclasses import replace
import unittest
from unittest.mock import patch

import z3

import test_router_level_prefix_analysis as prefix_tests
from utils.util_data import RouteAssumptionCase, SmtConstraint
from utils.util_router_interface import (
    compose_router_level_interfaces,
    render_router_level_interface,
)


class RouterLevelInterfaceTest(unittest.TestCase):
    def setUp(self):
        fixture = prefix_tests.ExplicitPrefixAnalysisTest()
        fixture.setUp()
        self.analyzer = fixture.analyzer
        self.reports = [
            self.analyzer.build_report_for_prefix(p)
            for p in ("203.0.113.0/24", "198.51.100.0/25")
        ]
        self.dst = z3.BitVec("0_dst-ip", 32)
        self.length = z3.Int("0_r0_OVERALL_BEST_None_prefixLength")
        self.permitted = z3.Bool("0_r0_OVERALL_BEST_None_permitted")
        self.first = z3.Bool("0_CONTROL-FORWARDING_r0_first")
        self.second = z3.Bool("0_CONTROL-FORWARDING_r0_second")
        self.decls = {
            str(v): v
            for v in (self.dst, self.length, self.permitted, self.first, self.second)
        }
        for attribute in ("metric", "adminDist", "localPref", "med"):
            name = f"0_r0_OVERALL_BEST_None_{attribute}"
            self.decls[name] = z3.Int(name)

    def compose(self, reports=None):
        return compose_router_level_interfaces(
            self.reports if reports is None else reports,
            destination_variable="|0_dst-ip|",
        )["r0"]

    def parse(self, interface, violation=False):
        return z3.And(
            *z3.parse_smt2_string(
                render_router_level_interface(interface, violation=violation),
                decls=self.decls,
            )
        )

    def assert_unsat(self, *formulas):
        s = z3.Solver()
        s.add(*formulas)
        self.assertEqual(s.check(), z3.unsat)

    def test_guarded_relation_matches_independent_branch_union(self):
        with patch.object(
            z3.Solver, "check", side_effect=AssertionError("composition must not solve")
        ):
            interface = self.compose()
        a = (self.dst & 0xFFFFFF00) == 0xCB007100
        b = (self.dst & 0xFFFFFF80) == 0xC6336400
        expected = z3.Or(
            z3.And(
                a, self.permitted, self.length == 24, self.first, z3.Not(self.second)
            ),
            z3.And(
                b, self.permitted, self.length == 25, z3.Not(self.first), self.second
            ),
        )
        self.assert_unsat(z3.Xor(self.parse(interface), expected))
        self.assertEqual(interface, self.compose(list(reversed(self.reports))))

    def test_violation_is_exact_complement_inside_domain(self):
        interface = self.compose()
        good, bad = self.parse(interface), self.parse(interface, True)
        domain = z3.Or(
            (self.dst & 0xFFFFFF00) == 0xCB007100, (self.dst & 0xFFFFFF80) == 0xC6336400
        )
        self.assert_unsat(good, bad)
        self.assert_unsat(z3.Xor(z3.Or(good, bad), domain))
        # No extra legacy prefix bounds may hide a violation.
        s = z3.Solver()
        s.add(bad, self.dst == 0xC6336401, self.length == 32)
        self.assertEqual(s.check(), z3.sat)

    def test_partial_success_does_not_hide_bad_region(self):
        interface = self.compose()
        fixed = z3.And(
            self.permitted, self.length == 24, self.first, z3.Not(self.second)
        )
        for violation in (False, True):
            s = z3.Solver()
            s.add(fixed, self.parse(interface, violation))
            self.assertEqual(s.check(), z3.sat)
        self.assert_unsat(self.parse(interface), self.dst == 0xC6336480)
        self.assert_unsat(self.parse(interface, True), self.dst == 0xC6336480)

    def test_no_route_and_default_regions(self):
        missing = self.analyzer.build_report_for_prefix("192.0.2.0/24")
        self.assert_unsat(self.parse(self.compose([missing])), self.permitted)
        default = self.analyzer.build_report_for_prefix("0.0.0.0/0")
        self.assertEqual(self.compose([default]).domain.expression, "true")

    def test_identical_obligations_share_one_guarded_clause(self):
        reports = [
            self.analyzer.build_report_for_prefix(p)
            for p in ("192.0.2.0/24", "192.0.3.0/24")
        ]
        interface = self.compose(reports)
        self.assertEqual(len(interface.guarantees), 1)
        self.assertEqual(interface.assumptions, ())
        self.assertIn("(=> (or ", interface.guarantees[0].expression)
        # Even with shared obligations, destinations outside the union are excluded.
        self.assert_unsat(self.parse(interface), self.dst == 0xC0000400)

    def test_overlap_empty_and_invalid_layouts_are_rejected(self):
        nested = self.analyzer.build_report_for_prefix("203.0.113.0/25")
        cases = (
            [],
            [self.reports[0], self.reports[0]],
            [self.reports[0], nested],
            [replace(self.reports[0], routers={})],
            [replace(self.reports[0], target_prefix="2001:db8::/32")],
            [replace(self.reports[0], target_prefix="192.0.2.0/24")],
            [replace(self.reports[0], peer_control_variables={"r0": {"absent": ()}})],
        )
        for reports in cases:
            with self.subTest(reports=reports), self.assertRaises(ValueError):
                self.compose(reports)

    def test_peer_route_and_loop_prevention_stay_coupled(self):
        report = self.reports[0]
        original = report.routers["r0"]
        peer = replace(
            original,
            router="r1",
            route_assumption_cases=(
                RouteAssumptionCase((SmtConstraint("(= peer_metric 1)"),), ("r0",)),
                RouteAssumptionCase((SmtConstraint("(= peer_metric 2)"),), ()),
            ),
            normal_control_constraints=(SmtConstraint("(= |peer_forward| false)"),),
        )
        report = replace(
            report,
            routers={"r0": original, "r1": peer},
            peer_control_variables={"r0": {"r1": ("|peer_forward|",)}},
        )
        interface = self.compose([report])
        metric, forward = z3.Int("peer_metric"), z3.Bool("peer_forward")
        assumptions = z3.And(
            *z3.parse_smt2_string(
                "\n".join(
                    c.render() for c in (interface.domain, *interface.assumptions)
                ),
                decls={**self.decls, "peer_metric": metric, "peer_forward": forward},
            )
        )
        self.assert_unsat(assumptions, metric == 1, z3.Not(forward))
        self.assert_unsat(assumptions, metric == 2, forward)
        for value, direction in ((1, True), (2, False)):
            s = z3.Solver()
            s.add(assumptions, metric == value, forward == direction)
            self.assertEqual(s.check(), z3.sat)


if __name__ == "__main__":
    unittest.main()
