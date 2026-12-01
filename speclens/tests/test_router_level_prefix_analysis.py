"""Explicit region analysis must not inherit another region's prefix bounds."""

import importlib.util
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

SPECLENS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SPECLENS))
spec = importlib.util.spec_from_file_location(
    "router_level_prefix_analysis", SPECLENS / "1_router_level_subspec.py"
)
module = importlib.util.module_from_spec(spec)
spec.loader.exec_module(module)

from utils.util_data import Route, RouterLevelInputs


class ExplicitPrefixAnalysisTest(unittest.TestCase):
    def setUp(self):
        # Exercise the real constructor and analysis; only file IO validation is
        # replaced because these tests supply typed RIB tables directly.
        with patch.object(module, "load_model_igp", return_value=False), patch.object(
            module, "validate_router_level_inputs"
        ):
            self.analyzer = module.RouterLevelSubspecAnalyzer("unused")
        self.analyzer.inputs = RouterLevelInputs(
            hostnames=["r0"],
            routes=[
                Route(
                    "r0",
                    "default",
                    "203.0.113.0/24",
                    "connected",
                    "null",
                    "first",
                    "null",
                    0,
                    0,
                    "0",
                ),
                Route(
                    "r0",
                    "default",
                    "198.51.100.0/25",
                    "connected",
                    "null",
                    "second",
                    "null",
                    0,
                    0,
                    "0",
                ),
            ],
            overall_attributes={"r0": frozenset({"permitted", "prefixLength"})},
            target_prefixes=["203.0.113.0/24", "198.51.100.0/25"],
            device_interfaces={"r0": {"first", "second"}},
        )

    def test_interleaved_regions_keep_their_routes_and_bounds(self):
        analyzer = self.analyzer
        analyzer.target_prefix = "203.0.113.0/24"
        original = analyzer.build_report()
        other = analyzer.build_report_for_prefix("198.51.100.0/25")
        self.assertEqual(analyzer.target_prefix, "203.0.113.0/24")
        self.assertEqual(original, analyzer.build_report())
        for report, length, interface in (
            (original, 24, "first"),
            (other, 25, "second"),
        ):
            router = report.routers["r0"]
            self.assertEqual(router.route_attributes.prefix_length, length)
            self.assertEqual(router.control_forwarding.active_interfaces, {interface})
            bounds = " ".join(c.expression for c in router.prefix_length_bounds)
            self.assertIn(
                f"(<= |0_r0_OVERALL_BEST_None_prefixLength| {length})", bounds
            )

    def test_explicit_analysis_does_not_need_a_configured_target(self):
        report = self.analyzer.build_report_for_prefix("198.51.100.0/25")
        self.assertEqual(report.target_prefix, "198.51.100.0/25")
        self.assertIsNone(self.analyzer.target_prefix)
        with self.assertRaisesRegex(RuntimeError, "loaded"):
            self.analyzer.build_report()

    def test_no_route_region_does_not_reuse_previous_route(self):
        self.analyzer.build_report_for_prefix("203.0.113.0/24")
        router = self.analyzer.build_report_for_prefix("192.0.2.0/24").routers["r0"]
        self.assertFalse(router.route_attributes.permitted)
        self.assertEqual(router.selected_routes, ())
        self.assertFalse(router.control_forwarding.active_interfaces)

    def test_invalid_regions_fail_without_changing_default(self):
        self.analyzer.target_prefix = "203.0.113.0/24"
        for prefix in ("invalid", "2001:db8::/32"):
            with self.subTest(prefix=prefix), self.assertRaises(ValueError):
                self.analyzer.build_report_for_prefix(prefix)
        self.assertEqual(self.analyzer.target_prefix, "203.0.113.0/24")

    def test_explicit_analysis_rejects_missing_rib_inventory(self):
        self.analyzer.inputs = RouterLevelInputs()
        with self.assertRaisesRegex(ValueError, "No devices"):
            self.analyzer.build_report_for_prefix("203.0.113.0/24")


if __name__ == "__main__":
    unittest.main()
