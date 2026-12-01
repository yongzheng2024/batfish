"""Normal file loading/output must preserve all target regions."""

import importlib.util
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

import z3

SPECLENS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SPECLENS))
spec = importlib.util.spec_from_file_location(
    "stage1_io", SPECLENS / "1_router_level_subspec.py"
)
stage1 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(stage1)
from utils import util_keyword as keys
from utils.util_file import assume_guarantee_file_name, load_target_dst_ip
from utils.util_subspec_routemap import RoutemapSubspecCalculator


class RouterLevelIOTest(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.work = Path(self.tmp.name)
        for name in keys.ROUTER_LEVEL_SUBSPEC_REQUIRED_FILES:
            (self.work / name).write_text("")
        self.put(keys.MODEL_IGP_FILE, "0\n")
        self.put(keys.COMMUNITY_INDEXES_FILE, "0\n")
        self.put(keys.HOSTNAMES_FILE, "r0\n")
        self.put(keys.INTERFACES_FILE, "r0,first\nr0,second\n")
        self.put(
            keys.OVERALL_ATTRIBUTES_FILE, "|0_r0_OVERALL_BEST_None_prefixLength|\n"
        )
        self.put(
            keys.DATA_PLANE_FILE,
            "r0 default 203.0.113.0/24 connected null first null 0 0 0\n"
            "r0 default 198.51.100.0/25 connected null second null 0 0 0\n",
        )
        self.put(
            keys.DST_IPS_FILE,
            "# target and protected\n203.0.113.0/24\n\n198.51.100.0/25\n",
        )

    def put(self, name, contents):
        (self.work / name).write_text(contents)

    def cli(self):
        return subprocess.run(
            [
                sys.executable,
                "-B",
                str(SPECLENS / "1_router_level_subspec.py"),
                str(self.work),
            ],
            capture_output=True,
            text=True,
            timeout=30,
        )

    def fragment(self, satisfaction=True):
        return (
            self.work
            / keys.ROUTER_LEVEL_SUBSPEC_DIR
            / assume_guarantee_file_name("r0", satisfaction=satisfaction)
        ).read_text()

    def test_real_cli_loads_both_regions_and_emits_both_directions(self):
        result = self.cli()
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        dst = z3.BitVec("0_dst-ip", 32)
        length = z3.Int("0_r0_OVERALL_BEST_None_prefixLength")
        permitted = z3.Bool("0_r0_OVERALL_BEST_None_permitted")
        first = z3.Bool("0_CONTROL-FORWARDING_r0_first")
        second = z3.Bool("0_CONTROL-FORWARDING_r0_second")
        decls = {str(v): v for v in (dst, length, permitted, first, second)}
        good = z3.And(*z3.parse_smt2_string(self.fragment(), decls=decls))
        bad = z3.And(*z3.parse_smt2_string(self.fragment(False), decls=decls))
        for address, size in ((0xCB007101, 24), (0xC6336401, 25)):
            s = z3.Solver()
            s.add(good, dst == address, length == size)
            self.assertEqual(s.check(), z3.sat)
            s = z3.Solver()
            s.add(good, dst == address, length != size)
            self.assertEqual(s.check(), z3.unsat)
        s = z3.Solver()
        s.add(good, bad)
        self.assertEqual(s.check(), z3.unsat)
        self.assertIsNone(load_target_dst_ip(self.work))

    def test_single_prefix_keeps_legacy_output_and_normalization(self):
        self.put(keys.DST_IPS_FILE, "# comment\n203.0.113.0/24\n")
        result = self.cli()
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("; Satisfaction assume-guarantee", self.fragment())
        self.assertNotIn("bvand", self.fragment())
        self.assertEqual(load_target_dst_ip(self.work), "203.0.113.0/24")

    def test_invalid_inputs_leave_previous_outputs_intact(self):
        self.assertEqual(self.cli().returncode, 0)
        before = self.fragment()
        for targets in (
            "",
            "203.0.113.0/24\n203.0.113.0/25\n",
            "203.0.113.0/24\n203.0.113.1/24\n",
            "::/0\n",
        ):
            with self.subTest(targets=targets):
                self.put(keys.DST_IPS_FILE, targets)
                self.assertNotEqual(self.cli().returncode, 0)
                self.assertEqual(self.fragment(), before)

    def test_more_specific_rib_requires_partition(self):
        self.put(keys.DST_IPS_FILE, "203.0.113.0/24\n198.51.100.0/24\n")
        result = self.cli()
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("more-specific RIB route", result.stdout + result.stderr)

    def test_model_igp_uses_existing_destination_namespace(self):
        self.put(keys.MODEL_IGP_FILE, "1\n")
        self.put(
            keys.OVERALL_ATTRIBUTES_FILE,
            "|0_SLICE-MAIN_r0_OVERALL_BEST_None_prefixLength|\n",
        )
        analyzer = stage1.RouterLevelSubspecAnalyzer(str(self.work))
        analyzer.load_inputs()
        interface = analyzer.build_interfaces()["r0"]
        self.assertEqual(interface.destination_variable, "|0_SLICE-MAIN_dst-ip|")
        self.assertNotIn("|0_dst-ip|", interface.domain.expression)
        self.assertIsNone(analyzer.target_prefix)

    def test_optional_model_summary_cannot_generalize_one_prefix_witness(self):
        calculator = RoutemapSubspecCalculator(self.work, ["r0"], self.work)
        with self.assertRaisesRegex(ValueError, "one satisfaction model"):
            calculator._load_prefix_constraints()
        self.put(keys.DST_IPS_FILE, "203.0.113.0/24\n")
        self.assertIsNotNone(calculator._load_prefix_constraints())


if __name__ == "__main__":
    unittest.main()
