"""Standalone programmable objects must carry their mode constraints into local slices."""
import importlib.util
from pathlib import Path
import sys
import tempfile
import unittest

SPECLENS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SPECLENS))
spec = importlib.util.spec_from_file_location("router_local_encoding", SPECLENS / "2_router_local_encoding.py")
module = importlib.util.module_from_spec(spec)
spec.loader.exec_module(module)


class ProgrammableDependenciesTest(unittest.TestCase):
    def test_shared_predicate_dependency_closure_and_mode(self):
        flag = "|0_r1_PrefixList_P_programmable_enabled|"
        first = "|0_r1_POLICY_IMPORT_to-r2_PrefixList_P_block1_expr1_programmable_matches|"
        second = "|0_r1_POLICY_IMPORT_to-r3_PrefixList_P_block1_expr1_programmable_matches|"
        mode = f"(assert (not {flag}))"
        binding = f"(assert (=> (not {flag}) (= {second} false)))"
        consistency = f"(assert (= {first} {second}))"
        source = [
            f"(assert (= |0_r1_OVERALL_BEST_None_permitted| {first}))",
            "(assert (= |0_r2_OVERALL_BEST_None_permitted| true))",
            mode, binding, consistency,
        ]
        with tempfile.TemporaryDirectory() as directory:
            builder = module.RouterLocalEncodingBuilder(["r1", "r2"], Path(directory))
            declarations = [f"(declare-fun {name} () Bool)" for name in
                            (flag, first, second, "|0_r1_OVERALL_BEST_None_permitted|",
                             "|0_r2_OVERALL_BEST_None_permitted|")]
            builder._load_program(declarations, source)
            builder._classify_assertions()
            builder._validate_classification()
            builder._resolve_dependencies()
            local = builder._final_assertions("r1")
            other = builder._final_assertions("r2")
            for required in (mode, binding, consistency):
                self.assertIn(required, local)
                self.assertNotIn(required, other)

    def test_unknown_assertions_still_fail(self):
        with tempfile.TemporaryDirectory() as directory:
            builder = module.RouterLocalEncodingBuilder(["r1"], Path(directory))
            builder._load_program(["(declare-fun unsupported_symbol () Bool)"],
                                  ["(assert unsupported_symbol)"])
            builder._classify_assertions()
            with self.assertRaisesRegex(ValueError, "unclassified"):
                builder._validate_classification()


if __name__ == "__main__":
    unittest.main()
