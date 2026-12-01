"""Consistency checks must reject solver failures, not treat them as UNSAT."""
import contextlib
import importlib.util
import io
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'speclens'))
from utils import util_smt

spec = importlib.util.spec_from_file_location('consistency', ROOT / 'speclens/3_consistency_checker.py')
consistency = importlib.util.module_from_spec(spec)
spec.loader.exec_module(consistency)


class ConsistencyStatusTest(unittest.TestCase):
    def test_only_exact_sat_unsat_pair_passes(self):
        good = {'satisfaction': (True, 'sat'), 'violation': (False, 'unsat')}
        self.assertTrue(consistency.ConsistencyChecker._router_passed(good))
        for result in ((False, 'unknown'), (False, 'Z3 error'),
                       (False, 'unsat (compatibility mode)'), (True, 'sat')):
            with self.subTest(result=result):
                bad = dict(good, violation=result)
                self.assertFalse(consistency.ConsistencyChecker._router_passed(bad))
                self.assertEqual(consistency._collect_consistency_failures({'r': bad}),
                                 {'r': ['violation']})
                with contextlib.redirect_stdout(io.StringIO()):
                    self.assertFalse(consistency._print_final_status(
                        {'r': bad}, router_filter=None, refined=False, initial_failures={}))

    def test_smt_errors_cannot_be_ignored_even_when_z3_prints_sat(self):
        for process in (
            subprocess.CompletedProcess([], 1, '(error "unknown constant missing")\nsat\n', ''),
            subprocess.CompletedProcess([], 1, 'sat\n', ''),
            subprocess.CompletedProcess([], 0, 'sat\n', 'solver failure'),
        ):
            with self.subTest(process=process), patch.object(util_smt, 'run_z3_text', return_value=process):
                result = util_smt.check_smt_satisfiability('(check-sat)')
                self.assertFalse(result[0])
                self.assertNotIn(result[1], ('sat', 'unsat'))

    def test_undeclared_assertion_is_rejected_by_real_solver(self):
        result = util_smt.check_smt_satisfiability('(assert missing)\n(check-sat)')
        self.assertFalse(result[0])
        self.assertIn('unknown constant', result[1])

    def test_unknown_is_reported_as_failure_in_summary(self):
        with tempfile.TemporaryDirectory() as tmp:
            checker = consistency.ConsistencyChecker.__new__(consistency.ConsistencyChecker)
            checker.work_dir = Path(tmp)
            checker.device_filter = None
            checker.verbose_flag = False
            checker.write_summary({'r': {'satisfaction': (True, 'sat'),
                                          'violation': (False, 'unknown')}})
            report = (Path(tmp) / '3_consistency_check/consistency_check.txt').read_text()
            self.assertIn('Violation: UNKNOWN', report)
            self.assertIn('Status: FAIL', report)
            self.assertIn('Failed devices: 1', report)
            self.assertNotIn('All tests passed', report)


if __name__ == '__main__':
    unittest.main()
