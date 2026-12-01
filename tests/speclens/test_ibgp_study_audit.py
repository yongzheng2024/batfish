"""Regression tests for the independent mutation-audit oracle."""
import importlib.util
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

spec = importlib.util.spec_from_file_location('ibgp_study_audit', Path(__file__).with_name('run_ibgp_study.py'))
audit = importlib.util.module_from_spec(spec)
spec.loader.exec_module(audit)


class MutationAuditTest(unittest.TestCase):
    def test_inconclusive_local_oracle_cannot_validate_rejection(self):
        for pair in (('unknown', 'sat'), ('timeout', 'sat'), ('error', 'sat'),
                     ('sat', 'sat'), ('unsat', 'unsat')):
            with self.subTest(pair=pair):
                status, prediction = audit.classify_prediction(
                    'unsat', 'sat', {'receiver': dict(zip(('satisfaction', 'violation'), pair))}, False)
                self.assertEqual(status, 'local_oracle_inconclusive')
                self.assertIsNone(prediction)

    def test_consistency_conflicting_reports_cannot_hide_failure(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / '0_all_hostnames.txt').write_text('r1\n')
            reports = root / '3_consistency_check'
            reports.mkdir()
            (reports / 'consistency_check.txt').write_text(
                'Device r1 | Satisfaction: SAT | Violation: SAT | Status: FAIL\n')
            (reports / 'consistency_check_r1.txt').write_text(
                'Device r1 | Satisfaction: SAT | Violation: UNSAT | Status: PASS\n')
            self.assertFalse(audit.read_consistency(root)['passed'])
            self.assertFalse(audit.read_consistency(root)['nodes']['r1']['passed'])

    def test_failed_pipeline_cannot_reuse_old_consistency_pass(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            observations = {'public': dict(name='public', output=str(root))}
            with patch.object(audit, 'read_consistency', return_value=dict(nodes={}, passed=True)):
                result = audit.check_all_consistency(observations, {'public': 1}, root)
            self.assertFalse(result[0]['passed'])

    def test_consistency_summary_requires_every_router(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / '0_all_hostnames.txt').write_text('r1\nr2\n')
            (root / '3_consistency_check').mkdir()
            summary = root / '3_consistency_check/consistency_check.txt'
            row = 'Device {} | Satisfaction: SAT | Violation: UNSAT | Status: PASS\n'
            summary.write_text(row.format('r1'))
            self.assertFalse(audit.read_consistency(root)['passed'])
            summary.write_text(row.format('r1') + row.format('r2'))
            self.assertTrue(audit.read_consistency(root)['passed'])
            summary.write_text(row.format('r1') + row.format('r2').replace('Status: PASS', 'Status: FAIL'))
            self.assertFalse(audit.read_consistency(root)['passed'])

    def prepare(self, root, *, name, sort, old, new, relation, field, property_holds, line=None):
        base, changed = root / 'base', root / 'changed'
        base.mkdir(); changed.mkdir()
        (base / 'smt_encoding.smt2').write_text(f'(assert (= {name} {old}))\n')
        (changed / 'smt_encoding.smt2').write_text(f'(assert (= {name} {new}))\n')
        (base / '4_subspec').mkdir()
        # Deliberately store an export policy under its consumer, not its owner.
        for level, label, key in [('field', 'Config Variable:', name), ('line', 'Line Group:', name.rsplit('__', 1)[0])]:
            (base / '4_subspec' / f'{level}_level_subspecs_receiver.txt').write_text(
                f'{level.title()}-Level Subspecs\n\n{label} {key}\nSubspecs (1):\n  1. '
                + (line if level == 'line' and line is not None else field)
                + (' AND configurable (permit) = {}' if level == 'line' else '') + '\n')
        (base / '3_consistency_check').mkdir()
        prefix = (f'(declare-fun {name} () {sort})\n'
                  f'(declare-fun |0_out| () {sort})\n(declare-fun |0_aux| () Bool)\n'
                  f'(assert (= {name} {old}))\n(assert (= |0_out| {name}))\n')
        for mode, guarantee in [('satisfaction', relation), ('violation', f'(not {relation})')]:
            (base / '3_consistency_check' / f'{mode}_check_receiver.smt2').write_text(
                prefix + f'(assert {guarantee})\n(check-sat)\n')
        case = dict(name='edit', mutation=dict(base='base', device='sender', match='sender', field=name.rsplit('__', 1)[1]))
        observations = {'base': dict(output=str(base)), 'edit': dict(output=str(changed), symbolic=property_holds)}
        return audit.audit_mutation(case, observations, root)

    def test_export_is_audited_at_receiving_router(self):
        name = 'Config_sender_List__Line1__action'
        with tempfile.TemporaryDirectory() as tmp:
            result = self.prepare(Path(tmp), name=name, sort='Bool', old='false', new='true',
                                  relation='(not |0_out|)', field=f'(not {name})', property_holds=False)
            self.assertEqual(result['status'], 'agrees')
            self.assertEqual(result['local_results'], {'receiver': {'satisfaction': 'unsat', 'violation': 'sat'}})
            self.assertEqual(result['line_allowed'], 'unsat')
            self.assertEqual(result['line_status'], 'agrees')

    def test_line_predicate_is_also_checked_against_local_guarantee(self):
        name = 'Config_sender_List__Line1__action'
        with tempfile.TemporaryDirectory() as tmp:
            result = self.prepare(Path(tmp), name=name, sort='Bool', old='false', new='true',
                                  relation='(not |0_out|)', field=f'(not {name})',
                                  line='true', property_holds=False)
            self.assertEqual(result['status'], 'agrees')
            self.assertEqual(result['line_status'], 'local_mismatch')
            self.assertTrue(result['line_prediction'])

    def test_free_network_state_is_not_misreported_as_a_pure_predicate(self):
        name = 'Config_sender_List__Line1__metric'
        with tempfile.TemporaryDirectory() as tmp:
            result = self.prepare(Path(tmp), name=name, sort='Int', old='0', new='1',
                                  relation='(>= |0_out| 0)', field=f'(and (>= {name} 0) |0_aux|)', property_holds=True)
            self.assertEqual(result['status'], 'indeterminate')
            self.assertEqual((result['allowed'], result['rejected']), ('sat', 'sat'))
            self.assertEqual(result['local_results']['receiver']['violation'], 'unsat')


if __name__ == '__main__':
    unittest.main()
