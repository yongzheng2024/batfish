"""SpecLens contract tests for real-node iBGP overlay encodings.

For integration tests, first export into a fresh temporary directory using
IbgpEncodingTest with Bazel --strategy=TestRunner=local and
--test_env=SPECLENS_TEST_EXPORT_DIR=<directory>. Then run unittest with the
same environment variable. Without it, only the standalone contracts run.
"""
import os
from pathlib import Path
import tempfile
import unittest

from pipeline_test_utils import stage1, stage2
from utils import util_keyword as k
from utils.util_file import _parse_bgp_route, load_overall_attributes
from utils.util_route_attributes import _as_path_cases, _bgp_state
from utils.util_data import RouteAttributes, RouteProtocol, Route, RouterLevelInputs
from utils.util_smt import run_z3_text, require_successful_z3_output


class OverlayContractTest(unittest.TestCase):
    def test_local_host_delivery_does_not_require_loopback_forwarding(self):
        analyzer = stage1.RouterLevelSubspecAnalyzer.__new__(stage1.RouterLevelSubspecAnalyzer)
        route = Route('c', 'default', '10.255.0.1/32', 'connected', 'AUTO/NONE(-1l)',
                      'lo0.0', 'null', 0, 0, '-')
        analyzer.inputs = RouterLevelInputs(routes=[route])
        control = stage1.ControlForwardingAnalyzer(
            {'c': {'lo0.0', 'uplink'}}, set(), stage1.SmtVariableNamer(False),
            lambda *_: set())
        self.assertTrue(analyzer._is_local_destination('c', '10.255.0.1/32'))
        self.assertFalse(analyzer._is_local_destination('b', '10.255.0.1/32'))
        self.assertFalse(analyzer._is_local_destination('c', '10.255.0.0/24'))
        state = control.analyze('c', [route], locally_delivered=True)
        self.assertFalse(state.active_interfaces)
        self.assertEqual(state.considered_interfaces, ('lo0.0', 'uplink'))
        route.protocol = 'local'
        self.assertTrue(analyzer._is_local_destination('c', '10.255.0.1/32'))
        route.protocol = 'isisL2'
        self.assertFalse(analyzer._is_local_destination('c', '10.255.0.1/32'))


    def test_packet_domains_survive_local_slicing(self):
        for model_igp in (False, True):
            prefix = '0_SLICE-MAIN_' if model_igp else '0_'
            port = f'|{prefix}dst-port|'
            protocol = f'|{prefix}ip-protocol|'
            best = f'|{prefix}r_OVERALL_BEST_None_permitted|'
            expressions = [
                f'(declare-fun {port} () Int)',
                f'(declare-fun {protocol} () Int)',
                f'(declare-fun {best} () Bool)',
                f'(assert {best})',
                f'(assert (>= {port} 0))',
                f'(assert (< {port} 65536))',
                f'(assert (>= {protocol} 0))',
                f'(assert (<= {protocol} 256))',
            ]
            with tempfile.TemporaryDirectory() as directory:
                builder = stage2.RouterLocalEncodingBuilder(
                    ['r'], Path(directory) / k.ROUTER_LOCAL_ENCODING_DIR, model_igp)
                builder.build_from_expressions(expressions)
                assertions = builder._final_assertions('r')
                program = '\n'.join([*builder._required_declarations(assertions), *assertions])
                for invalid in (f'(< {port} 0)', f'(= {port} 65536)', f'(< {protocol} 0)'):
                    query = program + f'\n(assert {invalid})\n(check-sat)'
                    self.assertEqual(require_successful_z3_output(run_z3_text(query), invalid), 'unsat')

    def test_ospf_export_depends_on_peer_import_definition(self):
        variables = {
            'leaf': '|0_leaf_OVERALL_BEST_None_permitted|',
            'source': '|0_source_OVERALL_BEST_None_permitted|',
            'export': '|0_source_OSPF_SINGLE-EXPORT__permitted|',
            'best': '|0_source_OSPF_BEST_None_permitted|',
            'import': '|0_source_OSPF_IMPORT_link_permitted|',
        }
        expressions = [f'(declare-fun {v} () Bool)' for v in variables.values()]
        for left, right in [('leaf', 'export'), ('source', 'best'), ('export', 'best'), ('best', 'import')]:
            expressions.append(f'(assert (= {variables[left]} {variables[right]}))')
        expressions.append(f'(assert (not {variables["import"]}))')
        with tempfile.TemporaryDirectory() as directory:
            builder = stage2.RouterLocalEncodingBuilder(
                ['leaf', 'source'], Path(directory) / k.ROUTER_LOCAL_ENCODING_DIR)
            builder.build_from_expressions(expressions)
            assertions = builder._final_assertions('leaf')
            program = '\n'.join([*builder._required_declarations(assertions), *assertions])
            self.assertEqual(require_successful_z3_output(run_z3_text(program + '\n(check-sat)'), 'baseline'), 'sat')
            query = program + f'\n(assert {variables["leaf"]})\n(check-sat)'
            self.assertEqual(require_successful_z3_output(run_z3_text(query), 'phantom OSPF route'), 'unsat')


    def test_old_and_extended_bgp_rows(self):
        row = 'c default 203.0.113.0/24 ibgp 10.0.0.1 [65100] [] 100 0 0'
        old, _ = _parse_bgp_route(row.split())
        self.assertIsNone(old.received_from)
        new, _ = _parse_bgp_route((row + ' 10.0.0.2 10.0.0.1 [167772162, 167772163] true').split())
        self.assertEqual(new.received_from, '10.0.0.2')
        self.assertEqual(new.clusters, (167772162, 167772163))
        self.assertTrue(new.received_from_client)
        with self.assertRaises(ValueError):
            _parse_bgp_route((row + ' 10.0.0.2 10.0.0.1 [] maybe').split())

    def test_main_attributes_are_keyed_by_real_router(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory)
            (path / k.OVERALL_ATTRIBUTES_FILE).write_text(
                '|0_SLICE-MAIN_c_OVERALL_BEST_None_nextHop|\n'
                '|0_SLICE-MAIN_c_OVERALL_BEST_None_receivedFromClient|\n'
                '|0_idle_OVERALL_BEST_None_permitted|\n'
                '|0_old_OVERALL_BEST_None_metric|\n')
            self.assertEqual(load_overall_attributes(path), {
                'c': frozenset({'nextHop', 'receivedFromClient'}),
                'idle': frozenset({'permitted'}),
                'old': frozenset({'metric'}),
            })

    def test_bgp_boundary_state_uses_encoder_cluster_layout(self):
        class Context:
            def get_overall_attributes(self, device):
                return {'nextHop', 'originator', 'clusters', 'receivedFromClient', 'bgpInternal'}
            def get_cluster_indexes(self):
                return 3, {167772162: 2}
        row, _ = _parse_bgp_route('c default 203.0.113.0/24 ibgp 10.0.0.1 [65100] [] 100 0 0 10.0.0.2 10.0.0.1 [167772162] false'.split())
        state = _bgp_state(Context(), 'c', RouteProtocol.IBGP, [row])
        self.assertEqual(state['nextHop'], '(_ bv167772161 32)')
        self.assertEqual(state['clusters'], '(_ bv4 3)')
        self.assertTrue(state['bgpInternal'])
        self.assertFalse(state['receivedFromClient'])
        external = _bgp_state(Context(), 'c', RouteProtocol.EBGP, [row])
        self.assertEqual(external['originator'], '(_ bv0 32)')
        self.assertEqual(external['clusters'], '(_ bv0 3)')
        row.received_from_client = None
        with self.assertRaisesRegex(ValueError, 'FromClient'):
            _bgp_state(Context(), 'c', RouteProtocol.IBGP, [row])
        for protocol in (RouteProtocol.STATIC, RouteProtocol.CONNECTED, RouteProtocol.OSPF):
            default = _bgp_state(Context(), 'c', protocol)
            self.assertEqual(default['nextHop'], '(_ bv0 32)')
            self.assertEqual(default['clusters'], '(_ bv0 3)')
            self.assertFalse(default['receivedFromClient'])
            self.assertFalse(default['bgpInternal'])

    def test_as_path_boundary_uses_layout_and_counts_repeats_only_in_length(self):
        class Context:
            def get_overall_attributes(self, device):
                return {'asPathMembers', 'firstAs'}
            def get_as_indexes(self):
                return 4, {65100: 3, 65000: 0}
        row, _ = _parse_bgp_route(
            'c default 203.0.113.0/24 ibgp 10.0.0.1 [65100, 65100, 99, 65000] [] 100 0 0'.split())
        self.assertEqual(row.aspath_length, 4)
        other, _ = _parse_bgp_route(
            'c default 203.0.113.0/24 ibgp 10.0.0.2 [65000, 99, 99, 99] [] 100 0 0'.split())
        cases = _as_path_cases(Context(), 'c', [row, row, other])
        self.assertEqual(cases, (
            {'asPathMembers': '(_ bv9 4)', 'firstAs': '(_ bv65100 32)'},
            {'asPathMembers': '(_ bv1 4)', 'firstAs': '(_ bv65000 32)'}))
        self.assertEqual(_as_path_cases(Context(), 'c'),
                         ({'asPathMembers': '(_ bv0 4)', 'firstAs': '(_ bv0 32)'},))
        builder = stage1.SmtConstraintBuilder(stage1.SmtVariableNamer(False))
        attrs = RouteAttributes(RouteProtocol.IBGP, None, None, as_path_cases=cases)
        normal, = builder.normal_route_constraints('c', attrs)
        negated, = builder.negated_route_constraints('c', attrs)
        self.assertTrue(normal.expression.startswith('(or (and '))
        self.assertEqual(negated.expression, f'(not {normal.expression})')

    def test_bit_layouts_are_cached_per_input_and_file(self):
        with tempfile.TemporaryDirectory() as directory:
            analyzer = stage1.RouterLevelSubspecAnalyzer.__new__(stage1.RouterLevelSubspecAnalyzer)
            analyzer.work_dir = Path(directory)
            analyzer.inputs = RouterLevelInputs()
            as_file = analyzer.work_dir / k.AS_INDEXES_FILE
            as_file.write_text('2\n65001: 1\n')
            (analyzer.work_dir / k.CLUSTER_INDEXES_FILE).write_text('1\n100: 0\n')
            self.assertEqual(analyzer.get_as_indexes(), (2, {65001: 1}))
            self.assertEqual(analyzer.get_cluster_indexes(), (1, {100: 0}))
            as_file.write_text('1\n65002: 0\n')
            self.assertEqual(analyzer.get_as_indexes(), (2, {65001: 1}))
            analyzer.inputs = RouterLevelInputs()
            self.assertEqual(analyzer.get_as_indexes(), (1, {65002: 0}))

    def test_invalid_cluster_layout_is_rejected(self):
        with tempfile.TemporaryDirectory() as directory:
            analyzer = stage1.RouterLevelSubspecAnalyzer.__new__(stage1.RouterLevelSubspecAnalyzer)
            analyzer.work_dir = Path(directory)
            analyzer.inputs = RouterLevelInputs()
            for layout in ('', '0\n', '1\n1: 1\n', '2\n1: 0\n2: 0\n', '2\n1: 0\n1: 1\n'):
                (analyzer.work_dir / k.CLUSTER_INDEXES_FILE).write_text(layout)
                with self.assertRaises(ValueError):
                    analyzer.get_cluster_indexes()

    def test_auxiliary_reachability_is_retained(self):
        with tempfile.TemporaryDirectory() as directory:
            builder = stage2.RouterLocalEncodingBuilder(['c', 'rr'], Path(directory), True)
            for prefix in ('0_SESSION-c-BGP-SESSION-10.0.0.3-10.0.0.2-SYN_', '0_NEXTHOP-10.0.0.1_', '0_SLICE-c_'):
                assertion = f'(assert (= |{prefix}_reachable_rr| true))'
                self.assertFalse(builder._should_remove_assertion(assertion))
                self.assertTrue(builder._has_device_slice_variable(assertion))
            self.assertTrue(builder._should_remove_assertion('(assert |0_SLICE-MAIN__reachable_c|)'))


@unittest.skipUnless(os.environ.get('SPECLENS_TEST_EXPORT_DIR'), 'set SPECLENS_TEST_EXPORT_DIR to Java fixture output')
class ActualExportTest(unittest.TestCase):
    def test_actual_export(self):
        self.check_export(Path(os.environ['SPECLENS_TEST_EXPORT_DIR']))

    def test_isis_underlay_export(self):
        self.check_export(Path(os.environ['SPECLENS_TEST_EXPORT_DIR']) / 'isis')

    def test_ospf_underlay_export(self):
        self.check_export(Path(os.environ['SPECLENS_TEST_EXPORT_DIR']) / 'ospf')

    def check_export(self, source):
        analyzer = stage1.RouterLevelSubspecAnalyzer(str(source))
        analyzer.load_inputs()
        report = analyzer.build_report()
        c = report.routers['c']
        self.assertEqual(c.control_forwarding.active_interfaces, frozenset({'BGP-SESSION-10.0.0.3-10.0.0.2'}))
        self.assertEqual(c.route_attributes.bgp_state['nextHop'], '(_ bv167772161 32)')
        self.assertEqual(c.route_attributes.bgp_state['originator'], '(_ bv167772161 32)')
        with tempfile.TemporaryDirectory() as directory:
            output = Path(directory)
            expressions = stage2.build_property_smt_slice(source / k.SMT_ENCODING_FILE, source / k.PROPERTY_VARIABLES_FILE, output / 'global.smt2')
            builder = stage2.RouterLocalEncodingBuilder(analyzer.inputs.hostnames, output / k.ROUTER_LOCAL_ENCODING_DIR, True)
            builder.build_from_expressions(expressions)
            # The local encoding must admit the exact simulated route state and control edge.
            for router, analysis in report.routers.items():
                assertions = builder._final_assertions(router)
                declarations = builder._required_declarations(assertions)
                observed = [constraint.render() for constraint in (*analysis.normal_route_constraints, *analysis.normal_control_constraints)]
                query = '\n'.join([*declarations, *assertions, *observed, '(check-sat)'])
                self.assertEqual(require_successful_z3_output(run_z3_text(query), router), 'sat', router)
                if router == 'c':
                    for wrong in ('(not |0_SLICE-MAIN_DATA-FORWARDING_c_ca|)',
                                  '|0_SLICE-MAIN_DATA-FORWARDING_c_cb|',
                                  '(not |0_SESSION-c-BGP-SESSION-10.0.0.3-10.0.0.2-SYN__reachable_c|)'):
                        counterexample = query.replace('(check-sat)', f'(assert {wrong})\n(check-sat)')
                        self.assertEqual(require_successful_z3_output(run_z3_text(counterexample), wrong), 'unsat')
            self.assertTrue(any('0_SESSION-' in line for line in builder._final_assertions('c')))
            self.assertTrue(any('0_NEXTHOP-' in line for line in builder._final_assertions('c')))

    def test_non_ibgp_export_uses_legacy_names(self):
        source = Path(os.environ['SPECLENS_TEST_EXPORT_DIR']) / 'legacy'
        analyzer = stage1.RouterLevelSubspecAnalyzer(str(source))
        analyzer.load_inputs()
        self.assertFalse(analyzer.model_igp)
        report = analyzer.build_report()
        self.assertEqual(report.routers['a'].control_forwarding.active_interfaces, frozenset({'external'}))
        self.assertEqual(report.routers['a'].route_attributes.bgp_state, {})
        self.assertEqual(report.routers['a'].route_attributes.as_path_cases,
                         ({'asPathMembers': '(_ bv2 2)'},))
        self.assertTrue(report.routers['a'].normal_route_constraints)
        self.assertFalse(any('SLICE-MAIN' in constraint.render()
                             for constraint in report.routers['a'].normal_route_constraints))


if __name__ == '__main__':
    unittest.main()
