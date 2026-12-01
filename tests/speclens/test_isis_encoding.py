"""IS-IS attributes, physical next hops, and shared-SPF slicing contracts.

Full configuration/simulation/SMT/subspec checks are in run_isis_study.py.
"""
from pathlib import Path
import tempfile
import unittest

from pipeline_test_utils import stage1, stage2
from utils import util_keyword as k
from utils.util_data import Route, RouteProtocol
from utils.util_smt import run_z3_text, require_successful_z3_output


class IsisEncodingContractTest(unittest.TestCase):
    def test_isis_next_hop_selects_only_the_actual_parallel_circuit(self):
        with tempfile.TemporaryDirectory() as directory:
            analyzer = stage1.RouterLevelSubspecAnalyzer.__new__(stage1.RouterLevelSubspecAnalyzer)
            analyzer.work_dir = Path(directory)
            (analyzer.work_dir / '0_sim_isis_next_hops.txt').write_text(
                'a\t10.0.1.2\tfast\na\t10.0.2.2\tslow\n'
                'a\t10.0.9.2\tlan@62@6c616e\na\t10.0.9.3\tlan@63@6c616e\n')
            control = stage1.ControlForwardingAnalyzer(
                {'a': {'fast', 'slow', 'lan@62@6c616e', 'lan@63@6c616e'}},
                set(), stage1.SmtVariableNamer(False), lambda *_: {'fast', 'slow'},
                get_isis_next_hops=analyzer._selected_isis_next_hops)
            def route(ip):
                return Route('a', 'default', '203.0.113.0/24', 'isisEL2', ip,
                             'dynamic', 'b', 35, 165, '-')
            self.assertEqual(control.analyze('a', [route('10.0.1.2')]).active_interfaces,
                             frozenset({'fast'}))
            self.assertEqual(control.analyze('a', [route('10.0.1.2'), route('10.0.2.2')]).active_interfaces,
                             frozenset({'fast', 'slow'}))
            self.assertEqual(control.analyze('a', [route('10.0.9.3')]).active_interfaces,
                             frozenset({'lan@63@6c616e'}))
            with self.assertRaisesRegex(ValueError, 'Missing IS-IS adjacency'):
                control.analyze('a', [route('10.0.99.1')])


    def test_all_isis_route_classes_preserve_concrete_attributes(self):
        class Context:
            def get_overall_attributes(self, device):
                return {'metric', 'adminDist', 'prefixLength', 'history'}
            def get_history_value(self, device, protocol):
                return {'ISIS_L1': '#b00', 'ISIS_L2': '#b01',
                        'ISIS_EL1': '#b10', 'ISIS_EL2': '#b11'}[protocol]
        for protocol in (RouteProtocol.ISIS_L1, RouteProtocol.ISIS_L2,
                         RouteProtocol.ISIS_EL1, RouteProtocol.ISIS_EL2):
            route = Route('b', 'default', '203.0.114.0/24', protocol.value, '10.0.1.1',
                          'dynamic', 'a', 37, 165, '-')
            handler = stage1.build_protocol_handlers()[protocol]
            attributes = handler.analyze(Context(), 'b', [route])
            self.assertEqual(attributes.metric, 37)
            self.assertEqual(attributes.admin_dist, 165)
            self.assertEqual(attributes.prefix_length, 24)
            self.assertEqual(attributes.history, Context().get_history_value('b', protocol.name))


    def test_connected_lan_edges_depend_on_packet_destination(self):
        with tempfile.TemporaryDirectory() as directory:
            analyzer = stage1.RouterLevelSubspecAnalyzer.__new__(stage1.RouterLevelSubspecAnalyzer)
            analyzer.work_dir = Path(directory)
            analyzer.namer = stage1.SmtVariableNamer('0_')
            (analyzer.work_dir / '0_physical_next_hops.txt').write_text(
                'a\tlan\tlan@62@6c616e\t10.0.9.2\n'
                'a\tlan\tlan@63@6c616e\t10.0.9.3\n')
            edges = {'lan@62@6c616e', 'lan@63@6c616e'}
            control = stage1.ControlForwardingAnalyzer(
                {'a': edges}, set(), analyzer.namer, lambda *_: set(),
                get_connected_edges=analyzer._connected_edges)
            route = Route('a', 'default', '10.0.9.0/24', 'connected', 'AUTO/NONE(-1l)',
                          'lan', 'null', 0, 0, '-')
            state = control.analyze('a', [route])
            builder = stage1.SmtConstraintBuilder(analyzer.namer)
            program = '(declare-fun |0_dst-ip| () (_ BitVec 32))\n'
            program += '\n'.join(f'(declare-fun {analyzer.namer.control_forwarding("a", e)} () Bool)' for e in edges)
            program += '\n' + '\n'.join(c.render() for c in builder.normal_control_constraints('a', state))
            # Address .2 forwards only toward b; .3 only toward c; another host toward neither.
            for address, active in ((167774466, 'lan@62@6c616e'), (167774467, 'lan@63@6c616e'), (167774468, None)):
                query = program + f'\n(assert (= |0_dst-ip| (_ bv{address} 32)))'
                self.assertEqual(require_successful_z3_output(run_z3_text(query + '\n(check-sat)'), 'connected baseline'), 'sat')
                for edge in edges:
                    variable = analyzer.namer.control_forwarding('a', edge)
                    wrong = f'(not {variable})' if edge == active else variable
                    self.assertEqual(require_successful_z3_output(run_z3_text(query + f'\n(assert {wrong})\n(check-sat)'), edge), 'unsat')
            violation = '\n'.join(c.render() for c in builder.negated_control_constraints('a', state))
            self.assertEqual(require_successful_z3_output(run_z3_text(program + '\n' + violation + '\n(check-sat)'), 'connected violation'), 'unsat')
            self.assertFalse(control.analyze('a', [route], locally_delivered=True).conditional_interfaces)


    def test_shared_spf_definitions_do_not_capture_peer_main_rib(self):
        distance = '|0_ISIS-SPF_ISIS_L2_61_62_step1_distance|'
        local = '|0_a_OVERALL_BEST_None_metric|'
        peer = '|0_b_OVERALL_BEST_None_metric|'
        expressions = [f'(declare-fun {v} () Int)' for v in (distance, local, peer)]
        expressions += [f'(assert (= {distance} 7))',
                        f'(assert (= {local} {distance}))',
                        f'(assert (= {peer} {distance}))']
        with tempfile.TemporaryDirectory() as directory:
            builder = stage2.RouterLocalEncodingBuilder(['a', 'b'], Path(directory) / k.ROUTER_LOCAL_ENCODING_DIR)
            builder.build_from_expressions(expressions)
            assertions = builder._final_assertions('a')
            declarations = builder._required_declarations(assertions)
            # A peer route is an assume-guarantee boundary; SPF is not one.
            query = '\n'.join([*declarations, f'(declare-fun {peer} () Int)', *assertions,
                                f'(assert (= {peer} 99))', '(check-sat)'])
            self.assertEqual(require_successful_z3_output(run_z3_text(query), 'peer boundary'), 'sat')
            query = query.replace('(check-sat)', f'(assert (not (= {local} 7)))\n(check-sat)')
            self.assertEqual(require_successful_z3_output(run_z3_text(query), 'SPF definition'), 'unsat')


if __name__ == '__main__':
    unittest.main()
