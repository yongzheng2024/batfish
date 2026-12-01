"""Compare indexed router closure with the original fixed-point rules."""
import importlib.util
from pathlib import Path
import random
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / 'speclens'))
spec = importlib.util.spec_from_file_location('local_encoding', ROOT / 'speclens/2_router_local_encoding.py')
stage2 = importlib.util.module_from_spec(spec)
spec.loader.exec_module(stage2)
from utils.util_smt import require_successful_z3_output, run_z3_text


class FixedPointBuilder(stage2.RouterLocalEncodingBuilder):
    def _resolve_dependencies(self):
        indexes = (self.state.route_dependencies, self.state.config_dependencies,
                   self.state.failure_dependencies, self.state.ssa_dependencies)
        for router in self.routers:
            assertions = self.state.assertions_by_router[router]
            while True:
                before = set(assertions)
                referenced = {v for line in before
                              for v in stage2.extract_symbolic_variables_let_aware(line)}
                for variable in referenced:
                    for index in indexes:
                        assertions.update(index.get(variable, ()))
                for variable, lines in self.state.ssa_dependencies.items():
                    for line in lines:
                        if stage2.extract_ssa_variables(line, exclude=variable) & referenced:
                            assertions.add(line)
                if assertions == before:
                    break


class RouterClosureTest(unittest.TestCase):
    def test_peer_owned_ssa_policy_definition_is_not_a_free_boundary_input(self):
        best = '|0_b_OVERALL_BEST_None_permitted|'
        exported = '|0_b_BGP_EXPORT_link_permitted|'
        imported = '|0_a_BGP_IMPORT_link_permitted|'
        declarations = [f'(declare-fun {v} () Bool)'
                        for v in (best, exported, imported, 'SSA_POLICY1')]
        assertions = [f'(assert (= SSA_POLICY1 {best}))',
                      f'(assert (= {exported} SSA_POLICY1))',
                      f'(assert (= {imported} {exported}))']
        with tempfile.TemporaryDirectory() as tmp:
            builder = stage2.RouterLocalEncodingBuilder(['a', 'b'], Path(tmp))
            builder._load_program(declarations, assertions)
            builder._classify_assertions()
            builder._validate_classification()
            builder._resolve_dependencies()
            local = builder._final_assertions('a')
            query = '\n'.join([*builder._required_declarations(local), *local,
                               f'(assert {best})', f'(assert (not {imported}))',
                               '(check-sat)'])
            self.assertEqual(require_successful_z3_output(run_z3_text(query), 'peer SSA'),
                             'unsat')

    def test_external_input_constraints_survive_router_slicing(self):
        best = '|0_r_OVERALL_BEST_None_permitted|'
        imported = '|0_r_BGP_IMPORT_link_permitted|'
        environment = '|0_r_BGP_EXPORT_ENV-192.0.2.2_permitted|'
        declarations = [f'(declare-fun {v} () Bool)' for v in (best, imported, environment)]
        transfers = [f'(assert (= {best} {imported}))',
                     f'(assert (= {imported} {environment}))']
        for closed, expected in ((False, 'sat'), (True, 'unsat')):
            with self.subTest(closed=closed), tempfile.TemporaryDirectory() as tmp:
                builder = stage2.RouterLocalEncodingBuilder(['r'], Path(tmp))
                assertions = transfers + ([f'(assert (not {environment}))'] if closed else [])
                builder._load_program(declarations, assertions)
                builder._classify_assertions()
                builder._validate_classification()
                builder._resolve_dependencies()
                local = builder._final_assertions('r')
                query = '\n'.join([*builder._required_declarations(local), *local,
                                   f'(assert {best})', '(check-sat)'])
                self.assertEqual(require_successful_z3_output(run_z3_text(query), 'boundary'), expected)

    def test_cycles_orphan_ssa_and_peer_boundaries_match_fixed_point(self):
        for seed in range(8):
            rng = random.Random(seed)
            roots = [f'|0_{r}_OVERALL_BEST_None_permitted|' for r in ('a', 'b', 'c')]
            ssa = [f'SSA_V{i}' for i in range(12)]
            imports = [f'|0_{r}_BGP_IMPORT_peer_permitted|' for r in ('a', 'b', 'c')]
            export = '|0_b_BGP_EXPORT_peer_permitted|'
            ospf = '|0_c_OSPF_IMPORT_peer_permitted|'
            config, failure = 'Config_b_policy', '|0_FAILED-EDGE_b_c|'
            symbols = roots + ssa + imports + [export, ospf, config, failure]
            declarations = [f'(declare-fun {v} () Bool)' for v in symbols]
            assertions = [f'(assert (= {root} {imported}))' for root, imported in zip(roots, imports)]
            assertions += [f'(assert (= {imports[0]} {export}))',
                           f'(assert (= {export} {roots[1]}))',
                           f'(assert (= {imports[1]} SSA_V0))',
                           f'(assert (= {imports[2]} {ospf}))',
                           f'(assert (= {ospf} {failure}))',
                           f'(assert (= SSA_V0 {config}))',
                           f'(assert {config})', f'(assert (not {failure}))']
            # Includes cycles, reverse SSA ownership, and disconnected definitions.
            assertions += [f'(assert (= {v} {rng.choice(ssa)}))' for v in ssa[1:]]
            rng.shuffle(assertions)
            with self.subTest(seed=seed), tempfile.TemporaryDirectory() as tmp:
                builders = []
                for cls in (FixedPointBuilder, stage2.RouterLocalEncodingBuilder):
                    builder = cls(['a', 'b', 'c'], Path(tmp) / cls.__name__)
                    builder._load_program(declarations, assertions)
                    builder._classify_assertions()
                    builder._validate_classification()
                    builder._resolve_dependencies()
                    builders.append(builder)
                for router in ('a', 'b', 'c'):
                    self.assertEqual(builders[0]._final_assertions(router),
                                     builders[1]._final_assertions(router))
                # Reading b's export must not absorb b's inbound BGP transfer.
                self.assertNotIn(f'(assert (= {imports[1]} SSA_V0))', builders[1]._final_assertions('a'))


if __name__ == '__main__':
    unittest.main()
