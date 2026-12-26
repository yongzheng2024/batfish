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


FORWARDING_PROPERTIES = ('reachability_new', 'isolation_new', 'load_balancing_new', 'waypointing_new')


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
    def test_path_ssa_names_are_indexed_with_their_dependencies(self):
        expr = '(assert (= SSA_AS-PATH-MEMBERS21 (ite SSA_RETURN4 SSA_AS-PATH-MEMBERS17 #b00)))'
        self.assertEqual(stage2.match_ssa_definition_variable(expr), 'SSA_AS-PATH-MEMBERS21')
        self.assertEqual(stage2.extract_ssa_variables(expr, exclude='SSA_AS-PATH-MEMBERS21'),
                         {'SSA_RETURN4', 'SSA_AS-PATH-MEMBERS17'})

    def test_global_forwarding_properties_do_not_constrain_local_forwarding(self):
        for model_igp in (False, True):
            with self.subTest(model_igp=model_igp), tempfile.TemporaryDirectory() as tmp:
                builder = stage2.RouterLocalEncodingBuilder(['r'], Path(tmp), model_igp)
                prefix = '0_SLICE-MAIN_' if model_igp else '0_'
                data = f'|{prefix}DATA-FORWARDING_r_eth0|'
                reach = '|0_GLOBAL-PROPERTY_reach_r|'
                for kind in FORWARDING_PROPERTIES:
                    root = f'|0_GLOBAL-PROPERTY_{kind}_r|'
                    self.assertTrue(builder._should_remove_assertion(f'(assert (not {root}))'))
                    self.assertTrue(builder._should_remove_assertion(
                        f'(assert (= {root} (and {data} {reach})))'))
                self.assertFalse(builder._should_remove_assertion(f'(assert (= {data} true))'))

    def test_slice_keeps_related_forwarding_and_fullsym_keeps_negation(self):
        for igp in (False, True):
            for kind in FORWARDING_PROPERTIES:
                with self.subTest(igp=igp, kind=kind), tempfile.TemporaryDirectory() as tmp:
                    directory = Path(tmp)
                    prefix = '0_SLICE-MAIN_' if igp else '0_'
                    # The router name contains a legacy reachability substring.
                    router = 'unreachable_r'
                    root = f'|0_GLOBAL-PROPERTY_{kind}_{router}|'
                    reach = f'|0_GLOBAL-PROPERTY_reach_{router}|'
                    best = f'|{prefix}{router}_OVERALL_BEST_None_permitted|'
                    control = f'|{prefix}CONTROL-FORWARDING_{router}_eth0|'
                    data = f'|{prefix}DATA-FORWARDING_{router}_eth0|'
                    acl = f'|{prefix}_{router}_eth0_OUTBOUND_block|'
                    # This unused interface has no dependency on the property or RIB.
                    idle_control = f'|{prefix}CONTROL-FORWARDING_{router}_eth1|'
                    idle_data = f'|{prefix}DATA-FORWARDING_{router}_eth1|'
                    variables = (root, reach, best, control, data, acl, idle_control, idle_data)
                    predicate = f'(not {reach})' if kind == 'isolation_new' else reach
                    goal = f'(not (and true (not {root})))'
                    lines = [f'(declare-fun {v} () Bool)' for v in variables] + [
                        f'(assert {best})', f'(assert (= {control} {best}))',
                        f'(assert (= {acl} false))', f'(assert (= {data} (and {control} {acl})))',
                        f'(assert (= {idle_control} false))', f'(assert (= {idle_data} {idle_control}))',
                        f'(assert (= {reach} {data}))', f'(assert (= {root} {predicate}))',
                        f'(assert {goal})',
                    ]
                    (directory / 'raw').write_text('\n'.join(lines))
                    (directory / 'roots').write_text(root)
                    (directory / 'goal').write_text(goal)
                    global_slice = stage2.build_property_smt_slice(
                        directory / 'raw', directory / 'roots', directory / 'verification')
                    baseline = stage2.build_global_subspec_encoding(
                        directory / 'goal', global_slice, directory / 'baseline')
                    self.assertIn(f'(assert (and true (not {root})))', baseline)
                    builder = stage2.RouterLocalEncodingBuilder(['r', router], directory, igp)
                    declarations = [line for line in global_slice if line.startswith('(declare')]
                    assertions = [line for line in global_slice if line.startswith('(assert')]
                    builder._load_program(declarations, assertions)
                    builder._classify_assertions()
                    builder._validate_classification()
                    builder._resolve_dependencies()
                    local = builder._final_assertions(router)
                    program = '\n'.join([*builder._required_declarations(local), *local])
                    self.assertNotIn('GLOBAL-PROPERTY_', program)
                    self.assertNotIn(acl, '\n'.join(builder._final_assertions('r')))
                    for v in (control, data, acl):
                        self.assertIn(v, program)
                    for v in (idle_control, idle_data):
                        self.assertNotIn(v, '\n'.join(global_slice))
                        self.assertNotIn(v, '\n'.join(baseline))
                        self.assertNotIn(v, program)
                    # The ACL blocks delivery. Negated isolation requires reachability.
                    verification, synthesis = (
                        ('sat', 'unsat') if kind == 'isolation_new' else ('unsat', 'sat'))
                    for query, result in [
                        ('\n'.join(global_slice), verification), ('\n'.join(baseline), synthesis),
                        (program, 'sat'),
                        (program + f'\n(assert (or (not {control}) {data}))', 'unsat'),
                    ]:
                        self.assertEqual(require_successful_z3_output(
                            run_z3_text(query + '\n(check-sat)'), kind), result)

    def test_inlined_path_keeps_the_receivers_rib_out_of_peer_slices(self):
        with tempfile.TemporaryDirectory() as tmp:
            for overlay in (False, True):
                builder = stage2.RouterLocalEncodingBuilder(['a', 'b'], Path(tmp), overlay)
                prefix = '0_SLICE-MAIN_' if overlay else '0_'
                selected = f'|{prefix}a_OVERALL_BEST_None_asPathMembers|'
                peer = f'|{prefix}b_OVERALL_BEST_None_asPathMembers|'
                imported = f'|{prefix}a_BGP_IMPORT_from_b_permitted|'
                export = f'|{prefix}b_BGP_EXPORT_to_a_permitted|'
                path = f'(bvor {peer} #b10)'
                select = f'(assert (=> {imported} (= {selected} {path})))'
                inbound = f'(assert (= {imported} (and {export} (= ((_ extract 0 0) {path}) #b0))))'
                merged = f'(assert (=> {export} (= {selected} {path})))'
                for assertion in (select, inbound, merged):
                    self.assertEqual(builder._local_owners(assertion), {'a'})

    def test_bgp_export_consumers_stop_at_receiver_boundary(self):
        # Sender b exports to a and c. Router a uses a filtered import.
        # Router c reads its export directly after import/export merging.
        for prefix in ('0_', '0_SLICE-MAIN_'):
            for kind in ('EXPORT_to_a', 'SINGLE-EXPORT_'):
                with self.subTest(prefix=prefix, kind=kind), tempfile.TemporaryDirectory() as tmp:
                    a, b, c = (f'|{prefix}{router}_OVERALL_BEST_None_permitted|'
                               for router in ('a', 'b', 'c'))
                    export = f'|{prefix}b_BGP_{kind}_permitted|'
                    other = (export if kind == 'SINGLE-EXPORT_'
                             else f'|{prefix}b_BGP_EXPORT_to_c_permitted|')
                    imported = f'|{prefix}a_BGP_IMPORT_from_b_permitted|'
                    declarations = [f'(declare-fun {v} () Bool)' for v in sorted({
                        a, b, c, export, other, imported, 'Config_a_in', 'Config_b_out'})]
                    policy = f'(assert (= {export} (and {b} Config_b_out)))'
                    inbound = f'(assert (= {imported} (and {export} Config_a_in)))'
                    select = f'(assert (= {a} {imported}))'
                    merged = f'(assert (= {c} {other}))'
                    other_policy = policy if other == export else f'(assert (= {other} {b}))'
                    assertions = [policy, inbound, select, merged, f'(assert {b})']
                    if other != export:
                        assertions.append(other_policy)
                    builder = stage2.RouterLocalEncodingBuilder(
                        ['a', 'b', 'c'], Path(tmp), model_igp=prefix != '0_')
                    builder._load_program(declarations, assertions)
                    builder._classify_assertions()
                    builder._validate_classification()
                    builder._resolve_dependencies()
                    local = builder._final_assertions('a')
                    for line in (policy, inbound, select):
                        self.assertIn(line, local)
                    self.assertNotIn(merged, local)
                    self.assertNotIn(f'(assert {b})', local)
                    self.assertNotIn(policy, builder._final_assertions('b'))
                    sibling = builder._final_assertions('c')
                    self.assertNotIn(inbound, sibling)
                    self.assertIn(merged, sibling)
                    self.assertIn(other_policy, sibling)
                    if other != export:
                        self.assertNotIn(other_policy, local)
                        self.assertNotIn(policy, sibling)
                    # Either peer best-route value must remain possible. The
                    # receiver selects a route iff both policies allow it.
                    program = '\n'.join([*builder._required_declarations(local), *local])
                    decision = f'(and {b} Config_b_out Config_a_in)'
                    for condition, expected in [
                        (b, 'sat'), (f'(not {b})', 'sat'),
                        (f'(not (= {a} {decision}))', 'unsat'),
                    ]:
                        query = program + f'\n(assert {condition})\n(check-sat)'
                        self.assertEqual(require_successful_z3_output(
                            run_z3_text(query), 'export then import'), expected)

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
