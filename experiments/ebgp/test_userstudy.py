import itertools
import json
from pathlib import Path
import unittest

from device_boundary import BoundaryStore
from ios_adapter import connected_origins, parse_ios
from message_flow import MessageFlow, PolicyAttributes, RouteShape
from message_guards import Guards, WorkLimit
from message_paths import Paths, PathMessage
from message_repair import negotiate
from object_implementation import realize, object_id
from predicate_flow import OutsideModel
from userstudy import (load_properties, obligations, ecmp_obligations, exactly,
                       forwarding_terms, evaluate_traces)

ROOT = Path(__file__).parent/'fixtures/userstudy_task1'


def fixture():
    original = {p.stem:p.read_text() for p in (ROOT/'original/configs').glob('*.cfg')}
    return connected_origins(original)[0]


def model(configs=None, **kwargs):
    return MessageFlow(configs or fixture(),parser=parse_ios,symbolic_prefixes=True,**kwargs).propagate()


class UserStudyTest(unittest.TestCase):
    def test_connected_conversion_is_complete_and_idempotent(self):
        original = {p.stem:p.read_text() for p in (ROOT/'original/configs').glob('*.cfg')}
        changed,edits = connected_origins(original)
        self.assertEqual(len(edits),5)
        self.assertEqual(connected_origins(changed),(changed,[]))
        for node, text in changed.items():
            router=parse_ios(text)
            self.assertFalse(router.statics)
            self.assertTrue(router.networks <= {str(a.network) for a in router.interfaces.values()})
        self.assertEqual(original['r3'],changed['r3'])

    def test_peer_group_inheritance_and_canonical_prefix(self):
        flow=model()
        self.assertEqual(sum(len(p) for p in flow.graph.values()),12)
        self.assertTrue(flow.graph['r3']['r2']['send'])
        self.assertEqual(flow.graph['r3']['r2']['in'],'R3_IN_FROM_R2')
        self.assertEqual(str(flow.routers['r1'].prefixes['isp1_network'][0][2]),'198.51.96.0/20')
        self.assertNotIn('Ethernet0/0',flow.routers['r1'].interfaces)

    def test_unknown_forwarding_statement_fails_closed(self):
        text=fixture()['r3'].replace('router bgp 300','ip access-group BLOCK in\nrouter bgp 300')
        with self.assertRaises(OutsideModel): parse_ios(text)

    def test_native_baseline_has_two_correlated_ecmp_paths(self):
        routes=model().concrete()['r3','203.0.113.0/24']
        self.assertEqual({(r.via,r.as_path,tuple(sorted(r.attributes.communities))) for r in routes},
                         {('192.18.1.5',(100,200,500),('200:100',)),
                          ('192.18.2.1',(200,200,500),('500:200',))})

    def test_full_repair_with_explicit_ecmp_and_predicate_language_gap(self):
        flow=model()
        props,_=load_properties(json.loads((ROOT/'original/properties.json').read_text()),flow)
        extra=json.loads((ROOT/'intent-clarifications.json').read_text())
        restricted=negotiate(flow,obligations(flow,props)+ecmp_obligations(flow,extra))
        self.assertEqual(restricted['status'],'EXHAUSTED_FINITE_CHOICES')
        flow=model(symbolic_dispositions=True)
        result=negotiate(flow,obligations(flow,props)+ecmp_obligations(flow,extra))
        self.assertEqual(result['status'],'FUNCTIONAL_REQUIREMENTS_DERIVED')
        self.assertGreater(result['stats']['backtracks'],0)
        candidate,implementation=realize(flow,result['decisions'])
        after=model(candidate,symbolic_dispositions=True)
        self.assertTrue(all(after.terms.value(row['term'],after.baseline()) for row in obligations(after,props)+ecmp_obligations(after,extra)))
        self.assertEqual({o['kind'] for o in implementation['objects']},{'community-list','prefix-list','route-map'})

    def test_route_map_disposition_is_shared_across_calls_and_reads_denied_outputs(self):
        flow=model(symbolic_dispositions=True)
        boundary=flow.boundaries['r1']
        a=PolicyAttributes(frozenset(['200:100']),123,55)
        b=PolicyAttributes(frozenset(['500:200']),234,66)
        boundary.evaluate('R1_OUT_TO_ISP1','203.0.113.0/24',a,a)
        boundary.evaluate('R1_OUT_TO_ISP1','192.0.2.0/24',b,b)
        knobs=[c for c in boundary.cells.values() if c['kind']=='route-map' and c['name']=='R1_OUT_TO_ISP1']
        self.assertEqual(len(knobs),3)
        self.assertTrue(all(c['input_kind']=='implementation-parameter' for c in knobs))
        # Deny clause could be made permit, and must preserve LP/MED if so.
        rows=[r for r in boundary.artifact()['relations'] if r['policy']=='R1_OUT_TO_ISP1']
        self.assertTrue(all('output.local_preference' in r['read_fields'] for r in rows))

    def test_boundary_profiles_do_not_reuse_different_implementation_languages(self):
        store=BoundaryStore()
        first=model(boundary_store=store)
        second=model(boundary_store=store,symbolic_dispositions=True)
        self.assertIsNot(first.boundaries['r1'],second.boundaries['r1'])

    def test_prefix_overrides_preserve_unseen_inputs_and_original_order(self):
        flow=model()
        key=next(k for k,c in flow.cells.items() if c['device']=='r3' and c['kind']=='prefix-list'
                 and c['name']=='private_ips' and c['input']=='192.168.129.0/24')
        configs,_=realize(flow,{key:True})
        after=model(configs)
        self.assertFalse(after.concrete()['r3','192.168.129.0/24'])
        before=flow.boundaries['r3']; changed=after.boundaries['r3']
        for prefix in ['192.168.128.0/24','192.168.128.128/25','192.168.129.128/25','203.0.113.0/24']:
            x=before.prefix_cell('private_ips',prefix); y=changed.prefix_cell('private_ips',prefix)
            self.assertEqual(before.guards.value(x,{k:c['native'] for k,c in before.cells.items()}),
                             changed.guards.value(y,{k:c['native'] for k,c in changed.cells.items()}))

    def test_object_identity_includes_kind(self):
        a=dict(device='r',kind='community-list',name='SHARED')
        b=dict(device='r',kind='prefix-list',name='SHARED')
        self.assertNotEqual(object_id(a),object_id(b))

    def test_exact_ecmp_count_keeps_correlations(self):
        g=Guards();a,b=g.var('a'),g.var('b')
        term=exactly(g,[a,b,g.negate(a)],2)
        for va,vb in itertools.product([False,True],repeat=2):
            self.assertEqual(g.value(term,dict(a=va,b=vb)),vb)

    def test_concurrent_paths_cannot_be_cartesianized(self):
        paths=Paths(Guards())
        with self.assertRaisesRegex(OutsideModel,'set-valued'):
            paths.merge(PathMessage(1,(((100,1),),)),PathMessage(1,(((200,1),),)))

    def test_route_presence_is_not_forwarding_reachability(self):
        flow=model()
        prefix='203.0.113.0/24'
        # Synthetic selected next-hop cycle with routes present at both routers.
        flow.selected['r1',prefix]={RouteShape(via=flow.links['r1','r3']):PathMessage(1)}
        flow.selected['r3',prefix]={RouteShape(via=flow.links['r3','r1']):PathMessage(1)}
        flow.routes['r1',prefix]=flow.routes['r3',prefix]=1
        may,must=forwarding_terms(flow,prefix,['isp2'])
        self.assertEqual(may['r3'],0);self.assertEqual(must['r3'],0)

    def test_all_ecmp_branches_must_succeed_and_missing_traces_fail(self):
        prop=dict(id='p',description='',sources=['r'],targets=['dst'],negate=False,addresses=1)
        snapshot=dict(flow_traces=[dict(ids=['p'],source='r',destination='1.1.1.1',traces=[
            dict(disposition='ACCEPTED',hops=['r','dst']),dict(disposition='NULL_ROUTED',hops=['r','bad'])])])
        self.assertFalse(evaluate_traces(snapshot,[prop])['all_passed'])
        snapshot['flow_traces']=[]
        with self.assertRaisesRegex(OutsideModel,'coverage'): evaluate_traces(snapshot,[prop])

    def test_exhaustive_packet_validation_has_an_explicit_budget(self):
        with self.assertRaises(WorkLimit):
            load_properties(json.loads((ROOT/'original/properties.json').read_text()),model(),packet_budget=1)


if __name__=='__main__':unittest.main()
