package org.batfish.starloom.sym;

import static org.batfish.starloom.fixtures.BgpFixtures.P;
import static org.batfish.starloom.fixtures.BgpFixtures.Q;
import static org.batfish.starloom.fixtures.BgpFixtures.VRF;
import static org.batfish.starloom.fixtures.ConcreteReplay.apply;
import static org.batfish.starloom.fixtures.RouteGoals.intent;
import static org.batfish.starloom.sym.SymbolicFixtures.Router;
import static org.batfish.starloom.sym.SymbolicFixtures.best;
import static org.batfish.starloom.sym.SymbolicFixtures.edge;
import static org.batfish.starloom.sym.SymbolicFixtures.edit;
import static org.batfish.starloom.sym.SymbolicFixtures.edits;
import static org.batfish.starloom.sym.SymbolicFixtures.origin;
import static org.batfish.starloom.sym.SymbolicFixtures.present;
import static org.batfish.starloom.sym.SymbolicFixtures.probe;
import static org.batfish.starloom.sym.SymbolicFixtures.reach;
import static org.batfish.starloom.sym.SymbolicFixtures.received;
import static org.batfish.starloom.sym.SymbolicFixtures.receiver;
import static org.batfish.starloom.sym.SymbolicFixtures.run;
import static org.batfish.starloom.sym.SymbolicFixtures.scope;
import static org.batfish.starloom.sym.SymbolicFixtures.snapshot;
import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertNotNull;
import static org.junit.Assert.assertNull;
import static org.junit.Assert.assertTrue;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableSet;
import java.io.IOException;
import java.util.ArrayList;
import java.util.List;
import java.util.SortedMap;
import java.util.stream.Collectors;
import org.batfish.datamodel.AsPath;
import org.batfish.datamodel.Bgpv4Route;
import org.batfish.datamodel.Configuration;
import org.batfish.datamodel.LineAction;
import org.batfish.datamodel.bgp.community.StandardCommunity;
import org.batfish.datamodel.routing_policy.Environment;
import org.batfish.datamodel.routing_policy.RoutingPolicy;
import org.batfish.datamodel.routing_policy.expr.BooleanExpr;
import org.batfish.datamodel.routing_policy.expr.Conjunction;
import org.batfish.datamodel.routing_policy.expr.Disjunction;
import org.batfish.datamodel.routing_policy.expr.ExplicitAsPathSet;
import org.batfish.datamodel.routing_policy.expr.MatchAsPath;
import org.batfish.datamodel.routing_policy.expr.NamedAsPathSet;
import org.batfish.datamodel.routing_policy.expr.Not;
import org.batfish.datamodel.routing_policy.expr.RegexAsPathSetElem;
import org.batfish.datamodel.routing_policy.statement.If;
import org.batfish.datamodel.routing_policy.statement.Statements;
import org.batfish.starloom.edit.BatfishConfigEditor;
import org.batfish.starloom.model.DeviceContract;
import org.batfish.starloom.model.NetworkIntent;
import org.batfish.starloom.model.StarLoomEdit;
import org.batfish.starloom.model.StarLoomEdit.Kind;
import org.batfish.starloom.reactive.ConstraintEvaluator;
import org.batfish.starloom.sim.BatfishSimulationAdapter;
import org.batfish.starloom.sim.BatfishSimulationAdapter.SimulationSnapshot;
import org.batfish.starloom.sim.PolicySliceInspector;
import org.batfish.starloom.sym.SelectiveSymbolicSimulator.SymbolicSimulationResult;
import org.batfish.starloom.sym.SymbolicRepairPlan.SymbolicEdgeDirective;
import org.batfish.starloom.sym.SymbolicRepairPlan.SyntheticClause;
import org.junit.Test;

/** Symbolic AS-path and community policy transforms, VRF bindings and shared exports. */
public final class SymbolicBgpPolicyTest {
  private static final String TAGS = "set community 65001:1 65001:2";

  private static MatchAsPath named(String name) {
    return new MatchAsPath(new NamedAsPathSet(name));
  }

  private static MatchAsPath explicit(String regex) {
    return new MatchAsPath(new ExplicitAsPathSet(new RegexAsPathSetElem(regex)));
  }

  private static RoutingPolicy guardPolicy(Configuration cfg, String name, BooleanExpr guard) {
    If clause =
        new If(
            "~10~",
            guard,
            ImmutableList.of(Statements.ReturnTrue.toStaticStatement()),
            ImmutableList.of(Statements.ReturnLocalDefaultAction.toStaticStatement()));
    return RoutingPolicy.builder()
        .setName(name)
        .setOwner(cfg)
        .setStatements(ImmutableList.of(clause))
        .build();
  }

  @Test
  public void orderedPrependsAndEmptyPathAgreeWithBatfishRegexes() throws IOException {
    Router r1 =
        origin("route-map OUT out")
            .lines("ip as-path access-list 10 permit ^$")
            .lines(
                "route-map OUT permit 10",
                " match as-path 10",
                " set as-path prepend 65110 65120 65110");
    SimulationSnapshot base = snapshot(r1, receiver());
    SortedMap<String, Configuration> configs = apply(base);
    // ExplicitAsPathSet matches non-empty paths with a leading space in Batfish IR.
    guardPolicy(configs.get("r2"), "ORDERED", explicit("^ 65001 65110 65120 65110$"));
    guardPolicy(configs.get("r2"), "WRONG", explicit("^ 65001 65120 65110 65110$"));
    base = BatfishSimulationAdapter.simulateFromConfigurations(configs);
    AsPath reference = new PolicySliceInspector(base).getBgpBest("r2", P).getAsPath();
    assertEquals(AsPath.ofSingletonAsSets(65001L, 65110L, 65120L, 65110L), reference);
    SymbolicRepairPlan.Builder plan =
        scope(P)
            .putClauseAttrOverride("r1|route_map|OUT", 10, "aspathprepend", "65110,65120,65110");
    for (String name : ImmutableList.of("ORDERED", "WRONG")) {
      plan.putAttachedPeerPolicy(VRF, "r2", "r1", "import", name);
      SymbolicRouteState route = edge(run(base, plan.build()), 1, 2, P);
      assertEquals(name, name.equals("ORDERED"), route.isReachableCandidate());
      if (route.isReachableCandidate()) {
        assertEquals(reference, route.toBatfishAsPath());
        assertEquals(reference.length(), route.getAsPathLen().getConstant());
      }
    }
  }

  @Test
  public void compoundAsPathGuardsRetainTheirBooleanStructure() throws IOException {
    Router sink =
        receiver()
            .lines(
                "ip as-path access-list 10 permit ^65001$",
                "ip as-path access-list 20 permit ^65099$");
    SimulationSnapshot base = snapshot(origin(), sink);
    SortedMap<String, Configuration> configs = apply(base);
    BooleanExpr yes = named("10");
    BooleanExpr no = named("20");
    BooleanExpr either = new Disjunction(ImmutableList.of(yes, no));
    List<BooleanExpr> guards =
        ImmutableList.of(
            new Conjunction(ImmutableList.of(yes, no)),
            either,
            new Not(yes),
            new Not(no),
            new Conjunction(ImmutableList.of(either, new Not(no))));
    List<Boolean> reference = new ArrayList<>();
    Bgpv4Route input = probe(AsPath.ofSingletonAsSets(65001L));
    for (int i = 0; i < guards.size(); i++) {
      RoutingPolicy policy = guardPolicy(configs.get("r2"), "GUARD" + i, guards.get(i));
      reference.add(policy.process(input, input.toBuilder(), Environment.Direction.IN));
    }
    assertEquals(ImmutableList.of(false, true, false, true, true), reference);
    base = BatfishSimulationAdapter.simulateFromConfigurations(configs);
    List<Boolean> observed = new ArrayList<>();
    for (int i = 0; i < guards.size(); i++) {
      String name = "GUARD" + i;
      SymbolicRepairPlan plan =
          scope(P)
              .putAttachedPeerPolicy(VRF, "r2", "r1", "import", name)
              .putClauseAttrOverride("r2|route_map|" + name, 10, "localpref", "150")
              .build();
      observed.add(edge(run(base, plan), 1, 2, P).isReachableCandidate());
    }
    assertEquals("AND, OR, NOT true, NOT false, nested AND/OR/NOT", reference, observed);
  }

  @Test
  public void asPathListRebindCanBeMaterialized() throws IOException {
    Router r2 =
        receiver("route-map IN in")
            .lines(
                "ip as-path access-list 10 permit ^$", "ip as-path access-list 20 permit ^65001$")
            .lines("route-map IN permit 10", " match as-path 10");
    SimulationSnapshot base = snapshot(origin(), r2);
    assertNull(new PolicySliceInspector(base).getBgpBest("r2", P));
    List<StarLoomEdit> changes =
        ImmutableList.of(
            edit(
                Kind.REBIND_RM_OBJECT,
                "r2",
                "IN",
                "seq",
                "10",
                "objectType",
                "as_path_list",
                "oldObject",
                "10",
                "newObject",
                "20"));
    NetworkIntent goal = intent(present("r2", VRF, P, true));
    received(run(base, edits(base, changes, goal), goal), 1, 2, P);
    SortedMap<String, Configuration> concrete =
        BatfishConfigEditor.applyEdits(base.getConfigurations(), base.getLayer3Topology(), changes);
    Bgpv4Route input = probe(AsPath.ofSingletonAsSets(65001L));
    assertTrue(
        concrete
            .get("r2")
            .getRoutingPolicies()
            .get("IN")
            .process(input, input.toBuilder(), Environment.Direction.IN));
  }

  private static StarLoomEdit attribute(
      String owner, String policy, int seq, String attr, String value) {
    return edit(
        Kind.SET_RM_ATTRIBUTE,
        owner,
        policy,
        "seq",
        Integer.toString(seq),
        "attribute",
        attr,
        "value",
        value);
  }

  @Test
  public void clonedPolicyDeletesCommunitiesUsingTheNewList() throws IOException {
    Router source =
        origin("route-map TAG out", "send-community")
            .link(3)
            .peer(3, 65003, "route-map TAG out", "send-community")
            .lines("route-map TAG permit 10", " " + TAGS);
    Router r2 =
        receiver("route-map ORIGINAL in")
            .lines("route-map ORIGINAL permit 20")
            .lines("ip prefix-list TARGET permit " + P);
    SimulationSnapshot base = snapshot(source, r2, new Router(3, 65003).link(1).peer(1, 65001));
    List<StarLoomEdit> changes =
        ImmutableList.of(
            edit(Kind.CREATE_COMMUNITY_LIST, "r2", "REMOVE", "communities", "65001:1"),
            edit(Kind.CREATE_ROUTE_MAP, "r2", "COPY"),
            edit(
                Kind.ATTACH_PEER_POLICY,
                "r2",
                "COPY",
                "direction",
                "in",
                "peerDevice",
                "r1",
                "routeMap",
                "COPY"),
            edit(
                Kind.ADD_RM_CLAUSE,
                "r2",
                "COPY",
                "seq",
                "10",
                "action",
                "PERMIT",
                "matchPrefixLists",
                "TARGET"),
            edit(Kind.ADD_RM_CLAUSE, "r2", "COPY", "seq", "20", "action", "PERMIT"),
            attribute("r2", "COPY", 10, "deleteCommunityList", "REMOVE"),
            attribute("r2", "COPY", 20, "deleteAllCommunities", "true"));
    NetworkIntent p = intent(present("r2", VRF, P, true));
    NetworkIntent q = intent(present("r2", VRF, Q, true));
    SimulationSnapshot after =
        BatfishSimulationAdapter.simulateFromConfigurations(
            BatfishConfigEditor.applyEdits(
                base.getConfigurations(), base.getLayer3Topology(), changes));
    PolicySliceInspector ref = new PolicySliceInspector(after);
    StandardCommunity keep = StandardCommunity.parse("65001:2");
    assertEquals(ImmutableSet.of(keep), ref.getBgpBest("r2", P).getStandardCommunities());
    SymbolicSimulationResult result = run(base, edits(base, changes, p, q), p, q);
    assertTrue(result.getSharedObjectSliceOverlaps().isEmpty());
    assertEquals(
        ImmutableSet.of(StandardCommunity.parse("65001:1"), keep),
        best(result, "r3", P).getConcreteCommunities());
    assertTrue(best(result, "r2", Q).getConcreteCommunities().isEmpty());
    assertEquals(
        ref.getBgpBest("r2", P).getStandardCommunities(),
        best(result, "r2", P).getConcreteCommunities());
  }

  @Test
  public void insertReplaceAndAsPathGuardAgreeAcrossEditAppliers() throws IOException {
    Router sink =
        receiver("route-map IN in")
            .lines("ip as-path access-list 20 permit ^65099$")
            .lines("route-map IN deny 20");
    SimulationSnapshot base = snapshot(origin(), sink);
    NetworkIntent p = intent(present("r2", VRF, P, true));
    Bgpv4Route wire = probe(AsPath.ofSingletonAsSets(65001L));
    List<Boolean> decisions = new ArrayList<>();
    for (StarLoomEdit add :
        ImmutableList.of(
            edit(Kind.ADD_RM_CLAUSE, "r2", "IN", "seq", "15", "action", "PERMIT"),
            edit(Kind.ADD_RM_CLAUSE, "r2", "IN", "seq", "20", "action", "PERMIT"),
            edit(
                Kind.ADD_RM_CLAUSE,
                "r2",
                "IN",
                "seq",
                "15",
                "action",
                "PERMIT",
                "matchAsPathLists",
                "20"))) {
      List<StarLoomEdit> change = ImmutableList.of(add);
      decisions.add(edge(run(base, edits(base, change, p)), 1, 2, P).isReachableCandidate());
      Configuration concrete =
          BatfishConfigEditor.applyEdits(base.getConfigurations(), base.getLayer3Topology(), change)
              .get("r2");
      decisions.add(
          concrete
              .getRoutingPolicies()
              .get("IN")
              .process(wire, wire.toBuilder(), Environment.Direction.IN));
    }
    assertEquals(
        "Symbolic/concrete pairs for insertion, replacement, and a nonmatching AS list",
        ImmutableList.of(true, true, true, true, false, false),
        decisions);
  }

  private SimulationSnapshot sharedExport() throws IOException {
    Router source =
        origin("route-map SHARED out")
            .link(3)
            .peer(3, 65003, "route-map SHARED out")
            .lines("ip prefix-list P permit " + P, "ip prefix-list Q permit " + Q)
            .lines("route-map SHARED permit 10", " match ip address prefix-list Q")
            .lines("route-map SHARED deny 20");
    return snapshot(source, receiver(), new Router(3, 65003).link(1).peer(1, 65001));
  }

  private static SyntheticClause matchPrefix(int seq, LineAction action, String list) {
    return new SyntheticClause(
        seq, action, ImmutableList.of(list), ImmutableList.of(), ImmutableList.of());
  }

  @Test
  public void tierTwoProtectedPrefixIsCheckedOutsideRepairTargets() throws IOException {
    SimulationSnapshot base = sharedExport();
    NetworkIntent target = reach("r2", P);
    NetworkIntent intact = reach("r3", Q);
    ConstraintEvaluator reference = new ConstraintEvaluator(base);
    assertFalse(reference.evaluateIntent(target));
    assertTrue(reference.evaluateIntent(intact));
    List<NetworkIntent> all = ImmutableList.of(target, intact);
    SymbolicRepairPlan.Builder plan =
        scope(P)
            .addLocalizedTarget("r1|route_map|SHARED")
            .addInsertedClause("r1|route_map|SHARED", matchPrefix(5, LineAction.PERMIT, "P"))
            .addInsertedClause("r1|route_map|SHARED", matchPrefix(6, LineAction.DENY, "Q"));
    PolicySliceInspector inspector = new PolicySliceInspector(base);
    SymbolicSimulationResult narrow =
        SelectiveSymbolicSimulator.simulate(
            base, inspector, plan.build(), all, ImmutableList.of(target));
    DeviceContract sibling = narrow.getContracts().get("r3|default");
    assertNotNull(sibling);
    assertTrue(sibling.getProtectedPrefixes().contains(Q));
    assertTrue(sibling.getGuarantees().containsAll(intact.getGoalConstraints()));
    SymbolicSimulationResult expanded =
        SelectiveSymbolicSimulator.simulate(
            base, inspector, plan.addTargetPrefix(Q).build(), all, ImmutableList.of(target));
    assertEquals(ImmutableList.of(intact), expanded.getRegressedIntactIntents());
    assertEquals(
        "Protecting Q must detect the same regression without manually targeting Q",
        expanded.getRegressedIntactIntents(),
        narrow.getRegressedIntactIntents());
    assertFalse(narrow.isFeasible());
  }

  @Test
  public void unrelatedPeerSplitPreservesSharedObjectOverlap() throws IOException {
    SimulationSnapshot base = sharedExport();
    NetworkIntent target = reach("r2", P);
    NetworkIntent sibling = intent(present("r3", VRF, P, false));
    String shared = "r1|route_map|SHARED";
    SymbolicRepairPlan.Builder plan =
        scope(P)
            .addLocalizedTarget(shared)
            .addInsertedClause(shared, matchPrefix(5, LineAction.PERMIT, "P"));
    List<NetworkIntent> all = ImmutableList.of(target, sibling);
    PolicySliceInspector inspector = new PolicySliceInspector(base);
    SymbolicSimulationResult before =
        SelectiveSymbolicSimulator.simulate(
            base, inspector, plan.build(), all, ImmutableList.of(target));
    assertEquals(
        ImmutableSet.of("r2|default", "r3|default"),
        before.getSharedObjectSliceOverlaps().get(shared));
    // The split concerns r2's reverse export. Both consumers still share r1's export.
    plan.putEdgeDirective(VRF, "r2", "r1", Q, SymbolicEdgeDirective.allow(true));
    SymbolicSimulationResult after =
        SelectiveSymbolicSimulator.simulate(
            base, inspector, plan.build(), all, ImmutableList.of(target));
    assertEquals(ImmutableList.of(sibling), after.getRegressedIntactIntents());
    assertFalse(after.getSiblingLeakages().isEmpty());
    assertEquals(before.getSharedObjectSliceOverlaps(), after.getSharedObjectSliceOverlaps());
  }

  @Test
  public void newPolicyBelongsToItsAttachedVrf() throws IOException {
    Router source = origin();
    Router sink = receiver();
    for (Router router : ImmutableList.of(source, sink)) {
      int other = 3 - router.id;
      String peer = "172.16.12." + other;
      router
          .lines(
              "vrf definition BLUE",
              " rd " + router.id + ":1",
              " address-family ipv4",
              " exit-address-family")
          .lines(
              "interface Ethernet1/0",
              " vrf forwarding BLUE",
              " ip address 172.16.12." + router.id + " 255.255.255.252");
      router.bgp.add(" address-family ipv4 vrf BLUE");
      router.bgp.add("  neighbor " + peer + " remote-as " + (65000 + other));
      router.bgp.add("  neighbor " + peer + " activate");
      if (router == source) {
        router.lines(
            "interface Loopback10", " vrf forwarding BLUE", " ip address 192.0.2.11 255.255.255.0");
        router.bgp.add("  network 192.0.2.0 mask 255.255.255.0");
      }
      router.bgp.add(" exit-address-family");
    }
    SimulationSnapshot base = snapshot(source, sink);
    ConstraintEvaluator ref = new ConstraintEvaluator(base);
    assertTrue(ref.evaluate(present("r2", VRF, P, true)));
    assertTrue(ref.evaluate(present("r2", "BLUE", P, true)));
    String map = "BLUE_ONLY";
    List<StarLoomEdit> changes =
        ImmutableList.of(
            edit(Kind.CREATE_ROUTE_MAP, "r1", map),
            edit(
                Kind.ATTACH_PEER_POLICY,
                "r1",
                map,
                "direction",
                "out",
                "peerDevice",
                "r2",
                "routeMap",
                map,
                "vrf",
                "BLUE"),
            edit(Kind.ADD_RM_CLAUSE, "r1", map, "seq", "10", "action", "DENY"));
    NetworkIntent blue = intent(present("r2", "BLUE", P, false));
    SymbolicSimulationResult result = run(base, edits(base, changes, blue), blue);
    assertTrue(result.getConflicts().toString(), result.isFeasible());
    best(result, "r2", P);
    assertNull(result.getConvergedRoutes().get(SymbolicRepairPlan.nodeKey("r2", "BLUE", P)));
    String object = PolicySliceInspector.configKey("r1", "route_map", map);
    assertEquals(
        ImmutableSet.of("r1|BLUE"),
        result.getContracts().values().stream()
            .filter(c -> c.getRepairedObjects().contains(object))
            .map(DeviceContract::getContractKey)
            .collect(Collectors.toSet()));
  }
}
