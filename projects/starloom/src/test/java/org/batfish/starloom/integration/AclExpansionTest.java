package org.batfish.starloom.integration;

import static org.batfish.starloom.fixtures.BgpFixtures.BLOCK;
import static org.batfish.starloom.fixtures.BgpFixtures.G0;
import static org.batfish.starloom.fixtures.BgpFixtures.NET;
import static org.batfish.starloom.fixtures.BgpFixtures.ONE;
import static org.batfish.starloom.fixtures.BgpFixtures.ORIGIN;
import static org.batfish.starloom.fixtures.BgpFixtures.P;
import static org.batfish.starloom.fixtures.BgpFixtures.VRF;
import static org.batfish.starloom.fixtures.BgpFixtures.bgp;
import static org.batfish.starloom.fixtures.BgpFixtures.network;
import static org.batfish.starloom.fixtures.BgpFixtures.peer;
import static org.batfish.starloom.fixtures.ConcreteReplay.replay;
import static org.batfish.starloom.fixtures.ExpansionFixtures.evaluate;
import static org.batfish.starloom.fixtures.ExpansionFixtures.expand;
import static org.batfish.starloom.fixtures.ExpansionFixtures.handler;
import static org.batfish.starloom.fixtures.ExpansionFixtures.installed;
import static org.batfish.starloom.fixtures.ExpansionFixtures.root;
import static org.batfish.starloom.fixtures.ExpansionFixtures.solvePolicy;
import static org.batfish.starloom.fixtures.IosFixtures.link;
import static org.batfish.starloom.fixtures.RouteGoals.edit;
import static org.batfish.starloom.fixtures.RouteGoals.flipInbound;
import static org.batfish.starloom.fixtures.RouteGoals.intent;
import static org.batfish.starloom.fixtures.RouteGoals.num;
import static org.batfish.starloom.fixtures.RouteGoals.present;
import static org.batfish.starloom.fixtures.RouteGoals.reach;
import static org.batfish.starloom.model.SymbolicConstraint.ConstraintOp.EQ;
import static org.batfish.starloom.model.SymbolicConstraint.ConstraintValue.ofBool;
import static org.batfish.starloom.model.SymbolicConstraint.ObservationPoint.forwarding;
import static org.batfish.starloom.model.SymbolicConstraint.RouteField.LOCAL_PREF;
import static org.batfish.starloom.model.SymbolicConstraint.RouteField.PRESENT;
import static org.batfish.starloom.reactive.ReactiveContext.ReactiveMode.ABSTRACT_BEHAVIORAL;
import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertTrue;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableMap;
import com.google.common.collect.ImmutableSet;
import java.io.IOException;
import java.util.ArrayList;
import java.util.List;
import org.batfish.datamodel.Configuration;
import org.batfish.datamodel.Flow;
import org.batfish.datamodel.Ip;
import org.batfish.datamodel.LineAction;
import org.batfish.starloom.model.NetworkIntent;
import org.batfish.starloom.model.ReactiveMessage.MessageScope;
import org.batfish.starloom.model.ReactiveMessage.ReactiveQuery;
import org.batfish.starloom.model.ReactiveMessage.ReactiveReply;
import org.batfish.starloom.model.ReactiveMessage.ReplyStatus;
import org.batfish.starloom.model.StarLoomEdit;
import org.batfish.starloom.model.StarLoomEdit.Kind;
import org.batfish.starloom.model.SymbolicConstraint;
import org.batfish.starloom.model.SymbolicConstraint.ObservationPoint;
import org.batfish.starloom.model.SymbolicConstraint.RouteField;
import org.batfish.starloom.reactive.AclRepairContributor;
import org.batfish.starloom.reactive.BgpPolicyRepairContributor;
import org.batfish.starloom.reactive.ConstraintEvaluator;
import org.batfish.starloom.reactive.ReactiveDeviceHandler;
import org.batfish.starloom.reactive.ReactiveMessenger;
import org.batfish.starloom.reactive.SelectiveSymbolicBackend;
import org.batfish.starloom.reactive.SimulationBackend.EvaluationOutcome;
import org.batfish.starloom.reactive.SimulationBackend.ExpansionState;
import org.batfish.starloom.reactive.SimulationBackend.SimulationMode;
import org.batfish.starloom.reactive.StarLoomEngine.StarLoomResult;
import org.batfish.starloom.sim.BatfishSimulationAdapter.SimulationSnapshot;
import org.batfish.starloom.sim.PolicySliceInspector;
import org.batfish.starloom.sym.SelectiveSymbolicSimulator.SymbolicSimulationResult;
import org.junit.Test;

/** Forwarding, ECMP and ACL repairs across successive symbolic expansions. */
public final class AclExpansionTest {
  // Data-plane permissions, isolation, and concrete validation of the second edit.
  private static final String FILTER =
      "ip access-list extended FILTER\n deny ip any 192.0.2.0 0.0.0.255\n permit ip any any\n!\n";

  private static void checkAclCascade(boolean inbound) throws IOException {
    String out = inbound ? "" : " ip access-group FILTER out\n";
    String in = inbound ? " ip access-group FILTER in\n" : "";
    SimulationSnapshot base =
        network(
            FILTER
                + link(0, "10.0.12.1", out)
                + BLOCK
                + "!\n"
                + bgp(1, 101)
                + peer("10.0.12.2", 102, "INBOUND in"),
            FILTER
                + link(0, "10.0.12.2", in)
                + ORIGIN
                + bgp(2, 102)
                + NET
                + peer("10.0.12.1", 101, ""));
    StarLoomEdit first = flipInbound();
    SimulationSnapshot reference = replay(base, ImmutableList.of(first));
    ExpansionState state = expand(base, first, reach());
    assertTrue(new ConstraintEvaluator(reference).evaluate(present("r1", P)));
    assertFalse(new ConstraintEvaluator(reference).evaluate(reach()));
    assertFalse(new ConstraintEvaluator(state.getSnapshot()).evaluate(reach()));
    assertEquals(1, state.getLocalization().getTriggers().size());
    assertEquals(
        ImmutableSet.of(P), state.getLocalization().getTriggers().get(0).getRepairPrefixes());
    assertEquals(1, state.getInspector().getAclBlockedRows("r1", P).size());
    String action = state.getInspector().getAclBlockedRows("r1", P).get(0).getAction();
    assertTrue(action, action.contains(inbound ? "blocked_in" : "blocked_out"));
    for (SimulationSnapshot snap : ImmutableList.of(reference, state.getSnapshot())) {
      ReactiveDeviceHandler h =
          handler(snap, ABSTRACT_BEHAVIORAL, ImmutableList.of(), new AclRepairContributor());
      ReactiveReply next = root(new ReactiveMessenger("acl", 3, 10, h), ImmutableList.of(reach()));
      assertEquals(ReplyStatus.CONDITIONAL, next.getStatus());
      List<StarLoomEdit> edits = new ArrayList<>(next.getOptions().get(0).getEdits());
      assertEquals(inbound ? "r2" : "r1", edits.get(0).getDevice());
      edits.add(first);
      assertTrue(new ConstraintEvaluator(replay(base, edits)).evaluate(reach()));
    }
  }

  @Test
  public void testPolicyThenOutboundAcl() throws IOException {
    checkAclCascade(false);
  }

  @Test
  public void testPolicyThenInboundAcl() throws IOException {
    checkAclCascade(true);
  }

  @Test
  public void testParallelLinkCannotBypassSelectedAcl() throws IOException {
    SimulationSnapshot base =
        network(
            FILTER
                + link(0, "10.0.12.1", " ip access-group FILTER out\n")
                + link(1, "10.0.14.1", "")
                + BLOCK
                + "!\n"
                + bgp(1, 101)
                + peer("10.0.12.2", 102, "INBOUND in"),
            link(0, "10.0.12.2", "")
                + link(1, "10.0.14.2", "")
                + ORIGIN
                + bgp(2, 102)
                + NET
                + peer("10.0.12.1", 101, ""));
    List<StarLoomEdit> edits = ImmutableList.of(flipInbound());
    SimulationSnapshot after = replay(base, edits);
    assertEquals(Ip.parse("10.0.12.2"), installed(after, P).getNextHopIp());
    assertFalse(new ConstraintEvaluator(after).evaluate(reach()));
    EvaluationOutcome result =
        evaluate(
            new SelectiveSymbolicBackend(false), base, edits, ImmutableList.of(intent(reach())));
    assertTrue(result.ranSymbolicSimulation());
    assertFalse(
        "The unselected link to the same peer cannot carry this blocked route",
        result.isSatisfied());
  }

  private static SimulationSnapshot filteredEcmp() throws IOException {
    return network(
        FILTER
            + link(0, "10.0.12.1", " ip access-group FILTER out\n")
            + link(1, "10.0.13.1", "")
            + BLOCK
            + "!\n"
            + bgp(1, 101)
            + " maximum-paths 2\n"
            + peer("10.0.12.2", 102, "INBOUND in")
            + peer("10.0.13.2", 102, "INBOUND in"),
        link(0, "10.0.12.2", "") + ORIGIN + bgp(2, 102) + NET + peer("10.0.12.1", 101, ""),
        link(0, "10.0.13.2", "")
            + ORIGIN.replace("192.0.2.1 ", "192.0.2.2 ")
            + bgp(3, 102)
            + NET
            + peer("10.0.13.1", 101, ""));
  }

  @Test
  public void testScopedPermissionOnBlockedEcmpLeg() throws IOException {
    SimulationSnapshot base = filteredEcmp();
    List<StarLoomEdit> edits = ImmutableList.of(flipInbound());
    SymbolicConstraint permit =
        new SymbolicConstraint(
            ObservationPoint.forwardingScoped("r1", ONE, RouteField.DATA_PLANE_PERMITTED, G0),
            EQ,
            ofBool(true));
    ConstraintEvaluator after = new ConstraintEvaluator(replay(base, edits));
    assertTrue(after.evaluate(reach()));
    assertFalse(after.evaluate(permit));
    EvaluationOutcome result =
        evaluate(
            new SelectiveSymbolicBackend(false), base, edits, ImmutableList.of(intent(permit)));
    assertTrue(result.ranSymbolicSimulation());
    assertFalse("The other ECMP leg cannot witness permission on " + G0, result.isSatisfied());
  }

  @Test
  public void testOneOpenEcmpLegSufficesForReachability() throws IOException {
    SimulationSnapshot base = filteredEcmp();
    List<StarLoomEdit> edits = ImmutableList.of(flipInbound());
    SimulationSnapshot after = replay(base, edits);
    assertTrue(new ConstraintEvaluator(after).evaluate(reach()));
    assertEquals(
        ImmutableSet.of("r3"), after.getForwardingGraphs().get(P).getForwardedTargets("r1"));
    EvaluationOutcome result =
        evaluate(
            new SelectiveSymbolicBackend(false), base, edits, ImmutableList.of(intent(reach())));
    assertTrue(
        "r3 supplies a path: " + result.getSymbolicResult().getConflicts(), result.isSatisfied());
  }

  @Test
  public void testForwardingIsolationAllowsRibPresence() throws IOException {
    SimulationSnapshot base =
        network(
            FILTER + link(0, "10.0.12.1", "") + bgp(1, 101) + peer("10.0.12.2", 102, ""),
            link(0, "10.0.12.2", "") + ORIGIN + bgp(2, 102) + NET + peer("10.0.12.1", 101, ""));
    List<StarLoomEdit> edits =
        ImmutableList.of(
            edit(
                Kind.ATTACH_INTERFACE_ACL,
                "r1",
                G0,
                ImmutableMap.of("aclName", "FILTER", "direction", "out")));
    SymbolicConstraint isolate =
        new SymbolicConstraint(forwarding("r1", ONE, PRESENT), EQ, ofBool(false));
    List<NetworkIntent> goals = ImmutableList.of(intent(isolate), intent(present("r1", P)));
    ConstraintEvaluator after = new ConstraintEvaluator(replay(base, edits));
    assertTrue(goals.stream().allMatch(after::evaluateIntent));
    EvaluationOutcome result = evaluate(new SelectiveSymbolicBackend(false), base, edits, goals);
    SymbolicSimulationResult trace = result.getSymbolicResult();
    assertTrue(trace.getSatisfiedViolatedIntents().contains(intent(isolate)));
    assertTrue(
        "ACL isolation requires no route withdrawal: " + trace.getConflicts(),
        result.isSatisfied());
  }

  @Test
  public void testNonDefaultVrfAclCascade() throws IOException {
    String blue = "ip vrf BLUE\n rd 100:1\n!\n";
    String vrf = " ip vrf forwarding BLUE\n ip address";
    SimulationSnapshot base =
        network(
            blue
                + FILTER
                + link(0, "10.0.12.1", " ip access-group FILTER out\n").replace(" ip address", vrf),
            blue + (link(0, "10.0.12.2", "") + ORIGIN).replace(" ip address", vrf));
    StarLoomEdit first =
        edit(
            Kind.ADD_STATIC_ROUTE,
            "r1",
            "route",
            ImmutableMap.of("vrf", "BLUE", "prefix", P.toString(), "nextHopIp", "10.0.12.2"));
    SimulationSnapshot reference = replay(base, ImmutableList.of(first));
    SymbolicConstraint blueReach =
        new SymbolicConstraint(forwarding("BLUE", "r1", ONE, PRESENT), EQ, ofBool(true));
    assertFalse(new ConstraintEvaluator(reference).evaluate(blueReach));
    assertEquals(1, new PolicySliceInspector(reference).getAclBlockedRows("BLUE", "r1", P).size());
    ExpansionState state = expand(base, first, blueReach);
    assertEquals(1, state.getInspector().getAclBlockedRows("BLUE", "r1", P).size());
    assertTrue(state.getInspector().getAclBlockedRows(VRF, "r1", P).isEmpty());
    ReactiveDeviceHandler h =
        handler(
            state.getSnapshot(),
            ABSTRACT_BEHAVIORAL,
            ImmutableList.of(),
            new AclRepairContributor());
    ReactiveMessenger bus = new ReactiveMessenger("vrf", 4, 10, h);
    ReactiveReply reply =
        bus.dispatch(
            ReactiveQuery.request(
                bus.nextQueryId(),
                bus.getBranchId(),
                "engine_trigger",
                "r1",
                new MessageScope("BLUE", "ipv4-unicast", ImmutableList.of(ONE)),
                ImmutableList.of(blueReach),
                0));
    assertEquals("BLUE", state.getLocalization().getTriggers().get(0).getVrf());
    assertEquals(ReplyStatus.CONDITIONAL, reply.getStatus());
  }

  @Test
  public void testOutboundAclEditExposesInboundAcl() throws IOException {
    SimulationSnapshot base =
        network(
            FILTER
                + link(0, "10.0.12.1", " ip access-group FILTER out\n")
                + bgp(1, 101)
                + peer("10.0.12.2", 102, ""),
            FILTER
                + link(0, "10.0.12.2", " ip access-group FILTER in\n")
                + ORIGIN
                + bgp(2, 102)
                + NET
                + peer("10.0.12.1", 101, ""));
    StarLoomEdit first = edit(Kind.FLIP_ACL_LINE, "r1", "FILTER", ImmutableMap.of("index", "0"));
    assertTrue(
        new PolicySliceInspector(base)
            .getAclBlockedRows("r1", P)
            .get(0)
            .getAction()
            .contains("outgoing"));
    SimulationSnapshot after = replay(base, ImmutableList.of(first));
    assertTrue(
        new PolicySliceInspector(after)
            .getAclBlockedRows("r1", P)
            .get(0)
            .getAction()
            .contains("incoming"));
    ExpansionState state = expand(base, first, reach());
    assertFalse(new ConstraintEvaluator(state.getSnapshot()).evaluate(reach()));
    assertEquals(
        ImmutableSet.of(P), state.getLocalization().getTriggers().get(0).getRepairPrefixes());
    assertEquals(1, state.getInspector().getAclBlockedRows("r1", P).size());
    ReactiveDeviceHandler h =
        handler(
            state.getSnapshot(),
            ABSTRACT_BEHAVIORAL,
            ImmutableList.of(),
            new AclRepairContributor());
    ReactiveReply reply = root(new ReactiveMessenger("acl", 4, 20, h), ImmutableList.of(reach()));
    assertEquals(ReplyStatus.CONDITIONAL, reply.getStatus());
    List<StarLoomEdit> edits = new ArrayList<>(reply.getOptions().get(0).getEdits());
    assertEquals("r2", edits.get(0).getDevice());
    edits.add(first);
    assertTrue(new ConstraintEvaluator(replay(base, edits)).evaluate(reach()));
  }

  private static void checkAclFirst(boolean block) throws IOException {
    String binding = block ? "" : " ip access-group FILTER out\n";
    SimulationSnapshot base =
        network(
            FILTER
                + link(0, "10.0.12.1", binding)
                + "route-map INBOUND permit 10\n!\n"
                + bgp(1, 101)
                + peer("10.0.12.2", 102, "INBOUND in"),
            link(0, "10.0.12.2", "") + ORIGIN + bgp(2, 102) + NET + peer("10.0.12.1", 101, ""));
    StarLoomEdit first =
        block
            ? edit(
                Kind.ATTACH_INTERFACE_ACL,
                "r1",
                G0,
                ImmutableMap.of("aclName", "FILTER", "direction", "out"))
            : edit(Kind.FLIP_ACL_LINE, "r1", "FILTER", ImmutableMap.of("index", "0"));
    SymbolicConstraint access =
        new SymbolicConstraint(forwarding("r1", ONE, PRESENT), EQ, ofBool(!block));
    SymbolicConstraint attr = num("r1", LOCAL_PREF, EQ, 150);
    assertFalse(new ConstraintEvaluator(base).evaluate(access));
    SimulationSnapshot reference = replay(base, ImmutableList.of(first));
    assertTrue(new ConstraintEvaluator(reference).evaluate(access));
    ExpansionState state = expand(base, first, access, attr);
    assertEquals(
        new PolicySliceInspector(reference).getAclBlockedRows("r1", P).size(),
        state.getInspector().getAclBlockedRows("r1", P).size());
    assertTrue(state.getLocalization().getIntactIntents().contains(intent(access)));
    assertTrue(new ConstraintEvaluator(state.getSnapshot()).evaluate(access));
    ReactiveDeviceHandler h =
        handler(
            state.getSnapshot(),
            ABSTRACT_BEHAVIORAL,
            ImmutableList.of(intent(access)),
            new BgpPolicyRepairContributor());
    ReactiveReply reply = root(new ReactiveMessenger("policy", 4, 20, h), ImmutableList.of(attr));
    assertEquals(ReplyStatus.CONDITIONAL, reply.getStatus());
    List<StarLoomEdit> edits = new ArrayList<>(reply.getOptions().get(0).getEdits());
    edits.add(first);
    assertTrue(
        new ConstraintEvaluator(replay(base, edits)).evaluateAll(ImmutableList.of(access, attr)));
    assertFalse(new ConstraintEvaluator(base).evaluate(access));
  }

  @Test
  public void testBlockAclThenPreference() throws IOException {
    checkAclFirst(true);
  }

  @Test
  public void testUnblockAclThenPreference() throws IOException {
    checkAclFirst(false);
  }

  @Test
  public void testPermittedOwnerDefeatsPrefixIsolation() throws IOException {
    // r2 owns .77 and the ACL explicitly permits it. A handful of probes cannot prove isolation.
    String allowOne =
        "ip access-list extended SINGLE\n permit ip any host 192.0.2.77\n"
            + " deny ip any 192.0.2.0 0.0.0.255\n permit ip any any\n!\n";
    SimulationSnapshot base =
        network(
            allowOne + link(0, "10.0.12.1", "") + bgp(1, 101) + peer("10.0.12.2", 102, ""),
            link(0, "10.0.12.2", "")
                + ORIGIN.replace("192.0.2.1 ", "192.0.2.77 ")
                + bgp(2, 102)
                + NET
                + peer("10.0.12.1", 101, ""));
    StarLoomEdit attach =
        edit(
            Kind.ATTACH_INTERFACE_ACL,
            "r1",
            G0,
            ImmutableMap.of("aclName", "SINGLE", "direction", "out"));
    Ip destination = Ip.parse("192.0.2.77");
    List<StarLoomEdit> edits = ImmutableList.of(attach);
    SimulationSnapshot after = replay(base, edits);
    assertTrue(after.getIpOwners().get(destination).contains("r2"));
    assertEquals(Ip.parse("10.0.12.2"), installed(after, P).getNextHopIp());
    Configuration r1 = after.getConfigurations().get("r1");
    Flow flow =
        Flow.builder()
            .setIngressNode("r1")
            .setIngressInterface(G0)
            .setSrcIp(Ip.parse("10.0.12.1"))
            .setDstIp(destination)
            .build();
    assertEquals(
        LineAction.PERMIT,
        r1.getAllInterfaces()
            .get(G0)
            .getOutgoingFilter()
            .filter(flow, G0, r1.getIpAccessLists(), r1.getIpSpaces())
            .getAction());
    SymbolicConstraint isolate =
        new SymbolicConstraint(forwarding("r1", ONE, PRESENT), EQ, ofBool(false));
    List<NetworkIntent> goals = ImmutableList.of(intent(isolate));
    assertFalse(new ConstraintEvaluator(base).evaluate(isolate));
    boolean concrete = new ConstraintEvaluator(after).evaluate(isolate);
    EvaluationOutcome outcome = evaluate(new SelectiveSymbolicBackend(false), base, edits, goals);
    boolean symbolic =
        outcome.getSymbolicResult().getSatisfiedViolatedIntents().contains(goals.get(0));
    StarLoomResult checked = solvePolicy(after, goals, SimulationMode.CONCRETE);
    boolean zeroCost = checked.isSolved() && checked.getBestCost() == 0;
    assertEquals(
        "A evaluator, B intent classifier, zero-cost solution on .77. Full B outcome="
            + outcome.isSatisfied(),
        ImmutableList.of(false, false, false),
        ImmutableList.of(concrete, symbolic, zeroCost));
  }
}
