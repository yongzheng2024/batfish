package org.batfish.starloom.sym;

import static org.batfish.starloom.fixtures.BgpFixtures.G0;
import static org.batfish.starloom.fixtures.BgpFixtures.NET;
import static org.batfish.starloom.fixtures.BgpFixtures.ONE;
import static org.batfish.starloom.fixtures.BgpFixtures.ORIGIN;
import static org.batfish.starloom.fixtures.BgpFixtures.P;
import static org.batfish.starloom.fixtures.BgpFixtures.Q;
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
import static org.batfish.starloom.fixtures.IosFixtures.link;
import static org.batfish.starloom.fixtures.RouteGoals.edit;
import static org.batfish.starloom.fixtures.RouteGoals.intent;
import static org.batfish.starloom.fixtures.RouteGoals.num;
import static org.batfish.starloom.fixtures.RouteGoals.present;
import static org.batfish.starloom.fixtures.RouteGoals.reach;
import static org.batfish.starloom.model.SymbolicConstraint.ConstraintOp.EQ;
import static org.batfish.starloom.model.SymbolicConstraint.ConstraintValue.ofBool;
import static org.batfish.starloom.model.SymbolicConstraint.ObservationPoint.bestRoute;
import static org.batfish.starloom.model.SymbolicConstraint.ObservationPoint.forwarding;
import static org.batfish.starloom.model.SymbolicConstraint.RouteField.LOCAL_PREF;
import static org.batfish.starloom.model.SymbolicConstraint.RouteField.PRESENT;
import static org.batfish.starloom.reactive.ReactiveContext.ReactiveMode.ABSTRACT_BEHAVIORAL;
import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertTrue;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableMap;
import java.io.IOException;
import java.util.ArrayList;
import java.util.List;
import org.batfish.datamodel.Configuration;
import org.batfish.datamodel.RoutingProtocol;
import org.batfish.starloom.model.NetworkIntent;
import org.batfish.starloom.model.PrefixTarget;
import org.batfish.starloom.model.ReactiveMessage.ReactiveReply;
import org.batfish.starloom.model.ReactiveMessage.ReplyStatus;
import org.batfish.starloom.model.StarLoomEdit;
import org.batfish.starloom.model.StarLoomEdit.Kind;
import org.batfish.starloom.model.SymbolicConstraint;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintValue;
import org.batfish.starloom.model.SymbolicConstraint.RouteField;
import org.batfish.starloom.reactive.BgpPolicyRepairContributor;
import org.batfish.starloom.reactive.ConstraintEvaluator;
import org.batfish.starloom.reactive.MissingChannelRepairContributor;
import org.batfish.starloom.reactive.ReactiveDeviceHandler;
import org.batfish.starloom.reactive.ReactiveMessenger;
import org.batfish.starloom.reactive.SelectiveSymbolicBackend;
import org.batfish.starloom.reactive.SimulationBackend.EvaluationOutcome;
import org.batfish.starloom.reactive.SimulationBackend.ExpansionState;
import org.batfish.starloom.reactive.SimulationBackend.SimulationMode;
import org.batfish.starloom.reactive.StarLoomEngine;
import org.batfish.starloom.reactive.StarLoomEngine.EngineConfig;
import org.batfish.starloom.reactive.StarLoomEngine.StarLoomResult;
import org.batfish.starloom.sim.BatfishSimulationAdapter.SimulationSnapshot;
import org.batfish.starloom.sim.PolicySliceInspector;
import org.batfish.starloom.sym.SelectiveSymbolicSimulator.SymbolicSimulationResult;
import org.junit.Test;

/** New or withdrawn BGP sessions and their effects on other prefixes. */
public final class SymbolicSessionTest {
  // Session establishment, loss of transport, and the impact of a new peer on other prefixes.
  private static StarLoomEdit addPeer(boolean ibgp) {
    return edit(
        ibgp ? Kind.ADD_IBGP_PEER : Kind.ADD_EBGP_PEER,
        "r1",
        "bgp",
        ImmutableMap.of("peerDevice", "r2", "nextHopSelf", "true"));
  }

  private static SimulationSnapshot missingPeer(boolean ibgp) throws IOException {
    // Keep the iBGP session's source reachable independently of the advertised prefix.
    String route = ibgp ? "ip route 172.16.0.2 255.255.255.255 10.0.12.2\n" : "";
    String endpoint =
        ibgp ? "interface Loopback0\n ip address 172.16.0.2 255.255.255.255\n!\n" : "";
    return network(
        link(0, "10.0.12.1", "") + route + bgp(1, 101),
        link(0, "10.0.12.2", "")
            + endpoint
            + ORIGIN.replace("Loopback0", "Loopback1")
            + bgp(2, ibgp ? 101 : 102)
            + NET);
  }

  private static void checkNewSession(boolean ibgp) throws IOException {
    SimulationSnapshot base = missingPeer(ibgp);
    StarLoomEdit first = addPeer(ibgp);
    assertTrue(new PolicySliceInspector(base).getActivePeerDevices(VRF, "r1").isEmpty());
    SimulationSnapshot reference = replay(base, ImmutableList.of(first));
    ExpansionState state = expand(base, first, reach(), num("r1", LOCAL_PREF, EQ, 150));
    SimulationSnapshot overlay = state.getSnapshot();
    assertEquals(
        ImmutableList.of("r2"),
        new PolicySliceInspector(reference).getActivePeerDevices(VRF, "r1"));
    assertEquals(ImmutableList.of("r2"), state.getInspector().getActivePeerDevices(VRF, "r1"));
    assertEquals(installed(reference, P).getProtocol(), installed(overlay, P).getProtocol());
    assertTrue(new ConstraintEvaluator(reference).evaluate(reach()));
    assertTrue(new ConstraintEvaluator(overlay).evaluate(reach()));
    assertTrue(state.getInspector().getImportedRoutes(VRF, "r1", P).containsKey("r2"));
    // Apply the next recommendation to the original baseline WITH the new session.
    SymbolicConstraint lp = num("r1", LOCAL_PREF, EQ, 150);
    ReactiveDeviceHandler h =
        handler(overlay, ABSTRACT_BEHAVIORAL, ImmutableList.of(), new BgpPolicyRepairContributor());
    ReactiveReply next = root(new ReactiveMessenger("second", 4, 64, h), ImmutableList.of(lp));
    assertEquals(ReplyStatus.CONDITIONAL, next.getStatus());
    List<StarLoomEdit> combined = new ArrayList<>(next.getOptions().get(0).getEdits());
    combined.add(first);
    assertTrue(
        new ConstraintEvaluator(replay(base, combined)).evaluateAll(ImmutableList.of(lp, reach())));
    for (Configuration cfg : base.getConfigurations().values()) {
      assertTrue(cfg.getDefaultVrf().getBgpProcess().getActiveNeighbors().isEmpty());
    }
  }

  @Test
  public void testNewEbgpThenImportPolicy() throws IOException {
    checkNewSession(false);
  }

  @Test
  public void testNewIbgpThenImportPolicy() throws IOException {
    checkNewSession(true);
  }

  @Test
  public void testUnreachableIbgpIsNotEstablished() throws IOException {
    // r2 peers from Loopback0. The physical link does not route that loopback at r1.
    SimulationSnapshot base =
        network(
            link(0, "10.0.12.1", "") + bgp(1, 101),
            link(0, "10.0.12.2", "") + ORIGIN + bgp(2, 101) + NET);
    StarLoomEdit first = addPeer(true);
    SimulationSnapshot concrete = replay(base, ImmutableList.of(first));
    PolicySliceInspector reference = new PolicySliceInspector(concrete);
    assertTrue(reference.getActivePeerDevices(VRF, "r1").isEmpty());
    ExpansionState state = expand(base, first, num("r1", LOCAL_PREF, EQ, 150));
    assertEquals(
        "Configured and established iBGP sessions differ without loopback reachability",
        reference.getActivePeerDevices(VRF, "r1"),
        state.getInspector().getActivePeerDevices(VRF, "r1"));
  }

  private static SimulationSnapshot twoPrefixPeer() throws IOException {
    return network(
        link(0, "10.0.12.1", "") + bgp(1, 101),
        link(0, "10.0.12.2", "")
            + ORIGIN
            + "interface Loopback1\n ip address 198.51.100.1 255.255.255.0\n!\n"
            + bgp(2, 102)
            + NET
            + " network 198.51.100.0 mask 255.255.255.0\n");
  }

  private static NetworkIntent protectQ() {
    return NetworkIntent.ofConstraints(
        "keep Q isolated",
        "isolation",
        "r1",
        PrefixTarget.of(Q),
        ImmutableList.of(
            new SymbolicConstraint(
                forwarding("r1", PrefixTarget.of(Q), PRESENT), EQ, ofBool(false))));
  }

  @Test
  public void testNewSessionRechecksIsolatedPrefix() throws IOException {
    SimulationSnapshot base = twoPrefixPeer();
    NetworkIntent isolated = protectQ();
    List<NetworkIntent> goals = ImmutableList.of(intent(reach()), isolated);
    List<StarLoomEdit> edits = ImmutableList.of(addPeer(false));
    assertTrue(new ConstraintEvaluator(base).evaluateIntent(isolated));
    ConstraintEvaluator after = new ConstraintEvaluator(replay(base, edits));
    assertTrue(after.evaluate(reach()));
    assertFalse(after.evaluateIntent(isolated));
    EvaluationOutcome candidate = evaluate(new SelectiveSymbolicBackend(false), base, edits, goals);
    assertTrue(candidate.ranSymbolicSimulation());
    SymbolicSimulationResult trace = candidate.getSymbolicResult();
    assertFalse(
        "New session leaks Q. Simulated targets=" + trace.getSimulatedTargetPrefixes(),
        candidate.isSatisfied());
    assertTrue(trace.getRegressedIntactIntents().contains(isolated));
  }

  @Test
  public void testBarePeerSolutionCannotLeakProtectedPrefix() throws IOException {
    SimulationSnapshot base = twoPrefixPeer();
    SymbolicConstraint bgpRoute =
        new SymbolicConstraint(
            bestRoute("r1", ONE, RouteField.PROTOCOL),
            EQ,
            ConstraintValue.ofProtocol(RoutingProtocol.BGP));
    List<NetworkIntent> goals = ImmutableList.of(intent(reach()), intent(bgpRoute), protectQ());
    // A bare peer consumes all 6 cost units. No existing policy blocks Q.
    EngineConfig config =
        EngineConfig.builder()
            .setSimulationMode(SimulationMode.SELECTIVE_SYMBOLIC)
            .setMaxDepth(1)
            .setMaxCost(6)
            .setContributors(ImmutableList.of(new MissingChannelRepairContributor()))
            .build();
    StarLoomResult result = StarLoomEngine.solveIntents(base, goals, config);
    if (result.isSolved()) {
      List<StarLoomEdit> chosen = result.getBestSolution().getNormalizedEdits();
      ConstraintEvaluator after = new ConstraintEvaluator(replay(base, chosen));
      assertTrue("Unsafe solution " + chosen + " spills Q", after.evaluateIntent(protectQ()));
      assertTrue(goals.stream().allMatch(after::evaluateIntent));
    }
    assertFalse("No cost-6 bare peer can filter just Q", result.isSolved());
  }

  @Test
  public void testTransportAclRemovesEstablishedSession() throws IOException {
    String filter =
        "ip access-list extended TRANSIT\n deny ip any 10.0.12.0 0.0.0.3\n"
            + " permit ip any any\n!\n";
    SimulationSnapshot base =
        network(
            filter + link(0, "10.0.12.1", "") + bgp(1, 101) + peer("10.0.12.2", 102, ""),
            link(0, "10.0.12.2", "") + ORIGIN + bgp(2, 102) + NET + peer("10.0.12.1", 101, ""));
    assertTrue(new ConstraintEvaluator(base).evaluate(reach()));
    StarLoomEdit first =
        edit(
            Kind.ATTACH_INTERFACE_ACL,
            "r1",
            G0,
            ImmutableMap.of("aclName", "TRANSIT", "direction", "out"));
    SimulationSnapshot reference = replay(base, ImmutableList.of(first));
    assertTrue(new PolicySliceInspector(reference).getActivePeerDevices(VRF, "r1").isEmpty());
    assertFalse(new ConstraintEvaluator(reference).evaluate(present("r1", P)));
    ExpansionState state = expand(base, first, num("r1", LOCAL_PREF, EQ, 150));
    assertEquals(
        "The overlay must withdraw a session when transport no longer works",
        ImmutableList.of(ImmutableList.of(), false),
        ImmutableList.of(
            state.getInspector().getActivePeerDevices(VRF, "r1"),
            new ConstraintEvaluator(state.getSnapshot()).evaluate(present("r1", P))));
  }
}
