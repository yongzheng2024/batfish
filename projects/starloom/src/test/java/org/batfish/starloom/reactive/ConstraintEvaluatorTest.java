package org.batfish.starloom.reactive;

import static org.batfish.starloom.fixtures.IosFixtures.versioned;
import static org.batfish.starloom.model.SymbolicConstraint.ConstraintOp.LT;
import static org.batfish.starloom.model.SymbolicConstraint.ConstraintOp.NE;
import static org.batfish.starloom.model.SymbolicConstraint.ConstraintValue.ofBool;
import static org.batfish.starloom.model.SymbolicConstraint.ConstraintValue.ofLong;
import static org.batfish.starloom.model.SymbolicConstraint.ObservationPoint.bestRoute;
import static org.batfish.starloom.model.SymbolicConstraint.ObservationPoint.forwarding;
import static org.batfish.starloom.model.SymbolicConstraint.ObservationPoint.forwardingScoped;
import static org.batfish.starloom.reactive.MessageFixtures.A;
import static org.batfish.starloom.reactive.MessageFixtures.B;
import static org.batfish.starloom.reactive.MessageFixtures.BOTH;
import static org.batfish.starloom.reactive.MessageFixtures.MISSING;
import static org.batfish.starloom.reactive.MessageFixtures.P;
import static org.batfish.starloom.reactive.MessageFixtures.Q;
import static org.batfish.starloom.reactive.MessageFixtures.R;
import static org.batfish.starloom.reactive.MessageFixtures.R1;
import static org.batfish.starloom.reactive.MessageFixtures.R2;
import static org.batfish.starloom.reactive.MessageFixtures.R3;
import static org.batfish.starloom.reactive.MessageFixtures.attachPeer;
import static org.batfish.starloom.reactive.MessageFixtures.edits;
import static org.batfish.starloom.reactive.MessageFixtures.eq;
import static org.hamcrest.Matchers.contains;
import static org.hamcrest.Matchers.containsInAnyOrder;
import static org.hamcrest.Matchers.empty;
import static org.hamcrest.Matchers.is;
import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertThat;
import static org.junit.Assert.assertTrue;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableSet;
import java.io.IOException;
import java.util.List;
import java.util.concurrent.atomic.AtomicInteger;
import java.util.stream.Collectors;
import org.batfish.datamodel.Ip;
import org.batfish.datamodel.Prefix;
import org.batfish.datamodel.RoutingProtocol;
import org.batfish.datamodel.bgp.community.StandardCommunity;
import org.batfish.starloom.edit.BatfishConfigEditor;
import org.batfish.starloom.model.NetworkIntent;
import org.batfish.starloom.model.PrefixTarget;
import org.batfish.starloom.model.SpecPredicate;
import org.batfish.starloom.model.SymbolicConstraint;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintOp;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintValue;
import org.batfish.starloom.model.SymbolicConstraint.ObservationPoint;
import org.batfish.starloom.model.SymbolicConstraint.RouteField;
import org.batfish.starloom.reactive.ReactiveMessenger.MergeResult;
import org.batfish.starloom.reactive.TriggerLocalizer.DeviceTrigger;
import org.batfish.starloom.reactive.TriggerLocalizer.LocalizationResult;
import org.batfish.starloom.sim.BatfishSimulationAdapter;
import org.batfish.starloom.sim.BatfishSimulationAdapter.ForwardingRow;
import org.batfish.starloom.sim.BatfishSimulationAdapter.SimulationSnapshot;
import org.batfish.starloom.sim.PolicySliceInspector;
import org.junit.BeforeClass;
import org.junit.Test;

/** Concrete route and forwarding facts across VRFs, absent routes and bundles. */
public final class ConstraintEvaluatorTest {
  private static final String DEFAULT = "default";
  private static final String VRFS = "ip vrf VRF_A\n rd 65000:1\n!\nip vrf VRF_B\n rd 65000:2\n!\n";
  private static final String MASK = "255.255.255.255";
  private static final String LINK_MASK = "255.255.255.252";
  private static final Prefix P1 = Prefix.parse("192.0.2.0/24");
  private static final Prefix P2 = Prefix.parse("198.51.100.0/24");
  private static final Prefix ABSENT = Prefix.parse("203.0.113.0/24");
  private static final StandardCommunity COMM_GOLD = StandardCommunity.parse("65001:100");

  private static SimulationSnapshot _snapshot;
  private final ConstraintEvaluator _eval = new ConstraintEvaluator(_snapshot);

  private static String port(String name, String vrf, String ip, String mask, String extra) {
    return "interface "
        + name
        + "\n"
        + (DEFAULT.equals(vrf) ? "" : " ip vrf forwarding " + vrf + "\n")
        + " ip address "
        + ip
        + " "
        + mask
        + "\n"
        + extra
        + "!\n";
  }

  // Default: P has two paths, Q loses r2 to an outbound ACL, R loses r3 to an inbound ACL.
  // VRF_A learns P via two iBGP sessions. VRF_B learns the same P via OSPF and has a tagged Q.
  @BeforeClass
  public static void prepareVrfs() throws IOException {
    StringBuilder routes = new StringBuilder();
    for (int host = 1; host <= 3; host++) {
      for (String hop : ImmutableList.of("10.0.12.2", "10.0.13.2")) {
        routes
            .append("ip route 192.0.2.")
            .append(host)
            .append(" ")
            .append(MASK)
            .append(" ")
            .append(hop)
            .append("\n");
      }
    }
    String r1 =
        "ip access-list extended DROP_Q\n deny ip any host 192.0.2.2\n permit ip any any\n!\n"
            + port(
                "GigabitEthernet0/0",
                DEFAULT,
                "10.0.12.1",
                LINK_MASK,
                " ip access-group DROP_Q out\n")
            + port("GigabitEthernet0/1", DEFAULT, "10.0.13.1", LINK_MASK, "")
            + port("GigabitEthernet0/2", A, "10.1.12.1", LINK_MASK, "")
            + port("GigabitEthernet0/3", A, "10.1.13.1", LINK_MASK, "")
            + port("GigabitEthernet0/4", B, "10.2.12.1", LINK_MASK, " ip ospf cost 17\n")
            + port("GigabitEthernet0/5", DEFAULT, "10.3.0.1", "255.255.255.0", "")
            + routes
            + "ip route 203.0.113.7 "
            + MASK
            + " 10.3.0.2\n"
            + "ip route 203.0.113.7 "
            + MASK
            + " 10.3.0.3\n"
            + "ip route 203.0.113.8 "
            + MASK
            + " 10.3.0.3\n"
            + "ip route vrf VRF_B 192.0.2.2 "
            + MASK
            + " 10.2.12.2 5 tag 91\n"
            + "route-map IMPORT permit 10\n set metric 43\n set local-preference 155\n!\n"
            + "route-map DENY_ALL deny 10\n!\n"
            + "router ospf 2 vrf VRF_B\n router-id 1.1.1.1\n network 10.2.12.0 0.0.0.3 area 0\n!\n"
            + "router bgp 65000\n bgp router-id 1.1.1.1\n address-family ipv4 vrf VRF_A\n"
            + "  bgp router-id 1.1.1.1\n  maximum-paths ibgp 2\n"
            + neighbor("10.1.12.2")
            + neighbor("10.1.13.2")
            + "  neighbor 10.1.12.2 route-map IMPORT in\n  neighbor 10.1.13.2 route-map IMPORT in\n"
            + " exit-address-family\n!\n";
    _snapshot = versioned(VRFS + r1, VRFS + provider(2), VRFS + provider(3));
  }

  private static String neighbor(String ip) {
    return "  neighbor " + ip + " remote-as 65000\n  neighbor " + ip + " activate\n";
  }

  private static String provider(int number) {
    boolean second = number == 2;
    String net = second ? "12" : "13";
    String rid = second ? "2.2.2.2" : "3.3.3.3";
    StringBuilder local = new StringBuilder();
    for (int host = 1; host <= 3; host++) {
      local.append(port("Loopback" + host, DEFAULT, "192.0.2." + host, MASK, ""));
    }
    return "ip access-list extended DROP_R\n"
        + " deny ip any host 192.0.2.3\n"
        + " permit ip any any\n"
        + "!\n"
        + "ip access-list extended DROP_SHARED\n"
        + " deny ip any host 203.0.113.7\n"
        + " permit ip any any\n"
        + "!\n"
        + port(
            "GigabitEthernet0/0",
            DEFAULT,
            "10.0." + net + ".2",
            LINK_MASK,
            second ? "" : " ip access-group DROP_R in\n")
        + port("GigabitEthernet0/1", A, "10.1." + net + ".2", LINK_MASK, "")
        + port(
            "GigabitEthernet0/5",
            DEFAULT,
            "10.3.0." + number,
            "255.255.255.0",
            second ? " ip access-group DROP_SHARED in\n" : "")
        + port("Loopback7", DEFAULT, "203.0.113.7", MASK, "")
        + port("Loopback8", DEFAULT, "203.0.113.8", MASK, "")
        + local
        + port("Loopback10", A, "192.0.2.1", MASK, "")
        + (second
            ? port("GigabitEthernet0/2", B, "10.2.12.2", LINK_MASK, "")
                + port("Loopback20", B, "192.0.2.1", MASK, " ip ospf cost 1\n")
                + port("Loopback21", B, "192.0.2.2", MASK, "")
                + "router ospf 2 vrf VRF_B\n router-id 2.2.2.2\n network 10.2.12.0 0.0.0.3 area 0\n"
                + " network 192.0.2.1 0.0.0.0 area 0\n!\n"
            : port("Loopback22", A, "10.2.12.2", MASK, ""))
        + "router bgp 65000\n bgp router-id "
        + rid
        + "\n address-family ipv4 vrf VRF_A\n"
        + "  bgp router-id "
        + rid
        + "\n  network 192.0.2.1 mask "
        + MASK
        + "\n"
        + neighbor("10.1." + net + ".1")
        + " exit-address-family\n!\n";
  }

  private void checkBest(String vrf, PrefixTarget target, RouteField field, ConstraintValue value) {
    SymbolicConstraint constraint = eq(bestRoute(vrf, R1, target, field), value);
    assertTrue(vrf + " " + constraint, _eval.evaluate(constraint));
  }

  @Test
  public void testBestRouteAcrossThreeVrfs() {
    checkBest(DEFAULT, P, RouteField.PROTOCOL, ConstraintValue.ofProtocol(RoutingProtocol.STATIC));
    checkBest(A, P, RouteField.PROTOCOL, ConstraintValue.ofProtocol(RoutingProtocol.IBGP));
    checkBest(B, P, RouteField.PROTOCOL, ConstraintValue.ofProtocol(RoutingProtocol.OSPF));
    checkBest(B, P, RouteField.ADMIN_DISTANCE, ofLong(110));
    checkBest(B, P, RouteField.METRIC, ofLong(18));
    checkBest(B, P, RouteField.ROUTE_SUBTYPE, ConstraintValue.ofString("ospf"));
    checkBest(B, Q, RouteField.TAG, ofLong(91));
    checkBest(B, Q, RouteField.ADMIN_DISTANCE, ofLong(5));
    checkBest(B, Q, RouteField.NEXT_HOP_IP, ConstraintValue.ofIp(Ip.parse("10.2.12.2")));
    assertFalse(
        _eval.evaluate(new SymbolicConstraint(bestRoute(B, P, RouteField.MED), NE, ofLong(43))));
  }

  @Test
  public void testForwardingTargetUsesEgressVrfForDuplicateIp() {
    // r2 owns this next hop on the attached link in B. r3 reuses the IP on a loopback in A.
    checkBest(B, Q, RouteField.NEXT_HOP_IP, ConstraintValue.ofIp(Ip.parse("10.2.12.2")));
    assertThat(
        _snapshot.getForwardingGraphs(B).get(Q.getRepresentative()).getForwardedTargets(R1),
        contains(R2));
  }

  @Test
  public void testNonDefaultBgpTieBreak() {
    // Establish that the deterministic witness is selected from an actual multipath tie.
    assertThat(
        _snapshot.getBgpRoutes(R1, A).stream()
            .filter(route -> P.contains(route.getNetwork()))
            .map(route -> route.getNextHopIp())
            .collect(Collectors.toList()),
        containsInAnyOrder(Ip.parse("10.1.12.2"), Ip.parse("10.1.13.2")));
    checkBest(A, P, RouteField.LEARNED_FROM_IBGP, ofBool(true));
    checkBest(A, P, RouteField.ADMIN_DISTANCE, ofLong(200));
    checkBest(A, P, RouteField.LOCAL_PREF, ofLong(155));
    checkBest(A, P, RouteField.MED, ofLong(43));
    checkBest(A, P, RouteField.ROUTE_SUBTYPE, ConstraintValue.ofString("ibgp"));
    checkBest(A, P, RouteField.NEXT_HOP_IP, ConstraintValue.ofIp(Ip.parse("10.1.12.2")));
  }

  @Test
  public void testMergedPeerPolicyWritesDeclaredVrf() throws IOException {
    // r2 is a peer only in VRF_A. Denying its imports must leave r3 as the sole provider.
    MergeResult merged =
        ReactiveMessenger.mergeOptions(ImmutableList.of(edits(attachPeer(A, "DENY_ALL"))));
    assertTrue(merged.isCompatible());
    SimulationSnapshot after =
        BatfishSimulationAdapter.simulateFromConfigurations(
            BatfishConfigEditor.applyEdits(
                _snapshot.getConfigurations(),
                _snapshot.getLayer3Topology(),
                merged.getMergedEdits()));
    assertThat(
        after.getForwardingGraphs(A).get(P.getRepresentative()).getForwardedTargets(R1),
        contains(R3));
    assertThat(
        after.getForwardingGraphs(DEFAULT).get(P.getRepresentative()).getForwardedTargets(R1),
        containsInAnyOrder(R2, R3));
  }

  private void checkPolarity(ObservationPoint lhs, boolean positive) {
    assertEquals(lhs.toString(), positive, _eval.evaluate(eq(lhs, ofBool(true))));
    assertEquals(lhs.toString(), !positive, _eval.evaluate(eq(lhs, ofBool(false))));
  }

  @Test
  public void testLoadBalancingAndWaypointPolarity() {
    for (PrefixTarget target : ImmutableList.of(P, Q, MISSING)) {
      checkPolarity(
          forwardingScoped(R1, target, RouteField.LOAD_BALANCING_MATCH, "1"), target.equals(Q));
      checkPolarity(
          forwardingScoped(R1, target, RouteField.LOAD_BALANCING_MATCH, "2"), target.equals(P));
      checkPolarity(
          forwardingScoped(R1, target, RouteField.WAYPOINT_ALL_PATHS, R3), target.equals(Q));
      checkPolarity(forwardingScoped(R1, target, RouteField.WAYPOINT_ALL_PATHS, R1), false);
    }
  }

  private void permitted(String node, PrefixTarget target, String qualifier, boolean want) {
    checkPolarity(forwardingScoped(node, target, RouteField.DATA_PLANE_PERMITTED, qualifier), want);
  }

  @Test
  public void testEgressPermissionByInterfaceAndPeer() {
    for (PrefixTarget target : ImmutableList.of(Q, R)) {
      boolean viaR2 = target.equals(R);
      permitted(R1, target, R2, viaR2);
      permitted(R1, target, "GigabitEthernet0/0", viaR2);
      permitted(R1, target, R3, !viaR2);
      permitted(R1, target, "GigabitEthernet0/1", !viaR2);
      checkPolarity(forwarding(R1, target, RouteField.DATA_PLANE_PERMITTED), false);
    }
    permitted(R2, Q, "Loopback2", true);
    permitted(R2, Q, "Loopback99", false);
    permitted(R1, MISSING, R2, false);
  }

  @Test
  public void testRemoteAclOnSharedLanUsesSelectedNextHop() {
    PrefixTarget lan = PrefixTarget.of(Prefix.parse("203.0.113.7/32"));
    assertThat(
        _snapshot.getForwardingGraphs().get(lan.getRepresentative()).getForwardedTargets(R1),
        contains(R3));
    permitted(R1, lan, R2, false);
    permitted(R1, lan, R3, true);
  }

  @Test
  public void testPeerQualifierExcludesOtherLanNeighbors() {
    PrefixTarget onlyR3 = PrefixTarget.of(Prefix.parse("203.0.113.8/32"));
    permitted(R1, onlyR3, R3, true);
    permitted(R1, onlyR3, R2, false);
  }

  @Test
  public void testUnknownDeviceCannotWitnessNegativeFact() {
    for (ObservationPoint lhs :
        ImmutableList.of(
            bestRoute("ghost", P, RouteField.PRESENT),
            forwardingScoped("ghost", P, RouteField.LOAD_BALANCING_MATCH, "2"),
            forwardingScoped("ghost", Q, RouteField.DATA_PLANE_PERMITTED, R2))) {
      assertFalse(_eval.evaluate(eq(lhs, ofBool(false))));
    }
  }

  @Test
  public void testRelativeForwardingCountPointwise() {
    ObservationPoint bundle = forwarding(R1, BOTH, RouteField.NEXT_HOP_COUNT);
    ObservationPoint one = forwarding(R1, Q, RouteField.NEXT_HOP_COUNT);
    ObservationPoint two = forwarding(R1, P, RouteField.NEXT_HOP_COUNT);
    assertTrue(_eval.evaluate(eq(bundle, ConstraintValue.relativeRef(bundle, 0))));
    assertTrue(_eval.evaluate(eq(one, ConstraintValue.relativeRef(two, -1))));
    assertTrue(_eval.evaluate(eq(two, ConstraintValue.relativeRef(one, 1))));
    assertFalse(_eval.evaluate(eq(bundle, ConstraintValue.relativeRef(one, 1))));
    assertFalse(
        _eval.evaluate(
            new SymbolicConstraint(
                two,
                NE,
                ConstraintValue.relativeRef(
                    forwarding(R1, MISSING, RouteField.NEXT_HOP_COUNT), 0))));
  }

  @Test
  public void testRelativeOffsetCannotWrap() {
    ObservationPoint lhs = forwarding(R1, Q, RouteField.NEXT_HOP_COUNT);
    // One is smaller than (one + Long.MAX_VALUE) in the mathematical inequality.
    assertTrue(
        _eval.evaluate(
            new SymbolicConstraint(lhs, LT, ConstraintValue.relativeRef(lhs, Long.MAX_VALUE))));
  }

  private static NetworkIntent intent(String id, ObservationPoint lhs, ConstraintValue value) {
    return NetworkIntent.ofConstraints(
        id,
        "audit",
        lhs.getDevice(),
        lhs.getVrf(),
        lhs.getTarget(),
        ImmutableList.of(eq(lhs, value)));
  }

  private static NetworkIntent cornetto(
      String vrf, String device, PrefixTarget prefix, SpecPredicate.SourceLabel label) {
    return NetworkIntent.fromSpecPredicate(
        new SpecPredicate(
            SpecPredicate.Type.LOAD_BALANCING, device, prefix.getRepresentative(), null, 2, label),
        vrf);
  }

  @Test
  public void testLocalizationGroupsOnlyByDeviceAndVrf() {
    NetworkIntent peer = intent("peer", forwarding(A, R2, P, RouteField.PRESENT), ofBool(true));
    NetworkIntent otherVrf =
        intent("other", forwarding(B, R1, P, RouteField.PRESENT), ofBool(true));
    NetworkIntent single = intent("single", forwarding(A, R1, P, RouteField.PRESENT), ofBool(true));
    PrefixTarget pec =
        PrefixTarget.pec("group", ImmutableList.of(P.getRepresentative(), Q.getRepresentative()));
    NetworkIntent group = intent("group", forwarding(A, R1, pec, RouteField.PRESENT), ofBool(true));
    NetworkIntent guard = intent("guard", forwarding(A, R3, Q, RouteField.PRESENT), ofBool(true));
    LocalizationResult result =
        TriggerLocalizer.localizeIntents(
            _snapshot,
            ImmutableList.of(peer, otherVrf, single, guard, group),
            (intent, snapshot, evaluator) -> intent.equals(guard));
    assertThat(result.getIntactIntents(), contains(guard));
    assertThat(result.getViolatedIntents(), contains(peer, otherVrf, single, group));
    List<DeviceTrigger> triggers = result.getTriggers();
    assertEquals(3, triggers.size());
    assertThat(triggers.get(0).getViolatedIntents(), contains(single, group));
    assertEquals(pec.getMembers(), triggers.get(0).getRepairPrefixes());
    assertThat(
        triggers.get(0).getLocalGoals(),
        containsInAnyOrder(
            single.getGoalConstraints().first(), group.getGoalConstraints().first()));
    assertThat(triggers.get(1).getViolatedIntents(), contains(otherVrf));
    assertThat(triggers.get(2).getViolatedIntents(), contains(peer));
  }

  @Test
  public void testMixedIntentsPreserveGuardrailOnRepairPrefix() {
    NetworkIntent intact = intent("reachable", forwarding(R1, Q, RouteField.PRESENT), ofBool(true));
    NetworkIntent lb = cornetto(DEFAULT, R1, Q, SpecPredicate.SourceLabel.BROKEN_REMOVED);
    NetworkIntent tag = intent("tag", bestRoute(B, R1, Q, RouteField.TAG), ofLong(19));
    NetworkIntent bgp = intent("bgp", bestRoute(A, R1, P, RouteField.LOCAL_PREF), ofLong(155));
    LocalizationResult result =
        TriggerLocalizer.localizeIntents(_snapshot, ImmutableList.of(tag, intact, bgp, lb));
    assertThat(result.getIntactIntents(), containsInAnyOrder(intact, bgp));
    assertThat(result.getViolatedIntents(), containsInAnyOrder(tag, lb));
    assertEquals(2, result.getTriggers().size());
    PolicySliceInspector inspector = new PolicySliceInspector(_snapshot);
    for (DeviceTrigger t : result.getTriggers()) {
      assertEquals(R1, t.getDevice());
      assertThat(t.getRepairPrefixes(), contains(Q.getRepresentative()));
      List<ForwardingRow> blocked =
          inspector.getAclBlockedRows(t.getVrf(), t.getDevice(), Q.getRepresentative());
      if (DEFAULT.equals(t.getVrf())) {
        assertThat(t.getViolatedIntents(), contains(lb));
        assertThat(t.getViolatedSpecs(), contains(lb.getSourcePredicate()));
        assertEquals(lb.getGoalConstraints(), t.getLocalGoals());
        assertEquals(1, blocked.size());
        assertEquals(DEFAULT, blocked.get(0).getVrf());
        assertEquals("GigabitEthernet0/0", blocked.get(0).getNextHopInterface());
      } else {
        assertEquals(B, t.getVrf());
        assertEquals(tag.getGoalConstraints(), t.getLocalGoals());
        assertThat(t.getViolatedIntents(), contains(tag));
        assertThat(blocked, empty());
      }
    }
  }

  @Test
  public void testCustomEvaluatorCanOverrideOneIntent() {
    NetworkIntent delegated =
        intent("present", bestRoute(B, R1, Q, RouteField.PRESENT), ofBool(true));
    NetworkIntent global = intent("global", bestRoute(A, R1, P, RouteField.PRESENT), ofBool(true));
    AtomicInteger calls = new AtomicInteger();
    LocalizationResult result =
        TriggerLocalizer.localizeIntents(
            _snapshot,
            ImmutableList.of(global, delegated),
            (i, snap, eval) -> {
              calls.incrementAndGet();
              assertEquals(_snapshot, snap);
              return !i.equals(global) && eval.evaluateIntent(i);
            });
    assertEquals(2, calls.get());
    assertThat(result.getIntactIntents(), contains(delegated));
    assertThat(result.getViolatedIntents(), contains(global));
    assertEquals(1, result.getTriggers().size());
    assertEquals(A, result.getTriggers().get(0).getVrf());
  }

  @Test
  public void testUnknownDeviceGuardForAdaptedNegativeIntent() {
    NetworkIntent unknown = cornetto(A, "ghost", P, SpecPredicate.SourceLabel.BROKEN_ADDED);
    assertFalse(_eval.evaluateIntent(unknown));
    LocalizationResult result =
        TriggerLocalizer.localizeIntents(_snapshot, ImmutableList.of(unknown));
    assertThat(result.getViolatedIntents(), contains(unknown));
  }

  @Test
  public void testConstraintEvaluatorAbsentSemanticsBundleAndRelativeRef() throws IOException {
    // r1 receives P1 and P2 via eBGP from r2 (AS 200) and r3 (AS 300) with ECMP multipath-relax.
    String r1 =
        "interface GigabitEthernet0/0\n ip address 10.0.12.1 255.255.255.252\n!\n"
            + "interface GigabitEthernet0/1\n ip address 10.0.13.1 255.255.255.252\n!\n"
            + "router bgp 100\n bgp router-id 1.1.1.1\n bgp bestpath as-path multipath-relax\n"
            + " neighbor 10.0.12.2 remote-as 200\n neighbor 10.0.13.2 remote-as 300\n"
            + " maximum-paths 2\n!\n";
    String r2 =
        "interface GigabitEthernet0/0\n ip address 10.0.12.2 255.255.255.252\n!\n"
            + "interface Loopback0\n ip address 192.0.2.1 255.255.255.0\n!\n"
            + "interface Loopback1\n ip address 198.51.100.1 255.255.255.0\n!\n"
            + "ip prefix-list P2_ONLY seq 10 permit 198.51.100.0/24\n!\n"
            + "route-map TAG permit 10\n match ip address prefix-list P2_ONLY\n"
            + " set community 65001:100\n set metric 15\n!\n"
            + "route-map TAG permit 20\n!\n"
            + "router bgp 200\n bgp router-id 2.2.2.2\n"
            + " network 192.0.2.0 mask 255.255.255.0\n"
            + " network 198.51.100.0 mask 255.255.255.0\n"
            + " neighbor 10.0.12.1 remote-as 100\n neighbor 10.0.12.1 send-community\n"
            + " neighbor 10.0.12.1 route-map TAG out\n!\n";
    String r3 =
        "interface GigabitEthernet0/0\n ip address 10.0.13.2 255.255.255.252\n!\n"
            + "interface Loopback0\n ip address 192.0.2.1 255.255.255.0\n!\n"
            + "router bgp 300\n bgp router-id 3.3.3.3\n"
            + " network 192.0.2.0 mask 255.255.255.0\n"
            + " neighbor 10.0.13.1 remote-as 100\n!\n";

    SimulationSnapshot snap = versioned(r1, r2, r3);
    PolicySliceInspector inspector = new PolicySliceInspector(snap);
    ConstraintEvaluator eval = new ConstraintEvaluator(snap, inspector);

    // Best-route fields on present prefix P1.
    assertThat(
        eval.evaluate(
            new SymbolicConstraint(
                ObservationPoint.bestRoute("r1", PrefixTarget.of(P1), RouteField.PRESENT),
                ConstraintOp.EQ,
                ConstraintValue.ofBool(true))),
        is(true));
    assertThat(
        eval.evaluate(
            new SymbolicConstraint(
                ObservationPoint.bestRoute("r1", PrefixTarget.of(P1), RouteField.PROTOCOL),
                ConstraintOp.EQ,
                ConstraintValue.ofProtocol(RoutingProtocol.BGP))),
        is(true));
    assertThat(
        eval.evaluate(
            new SymbolicConstraint(
                ObservationPoint.bestRoute("r1", PrefixTarget.of(P2), RouteField.COMMUNITIES),
                ConstraintOp.CONTAINS,
                ConstraintValue.ofCommunity(COMM_GOLD))),
        is(true));
    assertThat(
        eval.evaluate(
            new SymbolicConstraint(
                ObservationPoint.bestRoute("r1", PrefixTarget.of(P2), RouteField.MED),
                ConstraintOp.EQ,
                ConstraintValue.ofLong(15L))),
        is(true));

    // Forwarding ECMP & relative cross-route comparison.
    assertThat(
        eval.evaluate(
            new SymbolicConstraint(
                ObservationPoint.forwarding("r1", PrefixTarget.of(P1), RouteField.NEXT_HOP_COUNT),
                ConstraintOp.EQ,
                ConstraintValue.ofLong(2L))),
        is(true));
    assertThat(
        eval.evaluate(
            new SymbolicConstraint(
                ObservationPoint.forwarding("r1", PrefixTarget.of(P1), RouteField.NEXT_HOPS),
                ConstraintOp.EQ,
                ConstraintValue.ofStringSet(ImmutableSet.of("r2", "r3")))),
        is(true));
    assertThat(
        eval.evaluate(
            new SymbolicConstraint(
                ObservationPoint.bestRoute("r1", PrefixTarget.of(P2), RouteField.MED),
                ConstraintOp.EQ,
                ConstraintValue.relativeRef(
                    ObservationPoint.bestRoute("r1", PrefixTarget.of(P1), RouteField.MED), 15L))),
        is(true));
    assertThat(
        eval.evaluate(
            new SymbolicConstraint(
                ObservationPoint.bestRoute("r1", PrefixTarget.of(P1), RouteField.AS_PATH_LEN),
                ConstraintOp.EQ,
                ConstraintValue.relativeRef(
                    ObservationPoint.bestRoute("r1", PrefixTarget.of(P2), RouteField.AS_PATH_LEN),
                    0L))),
        is(true));
    // r2's overall best route for P1 is CONNECTED (Loopback0), so BGP-only AS_PATH_LEN is false.
    assertThat(
        eval.evaluate(
            new SymbolicConstraint(
                ObservationPoint.bestRoute("r2", PrefixTarget.of(P1), RouteField.PROTOCOL),
                ConstraintOp.EQ,
                ConstraintValue.ofProtocol(RoutingProtocol.CONNECTED))),
        is(true));
    assertThat(
        eval.evaluate(
            new SymbolicConstraint(
                ObservationPoint.bestRoute("r2", PrefixTarget.of(P1), RouteField.AS_PATH_LEN),
                ConstraintOp.EQ,
                ConstraintValue.ofLong(0L))),
        is(false));

    // Pointwise universal bundle semantics: P1 and P2 both present on r1, but only P1 has ECMP k=2.
    PrefixTarget both = PrefixTarget.bundle(ImmutableList.of(P1, P2));
    assertThat(
        eval.evaluate(
            new SymbolicConstraint(
                ObservationPoint.forwarding("r1", both, RouteField.PRESENT),
                ConstraintOp.EQ,
                ConstraintValue.ofBool(true))),
        is(true));
    assertThat(
        eval.evaluate(
            new SymbolicConstraint(
                ObservationPoint.forwarding("r1", both, RouteField.NEXT_HOP_COUNT),
                ConstraintOp.EQ,
                ConstraintValue.ofLong(2L))),
        is(false));

    // Strict absent-route semantics: ABSENT must NOT satisfy LOCAL_PREF NE 100 or NOT_CONTAINS.
    assertThat(
        eval.evaluate(
            new SymbolicConstraint(
                ObservationPoint.bestRoute("r1", PrefixTarget.of(ABSENT), RouteField.PRESENT),
                ConstraintOp.EQ,
                ConstraintValue.ofBool(false))),
        is(true));
    assertThat(
        eval.evaluate(
            new SymbolicConstraint(
                ObservationPoint.bestRoute("r1", PrefixTarget.of(ABSENT), RouteField.LOCAL_PREF),
                ConstraintOp.NE,
                ConstraintValue.ofLong(100L))),
        is(false));
    assertThat(
        eval.evaluate(
            new SymbolicConstraint(
                ObservationPoint.bestRoute("r1", PrefixTarget.of(ABSENT), RouteField.COMMUNITIES),
                ConstraintOp.NOT_CONTAINS,
                ConstraintValue.ofCommunity(COMM_GOLD))),
        is(false));
  }
}
