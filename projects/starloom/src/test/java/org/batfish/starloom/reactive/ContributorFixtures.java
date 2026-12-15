package org.batfish.starloom.reactive;

import static org.batfish.starloom.fixtures.IosFixtures.peer;
import static org.batfish.starloom.model.SymbolicConstraint.ConstraintOp.EQ;
import static org.batfish.starloom.model.SymbolicConstraint.ConstraintValue.ofBool;
import static org.batfish.starloom.model.SymbolicConstraint.ConstraintValue.relativeRef;
import static org.batfish.starloom.model.SymbolicConstraint.ObservationPoint.forwarding;
import static org.batfish.starloom.model.SymbolicConstraint.ObservationPoint.forwardingScoped;
import static org.hamcrest.Matchers.empty;
import static org.hamcrest.Matchers.equalTo;
import static org.hamcrest.Matchers.not;
import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertThat;
import static org.junit.Assert.assertTrue;

import com.google.common.collect.ImmutableList;
import java.io.IOException;
import java.util.List;
import java.util.function.Predicate;
import java.util.stream.Collectors;
import org.batfish.datamodel.Prefix;
import org.batfish.starloom.fixtures.ConcreteReplay;
import org.batfish.starloom.fixtures.IosFixtures;
import org.batfish.starloom.model.NetworkIntent;
import org.batfish.starloom.model.PrefixTarget;
import org.batfish.starloom.model.ReactiveMessage.MessageScope;
import org.batfish.starloom.model.ReactiveMessage.Option;
import org.batfish.starloom.model.ReactiveMessage.ReactiveQuery;
import org.batfish.starloom.model.ReactiveMessage.ReactiveReply;
import org.batfish.starloom.model.ReactiveMessage.ReplyStatus;
import org.batfish.starloom.model.SpecPredicate;
import org.batfish.starloom.model.StarLoomEdit.Kind;
import org.batfish.starloom.model.SymbolicConstraint;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintOp;
import org.batfish.starloom.model.SymbolicConstraint.ObservationPoint;
import org.batfish.starloom.model.SymbolicConstraint.RouteField;
import org.batfish.starloom.sim.BatfishSimulationAdapter.SimulationSnapshot;
import org.batfish.starloom.sim.PolicySliceInspector;

/** Topology, request and independent replay helpers for repair contributors. */
final class ContributorFixtures {
  static final Prefix P = Prefix.parse("192.0.2.0/24");
  static final Prefix Q = Prefix.parse("198.51.100.0/24");
  static final PrefixTarget ONE = PrefixTarget.of(P);
  static final PrefixTarget TWO = PrefixTarget.of(Q);
  static final PrefixTarget BOTH = PrefixTarget.bundle(ImmutableList.of(P, Q));
  static final String VRF = "default";
  private static final String MASK = "255.255.255.0";
  static final String G0 = "GigabitEthernet0/0";
  static final String G1 = "GigabitEthernet0/1";
  static final String LEFT = "10.0.12.1";
  static final String RIGHT = "10.0.12.2";
  static final String NET_P = " network 192.0.2.0 mask 255.255.255.0\n";
  static final String NET_Q = " network 198.51.100.0 mask 255.255.255.0\n";
  static final String PERMIT = "route-map EXPORT permit 10\n";
  static final String EXPORT = " neighbor 10.0.12.1 route-map EXPORT out\n";
  static final String OSPF = " ip ospf 1 area 0\n";

  static SimulationSnapshot network(String... routers) throws IOException {
    return IosFixtures.numbered(
        (host, body) -> "hostname " + host + "\n!\n" + body + "end\n", routers);
  }

  static String iface(String name, String ip, String vrf, String settings) {
    String binding = VRF.equals(vrf) ? "" : " ip vrf forwarding " + vrf + "\n";
    return "interface "
        + name
        + "\n"
        + binding
        + " ip address "
        + ip
        + " "
        + MASK
        + "\n"
        + settings
        + "!\n";
  }

  static String link(String name, String ip, String settings) {
    return iface(name, ip, VRF, settings);
  }

  static String origins(String vrf) {
    return iface("Loopback0", "192.0.2.1", vrf, "") + iface("Loopback1", "198.51.100.1", vrf, "");
  }

  static String bgp(int asn, int id, String settings) {
    return "router bgp " + asn + "\n bgp router-id 1.1.1." + id + "\n" + settings + "!\n";
  }

  static SymbolicConstraint present(String vrf, String node, PrefixTarget target, boolean want) {
    return new SymbolicConstraint(
        forwarding(vrf, node, target, RouteField.PRESENT), EQ, ofBool(want));
  }

  static SymbolicConstraint compare(
      ObservationPoint a, ConstraintOp op, ObservationPoint b, long offset) {
    return new SymbolicConstraint(a, op, relativeRef(b, offset));
  }

  static NetworkIntent intact(
      SpecPredicate.Type type, String device, Prefix prefix, String waypoint) {
    return NetworkIntent.fromSpecPredicate(
        new SpecPredicate(type, device, prefix, waypoint, null, SpecPredicate.SourceLabel.INTACT));
  }

  static ReactiveDeviceHandler handler(
      SimulationSnapshot snapshot,
      List<NetworkIntent> intact,
      ReactiveRepairContributor... contributors) {
    return new ReactiveDeviceHandler(
        new ReactiveContext(snapshot, new PolicySliceInspector(snapshot), intact),
        ImmutableList.copyOf(contributors),
        24,
        48);
  }

  static ReactiveReply request(ReactiveDeviceHandler handler, SymbolicConstraint... goals) {
    ReactiveMessenger messenger = new ReactiveMessenger("branch", 5, 100, handler);
    ObservationPoint lhs = goals[0].getLhs();
    return messenger.dispatch(
        ReactiveQuery.request(
            messenger.nextQueryId(),
            "branch",
            "trigger",
            lhs.getDevice(),
            new MessageScope(
                lhs.getVrf(),
                "ipv4-unicast",
                ImmutableList.copyOf(goals).stream()
                    .map(c -> c.getLhs().getTarget())
                    .collect(Collectors.toList())),
            ImmutableList.copyOf(goals),
            0));
  }

  static ReactiveReply demand(
      SimulationSnapshot snapshot,
      SymbolicConstraint goal,
      ReactiveRepairContributor... contributors) {
    assertFalse("initial goal " + goal, new ConstraintEvaluator(snapshot).evaluate(goal));
    return request(handler(snapshot, ImmutableList.of(), contributors), goal);
  }

  static SimulationSnapshot replay(SimulationSnapshot before, Option option) throws IOException {
    return ConcreteReplay.replay(before, option.getEdits());
  }

  static ConstraintEvaluator verify(
      SimulationSnapshot before, Option option, SymbolicConstraint goal) throws IOException {
    ConstraintEvaluator after = new ConstraintEvaluator(replay(before, option));
    assertTrue(
        "replayed edits " + option.getEdits() + " must establish " + goal, after.evaluate(goal));
    for (SymbolicConstraint assume : option.getAssume()) {
      assertTrue(
          "unwitnessed prerequisite " + assume + " for " + option.getEdits(),
          after.evaluate(assume));
    }
    return after;
  }

  static boolean has(Option option, Kind kind) {
    return option.getEdits().stream().anyMatch(e -> e.getKind() == kind);
  }

  static List<Option> matching(ReactiveReply reply, Predicate<Option> predicate) {
    assertThat(reply.getStatus(), equalTo(ReplyStatus.CONDITIONAL));
    List<Option> selected =
        reply.getOptions().stream().filter(predicate).collect(Collectors.toList());
    assertThat(
        "no matching witness among "
            + reply.getOptions().stream().map(Option::getEdits).collect(Collectors.toList()),
        selected,
        not(empty()));
    return selected;
  }

  static SymbolicConstraint ecmp() {
    return new SymbolicConstraint(
        forwardingScoped("r1", ONE, RouteField.LOAD_BALANCING_MATCH, "2"), EQ, ofBool(true));
  }

  static String via(String vrf, Prefix prefix, String nextHop) {
    return "ip route "
        + (VRF.equals(vrf) ? "" : "vrf " + vrf + " ")
        + prefix.getStartIp()
        + " "
        + MASK
        + " "
        + nextHop
        + "\n";
  }

  static String process(boolean isis, int id) {
    return isis
        ? "router isis CORE\n net 49.0001.0000.0000.000" + id + ".00\n is-type level-2-only\n!\n"
        : "router ospf 1\n router-id 1.1.1." + id + "\n!\n";
  }

  static SimulationSnapshot ibgpDiamond(int med, boolean longerPaths) throws IOException {
    // Both border routers learn the same external AS path. The r2 -> r1 export adds one hop.
    String r1 =
        link(G0, LEFT, "")
            + link(G1, "10.0.13.1", "")
            + bgp(
                100,
                1,
                peer(RIGHT, 100)
                    + peer("10.0.13.2", 100)
                    + " maximum-paths ibgp 2\n"
                    + " bgp bestpath as-path multipath-relax\n");
    String r2 =
        link(G0, RIGHT, "")
            + link(G1, "10.0.24.1", "")
            + PERMIT
            + " set as-path prepend 65050\n!\n"
            + bgp(
                100,
                2,
                peer(LEFT, 100)
                    + peer("10.0.24.2", 400)
                    + EXPORT
                    + " neighbor 10.0.12.1 next-hop-self\n");
    String r3 =
        link(G0, "10.0.13.2", "")
            + link(G1, "10.0.34.1", "")
            + bgp(
                100,
                3,
                peer("10.0.13.1", 100)
                    + peer("10.0.34.2", 400)
                    + " neighbor 10.0.13.1 next-hop-self\n");
    String r4 =
        link(G0, "10.0.24.2", "")
            + link(G1, "10.0.34.2", "")
            + origins(VRF)
            + "route-map METRIC permit 10\n set metric "
            + med
            + "\n"
            + (longerPaths ? " set as-path prepend 400\n" : "")
            + "!\nroute-map TO_R3 permit 10\n"
            + (longerPaths ? " set as-path prepend 400\n" : "")
            + "!\n"
            + bgp(
                400,
                4,
                NET_P
                    + peer("10.0.24.1", 100)
                    + peer("10.0.34.1", 100)
                    + " neighbor 10.0.24.1 route-map METRIC out\n"
                    + " neighbor 10.0.34.1 route-map TO_R3 out\n");
    return network(r1, r2, r3, r4);
  }

  private ContributorFixtures() {}
}
