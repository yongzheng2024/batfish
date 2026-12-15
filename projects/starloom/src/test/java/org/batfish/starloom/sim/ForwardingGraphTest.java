package org.batfish.starloom.sim;

import static org.batfish.starloom.fixtures.IosFixtures.versioned;
import static org.hamcrest.Matchers.contains;
import static org.hamcrest.Matchers.empty;
import static org.hamcrest.Matchers.hasItem;
import static org.hamcrest.Matchers.is;
import static org.junit.Assert.assertThat;

import java.io.IOException;
import org.batfish.datamodel.Prefix;
import org.batfish.starloom.model.PrefixTarget;
import org.batfish.starloom.model.SymbolicConstraint;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintOp;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintValue;
import org.batfish.starloom.model.SymbolicConstraint.ObservationPoint;
import org.batfish.starloom.model.SymbolicConstraint.RouteField;
import org.batfish.starloom.reactive.ConstraintEvaluator;
import org.batfish.starloom.sim.BatfishSimulationAdapter.SimulationSnapshot;
import org.junit.Test;

/** VRF isolation and permitted ECMP egress in the forwarding graph. */
public final class ForwardingGraphTest {
  private static final Prefix P1 = Prefix.parse("192.0.2.0/24");

  @Test
  public void testForwardingGraphIsolatesVrfsAndPreservesPermittedEcmpEgress() throws IOException {
    // 1. ECMP on r1 toward r2 (blocked by outgoing ACL) and r3 (permitted): r3 edge must survive!
    String r1 =
        "ip access-list extended BLOCK_P1\n"
            + " deny ip any 192.0.2.0 0.0.0.255\n"
            + " permit ip any any\n"
            + "!\n"
            + "interface GigabitEthernet0/0\n"
            + " ip address 10.0.12.1 255.255.255.252\n"
            + " ip access-group BLOCK_P1 out\n"
            + "!\n"
            + "interface GigabitEthernet0/1\n"
            + " ip address 10.0.13.1 255.255.255.252\n"
            + "!\n"
            + "ip vrf BLUE\n"
            + " rd 100:1\n"
            + "!\n"
            + "interface Loopback99\n"
            + " ip vrf forwarding BLUE\n"
            + " ip address 192.0.2.1 255.255.255.0\n"
            + "!\n"
            + "router bgp 100\n"
            + " bgp router-id 1.1.1.1\n"
            + " bgp bestpath as-path multipath-relax\n"
            + " neighbor 10.0.12.2 remote-as 200\n"
            + " neighbor 10.0.13.2 remote-as 300\n"
            + " maximum-paths 2\n"
            + "!\n";
    String r2 =
        "interface GigabitEthernet0/0\n ip address 10.0.12.2 255.255.255.252\n!\n"
            + "interface Loopback0\n ip address 192.0.2.1 255.255.255.0\n!\n"
            + "router bgp 200\n bgp router-id 2.2.2.2\n"
            + " network 192.0.2.0 mask 255.255.255.0\n neighbor 10.0.12.1 remote-as 100\n!\n";
    String r3 =
        "interface GigabitEthernet0/0\n ip address 10.0.13.2 255.255.255.252\n!\n"
            + "interface Loopback0\n ip address 192.0.2.1 255.255.255.0\n!\n"
            + "router bgp 300\n bgp router-id 3.3.3.3\n"
            + " network 192.0.2.0 mask 255.255.255.0\n neighbor 10.0.13.1 remote-as 100\n!\n";

    SimulationSnapshot snap = versioned(r1, r2, r3);
    // Default VRF: r1 still reaches P1 via r3 only (r2 blocked by Gi0/0 outgoing ACL).
    ForwardingGraph defaultGraph = snap.getForwardingGraphs("default").get(P1);
    assertThat(defaultGraph.getForwardedTargets("r1"), contains("r3"));
    assertThat(defaultGraph.getReachableNodes(), hasItem("r1"));
    // BLUE VRF: r1 accepts P1 locally on Loopback99 without colliding with default VRF graph.
    ForwardingGraph blueGraph = snap.getForwardingGraphs("BLUE").get(P1);
    assertThat(blueGraph.getReachableNodes(), contains("r1"));
    assertThat(blueGraph.getForwardedTargets("r1"), empty());
    // Scoped DATA_PLANE_PERMITTED distinguishes blocked Gi0/0 (r2) from permitted Gi0/1 (r3).
    ConstraintEvaluator eval = new ConstraintEvaluator(snap);
    assertThat(
        eval.evaluate(
            new SymbolicConstraint(
                ObservationPoint.forwardingScoped(
                    "r1",
                    PrefixTarget.of(P1),
                    RouteField.DATA_PLANE_PERMITTED,
                    "GigabitEthernet0/0"),
                ConstraintOp.EQ,
                ConstraintValue.ofBool(false))),
        is(true));
    assertThat(
        eval.evaluate(
            new SymbolicConstraint(
                ObservationPoint.forwardingScoped(
                    "r1", PrefixTarget.of(P1), RouteField.DATA_PLANE_PERMITTED, "r2"),
                ConstraintOp.EQ,
                ConstraintValue.ofBool(false))),
        is(true));
    assertThat(
        eval.evaluate(
            new SymbolicConstraint(
                ObservationPoint.forwardingScoped(
                    "r1", PrefixTarget.of(P1), RouteField.DATA_PLANE_PERMITTED, "r3"),
                ConstraintOp.EQ,
                ConstraintValue.ofBool(true))),
        is(true));
    // Unknown device must never vacuously satisfy PRESENT == false.
    assertThat(
        eval.evaluate(
            new SymbolicConstraint(
                ObservationPoint.forwarding("nonexistent", PrefixTarget.of(P1), RouteField.PRESENT),
                ConstraintOp.EQ,
                ConstraintValue.ofBool(false))),
        is(false));
  }
}
