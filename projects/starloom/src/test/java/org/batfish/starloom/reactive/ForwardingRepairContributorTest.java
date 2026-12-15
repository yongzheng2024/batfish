package org.batfish.starloom.reactive;

import static org.batfish.starloom.model.SymbolicConstraint.ConstraintOp.EQ;
import static org.batfish.starloom.model.SymbolicConstraint.ConstraintValue.ofBool;
import static org.batfish.starloom.model.SymbolicConstraint.ObservationPoint.forwardingScoped;
import static org.batfish.starloom.reactive.ContributorFixtures.G0;
import static org.batfish.starloom.reactive.ContributorFixtures.G1;
import static org.batfish.starloom.reactive.ContributorFixtures.LEFT;
import static org.batfish.starloom.reactive.ContributorFixtures.ONE;
import static org.batfish.starloom.reactive.ContributorFixtures.OSPF;
import static org.batfish.starloom.reactive.ContributorFixtures.P;
import static org.batfish.starloom.reactive.ContributorFixtures.Q;
import static org.batfish.starloom.reactive.ContributorFixtures.RIGHT;
import static org.batfish.starloom.reactive.ContributorFixtures.TWO;
import static org.batfish.starloom.reactive.ContributorFixtures.VRF;
import static org.batfish.starloom.reactive.ContributorFixtures.demand;
import static org.batfish.starloom.reactive.ContributorFixtures.ecmp;
import static org.batfish.starloom.reactive.ContributorFixtures.has;
import static org.batfish.starloom.reactive.ContributorFixtures.iface;
import static org.batfish.starloom.reactive.ContributorFixtures.link;
import static org.batfish.starloom.reactive.ContributorFixtures.matching;
import static org.batfish.starloom.reactive.ContributorFixtures.network;
import static org.batfish.starloom.reactive.ContributorFixtures.origins;
import static org.batfish.starloom.reactive.ContributorFixtures.present;
import static org.batfish.starloom.reactive.ContributorFixtures.process;
import static org.batfish.starloom.reactive.ContributorFixtures.replay;
import static org.batfish.starloom.reactive.ContributorFixtures.verify;
import static org.batfish.starloom.reactive.ContributorFixtures.via;
import static org.hamcrest.Matchers.equalTo;
import static org.hamcrest.Matchers.hasSize;
import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertThat;
import static org.junit.Assert.assertTrue;

import java.io.IOException;
import org.batfish.starloom.model.PrefixTarget;
import org.batfish.starloom.model.ReactiveMessage.Option;
import org.batfish.starloom.model.StarLoomEdit.Kind;
import org.batfish.starloom.model.SymbolicConstraint;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintValue;
import org.batfish.starloom.model.SymbolicConstraint.RouteField;
import org.batfish.starloom.sim.BatfishSimulationAdapter.SimulationSnapshot;
import org.junit.Test;

/** Static, IGP and ACL contributors with concrete forwarding checks. */
public final class ForwardingRepairContributorTest {
  private static final String BLUE = "BLUE";
  private static final String ISIS = " ip router isis CORE\n";

  private SimulationSnapshot bluePair(String routes) throws IOException {
    String declare = "ip vrf BLUE\n rd 100:1\n!\n";
    return network(
        declare + iface(G0, LEFT, BLUE, "") + routes,
        declare + iface(G0, RIGHT, BLUE, "") + origins(BLUE));
  }

  @Test
  public void testStaticOfferInNonDefaultVrf() throws IOException {
    SimulationSnapshot base = bluePair("");
    SymbolicConstraint goal = present(BLUE, "r1", ONE, true);
    for (Option option :
        matching(
            demand(base, goal, new MissingChannelRepairContributor()),
            o -> has(o, Kind.ADD_STATIC_ROUTE))) {
      ConstraintEvaluator after = verify(base, option, goal);
      assertFalse(after.evaluate(present(VRF, "r1", ONE, true)));
    }
  }

  @Test
  public void testDeleteStaticRouteInNonDefaultVrf() throws IOException {
    SimulationSnapshot base =
        bluePair(
            via(BLUE, P, RIGHT)
                + via(BLUE, Q, RIGHT)
                + link(G1, "10.0.13.1", "")
                + via(VRF, P, "10.0.13.2"));
    SymbolicConstraint goal = present(BLUE, "r1", ONE, false);
    SymbolicConstraint keep = present(BLUE, "r1", TWO, true);
    assertTrue(new ConstraintEvaluator(base).evaluate(keep));
    for (Option option :
        matching(
            demand(base, goal, new StaticRouteRepairContributor()),
            o -> has(o, Kind.DELETE_STATIC_ROUTE))) {
      SimulationSnapshot after = replay(base, option);
      ConstraintEvaluator evaluator = new ConstraintEvaluator(after);
      assertTrue(evaluator.evaluate(goal));
      assertTrue(evaluator.evaluate(keep));
      assertThat(
          after.getConfigurations().get("r1").getDefaultVrf().getStaticRoutes(),
          equalTo(base.getConfigurations().get("r1").getDefaultVrf().getStaticRoutes()));
      assertThat(
          after.getConfigurations().get("r1").getVrfs().get(BLUE).getStaticRoutes(), hasSize(1));
    }
  }

  private static String igpLink(String name, String ip, boolean isis, int cost) {
    return link(
        name,
        ip,
        isis ? ISIS + " isis metric " + cost + "\n" : OSPF + " ip ospf cost " + cost + "\n");
  }

  private SimulationSnapshot igpDiamond(boolean isis) throws IOException {
    return network(
        igpLink(G0, LEFT, isis, 8) + igpLink(G1, "10.0.13.1", isis, 25) + process(isis, 1),
        igpLink(G0, RIGHT, isis, 10) + igpLink(G1, "10.0.24.1", isis, 9) + process(isis, 2),
        igpLink(G0, "10.0.13.2", isis, 10) + igpLink(G1, "10.0.34.1", isis, 4) + process(isis, 3),
        igpLink(G0, "10.0.24.2", isis, 10)
            + igpLink(G1, "10.0.34.2", isis, 10)
            + link(
                "Loopback0", "192.0.2.1", isis ? ISIS : OSPF + " ip ospf network point-to-point\n")
            + process(isis, 4));
  }

  private void checkIgp(boolean isis, SymbolicConstraint goal) throws IOException {
    SimulationSnapshot base = igpDiamond(isis);
    for (Option option :
        matching(
            demand(base, goal, new IgpRepairContributor()),
            o -> has(o, isis ? Kind.SET_ISIS_METRIC : Kind.SET_OSPF_COST))) {
      verify(base, option, goal);
      assertTrue(
          option.getAssume().stream()
              .anyMatch(
                  c ->
                      c.getLhs().getField() == RouteField.METRIC
                          && c.getRhs().getKind() == ConstraintValue.Kind.RELATIVE_REF));
    }
  }

  @Test
  public void testOspfEcmpWithUnequalBorderDistances() throws IOException {
    checkIgp(false, ecmp());
  }

  @Test
  public void testIsisEcmpWithUnequalBorderDistances() throws IOException {
    checkIgp(true, ecmp());
  }

  @Test
  public void testIsisWaypointWithUnequalBorderDistances() throws IOException {
    checkIgp(
        true,
        new SymbolicConstraint(
            forwardingScoped("r1", ONE, RouteField.WAYPOINT_ALL_PATHS, "r3"), EQ, ofBool(true)));
  }

  private static SymbolicConstraint permitted(PrefixTarget target, String peer, boolean value) {
    return new SymbolicConstraint(
        forwardingScoped("r1", target, RouteField.DATA_PLANE_PERMITTED, peer), EQ, ofBool(value));
  }

  @Test
  public void testSharedLanUnblocksOnlySelectedPeer() throws IOException {
    String acl =
        "ip access-list extended BLOCK\n deny ip any 192.0.2.0 0.0.0.255\n"
            + " permit ip any any\n!\n";
    SimulationSnapshot base =
        network(
            link(G0, LEFT, "") + via(VRF, P, RIGHT) + via(VRF, P, "10.0.12.3"),
            acl + link(G0, RIGHT, " ip access-group BLOCK in\n") + origins(VRF),
            acl + link(G0, "10.0.12.3", " ip access-group BLOCK in\n") + origins(VRF));
    SymbolicConstraint goal = permitted(ONE, "r3", true);
    assertTrue(new ConstraintEvaluator(base).evaluate(permitted(ONE, "r2", false)));
    for (Option option : matching(demand(base, goal, new AclRepairContributor()), o -> true)) {
      assertTrue(option.getEdits().stream().allMatch(e -> "r3".equals(e.getDevice())));
      assertTrue(verify(base, option, goal).evaluate(permitted(ONE, "r2", false)));
    }
  }

  @Test
  public void testNewOutgoingAclPreservesOtherTraffic() throws IOException {
    SimulationSnapshot base =
        network(
            link(G0, LEFT, "") + via(VRF, P, RIGHT) + via(VRF, Q, RIGHT),
            link(G0, RIGHT, "") + origins(VRF));
    SymbolicConstraint goal = permitted(ONE, "r2", false);
    assertTrue(new ConstraintEvaluator(base).evaluate(permitted(TWO, "r2", true)));
    for (Option option :
        matching(demand(base, goal, new AclRepairContributor()), o -> has(o, Kind.CREATE_ACL))) {
      assertTrue(verify(base, option, goal).evaluate(permitted(TWO, "r2", true)));
    }
  }
}
