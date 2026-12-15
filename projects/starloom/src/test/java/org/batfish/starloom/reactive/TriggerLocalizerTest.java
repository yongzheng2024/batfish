package org.batfish.starloom.reactive;

import static org.batfish.starloom.fixtures.BgpFixtures.EBGP_RECEIVER;
import static org.batfish.starloom.fixtures.IosFixtures.versioned;
import static org.hamcrest.Matchers.contains;
import static org.hamcrest.Matchers.empty;
import static org.hamcrest.Matchers.equalTo;
import static org.hamcrest.Matchers.hasItem;
import static org.hamcrest.Matchers.is;
import static org.hamcrest.Matchers.not;
import static org.junit.Assert.assertThat;

import com.google.common.collect.ImmutableList;
import java.io.IOException;
import org.batfish.datamodel.Prefix;
import org.batfish.datamodel.bgp.community.StandardCommunity;
import org.batfish.starloom.model.NetworkIntent;
import org.batfish.starloom.model.PrefixTarget;
import org.batfish.starloom.model.SpecPredicate;
import org.batfish.starloom.model.SymbolicConstraint;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintOp;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintValue;
import org.batfish.starloom.model.SymbolicConstraint.ObservationPoint;
import org.batfish.starloom.model.SymbolicConstraint.RouteField;
import org.batfish.starloom.sim.BatfishSimulationAdapter.SimulationSnapshot;
import org.batfish.starloom.sim.PolicySliceInspector;
import org.junit.Test;

/** Trigger bundling, guardrails and property-specific intent evaluation. */
public final class TriggerLocalizerTest {
  private static final Prefix P1 = Prefix.parse("192.0.2.0/24");
  private static final Prefix P2 = Prefix.parse("198.51.100.0/24");
  private static final StandardCommunity COMM_GOLD = StandardCommunity.parse("65001:100");

  @Test
  public void testTriggerLocalizerGuardrailBundlingAndNegatedPredicates() throws IOException {
    // r2 shares a single prefix-list SHARED across P1 (permitted) and P2 (missing), exporting to
    // r1.
    String r2 =
        "interface GigabitEthernet0/0\n ip address 10.0.12.2 255.255.255.252\n!\n"
            + "interface Loopback0\n ip address 192.0.2.1 255.255.255.0\n!\n"
            + "interface Loopback1\n ip address 198.51.100.1 255.255.255.0\n!\n"
            + "ip prefix-list SHARED permit 192.0.2.0/24\n"
            + "route-map OUT permit 10\n match ip address prefix-list SHARED\n!\n"
            + "router bgp 200\n bgp router-id 2.2.2.2\n"
            + " network 192.0.2.0 mask 255.255.255.0\n"
            + " network 198.51.100.0 mask 255.255.255.0\n"
            + " neighbor 10.0.12.1 remote-as 100\n neighbor 10.0.12.1 route-map OUT out\n!\n";

    SimulationSnapshot snap = versioned(EBGP_RECEIVER, r2);
    PolicySliceInspector inspector = new PolicySliceInspector(snap);

    SpecPredicate p1Intact =
        new SpecPredicate(
            SpecPredicate.Type.REACHABILITY,
            "r1",
            P1,
            null,
            null,
            SpecPredicate.SourceLabel.INTACT);
    SpecPredicate p2Violated =
        new SpecPredicate(
            SpecPredicate.Type.REACHABILITY,
            "r1",
            P2,
            null,
            null,
            SpecPredicate.SourceLabel.BROKEN_REMOVED);

    // Intact-only input yields zero triggers.
    TriggerLocalizer.LocalizationResult intactOnly =
        TriggerLocalizer.localize(snap, inspector, ImmutableList.of(p1Intact));
    assertThat(intactOnly.isAllSatisfied(), is(true));
    assertThat(intactOnly.getTriggers(), empty());

    // Combined input localizes r1 for P2 and bundles P1 as a protected guardrail via SHARED.
    TriggerLocalizer.LocalizationResult loc =
        TriggerLocalizer.localize(snap, inspector, ImmutableList.of(p1Intact, p2Violated));
    assertThat(loc.getIntactSpecs(), contains(p1Intact));
    assertThat(loc.getViolatedSpecs(), contains(p2Violated));
    assertThat(loc.getTriggers().size(), equalTo(1));

    TriggerLocalizer.DeviceTrigger trigger = loc.getTriggers().get(0);
    assertThat(trigger.getDevice(), equalTo("r1"));
    assertThat(trigger.getRepairPrefixes(), contains(P2));
    assertThat(trigger.getProtectedPrefixes(), hasItem(P1));
    assertThat(trigger.getLocalGoals(), is(not(empty())));
  }

  @Test
  public void testPropertyAgnosticIntentsAndIsolationNegatedLoadBalancingConsistency()
      throws IOException {
    // r1 has eBGP route for P1 (AD 20, no gold community), no route for P2, and static route for
    // P2 in VRF BLUE (AD 1, tag 42).
    String r1 =
        "ip vrf BLUE\n rd 100:1\n!\n"
            + "interface GigabitEthernet0/0\n ip address 10.0.12.1 255.255.255.252\n!\n"
            + "interface Loopback10\n ip vrf forwarding BLUE\n"
            + " ip address 10.99.0.1 255.255.255.0\n!\n"
            + "ip route vrf BLUE 198.51.100.0 255.255.255.0 Null0 tag 42\n"
            + "router bgp 100\n bgp router-id 1.1.1.1\n neighbor 10.0.12.2 remote-as 200\n!\n";
    String r2 =
        "interface GigabitEthernet0/0\n ip address 10.0.12.2 255.255.255.252\n!\n"
            + "interface Loopback0\n ip address 192.0.2.1 255.255.255.0\n!\n"
            + "router bgp 200\n bgp router-id 2.2.2.2\n"
            + " network 192.0.2.0 mask 255.255.255.0\n neighbor 10.0.12.1 remote-as 100\n!\n";

    SimulationSnapshot snap = versioned(r1, r2);
    PolicySliceInspector inspector = new PolicySliceInspector(snap);
    ConstraintEvaluator eval = new ConstraintEvaluator(snap);

    // 1. Control-plane intents across multiple VRFs (beyond Cornetto's 4 forwarding predicates).
    NetworkIntent wantGoldCommunity =
        NetworkIntent.ofConstraints(
            "bgp_gold_p1",
            "bgp_policy",
            "r1",
            PrefixTarget.of(P1),
            ImmutableList.of(
                new SymbolicConstraint(
                    ObservationPoint.bestRoute("r1", PrefixTarget.of(P1), RouteField.COMMUNITIES),
                    ConstraintOp.CONTAINS,
                    ConstraintValue.ofCommunity(COMM_GOLD))));
    NetworkIntent blueStaticTagIntact =
        NetworkIntent.ofConstraints(
            "blue_static_tag",
            "static_policy",
            "r1",
            "BLUE",
            PrefixTarget.of(P2),
            ImmutableList.of(
                new SymbolicConstraint(
                    ObservationPoint.bestRoute(
                        "BLUE", "r1", PrefixTarget.of(P2), RouteField.ADMIN_DISTANCE),
                    ConstraintOp.EQ,
                    ConstraintValue.ofLong(1L)),
                new SymbolicConstraint(
                    ObservationPoint.bestRoute("BLUE", "r1", PrefixTarget.of(P2), RouteField.TAG),
                    ConstraintOp.EQ,
                    ConstraintValue.ofLong(42L))));

    // 2. ISOLATION (satisfied on P2 in default VRF) & negated LOAD_BALANCING (satisfied when P2 is
    // absent) must BOTH evaluate to true without goal contradiction.
    NetworkIntent isolationP2 =
        NetworkIntent.fromSpecPredicate(
            new SpecPredicate(
                SpecPredicate.Type.ISOLATION,
                "r1",
                P2,
                null,
                null,
                SpecPredicate.SourceLabel.INTACT));
    NetworkIntent negatedLbP2 =
        NetworkIntent.fromSpecPredicate(
            new SpecPredicate(
                SpecPredicate.Type.LOAD_BALANCING,
                "r1",
                P2,
                null,
                2,
                SpecPredicate.SourceLabel.BROKEN_ADDED));

    assertThat(eval.evaluateIntent(wantGoldCommunity), is(false));
    assertThat(eval.evaluateIntent(blueStaticTagIntact), is(true));
    assertThat(eval.evaluateIntent(isolationP2), is(true));
    assertThat(eval.evaluateIntent(negatedLbP2), is(true));

    TriggerLocalizer.LocalizationResult loc =
        TriggerLocalizer.localizeIntents(
            snap,
            inspector,
            ImmutableList.of(wantGoldCommunity, blueStaticTagIntact, isolationP2, negatedLbP2));
    assertThat(loc.getViolatedIntents(), contains(wantGoldCommunity));
    assertThat(loc.getIntactIntents().size(), equalTo(3));
    assertThat(loc.getTriggers().size(), equalTo(1));
    assertThat(loc.getTriggers().get(0).getVrf(), equalTo("default"));
    assertThat(loc.getTriggers().get(0).getRepairPrefixes(), contains(P1));
  }
}
