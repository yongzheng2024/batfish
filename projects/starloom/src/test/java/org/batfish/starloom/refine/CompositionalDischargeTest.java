package org.batfish.starloom.refine;

import static org.hamcrest.MatcherAssert.assertThat;
import static org.hamcrest.Matchers.empty;
import static org.hamcrest.Matchers.is;
import static org.hamcrest.Matchers.not;

import com.google.common.collect.ImmutableMap;
import com.google.common.collect.ImmutableSet;
import java.util.List;
import org.batfish.datamodel.Configuration;
import org.batfish.datamodel.Prefix;
import org.batfish.starloom.model.DeviceContract;
import org.batfish.starloom.model.PrefixTarget;
import org.batfish.starloom.model.SymbolicConstraint;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintOp;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintValue;
import org.batfish.starloom.model.SymbolicConstraint.ObservationPoint;
import org.batfish.starloom.model.SymbolicConstraint.RouteField;
import org.batfish.starloom.reactive.ContractSynthesizer;
import org.junit.Test;

/** Logical entailment of consumer assumptions by upstream guarantees. */
public final class CompositionalDischargeTest {
  private static final String VRF = Configuration.DEFAULT_VRF_NAME;
  private static final Prefix P1 = Prefix.parse("192.0.2.0/24");

  @Test
  public void testCompositionalDischargeProverEnforcesTrueLogicalEntailment() {
    ObservationPoint r0As =
        ObservationPoint.bestRoute(VRF, "r0", PrefixTarget.of(P1), RouteField.AS_PATH_LEN);
    ObservationPoint r1As =
        ObservationPoint.bestRoute(VRF, "r1", PrefixTarget.of(P1), RouteField.AS_PATH_LEN);
    ObservationPoint r2As =
        ObservationPoint.bestRoute(VRF, "r2", PrefixTarget.of(P1), RouteField.AS_PATH_LEN);
    SymbolicConstraint r3Assume =
        new SymbolicConstraint(r2As, ConstraintOp.EQ, ConstraintValue.relativeRef(r1As, -1L));

    // Case 1: Loose intervals r1 <= 3 and r2 >= 1 do NOT entail r2 == r1 - 1.
    DeviceContract r1Loose =
        new DeviceContract(
            "r1",
            VRF,
            ImmutableSet.of(P1),
            ImmutableSet.of(),
            ImmutableSet.of(),
            ImmutableSet.of(),
            ImmutableSet.of(
                new SymbolicConstraint(r1As, ConstraintOp.LE, ConstraintValue.ofLong(3L))));
    DeviceContract r2Loose =
        new DeviceContract(
            "r2",
            VRF,
            ImmutableSet.of(P1),
            ImmutableSet.of(),
            ImmutableSet.of(),
            ImmutableSet.of(),
            ImmutableSet.of(
                new SymbolicConstraint(r2As, ConstraintOp.GE, ConstraintValue.ofLong(1L))));
    DeviceContract r3 =
        new DeviceContract(
            "r3",
            VRF,
            ImmutableSet.of(P1),
            ImmutableSet.of(),
            ImmutableSet.of(),
            ImmutableSet.of(r3Assume),
            ImmutableSet.of());
    List<String> looseErrors =
        ContractSynthesizer.verifyCompositionalDischarge(
            ImmutableMap.of("r1|default", r1Loose, "r2|default", r2Loose, "r3|default", r3));
    assertThat(
        "Loose intervals must NOT pass compositional discharge for equality",
        looseErrors,
        is(not(empty())));

    // Case 2: Multi-hop transfer chain r0 == 1, r1 == r0 + 1, r2 == 1 MUST entail r2 == r1 - 1!
    DeviceContract r0Exact =
        new DeviceContract(
            "r0",
            VRF,
            ImmutableSet.of(P1),
            ImmutableSet.of(),
            ImmutableSet.of(),
            ImmutableSet.of(),
            ImmutableSet.of(
                new SymbolicConstraint(r0As, ConstraintOp.EQ, ConstraintValue.ofLong(1L))));
    DeviceContract r1Transfer =
        new DeviceContract(
            "r1",
            VRF,
            ImmutableSet.of(P1),
            ImmutableSet.of(),
            ImmutableSet.of(),
            ImmutableSet.of(),
            ImmutableSet.of(
                new SymbolicConstraint(
                    r1As, ConstraintOp.EQ, ConstraintValue.relativeRef(r0As, 1L))));
    DeviceContract r2Exact =
        new DeviceContract(
            "r2",
            VRF,
            ImmutableSet.of(P1),
            ImmutableSet.of(),
            ImmutableSet.of(),
            ImmutableSet.of(),
            ImmutableSet.of(
                new SymbolicConstraint(r2As, ConstraintOp.EQ, ConstraintValue.ofLong(1L))));
    List<String> chainErrors =
        ContractSynthesizer.verifyCompositionalDischarge(
            ImmutableMap.of(
                "r0|default",
                r0Exact,
                "r1|default",
                r1Transfer,
                "r2|default",
                r2Exact,
                "r3|default",
                r3));
    assertThat(
        "Exact multi-hop transfer chain must satisfy compositional discharge",
        chainErrors,
        is(empty()));

    // Case 3: Pure symbolic diamond WITHOUT constant pinning on r2:
    // G_r1: r1 = r2 + 1, G_r2: r2.PRESENT = true (no constant!) MUST entail A_r3: r2 = r1 - 1
    // universally for ALL symbolic k!
    DeviceContract r1SymDiamond =
        new DeviceContract(
            "r1",
            VRF,
            ImmutableSet.of(P1),
            ImmutableSet.of(),
            ImmutableSet.of(),
            ImmutableSet.of(
                new SymbolicConstraint(
                    ObservationPoint.bestRoute(VRF, "r2", PrefixTarget.of(P1), RouteField.PRESENT),
                    ConstraintOp.EQ,
                    ConstraintValue.ofBool(true))),
            ImmutableSet.of(
                new SymbolicConstraint(
                    r1As, ConstraintOp.EQ, ConstraintValue.relativeRef(r2As, 1L))));
    DeviceContract r2FreeRoot =
        new DeviceContract(
            "r2",
            VRF,
            ImmutableSet.of(P1),
            ImmutableSet.of(),
            ImmutableSet.of(),
            ImmutableSet.of(),
            ImmutableSet.of(
                new SymbolicConstraint(
                    ObservationPoint.bestRoute(VRF, "r2", PrefixTarget.of(P1), RouteField.PRESENT),
                    ConstraintOp.EQ,
                    ConstraintValue.ofBool(true))));
    assertThat(
        "Symbolic diamond G_r1: r1=r2+1 must discharge A_r3: r2=r1-1 without pinning r2",
        ContractSynthesizer.verifyCompositionalDischarge(
            ImmutableMap.of(
                "r1|default", r1SymDiamond, "r2|default", r2FreeRoot, "r3|default", r3)),
        is(empty()));

    // Case 4: Multi-point tightening of shared symbolic k:
    // G_r2: r2 >= 1, G_r1: r1 = r2 + 1 /\ r1 <= 4 => r2 in [1, 3], r1 in [2, 4] (NOT pinned!).
    DeviceContract r2Lower =
        new DeviceContract(
            "r2",
            VRF,
            ImmutableSet.of(P1),
            ImmutableSet.of(),
            ImmutableSet.of(),
            ImmutableSet.of(),
            ImmutableSet.of(
                new SymbolicConstraint(r2As, ConstraintOp.GE, ConstraintValue.ofLong(1L))));
    DeviceContract r1Upper =
        new DeviceContract(
            "r1",
            VRF,
            ImmutableSet.of(P1),
            ImmutableSet.of(),
            ImmutableSet.of(),
            ImmutableSet.of(),
            ImmutableSet.of(
                new SymbolicConstraint(
                    r1As, ConstraintOp.EQ, ConstraintValue.relativeRef(r2As, 1L)),
                new SymbolicConstraint(r1As, ConstraintOp.LE, ConstraintValue.ofLong(4L))));
    DeviceContract r3TightBounds =
        new DeviceContract(
            "r3",
            VRF,
            ImmutableSet.of(P1),
            ImmutableSet.of(),
            ImmutableSet.of(),
            ImmutableSet.of(
                r3Assume,
                new SymbolicConstraint(r2As, ConstraintOp.LE, ConstraintValue.ofLong(3L)),
                new SymbolicConstraint(r1As, ConstraintOp.GE, ConstraintValue.ofLong(2L))),
            ImmutableSet.of());
    assertThat(
        "Multi-point tightening of shared symbolic k must entail tight interval bounds",
        ContractSynthesizer.verifyCompositionalDischarge(
            ImmutableMap.of(
                "r1|default", r1Upper, "r2|default", r2Lower, "r3|default", r3TightBounds)),
        is(empty()));
    DeviceContract r3OverPinned =
        new DeviceContract(
            "r3",
            VRF,
            ImmutableSet.of(P1),
            ImmutableSet.of(),
            ImmutableSet.of(),
            ImmutableSet.of(
                new SymbolicConstraint(r2As, ConstraintOp.EQ, ConstraintValue.ofLong(1L))),
            ImmutableSet.of());
    assertThat(
        "Interval k in [1, 3] must NOT falsely entail pinned constant r2 == 1",
        ContractSynthesizer.verifyCompositionalDischarge(
            ImmutableMap.of(
                "r1|default", r1Upper, "r2|default", r2Lower, "r3|default", r3OverPinned)),
        is(not(empty())));

    // Case 5: Anti-circularity: consumer r3's own guarantees must NEVER discharge A_r3.
    ObservationPoint r3As =
        ObservationPoint.bestRoute(VRF, "r3", PrefixTarget.of(P1), RouteField.AS_PATH_LEN);
    DeviceContract r3SelfJustify =
        new DeviceContract(
            "r3",
            VRF,
            ImmutableSet.of(P1),
            ImmutableSet.of(),
            ImmutableSet.of(),
            ImmutableSet.of(r3Assume),
            ImmutableSet.of(
                new SymbolicConstraint(
                    r3As, ConstraintOp.EQ, ConstraintValue.relativeRef(r1As, 1L)),
                new SymbolicConstraint(
                    r3As, ConstraintOp.EQ, ConstraintValue.relativeRef(r2As, 2L))));
    DeviceContract r1Empty =
        new DeviceContract(
            "r1",
            VRF,
            ImmutableSet.of(P1),
            ImmutableSet.of(),
            ImmutableSet.of(),
            ImmutableSet.of(),
            ImmutableSet.of(
                new SymbolicConstraint(
                    ObservationPoint.bestRoute(VRF, "r1", PrefixTarget.of(P1), RouteField.PRESENT),
                    ConstraintOp.EQ,
                    ConstraintValue.ofBool(true))));
    assertThat(
        "Consumer r3's own guarantees must never circularly discharge A_r3",
        ContractSynthesizer.verifyCompositionalDischarge(
            ImmutableMap.of(
                "r1|default", r1Empty, "r2|default", r2FreeRoot, "r3|default", r3SelfJustify)),
        is(not(empty())));

    // Case 6: Difference Logic inequality transfer chain (NOT just EQ!):
    // G_r2: r2 <= r0 + 1, G_r1: r1 <= r2 + 2 => A_r3: r1 <= r0 + 3 for ALL r0 (rejects <= r0 + 2).
    DeviceContract r2Ineq =
        new DeviceContract(
            "r2",
            VRF,
            ImmutableSet.of(P1),
            ImmutableSet.of(),
            ImmutableSet.of(),
            ImmutableSet.of(),
            ImmutableSet.of(
                new SymbolicConstraint(
                    r2As, ConstraintOp.LE, ConstraintValue.relativeRef(r0As, 1L))));
    DeviceContract r1Ineq =
        new DeviceContract(
            "r1",
            VRF,
            ImmutableSet.of(P1),
            ImmutableSet.of(),
            ImmutableSet.of(),
            ImmutableSet.of(),
            ImmutableSet.of(
                new SymbolicConstraint(
                    r1As, ConstraintOp.LE, ConstraintValue.relativeRef(r2As, 2L))));
    DeviceContract r0PresentOnly =
        new DeviceContract(
            "r0",
            VRF,
            ImmutableSet.of(P1),
            ImmutableSet.of(),
            ImmutableSet.of(),
            ImmutableSet.of(),
            ImmutableSet.of(
                new SymbolicConstraint(
                    ObservationPoint.bestRoute(VRF, "r0", PrefixTarget.of(P1), RouteField.PRESENT),
                    ConstraintOp.EQ,
                    ConstraintValue.ofBool(true))));
    DeviceContract r3IneqValid =
        new DeviceContract(
            "r3",
            VRF,
            ImmutableSet.of(P1),
            ImmutableSet.of(),
            ImmutableSet.of(),
            ImmutableSet.of(
                new SymbolicConstraint(
                    r1As, ConstraintOp.LE, ConstraintValue.relativeRef(r0As, 3L))),
            ImmutableSet.of());
    assertThat(
        "Difference Logic must prove transitive inequality chain r1 <= r0 + 3 for all r0",
        ContractSynthesizer.verifyCompositionalDischarge(
            ImmutableMap.of(
                "r0|default",
                r0PresentOnly,
                "r1|default",
                r1Ineq,
                "r2|default",
                r2Ineq,
                "r3|default",
                r3IneqValid)),
        is(empty()));
    DeviceContract r3IneqTooTight =
        new DeviceContract(
            "r3",
            VRF,
            ImmutableSet.of(P1),
            ImmutableSet.of(),
            ImmutableSet.of(),
            ImmutableSet.of(
                new SymbolicConstraint(
                    r1As, ConstraintOp.LE, ConstraintValue.relativeRef(r0As, 2L))),
            ImmutableSet.of());
    assertThat(
        "Difference Logic must reject unentailed tighter inequality r1 <= r0 + 2",
        ContractSynthesizer.verifyCompositionalDischarge(
            ImmutableMap.of(
                "r0|default",
                r0PresentOnly,
                "r1|default",
                r1Ineq,
                "r2|default",
                r2Ineq,
                "r3|default",
                r3IneqTooTight)),
        is(not(empty())));

    // Case 7: Negative-cycle contradiction detection: r1 <= 1 /\ r1 >= 2 must be rejected.
    DeviceContract r1Contradiction =
        new DeviceContract(
            "r1",
            VRF,
            ImmutableSet.of(P1),
            ImmutableSet.of(),
            ImmutableSet.of(),
            ImmutableSet.of(),
            ImmutableSet.of(
                new SymbolicConstraint(r1As, ConstraintOp.LE, ConstraintValue.ofLong(1L)),
                new SymbolicConstraint(r1As, ConstraintOp.GE, ConstraintValue.ofLong(2L))));
    assertThat(
        "Contradictory numeric guarantees (negative difference cycle) must fail discharge",
        ContractSynthesizer.verifyCompositionalDischarge(
            ImmutableMap.of("r1|default", r1Contradiction)),
        is(not(empty())));
  }
}
