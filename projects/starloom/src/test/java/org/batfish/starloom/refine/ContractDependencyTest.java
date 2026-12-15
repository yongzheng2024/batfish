package org.batfish.starloom.refine;

import static org.batfish.starloom.fixtures.IosFixtures.routers;
import static org.batfish.starloom.fixtures.SearchFixtures.BLUE;
import static org.batfish.starloom.fixtures.SearchFixtures.DEFAULT;
import static org.batfish.starloom.fixtures.SearchFixtures.ORIGIN;
import static org.batfish.starloom.fixtures.SearchFixtures.P;
import static org.batfish.starloom.fixtures.SearchFixtures.Q;
import static org.batfish.starloom.fixtures.SearchFixtures.T;
import static org.batfish.starloom.fixtures.SearchFixtures.U;
import static org.batfish.starloom.fixtures.SearchFixtures.option;
import static org.batfish.starloom.fixtures.SearchFixtures.present;
import static org.batfish.starloom.fixtures.SearchFixtures.spec;
import static org.batfish.starloom.fixtures.SearchFixtures.synth;
import static org.hamcrest.Matchers.containsString;
import static org.hamcrest.Matchers.empty;
import static org.hamcrest.Matchers.is;
import static org.hamcrest.Matchers.not;
import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertThat;
import static org.junit.Assert.assertTrue;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableMap;
import com.google.common.collect.ImmutableSet;
import java.io.IOException;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;
import org.batfish.datamodel.Configuration;
import org.batfish.datamodel.Prefix;
import org.batfish.starloom.model.DeviceContract;
import org.batfish.starloom.model.NetworkIntent;
import org.batfish.starloom.model.PrefixTarget;
import org.batfish.starloom.model.ReactiveMessage.Option;
import org.batfish.starloom.model.SpecPredicate;
import org.batfish.starloom.model.SymbolicConstraint;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintOp;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintValue;
import org.batfish.starloom.model.SymbolicConstraint.ObservationPoint;
import org.batfish.starloom.model.SymbolicConstraint.RouteField;
import org.batfish.starloom.reactive.ConstraintEvaluator;
import org.batfish.starloom.reactive.ContractSynthesizer;
import org.batfish.starloom.reactive.ContractSynthesizer.SynthesisResult;
import org.batfish.starloom.sim.BatfishSimulationAdapter.SimulationSnapshot;
import org.junit.Test;

/** Acyclic dependencies and witness obligations across prefixes and VRFs. */
public final class ContractDependencyTest {
  private static final Prefix P1 = Prefix.parse("192.0.2.0/24");

  private static DeviceContract contract(
      String device,
      String vrf,
      Set<SymbolicConstraint> assumes,
      Set<SymbolicConstraint> guarantees) {
    return new DeviceContract(
        device,
        vrf,
        ImmutableSet.of(P),
        ImmutableSet.of(Q),
        ImmutableSet.of(),
        assumes,
        guarantees);
  }

  private static List<String> cycles(DeviceContract... contracts) {
    Map<String, DeviceContract> byKey = new LinkedHashMap<>();
    for (DeviceContract c : contracts) {
      byKey.put(c.getContractKey(), c);
    }
    return ContractSynthesizer.verifyDependencyGraphAcyclic(byKey);
  }

  private static SymbolicConstraint relation(
      String left, Prefix p, String right, Prefix q, RouteField field, long offset) {
    return new SymbolicConstraint(
        ObservationPoint.bestRoute(left, PrefixTarget.of(p), field),
        ConstraintOp.EQ,
        ConstraintValue.relativeRef(
            ObservationPoint.bestRoute(right, PrefixTarget.of(q), field), offset));
  }

  @Test
  public void testSelfJustifyingContractIsACycle() {
    SymbolicConstraint a = present("r1", P);
    assertFalse(
        "Assuming one's own guarantee has no independent provider",
        cycles(contract("r1", DEFAULT, ImmutableSet.of(a), ImmutableSet.of(a))).isEmpty());
  }

  @Test
  public void testReciprocalDependenciesAcrossVrfsOnOneDevice() {
    SymbolicConstraint blue = present("r1", BLUE, P, true);
    SymbolicConstraint base = present("r1", P);
    DeviceContract consumer = contract("r1", DEFAULT, ImmutableSet.of(blue), ImmutableSet.of(base));
    assertTrue(
        cycles(consumer, contract("r1", BLUE, ImmutableSet.of(), ImmutableSet.of(blue))).isEmpty());
    assertFalse(
        cycles(consumer, contract("r1", BLUE, ImmutableSet.of(base), ImmutableSet.of(blue)))
            .isEmpty());
  }

  @Test
  public void testCrossPrefixReferenceCycleAndAcyclicControl() {
    SymbolicConstraint a = relation("left", P, "r2", Q, RouteField.METRIC, 0);
    SymbolicConstraint b = relation("right", Q, "r1", P, RouteField.METRIC, 0);
    DeviceContract c1 = contract("r1", DEFAULT, ImmutableSet.of(a), ImmutableSet.of());
    assertTrue(cycles(c1).isEmpty());
    assertFalse(
        cycles(c1, contract("r2", DEFAULT, ImmutableSet.of(b), ImmutableSet.of())).isEmpty());
  }

  @Test
  public void testRelativeReferenceNeedsNumericProviderGuarantees() throws IOException {
    SimulationSnapshot snap = routers(ORIGIN, ORIGIN, ORIGIN);
    SymbolicConstraint eq = relation("r2", P, "r3", Q, RouteField.METRIC, 0);
    ConstraintEvaluator eval = new ConstraintEvaluator(snap);
    assertTrue(eval.evaluate(eq));
    DeviceContract consumer = contract("r1", DEFAULT, ImmutableSet.of(eq), ImmutableSet.of());
    DeviceContract r2 =
        contract("r2", DEFAULT, ImmutableSet.of(), ImmutableSet.of(present("r2", T, false)));
    DeviceContract r3 =
        contract("r3", DEFAULT, ImmutableSet.of(), ImmutableSet.of(present("r3", T, false)));
    assertFalse(
        "Facts about unrelated absent routes cannot establish the metric equality",
        ContractSynthesizer.verifyContracts(
                ImmutableMap.of("r1|default", consumer, "r2|default", r2, "r3|default", r3), eval)
            .isEmpty());
  }

  @Test
  public void testNegativeAssumptionClosureAndWitnessErrors() throws IOException {
    SimulationSnapshot snap = routers(ORIGIN, ORIGIN);
    SymbolicConstraint absent = present("r2", T, false);
    NetworkIntent isolated = spec(SpecPredicate.Type.ISOLATION, "r1", T);
    SymbolicConstraint goal = isolated.getGoalConstraints().first();
    Option trace =
        option(
            ImmutableList.of(absent, present("r2", U)),
            goal,
            ImmutableList.of(),
            ImmutableSet.of());
    SynthesisResult syn = synth(snap, isolated, ImmutableList.of(), trace);
    assertTrue(syn.getWitnessErrors().toString(), syn.isAllWitnessed());
    assertEquals(ImmutableSet.of(absent), syn.getContracts().get("r1|default").getAssumptions());
    assertTrue(syn.getContracts().get("r2|default").getGuarantees().contains(absent));
    DeviceContract bad =
        contract("r1", DEFAULT, ImmutableSet.of(absent), ImmutableSet.of(present("r1", U)));
    String errors =
        ContractSynthesizer.verifyContracts(
                ImmutableMap.of("r1|default", bad), new ConstraintEvaluator(snap))
            .toString();
    assertTrue(errors, errors.contains(absent.canonicalKey()));
    assertTrue(errors, errors.contains(present("r1", U).canonicalKey()));
  }

  @Test
  public void testUnderlayReferenceCannotJustifyItselfThroughOverlay() {
    SymbolicConstraint overlay = relation("r1", P, "r2", Q, RouteField.METRIC, 0);
    SymbolicConstraint underlay = relation("r2", Q, "r1", P, RouteField.METRIC, 0);
    DeviceContract a =
        contract(
            "r1",
            DEFAULT,
            ImmutableSet.of(present("r2", Q)),
            ImmutableSet.of(overlay, present("r1", P)));
    DeviceContract b =
        contract(
            "r2",
            DEFAULT,
            ImmutableSet.of(present("r1", P)),
            ImmutableSet.of(underlay, present("r2", Q)));
    assertFalse(
        "Both advertised metric values refer back to each other without an anchor",
        cycles(a, b).isEmpty());
  }

  @Test
  public void testCircularAssumeGuaranteeDependencyIsRejectedByDagVerifier() {
    SymbolicConstraint r2Present =
        new SymbolicConstraint(
            ObservationPoint.bestRoute("r2", PrefixTarget.of(P1), RouteField.PRESENT),
            ConstraintOp.EQ,
            ConstraintValue.ofBool(true));
    SymbolicConstraint r1Present =
        new SymbolicConstraint(
            ObservationPoint.bestRoute("r1", PrefixTarget.of(P1), RouteField.PRESENT),
            ConstraintOp.EQ,
            ConstraintValue.ofBool(true));
    DeviceContract c1 =
        new DeviceContract(
            "r1",
            Configuration.DEFAULT_VRF_NAME,
            com.google.common.collect.ImmutableSet.of(P1),
            com.google.common.collect.ImmutableSet.of(),
            com.google.common.collect.ImmutableSet.of(),
            com.google.common.collect.ImmutableSet.of(r2Present),
            com.google.common.collect.ImmutableSet.of(r1Present));
    DeviceContract c2 =
        new DeviceContract(
            "r2",
            Configuration.DEFAULT_VRF_NAME,
            com.google.common.collect.ImmutableSet.of(P1),
            com.google.common.collect.ImmutableSet.of(),
            com.google.common.collect.ImmutableSet.of(),
            com.google.common.collect.ImmutableSet.of(r1Present),
            com.google.common.collect.ImmutableSet.of(r2Present));
    java.util.Map<String, DeviceContract> cyclic = new java.util.TreeMap<>();
    cyclic.put(c1.getContractKey(), c1);
    cyclic.put(c2.getContractKey(), c2);

    List<String> cycleErrors = ContractSynthesizer.verifyDependencyGraphAcyclic(cyclic);
    assertThat("must detect r1 <-> r2 cycle", cycleErrors, is(not(empty())));
    assertThat(cycleErrors.get(0), containsString("Circular Assume-Guarantee dependency"));
  }
}
