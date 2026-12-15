package org.batfish.starloom.refine;

import static org.batfish.starloom.fixtures.BgpFixtures.ONE;
import static org.batfish.starloom.fixtures.BgpFixtures.P;
import static org.batfish.starloom.fixtures.BgpFixtures.Q;
import static org.batfish.starloom.fixtures.BgpFixtures.VRF;
import static org.batfish.starloom.model.SymbolicConstraint.ConstraintValue.relativeRef;
import static org.batfish.starloom.model.SymbolicConstraint.ObservationPoint.bestRoute;

import com.google.common.collect.ImmutableMap;
import com.google.common.collect.ImmutableSet;
import java.util.Map;
import java.util.Set;
import org.batfish.starloom.model.DeviceContract;
import org.batfish.starloom.model.SymbolicConstraint;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintOp;
import org.batfish.starloom.model.SymbolicConstraint.RouteField;

/** Contract builders and entailment checks for the refinement tests. */
final class ContractFixtures {
  static DeviceContract contract(
      String name, Set<SymbolicConstraint> assumes, SymbolicConstraint... guarantees) {
    return new DeviceContract(
        name,
        VRF,
        ImmutableSet.of(P, Q),
        ImmutableSet.of(),
        ImmutableSet.of(),
        assumes,
        ImmutableSet.copyOf(guarantees));
  }

  static Map<String, DeviceContract> contracts(DeviceContract... parts) {
    ImmutableMap.Builder<String, DeviceContract> result = ImmutableMap.builder();
    for (DeviceContract part : parts) {
      result.put(part.getContractKey(), part);
    }
    return result.build();
  }

  static SymbolicConstraint relation(
      String left, RouteField field, ConstraintOp op, String right, long offset) {
    return new SymbolicConstraint(
        bestRoute(left, ONE, field), op, relativeRef(bestRoute(right, ONE, field), offset));
  }

  static boolean discharged(DeviceContract... parts) {
    return DifferenceLogicProver.verifyCompositionalDischarge(contracts(parts)).isEmpty();
  }

  private ContractFixtures() {}
}
