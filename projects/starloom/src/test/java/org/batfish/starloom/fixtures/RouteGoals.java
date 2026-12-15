package org.batfish.starloom.fixtures;

import static org.batfish.starloom.fixtures.BgpFixtures.G0;
import static org.batfish.starloom.fixtures.BgpFixtures.ONE;
import static org.batfish.starloom.fixtures.BgpFixtures.P;
import static org.batfish.starloom.fixtures.BgpFixtures.VRF;
import static org.batfish.starloom.model.SymbolicConstraint.ConstraintOp.EQ;
import static org.batfish.starloom.model.SymbolicConstraint.ConstraintValue.ofBool;
import static org.batfish.starloom.model.SymbolicConstraint.ConstraintValue.ofLong;
import static org.batfish.starloom.model.SymbolicConstraint.ObservationPoint.bestRoute;
import static org.batfish.starloom.model.SymbolicConstraint.ObservationPoint.forwarding;
import static org.batfish.starloom.model.SymbolicConstraint.RouteField.PRESENT;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableMap;
import java.util.Map;
import org.batfish.datamodel.Prefix;
import org.batfish.starloom.model.DeviceContract;
import org.batfish.starloom.model.NetworkIntent;
import org.batfish.starloom.model.PrefixTarget;
import org.batfish.starloom.model.StarLoomEdit;
import org.batfish.starloom.model.StarLoomEdit.Kind;
import org.batfish.starloom.model.SymbolicConstraint;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintOp;
import org.batfish.starloom.model.SymbolicConstraint.ObservationPoint;
import org.batfish.starloom.model.SymbolicConstraint.RouteField;
import org.batfish.starloom.sym.SymbolicRepairPlan;

/** Constraints and edits for the BGP differential topologies. */
public final class RouteGoals {
  public static StarLoomEdit edit(
      Kind kind, String owner, String object, Map<String, String> params) {
    return new StarLoomEdit(kind, owner, object, params, kind + " " + object + " " + params);
  }

  public static SymbolicConstraint present(String device, Prefix p) {
    return new SymbolicConstraint(bestRoute(device, PrefixTarget.of(p), PRESENT), EQ, ofBool(true));
  }

  public static SymbolicConstraint num(String device, RouteField field, ConstraintOp op, long n) {
    return new SymbolicConstraint(bestRoute(device, ONE, field), op, ofLong(n));
  }

  public static NetworkIntent intent(SymbolicConstraint... goals) {
    ObservationPoint point = goals[0].getLhs();
    return NetworkIntent.ofConstraints(
        goals[0].canonicalKey(),
        "audit",
        point.getDevice(),
        point.getVrf(),
        point.getTarget(),
        ImmutableList.copyOf(goals));
  }

  public static StarLoomEdit flipInbound() {
    return edit(Kind.FLIP_RM_CLAUSE, "r1", "INBOUND", ImmutableMap.of("seq", "10"));
  }

  public static SymbolicConstraint reach() {
    return new SymbolicConstraint(forwarding("r1", ONE, PRESENT), EQ, ofBool(true));
  }

  public static String node(String name) {
    return SymbolicRepairPlan.nodeKey(name, VRF, P);
  }

  public static String key(String name) {
    return DeviceContract.contractKey(name, VRF);
  }

  public static SymbolicConstraint ecmp() {
    return new SymbolicConstraint(forwarding("r1", ONE, RouteField.NEXT_HOP_COUNT), EQ, ofLong(2));
  }

  public static SymbolicConstraint waypoint() {
    return new SymbolicConstraint(
        ObservationPoint.forwardingScoped("r1", ONE, RouteField.WAYPOINT_ALL_PATHS, "r2"),
        EQ,
        ofBool(true));
  }

  public static StarLoomEdit unpassive() {
    return edit(Kind.SET_OSPF_PASSIVE, "r1", G0, ImmutableMap.of("passive", "false"));
  }

  public static SymbolicConstraint absent() {
    return new SymbolicConstraint(bestRoute("r1", ONE, PRESENT), EQ, ofBool(false));
  }

  private RouteGoals() {}
}
