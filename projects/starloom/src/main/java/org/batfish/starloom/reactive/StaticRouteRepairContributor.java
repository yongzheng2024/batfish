package org.batfish.starloom.reactive;

import com.google.common.collect.ImmutableList;
import java.util.LinkedHashMap;
import java.util.Map;
import javax.annotation.Nonnull;
import org.batfish.datamodel.Configuration;
import org.batfish.datamodel.Ip;
import org.batfish.datamodel.Prefix;
import org.batfish.datamodel.StaticRoute;
import org.batfish.datamodel.Vrf;
import org.batfish.starloom.model.ReactiveMessage.Option;
import org.batfish.starloom.model.ReactiveMessage.ReactiveQuery;
import org.batfish.starloom.model.StarLoomEdit;
import org.batfish.starloom.model.SymbolicConstraint;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintOp;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintValue;
import org.batfish.starloom.model.SymbolicConstraint.RouteField;

/**
 * Pluggable {@code STATIC} route slice contributor handling deletion of unwanted or shadowing
 * static routes across any VRF. (Candidate static route creation is probed via {@code OFFER} in
 * {@link MissingChannelRepairContributor}.)
 */
public final class StaticRouteRepairContributor implements ReactiveRepairContributor {

  @Override
  @Nonnull
  public String getName() {
    return "static";
  }

  @Override
  public void contributeRequest(
      @Nonnull ReactiveQuery query,
      @Nonnull SymbolicConstraint goal,
      @Nonnull Prefix memberPrefix,
      @Nonnull ReactiveContext ctx,
      @Nonnull ReactiveMessenger messenger,
      @Nonnull Map<String, Option> outOptions) {
    RouteField field = goal.getLhs().getField();
    boolean wantBlock =
        (field == RouteField.PRESENT && isBooleanFalse(goal.getOp(), goal.getRhs()))
            || (field == RouteField.WAYPOINT_ALL_PATHS
                && isBooleanFalse(goal.getOp(), goal.getRhs()));
    if (!wantBlock) {
      return;
    }

    String device = goal.getLhs().getDevice();
    String vrfName = goal.getLhs().getVrf();
    Configuration cfg = ctx.getSnapshot().getConfigurations().get(device);
    if (cfg == null) {
      return;
    }
    Vrf vrf = cfg.getVrfs().get(vrfName);
    if (vrf == null) {
      return;
    }
    for (StaticRoute sr : vrf.getStaticRoutes()) {
      if (!memberPrefix.equals(sr.getNetwork())) {
        continue;
      }
      Map<String, String> params = new LinkedHashMap<>();
      params.put("vrf", vrfName);
      params.put("prefix", memberPrefix.toString());
      if (sr.getNextHopIp() != null && !Ip.AUTO.equals(sr.getNextHopIp())) {
        params.put("nextHopIp", sr.getNextHopIp().toString());
      }
      if (sr.getNextHopInterface() != null) {
        params.put("nextHopInterface", sr.getNextHopInterface());
      }
      params.put("admin", Integer.toString(sr.getAdministrativeCost()));
      StarLoomEdit del =
          new StarLoomEdit(
              StarLoomEdit.Kind.DELETE_STATIC_ROUTE,
              device,
              memberPrefix.toString(),
              params,
              "delete static route " + memberPrefix + " in VRF " + vrfName + " on " + device);
      String staticObj = ReactiveContext.objectId(device, "static", vrfName);
      ctx.recordOption(
          outOptions,
          new Option(
              ctx.nextTrialId("del_static"),
              ImmutableList.of(),
              ImmutableList.of(goal),
              ImmutableList.of(del),
              ImmutableList.of(staticObj),
              ImmutableList.of(staticObj),
              ImmutableList.of()));
    }
  }

  private static boolean isBooleanFalse(ConstraintOp op, ConstraintValue rhs) {
    return rhs.getKind() == ConstraintValue.Kind.BOOLEAN
        && ((op == ConstraintOp.EQ && Boolean.FALSE.equals(rhs.getBoolValue()))
            || (op == ConstraintOp.NE && Boolean.TRUE.equals(rhs.getBoolValue())));
  }
}
