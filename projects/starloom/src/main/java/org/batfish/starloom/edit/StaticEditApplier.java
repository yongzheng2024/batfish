package org.batfish.starloom.edit;

import static com.google.common.base.Preconditions.checkArgument;

import java.util.Map;
import java.util.SortedMap;
import java.util.SortedSet;
import java.util.TreeSet;
import javax.annotation.Nonnull;
import org.batfish.datamodel.Configuration;
import org.batfish.datamodel.Ip;
import org.batfish.datamodel.Prefix;
import org.batfish.datamodel.StaticRoute;
import org.batfish.datamodel.Topology;
import org.batfish.datamodel.Vrf;
import org.batfish.datamodel.route.nh.NextHopDiscard;
import org.batfish.starloom.model.StarLoomEdit;

/**
 * {@link EditApplier} for {@link StarLoomEdit.Domain#STATIC}: adding and deleting VRF static routes
 * (next-hop IP, next-hop interface, or discard/null route).
 */
public final class StaticEditApplier implements EditApplier {

  @Override
  @Nonnull
  public StarLoomEdit.Domain getDomain() {
    return StarLoomEdit.Domain.STATIC;
  }

  @Override
  public boolean supports(@Nonnull StarLoomEdit.Kind kind) {
    return kind.getDomain() == StarLoomEdit.Domain.STATIC;
  }

  @Override
  public void apply(
      @Nonnull SortedMap<String, Configuration> configs,
      @Nonnull Topology layer3Topology,
      @Nonnull StarLoomEdit edit) {
    Configuration config = configs.get(edit.getDevice());
    checkArgument(config != null, "Unknown device: %s", edit.getDevice());
    Map<String, String> p = edit.getParams();
    String explicitVrf = p.get("vrf");
    Vrf vrf =
        explicitVrf == null || explicitVrf.trim().isEmpty()
            ? config.getDefaultVrf()
            : config.getVrfs().get(explicitVrf);
    checkArgument(
        vrf != null,
        "VRF %s not found on %s",
        explicitVrf == null ? "default" : explicitVrf,
        edit.getDevice());

    SortedSet<StaticRoute> routes = new TreeSet<>(vrf.getStaticRoutes());
    Prefix prefix = Prefix.parse(p.get("prefix"));
    switch (edit.getKind()) {
      case ADD_STATIC_ROUTE:
        routes.add(buildStaticRoute(prefix, p));
        vrf.setStaticRoutes(routes);
        break;
      case DELETE_STATIC_ROUTE:
        String nextHopIpStr = p.get("nextHopIp");
        String nextHopIface = p.get("nextHopInterface");
        String adminStr = p.get("admin");
        Integer adminFilter =
            adminStr == null || adminStr.trim().isEmpty()
                ? null
                : Integer.parseInt(adminStr.trim());
        routes.removeIf(
            r -> {
              if (!r.getNetwork().equals(prefix)) {
                return false;
              }
              if (nextHopIpStr != null
                  && !nextHopIpStr.isEmpty()
                  && !Ip.parse(nextHopIpStr).equals(r.getNextHopIp())) {
                return false;
              }
              if (nextHopIface != null
                  && !nextHopIface.isEmpty()
                  && !nextHopIface.equals(r.getNextHopInterface())) {
                return false;
              }
              if (adminFilter != null && r.getAdministrativeCost() != adminFilter) {
                return false;
              }
              return true;
            });
        vrf.setStaticRoutes(routes);
        break;
      default:
        throw new IllegalArgumentException("Unsupported static edit kind: " + edit.getKind());
    }
  }

  private static StaticRoute buildStaticRoute(Prefix prefix, Map<String, String> p) {
    int admin = Integer.parseInt(p.getOrDefault("admin", "1"));
    StaticRoute.Builder builder =
        StaticRoute.builder().setNetwork(prefix).setAdministrativeCost(admin);
    boolean discard = Boolean.parseBoolean(p.getOrDefault("discard", "false"));
    String nextHopIp = p.get("nextHopIp");
    String nextHopIface = p.get("nextHopInterface");
    if (discard) {
      builder.setNextHop(NextHopDiscard.instance());
    } else {
      checkArgument(
          (nextHopIp != null && !nextHopIp.isEmpty())
              || (nextHopIface != null && !nextHopIface.isEmpty()),
          "Static route for %s requires nextHopIp, nextHopInterface, or discard=true",
          prefix);
      if (nextHopIp != null && !nextHopIp.isEmpty()) {
        builder.setNextHopIp(Ip.parse(nextHopIp));
      }
      if (nextHopIface != null && !nextHopIface.isEmpty()) {
        builder.setNextHopInterface(nextHopIface);
      }
    }
    return builder.build();
  }
}
