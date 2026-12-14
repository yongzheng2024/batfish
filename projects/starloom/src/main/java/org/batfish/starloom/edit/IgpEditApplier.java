package org.batfish.starloom.edit;

import static com.google.common.base.Preconditions.checkArgument;

import java.util.Collections;
import java.util.Locale;
import java.util.Map;
import java.util.SortedMap;
import javax.annotation.Nonnull;
import javax.annotation.Nullable;
import org.batfish.datamodel.Configuration;
import org.batfish.datamodel.Interface;
import org.batfish.datamodel.NetworkConfigurations;
import org.batfish.datamodel.Topology;
import org.batfish.datamodel.isis.IsisInterfaceLevelSettings;
import org.batfish.datamodel.isis.IsisInterfaceSettings;
import org.batfish.datamodel.ospf.OspfInterfaceSettings;
import org.batfish.datamodel.ospf.OspfTopologyUtils;
import org.batfish.starloom.model.StarLoomEdit;

/**
 * {@link EditApplier} for {@link StarLoomEdit.Domain#IGP}: OSPF interface cost/passive state and
 * IS-IS level-1/level-2 interface metric updates.
 */
public final class IgpEditApplier implements EditApplier {

  @Override
  @Nonnull
  public StarLoomEdit.Domain getDomain() {
    return StarLoomEdit.Domain.IGP;
  }

  @Override
  public boolean supports(@Nonnull StarLoomEdit.Kind kind) {
    return kind.getDomain() == StarLoomEdit.Domain.IGP;
  }

  @Override
  public void apply(
      @Nonnull SortedMap<String, Configuration> configs,
      @Nonnull Topology layer3Topology,
      @Nonnull StarLoomEdit edit) {
    Configuration config = configs.get(edit.getDevice());
    checkArgument(config != null, "Unknown device: %s", edit.getDevice());
    Interface iface = config.getAllInterfaces().get(edit.getTargetObject());
    checkArgument(
        iface != null, "Interface %s not found on %s", edit.getTargetObject(), edit.getDevice());

    Map<String, String> p = edit.getParams();
    switch (edit.getKind()) {
      case SET_OSPF_COST:
        applySetOspfCost(iface, Integer.parseInt(p.get("cost")));
        break;
      case SET_OSPF_PASSIVE:
        applySetOspfPassive(iface, parseStrictBoolean(p.get("passive"), "passive"));
        break;
      case SET_ISIS_METRIC:
        applySetIsisMetric(iface, p.getOrDefault("level", "both"), Long.parseLong(p.get("metric")));
        break;
      default:
        throw new IllegalArgumentException("Unsupported IGP edit kind: " + edit.getKind());
    }
  }

  private static boolean parseStrictBoolean(@Nullable String raw, String paramName) {
    checkArgument(raw != null && !raw.trim().isEmpty(), "Missing boolean parameter: %s", paramName);
    String norm = raw.trim().toLowerCase(Locale.ROOT);
    if ("true".equals(norm)) {
      return true;
    }
    if ("false".equals(norm)) {
      return false;
    }
    throw new IllegalArgumentException(
        "Invalid boolean value '" + raw + "' for parameter " + paramName);
  }

  private static void applySetOspfCost(Interface iface, int cost) {
    checkArgument(cost >= 1 && cost <= 65535, "OSPF cost must be in [1, 65535], got %s", cost);
    OspfInterfaceSettings cur = iface.getOspfSettings();
    checkArgument(
        cur != null,
        "OSPF settings not configured on %s:%s",
        iface.getOwner().getHostname(),
        iface.getName());
    cur.setCost(cost);
  }

  private static void applySetOspfPassive(Interface iface, boolean passive) {
    OspfInterfaceSettings cur = iface.getOspfSettings();
    checkArgument(
        cur != null,
        "OSPF settings not configured on %s:%s",
        iface.getOwner().getHostname(),
        iface.getName());
    OspfInterfaceSettings updated =
        OspfInterfaceSettings.builder()
            .setAreaName(cur.getAreaName())
            .setCost(cur.getCost())
            .setDeadInterval(cur.getDeadInterval())
            .setEnabled(cur.getEnabled())
            .setHelloInterval(cur.getHelloInterval())
            .setHelloMultiplier(cur.getHelloMultiplier())
            .setInboundDistributeListPolicy(cur.getInboundDistributeListPolicy())
            .setNbmaNeighbors(cur.getNbmaNeighbors())
            .setNetworkType(cur.getNetworkType())
            .setPassive(passive)
            .setProcess(cur.getProcess())
            .build();
    iface.setOspfSettings(updated);
    Configuration owner = iface.getOwner();
    OspfTopologyUtils.initNeighborConfigs(
        NetworkConfigurations.of(Collections.singletonMap(owner.getHostname(), owner)));
  }

  private static void applySetIsisMetric(Interface iface, String level, long metric) {
    checkArgument(metric >= 1, "IS-IS metric must be >= 1, got %s", metric);
    IsisInterfaceSettings cur = iface.getIsis();
    checkArgument(
        cur != null,
        "IS-IS settings not configured on %s:%s",
        iface.getOwner().getHostname(),
        iface.getName());
    String norm = level == null ? "" : level.trim().toLowerCase(Locale.ROOT);
    boolean updateL1 = "l1".equals(norm) || "level1".equals(norm) || "both".equals(norm);
    boolean updateL2 = "l2".equals(norm) || "level2".equals(norm) || "both".equals(norm);
    checkArgument(
        updateL1 || updateL2,
        "Invalid IS-IS level '%s'; expected l1, level1, l2, level2, or both",
        level);
    IsisInterfaceLevelSettings l1 =
        updateL1 ? withLevelCost(cur.getLevel1(), metric) : cur.getLevel1();
    IsisInterfaceLevelSettings l2 =
        updateL2 ? withLevelCost(cur.getLevel2(), metric) : cur.getLevel2();
    IsisInterfaceSettings updated =
        IsisInterfaceSettings.builder()
            .setBfdLivenessDetectionMinimumInterval(cur.getBfdLivenessDetectionMinimumInterval())
            .setBfdLivenessDetectionMultiplier(cur.getBfdLivenessDetectionMultiplier())
            .setIsoAddress(cur.getIsoAddress())
            .setLevel1(l1)
            .setLevel2(l2)
            .setPointToPoint(cur.getPointToPoint())
            .build();
    iface.setIsis(updated);
  }

  @Nullable
  private static IsisInterfaceLevelSettings withLevelCost(
      @Nullable IsisInterfaceLevelSettings cur, long metric) {
    if (cur == null) {
      return null;
    }
    return IsisInterfaceLevelSettings.builder()
        .setCost(metric)
        .setHelloAuthenticationKey(cur.getHelloAuthenticationKey())
        .setHelloAuthenticationType(cur.getHelloAuthenticationType())
        .setHelloInterval(cur.getHelloInterval())
        .setHoldTime(cur.getHoldTime())
        .setMode(cur.getMode())
        .build();
  }
}
