package org.batfish.starloom.core;

import static java.util.Objects.requireNonNull;

import com.google.common.collect.ImmutableList;
import java.util.ArrayList;
import java.util.Collection;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.TreeSet;
import javax.annotation.Nonnull;
import org.batfish.datamodel.AbstractRoute;
import org.batfish.datamodel.AsSet;
import org.batfish.datamodel.BgpProcess;
import org.batfish.datamodel.Bgpv4Route;
import org.batfish.datamodel.Configuration;
import org.batfish.datamodel.Interface;
import org.batfish.datamodel.OspfExternalRoute;
import org.batfish.datamodel.Prefix;
import org.batfish.datamodel.RoutingProtocol;
import org.batfish.datamodel.Vrf;
import org.batfish.datamodel.isis.IsisInterfaceMode;
import org.batfish.datamodel.isis.IsisInterfaceSettings;
import org.batfish.datamodel.isis.IsisProcess;
import org.batfish.datamodel.ospf.OspfInterfaceSettings;
import org.batfish.datamodel.ospf.OspfProcess;
import org.batfish.starloom.model.NetworkIntent;
import org.batfish.starloom.model.SymbolicConstraint;
import org.batfish.starloom.model.SymbolicConstraint.RouteField;
import org.batfish.starloom.sim.BatfishSimulationAdapter.SimulationSnapshot;

/**
 * Explicit v1 Fail-Closed capability profile for StarLoom Clean Core.
 *
 * <p>Frozen v1 profile ({@value #PROFILE_VERSION}): default VRF IPv4 unicast, eBGP + iBGP (incl.
 * RFC 4456 RR), single-area OSPF, single-level IS-IS, Static (with AD, discard, and LPM/recursive
 * NH resolution), direct BGP session {@code OFFER}, and structured one-way redistribution
 * ({@code Connected/Static/IGP -> BGP}). Any unsupported feature active on the dependency closure
 * fails closed with {@link CertificationStatus#UNSUPPORTED} rather than silently approximating.
 */
public final class CapabilityProfile {

  public static final String PROFILE_VERSION = "starloom-core-v1.0";
  private static final String DEFAULT_VRF = Configuration.DEFAULT_VRF_NAME;

  private CapabilityProfile() {}

  /** Explicit certification/support outcome status required for every contract and engine result. */
  public enum CertificationStatus {
    /** Every local A => G, scoped compositional discharge, FIB reachability, and intent check passed. */
    CERTIFIED,
    /** Feasible witness found, but proof is incomplete or truncated (must not be treated as certified). */
    UNKNOWN,
    /** Input network, intent, or policy uses a feature outside the declared v1 capability slice. */
    UNSUPPORTED,
    /** Search exhausted its budget before proving optimality or exhausting the declared candidate space. */
    TRUNCATED
  }

  /** Immutable report produced by checking a snapshot + intent set against the v1 capability slice. */
  public static final class CapabilityReport {
    @Nonnull private final String _profileVersion;
    @Nonnull private final ImmutableList<String> _unsupportedReasons;

    public CapabilityReport(@Nonnull String profileVersion, @Nonnull List<String> unsupportedReasons) {
      _profileVersion = requireNonNull(profileVersion, "profileVersion");
      _unsupportedReasons = ImmutableList.copyOf(unsupportedReasons);
    }

    @Nonnull
    public String getProfileVersion() {
      return _profileVersion;
    }

    public boolean isSupported() {
      return _unsupportedReasons.isEmpty();
    }

    @Nonnull
    public List<String> getUnsupportedReasons() {
      return _unsupportedReasons;
    }
  }

  /**
   * Checks whether the snapshot and intents lie inside the declared v1 capability slice (scoped to
   * the dependency closure {@code closurePrefixes}).
   */
  @Nonnull
  public static CapabilityReport checkCapabilities(
      @Nonnull SimulationSnapshot snapshot,
      @Nonnull Collection<NetworkIntent> intents,
      @Nonnull Set<Prefix> closurePrefixes) {
    requireNonNull(snapshot, "snapshot");
    requireNonNull(intents, "intents");
    requireNonNull(closurePrefixes, "closurePrefixes");

    List<String> reasons = new ArrayList<>();

    // 1. Validate intents (default VRF only, supported fields/predicates only).
    for (NetworkIntent intent : intents) {
      if (!DEFAULT_VRF.equals(intent.getVrf())) {
        reasons.add(
            "Non-default VRF intent unsupported in v1: "
                + intent.getDevice()
                + " vrf="
                + intent.getVrf());
      }
      if (intent.getSourcePredicate() == null) {
        for (SymbolicConstraint gc : intent.getGoalConstraints()) {
          if (!isSupportedConstraintField(gc.getLhs().getField())) {
            reasons.add("Unsupported generic intent field in v1: " + gc.getLhs().getField());
          }
        }
      }
    }

    // 2. Validate active protocol features in the dependency closure.
    for (Map.Entry<String, Configuration> ce : snapshot.getConfigurations().entrySet()) {
      String dev = ce.getKey();
      Configuration cfg = ce.getValue();
      Vrf vrf = cfg.getVrfs().get(DEFAULT_VRF);
      if (vrf == null) {
        continue;
      }

      // 2a. BGP features: reject confederations and ACTIVE multi-path Add-Path sessions
      //     (do not reject unused `bgp additional-paths` boilerplate when each peer advertises
      //     at most 1 path per prefix!).
      BgpProcess bgp = vrf.getBgpProcess();
      if (bgp != null) {
        if (bgp.getConfederation() != null) {
          reasons.add("BGP confederation unsupported in v1 on " + dev);
        }
        // Sound Add-Path check: multiple routes from the same (peer, prefix) collapse soundly
        // ONLY when ALL such routes have identical next-hop IP AND the receiver has NO user
        // import route-map on that peer AND does not re-advertise multipath downstream (e.g. a
        // leaf echoing equal-cost routes); otherwise Fail-Closed UNSUPPORTED!
        Map<String, List<Bgpv4Route>> routesByPeerPfx = new HashMap<>();
        for (Bgpv4Route br : snapshot.getBgpRoutes(dev, DEFAULT_VRF)) {
          if (!closurePrefixes.contains(br.getNetwork())) {
            continue;
          }
          String key = br.getNetwork() + "|" + br.getReceivedFromIp();
          routesByPeerPfx.computeIfAbsent(key, k -> new ArrayList<>()).add(br);
        }
        for (Map.Entry<String, List<Bgpv4Route>> rpe : routesByPeerPfx.entrySet()) {
          List<Bgpv4Route> group = rpe.getValue();
          if (group.size() <= 1) {
            continue;
          }
          Set<String> nhs = new TreeSet<>();
          Set<String> attrSigs = new TreeSet<>();
          for (Bgpv4Route br : group) {
            nhs.add(String.valueOf(br.getNextHopIp()));
            attrSigs.add(
                br.getLocalPreference()
                    + "|"
                    + br.getAsPath().length()
                    + "|"
                    + br.getMetric()
                    + "|"
                    + br.getStandardCommunities());
          }
          if (nhs.size() > 1) {
            reasons.add(
                "Active multi-next-hop BGP Add-Path session unsupported in v1 on "
                    + dev
                    + " key="
                    + rpe.getKey());
            break;
          }
          if (attrSigs.size() > 1) {
            // Distinct attributes/communities on same-NH Add-Path: sound ONLY if receiver has NO
            // user import policy on the sending peer AND is a single-peer BGP leaf!
            org.batfish.datamodel.Ip peerIp = group.get(0).getReceivedFromIp();
            boolean hasUserImportRm = false;
            int activePeerCount = bgp.getActiveNeighbors().size();
            for (org.batfish.datamodel.BgpActivePeerConfig pc :
                bgp.getActiveNeighbors().values()) {
              if (peerIp != null && peerIp.equals(pc.getPeerAddress())) {
                String rawImp =
                    pc.getIpv4UnicastAddressFamily() != null
                        ? pc.getIpv4UnicastAddressFamily().getImportPolicy()
                        : null;
                if (org.batfish.starloom.edit.PolicyEditApplier.extractSourceExportRouteMap(
                        cfg, rawImp)
                    != null) {
                  hasUserImportRm = true;
                }
              }
            }
            if (hasUserImportRm || activePeerCount > 1) {
              reasons.add(
                  "Active multi-attribute BGP Add-Path session unsupported in v1 on "
                      + dev
                      + " key="
                      + rpe.getKey());
              break;
            }
          }
        }
      }

      // 2b. OSPF: reject multi-area on active interfaces or OSPF external E1/E2 routes on closure.
      if (!vrf.getOspfProcesses().isEmpty()) {
        Set<Long> activeAreas = new TreeSet<>();
        for (Interface iface : cfg.getAllInterfaces(DEFAULT_VRF).values()) {
          if (!iface.getActive()) {
            continue;
          }
          OspfInterfaceSettings ospfIf = iface.getOspfSettings();
          if (ospfIf != null && ospfIf.getEnabled() && ospfIf.getAreaName() != null) {
            activeAreas.add(ospfIf.getAreaName());
          }
        }
        if (activeAreas.size() > 1) {
          reasons.add("Multi-area OSPF unsupported in v1 on " + dev + " areas=" + activeAreas);
        }
        for (OspfProcess op : vrf.getOspfProcesses().values()) {
          if (op.getExportPolicy() != null
              && cfg.getRoutingPolicies().containsKey(op.getExportPolicy())) {
            String repr = cfg.getRoutingPolicies().get(op.getExportPolicy()).getStatements().toString();
            if (repr.contains("BGP") || repr.contains("IBGP")) {
              reasons.add("Feedback redistribution BGP->OSPF unsupported in v1 on " + dev);
            }
          }
        }
      }

      // 2c. IS-IS: reject mixed L1+L2 active interfaces (L1/L2 leaking) in v1.
      IsisProcess isis = vrf.getIsisProcess();
      if (isis != null) {
        boolean hasL1 = false;
        boolean hasL2 = false;
        for (Interface iface : cfg.getAllInterfaces(DEFAULT_VRF).values()) {
          if (!iface.getActive()) {
            continue;
          }
          IsisInterfaceSettings isisIf = iface.getIsis();
          if (isisIf == null) {
            continue;
          }
          if (isisIf.getLevel1() != null && isisIf.getLevel1().getMode() != IsisInterfaceMode.UNSET) {
            hasL1 = true;
          }
          if (isisIf.getLevel2() != null && isisIf.getLevel2().getMode() != IsisInterfaceMode.UNSET) {
            hasL2 = true;
          }
        }
        if (hasL1 && hasL2) {
          reasons.add("Mixed IS-IS L1/L2 leaking unsupported in v1 on " + dev);
        }
      }

      // 2d. Baseline routes on closure prefixes: reject AS_SET aggregates and OSPF E1/E2.
      for (AbstractRoute r : snapshot.getMainRibRoutes(dev, DEFAULT_VRF)) {
        if (!closurePrefixes.contains(r.getNetwork())) {
          continue;
        }
        if (r instanceof Bgpv4Route) {
          for (AsSet s : ((Bgpv4Route) r).getAsPath().getAsSets()) {
            if (s.getAsns().size() > 1) {
              reasons.add(
                  "BGP AS_SET aggregate unsupported in v1 on " + dev + " prefix=" + r.getNetwork());
            }
          }
        } else if (r instanceof OspfExternalRoute
            || r.getProtocol() == RoutingProtocol.OSPF_E1
            || r.getProtocol() == RoutingProtocol.OSPF_E2
            || r.getProtocol() == RoutingProtocol.OSPF_IA) {
          reasons.add(
              "OSPF non-intra route ("
                  + r.getProtocol()
                  + ") unsupported in v1 on "
                  + dev
                  + " prefix="
                  + r.getNetwork());
        }
      }
    }

    return new CapabilityReport(PROFILE_VERSION, reasons);
  }

  private static boolean isSupportedConstraintField(@Nonnull RouteField field) {
    switch (field) {
      case PRESENT:
      case PROTOCOL:
      case LOCAL_PREF:
      case AS_PATH_LEN:
      case MED:
      case METRIC:
      case COMMUNITIES:
      case NEXT_HOPS:
      case NEXT_HOP_COUNT:
      case WAYPOINT_ALL_PATHS:
        return true;
      default:
        return false;
    }
  }
}
