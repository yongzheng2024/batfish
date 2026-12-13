package org.batfish.starloom.reactive;

import com.google.common.collect.ImmutableSortedSet;
import java.math.BigInteger;
import java.util.ArrayList;
import java.util.Collection;
import java.util.Collections;
import java.util.Comparator;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Locale;
import java.util.Objects;
import java.util.Set;
import java.util.SortedMap;
import java.util.SortedSet;
import javax.annotation.Nonnull;
import javax.annotation.Nullable;
import org.batfish.datamodel.AbstractRoute;
import org.batfish.datamodel.AnnotatedRoute;
import org.batfish.datamodel.Bgpv4Route;
import org.batfish.datamodel.ConcreteInterfaceAddress;
import org.batfish.datamodel.Configuration;
import org.batfish.datamodel.GenericRib;
import org.batfish.datamodel.Interface;
import org.batfish.datamodel.Ip;
import org.batfish.datamodel.Prefix;
import org.batfish.datamodel.RoutingProtocol;
import org.batfish.datamodel.bgp.community.StandardCommunity;
import org.batfish.datamodel.collections.NodeInterfacePair;
import org.batfish.starloom.model.NetworkIntent;
import org.batfish.starloom.model.SpecPredicate;
import org.batfish.starloom.model.SymbolicConstraint;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintOp;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintValue;
import org.batfish.starloom.model.SymbolicConstraint.ObservationPoint;
import org.batfish.starloom.model.SymbolicConstraint.ObservationStage;
import org.batfish.starloom.model.SymbolicConstraint.RouteField;
import org.batfish.starloom.sim.BatfishSimulationAdapter;
import org.batfish.starloom.sim.ForwardingGraph;
import org.batfish.starloom.sim.PolicySliceInspector;

/**
 * Deterministic evaluator for {@link SymbolicConstraint}s over a converged {@link
 * BatfishSimulationAdapter.SimulationSnapshot}.
 *
 * <p>Follows pointwise universal semantics over {@link org.batfish.starloom.model.PrefixTarget}
 * members and strict absent-route semantics: when a route or forwarding entry is absent, every
 * attribute constraint other than {@code PRESENT == false} (or {@code PRESENT != true}) evaluates
 * to {@code false}.
 */
public final class ConstraintEvaluator {

  @Nonnull private final BatfishSimulationAdapter.SimulationSnapshot _snapshot;

  public ConstraintEvaluator(@Nonnull BatfishSimulationAdapter.SimulationSnapshot snapshot) {
    _snapshot = Objects.requireNonNull(snapshot, "snapshot");
  }

  public ConstraintEvaluator(
      @Nonnull BatfishSimulationAdapter.SimulationSnapshot snapshot,
      @Nonnull PolicySliceInspector inspector) {
    _snapshot = Objects.requireNonNull(snapshot, "snapshot");
    Objects.requireNonNull(inspector, "inspector");
  }

  /** Evaluates a {@link NetworkIntent} by checking all of its goal constraints. */
  public boolean evaluateIntent(@Nonnull NetworkIntent intent) {
    Objects.requireNonNull(intent, "intent");
    return evaluateAll(intent.getGoalConstraints());
  }

  /** Evaluates a conjunction of constraints (all must hold). */
  public boolean evaluateAll(@Nonnull Collection<SymbolicConstraint> constraints) {
    for (SymbolicConstraint c : constraints) {
      if (!evaluate(c)) {
        return false;
      }
    }
    return true;
  }

  /** Evaluates a single constraint pointwise across every concrete prefix in its target. */
  public boolean evaluate(@Nonnull SymbolicConstraint constraint) {
    ObservationPoint lhs = constraint.getLhs();
    for (Prefix member : lhs.getTarget().getMembers()) {
      if (!evaluateForPrefix(lhs, member, constraint.getOp(), constraint.getRhs())) {
        return false;
      }
    }
    return true;
  }

  private boolean evaluateForPrefix(
      ObservationPoint lhs, Prefix prefix, ConstraintOp op, ConstraintValue rhs) {
    if (lhs.getStage() == ObservationStage.BEST_ROUTE) {
      return evaluateBestRoute(lhs, prefix, op, rhs);
    }
    return evaluateForwarding(lhs, prefix, op, rhs);
  }

  private boolean evaluateBestRoute(
      ObservationPoint lhs, Prefix prefix, ConstraintOp op, ConstraintValue rhs) {
    if (!_snapshot.getConfigurations().containsKey(lhs.getDevice())) {
      return false;
    }
    AbstractRoute best = findOverallBestRoute(lhs.getDevice(), lhs.getVrf(), prefix);
    RouteField field = lhs.getField();
    if (field == RouteField.PRESENT) {
      return compareBool(best != null, op, rhs.getBoolValue());
    }
    if (best == null) {
      return false;
    }

    Bgpv4Route bgp = best instanceof Bgpv4Route ? (Bgpv4Route) best : null;
    switch (field) {
      case PROTOCOL:
        return compareEquality(best.getProtocol(), op, rhs.getProtocolValue());
      case AS_PATH_LEN:
        if (bgp == null) {
          return false;
        }
        return compareNumeric(bgp.getAsPath().length(), op, rhs, prefix);
      case LOCAL_PREF:
        if (bgp == null) {
          return false;
        }
        return compareNumeric(bgp.getLocalPreference(), op, rhs, prefix);
      case MED:
        if (bgp == null) {
          return false;
        }
        return compareNumeric(bgp.getMetric(), op, rhs, prefix);
      case METRIC:
        return compareNumeric(best.getMetric(), op, rhs, prefix);
      case ADMIN_DISTANCE:
        return compareNumeric(best.getAdministrativeCost(), op, rhs, prefix);
      case TAG:
        return compareNumeric(best.getTag(), op, rhs, prefix);
      case COMMUNITIES:
        if (bgp == null) {
          return false;
        }
        return compareCommunitySet(bgp.getStandardCommunities(), op, rhs);
      case NEXT_HOP_IP:
        Ip nh = best.getNextHopIp();
        if (nh == null || Ip.AUTO.equals(nh)) {
          return false;
        }
        return compareEquality(nh, op, rhs.getIpValue());
      case LEARNED_FROM_IBGP:
        boolean isIbgp = best.getProtocol() == RoutingProtocol.IBGP;
        return compareBool(isIbgp, op, rhs.getBoolValue());
      case ROUTE_SUBTYPE:
        return compareEquality(best.getProtocol().protocolName(), op, rhs.getStringValue());
      default:
        throw new IllegalArgumentException("Unsupported BEST_ROUTE field: " + field);
    }
  }

  private boolean evaluateForwarding(
      ObservationPoint lhs, Prefix prefix, ConstraintOp op, ConstraintValue rhs) {
    String device = lhs.getDevice();
    if (!_snapshot.getConfigurations().containsKey(device)) {
      return false;
    }
    String vrf = lhs.getVrf();
    ForwardingGraph graph = _snapshot.getForwardingGraphs(vrf).get(prefix);
    boolean reachable = graph != null && graph.getReachableNodes().contains(device);
    RouteField field = lhs.getField();

    if (field == RouteField.PRESENT) {
      return compareBool(reachable, op, rhs.getBoolValue());
    }
    if (field == RouteField.DATA_PLANE_PERMITTED) {
      boolean permitted = isDataPlanePermitted(device, vrf, prefix, lhs.getQualifier());
      return compareBool(permitted, op, rhs.getBoolValue());
    }
    if (field == RouteField.WAYPOINT_ALL_PATHS) {
      String waypoint = lhs.getQualifier();
      if (graph == null || waypoint == null) {
        return compareBool(false, op, rhs.getBoolValue());
      }
      SpecPredicate wp =
          new SpecPredicate(
              SpecPredicate.Type.WAYPOINTING,
              device,
              prefix,
              waypoint,
              null,
              SpecPredicate.SourceLabel.INTACT);
      boolean holds = graph.evaluate(wp, _snapshot.getConfigurations().keySet());
      return compareBool(holds, op, rhs.getBoolValue());
    }
    if (field == RouteField.LOAD_BALANCING_MATCH) {
      String q = lhs.getQualifier();
      if (graph == null || q == null) {
        return compareBool(false, op, rhs.getBoolValue());
      }
      int k = Integer.parseInt(q.trim());
      boolean holds = reachable && graph.getForwardedTargets(device).size() == k;
      return compareBool(holds, op, rhs.getBoolValue());
    }

    if (!reachable) {
      return false;
    }

    Set<String> forwardedTargets = graph.getForwardedTargets(device);
    switch (field) {
      case NEXT_HOPS:
        return compareStringSet(forwardedTargets, op, rhs);
      case NEXT_HOP_COUNT:
        return compareNumeric(forwardedTargets.size(), op, rhs, prefix);
      default:
        throw new IllegalArgumentException("Unsupported FORWARDING field: " + field);
    }
  }

  private boolean isDataPlanePermitted(
      String device, String vrf, Prefix prefix, @Nullable String qualifier) {
    boolean matchedAnyRow = false;
    for (BatfishSimulationAdapter.ForwardingRow row : _snapshot.getForwardingRows()) {
      if (!row.getNode().equals(device)
          || !row.getVrf().equals(vrf)
          || !row.getPrefix().equals(prefix)) {
        continue;
      }
      if (qualifier != null && !qualifier.isEmpty()) {
        boolean ifaceMatch = qualifier.equals(row.getNextHopInterface());
        boolean peerMatch = rowMatchesPeer(row, qualifier);
        if (!ifaceMatch && !peerMatch) {
          continue;
        }
      }
      matchedAnyRow = true;
      String action = row.getAction().toLowerCase(Locale.ROOT);
      if (action.startsWith("forwarded_blocked") || "denied".equals(action)) {
        return false;
      }
    }
    return matchedAnyRow;
  }

  private boolean rowMatchesPeer(BatfishSimulationAdapter.ForwardingRow row, String peerDevice) {
    Ip nhIp = row.getNextHopIp();
    String iface = row.getNextHopInterface();
    if (nhIp != null && !Ip.AUTO.equals(nhIp)) {
      Set<String> resolved = new LinkedHashSet<>();
      if (iface != null) {
        NodeInterfacePair src = NodeInterfacePair.of(row.getNode(), iface);
        for (NodeInterfacePair nbr : _snapshot.getLayer3Topology().getNeighbors(src)) {
          if (nbr.getHostname().equals(row.getNode())) {
            continue;
          }
          Configuration remote = _snapshot.getConfigurations().get(nbr.getHostname());
          Interface remoteIface =
              remote == null ? null : remote.getAllInterfaces().get(nbr.getInterface());
          if (remoteIface != null && remoteIface.getActive() && interfaceHasIp(remoteIface, nhIp)) {
            resolved.add(nbr.getHostname());
          }
        }
      }
      if (resolved.isEmpty()) {
        for (Configuration cfg : _snapshot.getConfigurations().values()) {
          if (cfg.getHostname().equals(row.getNode())) {
            continue;
          }
          for (Interface cand : cfg.getAllInterfaces(row.getVrf()).values()) {
            if (cand.getActive() && interfaceHasIp(cand, nhIp)) {
              resolved.add(cfg.getHostname());
            }
          }
        }
      }
      if (resolved.isEmpty()) {
        Set<String> owners = _snapshot.getIpOwners().get(nhIp);
        if (owners != null) {
          for (String owner : owners) {
            if (!owner.equals(row.getNode())) {
              resolved.add(owner);
            }
          }
        }
      }
      if (!resolved.isEmpty()) {
        return resolved.contains(peerDevice);
      }
    }
    if (iface != null) {
      NodeInterfacePair src = NodeInterfacePair.of(row.getNode(), iface);
      for (NodeInterfacePair nbr : _snapshot.getLayer3Topology().getNeighbors(src)) {
        if (peerDevice.equals(nbr.getHostname())) {
          return true;
        }
      }
    }
    return false;
  }

  private static boolean interfaceHasIp(Interface iface, Ip ip) {
    for (ConcreteInterfaceAddress addr : iface.getAllConcreteAddresses()) {
      if (ip.equals(addr.getIp())) {
        return true;
      }
    }
    return false;
  }

  @Nullable
  private AbstractRoute findOverallBestRoute(String device, String vrf, Prefix prefix) {
    SortedMap<String, GenericRib<AnnotatedRoute<AbstractRoute>>> vrfRibs =
        _snapshot.getDataPlane().getRibs().get(device);
    if (vrfRibs == null) {
      return null;
    }
    GenericRib<AnnotatedRoute<AbstractRoute>> rib = vrfRibs.get(vrf);
    if (rib == null) {
      return null;
    }
    List<AbstractRoute> matches = new ArrayList<>();
    for (AbstractRoute r : rib.getRoutes()) {
      if (prefix.equals(r.getNetwork())) {
        matches.add(r);
      }
    }
    if (matches.isEmpty()) {
      return null;
    }
    matches.sort(
        Comparator.comparingInt(AbstractRoute::getAdministrativeCost)
            .thenComparingLong(AbstractRoute::getMetric)
            .thenComparing(r -> r.getProtocol().name())
            .thenComparing(AbstractRoute::toString));
    AbstractRoute exact = matches.get(0);
    if (exact instanceof Bgpv4Route) {
      Bgpv4Route bgpBest = findDeterministicBgpBest(device, vrf, prefix);
      if (bgpBest != null) {
        return bgpBest;
      }
    }
    return exact;
  }

  @Nullable
  private Bgpv4Route findDeterministicBgpBest(String device, String vrf, Prefix prefix) {
    List<Bgpv4Route> candidates = new ArrayList<>();
    for (Bgpv4Route r : _snapshot.getBgpRoutes(device, vrf)) {
      if (prefix.equals(r.getNetwork())) {
        candidates.add(r);
      }
    }
    if (candidates.isEmpty()) {
      return null;
    }
    candidates.sort(
        Comparator.comparingLong(Bgpv4Route::getLocalPreference)
            .reversed()
            .thenComparingInt(r -> r.getAsPath().length())
            .thenComparingLong(Bgpv4Route::getMetric)
            .thenComparing(
                Bgpv4Route::getOriginatorIp, Comparator.nullsFirst(Comparator.naturalOrder()))
            .thenComparing(r -> r.getReceivedFromIp() == null ? Ip.ZERO : r.getReceivedFromIp()));
    return candidates.get(0);
  }

  private boolean compareNumeric(
      long actual, ConstraintOp op, ConstraintValue rhs, Prefix lhsMemberPrefix) {
    BigInteger rhsValue = resolveNumericRhs(rhs, lhsMemberPrefix);
    if (rhsValue == null) {
      return false;
    }
    int cmp = BigInteger.valueOf(actual).compareTo(rhsValue);
    switch (op) {
      case EQ:
        return cmp == 0;
      case NE:
        return cmp != 0;
      case LT:
        return cmp < 0;
      case LE:
        return cmp <= 0;
      case GT:
        return cmp > 0;
      case GE:
        return cmp >= 0;
      default:
        throw new IllegalArgumentException("Non-numeric operator: " + op);
    }
  }

  @Nullable
  private BigInteger resolveNumericRhs(ConstraintValue rhs, Prefix lhsMemberPrefix) {
    if (rhs.getKind() == ConstraintValue.Kind.LONG) {
      return BigInteger.valueOf(rhs.getLongValue());
    }
    if (rhs.getKind() == ConstraintValue.Kind.RELATIVE_REF) {
      ObservationPoint ref = rhs.getRefPoint();
      Prefix refPrefix =
          ref.getTarget().contains(lhsMemberPrefix)
              ? lhsMemberPrefix
              : ref.getTarget().getRepresentative();
      Long base = readNumericField(ref, refPrefix);
      return base == null
          ? null
          : BigInteger.valueOf(base).add(BigInteger.valueOf(rhs.getOffset()));
    }
    return null;
  }

  @Nullable
  private Long readNumericField(ObservationPoint pt, Prefix prefix) {
    if (pt.getStage() == ObservationStage.BEST_ROUTE) {
      AbstractRoute best = findOverallBestRoute(pt.getDevice(), pt.getVrf(), prefix);
      if (best == null) {
        return null;
      }
      Bgpv4Route bgp = best instanceof Bgpv4Route ? (Bgpv4Route) best : null;
      switch (pt.getField()) {
        case AS_PATH_LEN:
          return bgp == null ? null : (long) bgp.getAsPath().length();
        case LOCAL_PREF:
          return bgp == null ? null : bgp.getLocalPreference();
        case MED:
          return bgp == null ? null : bgp.getMetric();
        case METRIC:
          return best.getMetric();
        case ADMIN_DISTANCE:
          return (long) best.getAdministrativeCost();
        case TAG:
          return best.getTag();
        default:
          return null;
      }
    }
    ForwardingGraph graph = _snapshot.getForwardingGraphs(pt.getVrf()).get(prefix);
    if (graph == null || !graph.getReachableNodes().contains(pt.getDevice())) {
      return null;
    }
    if (pt.getField() == RouteField.NEXT_HOP_COUNT) {
      return (long) graph.getForwardedTargets(pt.getDevice()).size();
    }
    return null;
  }

  private static boolean compareBool(boolean actual, ConstraintOp op, Boolean expected) {
    return op == ConstraintOp.EQ ? actual == expected : actual != expected;
  }

  private static <T> boolean compareEquality(T actual, ConstraintOp op, T expected) {
    boolean eq = Objects.equals(actual, expected);
    return op == ConstraintOp.EQ ? eq : !eq;
  }

  private static boolean compareCommunitySet(
      Set<StandardCommunity> actual, ConstraintOp op, ConstraintValue rhs) {
    switch (op) {
      case CONTAINS:
        return actual.contains(rhs.getCommunityValue());
      case NOT_CONTAINS:
        return !actual.contains(rhs.getCommunityValue());
      case EQ:
        return ImmutableSortedSet.copyOf(actual).equals(rhs.getCommunitySet());
      case NE:
        return !ImmutableSortedSet.copyOf(actual).equals(rhs.getCommunitySet());
      case CONTAINS_ALL:
        return actual.containsAll(rhs.getCommunitySet());
      case DISJOINT_FROM:
        return Collections.disjoint(actual, rhs.getCommunitySet());
      default:
        throw new IllegalArgumentException("Unsupported community-set operator: " + op);
    }
  }

  private static boolean compareStringSet(
      Set<String> actual, ConstraintOp op, ConstraintValue rhs) {
    SortedSet<String> norm = ImmutableSortedSet.copyOf(actual);
    switch (op) {
      case CONTAINS:
        return norm.contains(rhs.getStringValue());
      case NOT_CONTAINS:
        return !norm.contains(rhs.getStringValue());
      case EQ:
        return norm.equals(rhs.getStringSet());
      case NE:
        return !norm.equals(rhs.getStringSet());
      case CONTAINS_ALL:
        return norm.containsAll(rhs.getStringSet());
      case DISJOINT_FROM:
        return Collections.disjoint(norm, rhs.getStringSet());
      default:
        throw new IllegalArgumentException("Unsupported string-set operator: " + op);
    }
  }
}
