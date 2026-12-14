package org.batfish.starloom.sym;

import static java.util.Objects.requireNonNull;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableSortedMap;
import com.google.common.collect.ImmutableSortedSet;
import java.util.ArrayList;
import java.util.Collection;
import java.util.Collections;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Locale;
import java.util.Map;
import java.util.Objects;
import java.util.Set;
import java.util.SortedMap;
import java.util.SortedSet;
import java.util.TreeMap;
import java.util.TreeSet;
import javax.annotation.Nonnull;
import javax.annotation.Nullable;
import org.batfish.datamodel.Configuration;
import org.batfish.datamodel.Interface;
import org.batfish.datamodel.Ip;
import org.batfish.datamodel.IpProtocol;
import org.batfish.datamodel.IpWildcard;
import org.batfish.datamodel.LineAction;
import org.batfish.datamodel.Prefix;
import org.batfish.datamodel.RouteFilterLine;
import org.batfish.datamodel.RoutingProtocol;
import org.batfish.datamodel.SubRange;
import org.batfish.datamodel.bgp.community.StandardCommunity;
import org.batfish.datamodel.ospf.OspfMetricType;
import org.batfish.starloom.model.NetworkIntent;
import org.batfish.starloom.model.ReactiveMessage.Option;
import org.batfish.starloom.model.StarLoomEdit;
import org.batfish.starloom.model.SymbolicConstraint;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintOp;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintValue;
import org.batfish.starloom.model.SymbolicConstraint.ObservationStage;
import org.batfish.starloom.model.SymbolicConstraint.RouteField;
import org.batfish.starloom.reactive.ContractSynthesizer.DerivationStep;
import org.batfish.starloom.sim.BatfishSimulationAdapter.SimulationSnapshot;
import org.batfish.starloom.sim.PolicySliceInspector;

/**
 * General input plan to {@link SelectiveSymbolicSimulator}, bridging distributed {@code REQUEST /
 * OFFER / REPLY} communication directly into multi-protocol selective symbolic simulation without
 * requiring concrete repaired configurations to be materialized first.
 *
 * <p>Captures:
 *
 * <ul>
 *   <li>{@code localizedTargets}: whitelist of physical configuration objects whose behavior is
 *       simulated symbolically (all non-whitelisted objects execute concretely on Batfish IR).
 *   <li>Missing/structural control-plane channels: candidate eBGP/iBGP sessions, BGP originations,
 *       static routes, IGP metric/passive overrides, and interface ACL overrides.
 *   <li>Directional edge transfer directives and per-node selection preferences (preferred peers,
 *       ECMP sets, reachability, isolation, or unconstrained free propagation).
 * </ul>
 */
public final class SymbolicRepairPlan {

  /** Symbolic action on a directed BGP edge {@code (vrf, sender -> receiver, prefix)}. */
  public enum EdgeAction {
    /** Leave edge behavior governed purely by concrete policy or localized target whitelist. */
    DEFAULT,
    /** Symbolically allow/unblock advertisement on this edge. */
    ALLOW,
    /** Symbolically block/filter advertisement on this edge. */
    BLOCK,
    /** Symbolically allow AND expose bounded symbolic attribute knobs (LP/prepend/MED/comm). */
    SYMBOLIC_TUNE
  }

  /** Symbolic route selection constraint on {@code (device, vrf, prefix)}. */
  public enum SelectionMode {
    /** Unconstrained downstream/sibling node: run free deterministic/symbolic best-path. */
    FREE,
    /** Node must converge to a reachable route for {@code prefix}. */
    REQUIRE_PRESENT,
    /** Node must converge to NO route (isolation) for {@code prefix}. */
    REQUIRE_ABSENT,
    /** Node must select {@code preferredPeers} (single next-hop or exact ECMP set). */
    PREFER_PEERS
  }

  /** Candidate missing eBGP/iBGP session injected symbolically during simulation. */
  public static final class SymbolicBgpSession {
    @Nonnull public final String vrf;
    @Nonnull public final String deviceA;
    @Nonnull public final String deviceB;
    public final boolean isIbgp;
    public final boolean nextHopSelfA;
    public final boolean nextHopSelfB;

    public SymbolicBgpSession(
        String vrf,
        String deviceA,
        String deviceB,
        boolean isIbgp,
        boolean nextHopSelfA,
        boolean nextHopSelfB) {
      this.vrf = requireNonNull(vrf, "vrf");
      this.deviceA = requireNonNull(deviceA, "deviceA");
      this.deviceB = requireNonNull(deviceB, "deviceB");
      this.isIbgp = isIbgp;
      this.nextHopSelfA = nextHopSelfA;
      this.nextHopSelfB = nextHopSelfB;
    }

    @Override
    public boolean equals(Object o) {
      if (this == o) {
        return true;
      }
      if (!(o instanceof SymbolicBgpSession)) {
        return false;
      }
      SymbolicBgpSession other = (SymbolicBgpSession) o;
      return isIbgp == other.isIbgp
          && nextHopSelfA == other.nextHopSelfA
          && nextHopSelfB == other.nextHopSelfB
          && vrf.equals(other.vrf)
          && deviceA.equals(other.deviceA)
          && deviceB.equals(other.deviceB);
    }

    @Override
    public int hashCode() {
      return Objects.hash(vrf, deviceA, deviceB, isIbgp, nextHopSelfA, nextHopSelfB);
    }
  }

  /** Candidate BGP origination or static route injected (or withdrawn) symbolically. */
  public static final class SymbolicOrigination {
    @Nonnull public final String device;
    @Nonnull public final String vrf;
    @Nonnull public final Prefix prefix;
    @Nonnull public final RoutingProtocol protocol;
    @Nullable public final String nextHopPeer;
    @Nullable public final Ip nextHopIp;
    @Nullable public final String nextHopInterface;
    public final long adminDistance;
    @Nullable public final Long filterAdminDistance;
    public final long metric;
    public final boolean withdraw;
    public final boolean discard;

    public SymbolicOrigination(
        String device,
        String vrf,
        Prefix prefix,
        RoutingProtocol protocol,
        @Nullable String nextHopPeer,
        @Nullable Ip nextHopIp,
        long adminDistance,
        long metric,
        boolean withdraw) {
      this(
          device,
          vrf,
          prefix,
          protocol,
          nextHopPeer,
          nextHopIp,
          null,
          adminDistance,
          null,
          metric,
          withdraw,
          false);
    }

    public SymbolicOrigination(
        String device,
        String vrf,
        Prefix prefix,
        RoutingProtocol protocol,
        @Nullable String nextHopPeer,
        @Nullable Ip nextHopIp,
        @Nullable String nextHopInterface,
        long adminDistance,
        @Nullable Long filterAdminDistance,
        long metric,
        boolean withdraw,
        boolean discard) {
      this.device = requireNonNull(device, "device");
      this.vrf = requireNonNull(vrf, "vrf");
      this.prefix = requireNonNull(prefix, "prefix");
      this.protocol = requireNonNull(protocol, "protocol");
      this.nextHopPeer = nextHopPeer;
      this.nextHopIp = nextHopIp;
      this.nextHopInterface = nextHopInterface;
      this.adminDistance = adminDistance;
      this.filterAdminDistance = filterAdminDistance;
      this.metric = metric;
      this.withdraw = withdraw;
      this.discard = discard;
    }
  }

  /** Symbolic OSPF / IS-IS interface override (metric change or clearing passive-interface). */
  public static final class SymbolicIgpOverride {
    @Nonnull public final String device;
    @Nonnull public final String vrf;
    @Nonnull public final String interfaceName;
    @Nonnull public final RoutingProtocol protocol;
    @Nullable public final Long costOverride;
    @Nullable public final Boolean passiveOverride;

    public SymbolicIgpOverride(
        String device,
        String vrf,
        String interfaceName,
        RoutingProtocol protocol,
        @Nullable Long costOverride,
        @Nullable Boolean passiveOverride) {
      this.device = requireNonNull(device, "device");
      this.vrf = requireNonNull(vrf, "vrf");
      this.interfaceName = requireNonNull(interfaceName, "interfaceName");
      this.protocol = requireNonNull(protocol, "protocol");
      this.costOverride = costOverride;
      this.passiveOverride = passiveOverride;
    }
  }

  /** Directional transfer directive on a BGP edge {@code (vrf, sender -> receiver, prefix)}. */
  public static final class SymbolicEdgeDirective {
    @Nonnull public final EdgeAction action;
    @Nullable public final Long minLocalPref;
    @Nullable public final Long maxLocalPref;
    @Nullable public final Long minPrependDelta;
    @Nullable public final Long maxPrependDelta;
    @Nullable public final Long minMed;
    @Nullable public final Long maxMed;
    @Nonnull public final ImmutableSortedSet<StandardCommunity> addedCommunities;
    @Nonnull public final ImmutableSortedSet<StandardCommunity> removedCommunities;
    public final boolean communitiesSymbolic;
    public final boolean perPeerSplit;

    public SymbolicEdgeDirective(
        EdgeAction action,
        @Nullable Long minLocalPref,
        @Nullable Long maxLocalPref,
        @Nullable Long minPrependDelta,
        @Nullable Long maxPrependDelta,
        @Nullable Long minMed,
        @Nullable Long maxMed,
        Collection<StandardCommunity> addedCommunities,
        Collection<StandardCommunity> removedCommunities,
        boolean communitiesSymbolic,
        boolean perPeerSplit) {
      this.action = requireNonNull(action, "action");
      this.minLocalPref = minLocalPref;
      this.maxLocalPref = maxLocalPref;
      this.minPrependDelta = minPrependDelta;
      this.maxPrependDelta = maxPrependDelta;
      this.minMed = minMed;
      this.maxMed = maxMed;
      this.addedCommunities = ImmutableSortedSet.copyOf(addedCommunities);
      this.removedCommunities = ImmutableSortedSet.copyOf(removedCommunities);
      this.communitiesSymbolic = communitiesSymbolic;
      this.perPeerSplit = perPeerSplit;
    }

    public static SymbolicEdgeDirective allow(boolean perPeerSplit) {
      return new SymbolicEdgeDirective(
          EdgeAction.ALLOW,
          null,
          null,
          null,
          null,
          null,
          null,
          Collections.emptyList(),
          Collections.emptyList(),
          false,
          perPeerSplit);
    }

    public static SymbolicEdgeDirective block(boolean perPeerSplit) {
      return new SymbolicEdgeDirective(
          EdgeAction.BLOCK,
          null,
          null,
          null,
          null,
          null,
          null,
          Collections.emptyList(),
          Collections.emptyList(),
          false,
          perPeerSplit);
    }

    public static SymbolicEdgeDirective symbolicTune(
        @Nullable Long minLp,
        @Nullable Long maxLp,
        @Nullable Long minPrepDelta,
        @Nullable Long maxPrepDelta,
        @Nullable Long minMed,
        @Nullable Long maxMed,
        Collection<StandardCommunity> addedComms,
        Collection<StandardCommunity> removedComms,
        boolean communitiesSymbolic,
        boolean perPeerSplit) {
      return new SymbolicEdgeDirective(
          EdgeAction.SYMBOLIC_TUNE,
          minLp,
          maxLp,
          minPrepDelta,
          maxPrepDelta,
          minMed,
          maxMed,
          addedComms,
          removedComms,
          communitiesSymbolic,
          perPeerSplit);
    }
  }

  /** Symbolic cross-protocol redistribution rule (e.g. OSPF/Static -> BGP or BGP -> OSPF E1/E2). */
  public static final class SymbolicRedistribution {
    @Nonnull public final String device;
    @Nonnull public final String vrf;
    @Nonnull public final RoutingProtocol sourceProtocol;
    @Nonnull public final RoutingProtocol targetProtocol;
    @Nullable public final String routeMapName;
    @Nullable public final OspfMetricType ospfMetricType;
    public final long seedMetric;

    public SymbolicRedistribution(
        String device,
        String vrf,
        RoutingProtocol sourceProtocol,
        RoutingProtocol targetProtocol,
        @Nullable String routeMapName,
        @Nullable OspfMetricType ospfMetricType,
        long seedMetric) {
      this.device = requireNonNull(device, "device");
      this.vrf = requireNonNull(vrf, "vrf");
      this.sourceProtocol = requireNonNull(sourceProtocol, "sourceProtocol");
      this.targetProtocol = requireNonNull(targetProtocol, "targetProtocol");
      this.routeMapName = routeMapName;
      this.ospfMetricType = ospfMetricType;
      this.seedMetric = seedMetric;
    }
  }

  /** Symbolic BGP peer generated route (e.g., {@code default-originate} for {@code 0.0.0.0/0}). */
  public static final class SymbolicGeneratedRoute {
    @Nonnull public final String device;
    @Nonnull public final String vrf;
    @Nullable public final String peerDevice;
    @Nonnull public final Prefix prefix;
    @Nullable public final String generationPolicy;
    @Nullable public final String attributePolicy;

    public SymbolicGeneratedRoute(
        String device,
        String vrf,
        @Nullable String peerDevice,
        Prefix prefix,
        @Nullable String generationPolicy,
        @Nullable String attributePolicy) {
      this.device = requireNonNull(device, "device");
      this.vrf = requireNonNull(vrf, "vrf");
      this.peerDevice = peerDevice;
      this.prefix = requireNonNull(prefix, "prefix");
      this.generationPolicy = generationPolicy;
      this.attributePolicy = attributePolicy;
    }
  }

  /** Clause inside a newly created / cloned or inserted symbolic route-map overlay. */
  public static final class SyntheticClause {
    public final int seq;
    @Nonnull public final LineAction action;
    @Nonnull public final ImmutableList<String> prefixLists;
    @Nonnull public final ImmutableList<String> communityLists;
    @Nonnull public final ImmutableList<String> asPathLists;

    public SyntheticClause(
        int seq,
        LineAction action,
        Collection<String> prefixLists,
        Collection<String> communityLists,
        Collection<String> asPathLists) {
      this.seq = seq;
      this.action = requireNonNull(action, "action");
      this.prefixLists = ImmutableList.copyOf(prefixLists);
      this.communityLists = ImmutableList.copyOf(communityLists);
      this.asPathLists = ImmutableList.copyOf(asPathLists);
    }
  }

  /** Fine-grained ACL line edit overlay evaluated against real Batfish {@code IpAccessList}s. */
  public static final class SymbolicAclLineEdit {
    public enum Op {
      CREATE,
      ADD,
      DELETE,
      FLIP
    }

    @Nonnull public final Op op;
    @Nullable public final Integer index;
    @Nullable public final LineAction action;
    @Nullable public final String srcPrefix;
    @Nullable public final String dstPrefix;
    @Nullable public final String ipProtocol;
    @Nullable public final String srcPort;
    @Nullable public final String dstPort;
    @Nullable public final String lineName;

    public SymbolicAclLineEdit(
        Op op,
        @Nullable Integer index,
        @Nullable LineAction action,
        @Nullable String srcPrefix,
        @Nullable String dstPrefix,
        @Nullable String ipProtocol,
        @Nullable String srcPort,
        @Nullable String dstPort,
        @Nullable String lineName) {
      this.op = requireNonNull(op, "op");
      this.index = index;
      this.action = action;
      this.srcPrefix = srcPrefix;
      this.dstPrefix = dstPrefix;
      this.ipProtocol = ipProtocol;
      this.srcPort = srcPort;
      this.dstPort = dstPort;
      this.lineName = lineName;
    }
  }

  /** Optional L3/L4 flow header probe used when evaluating interface ACL overlays for a prefix. */
  public static final class SymbolicFlowSpec {
    @Nullable public final Ip srcIp;
    @Nullable public final IpProtocol ipProtocol;
    @Nullable public final Integer srcPort;
    @Nullable public final Integer dstPort;
    @Nullable public final Integer icmpType;
    @Nullable public final Integer icmpCode;

    public SymbolicFlowSpec(
        @Nullable Ip srcIp,
        @Nullable IpProtocol ipProtocol,
        @Nullable Integer srcPort,
        @Nullable Integer dstPort) {
      this(srcIp, ipProtocol, srcPort, dstPort, null, null);
    }

    public SymbolicFlowSpec(
        @Nullable Ip srcIp,
        @Nullable IpProtocol ipProtocol,
        @Nullable Integer srcPort,
        @Nullable Integer dstPort,
        @Nullable Integer icmpType,
        @Nullable Integer icmpCode) {
      this.srcIp = srcIp;
      this.ipProtocol = ipProtocol;
      this.srcPort = srcPort;
      this.dstPort = dstPort;
      this.icmpType = icmpType;
      this.icmpCode = icmpCode;
    }
  }

  /** Ordered community-list entry preserving explicit {@code PERMIT}/{@code DENY} action. */
  public static final class SymbolicCommunityLine {
    @Nonnull public final LineAction action;
    @Nonnull public final StandardCommunity community;

    public SymbolicCommunityLine(LineAction action, StandardCommunity community) {
      this.action = requireNonNull(action, "action");
      this.community = requireNonNull(community, "community");
    }
  }

  /** Selection directive on {@code (device, vrf, prefix)}. */
  public static final class NodeSelectionDirective {
    @Nonnull public final SelectionMode mode;
    @Nonnull public final ImmutableSortedSet<String> preferredPeers;
    @Nonnull public final ImmutableSortedSet<String> forbiddenPeers;
    @Nullable public final RoutingProtocol requiredProtocol;
    @Nonnull public final ImmutableList<SymbolicConstraint> attributeConstraints;
    public final boolean ribAbsenceRequired;

    public NodeSelectionDirective(
        SelectionMode mode,
        Collection<String> preferredPeers,
        Collection<String> forbiddenPeers,
        @Nullable RoutingProtocol requiredProtocol,
        Collection<SymbolicConstraint> attributeConstraints) {
      this(
          mode,
          preferredPeers,
          forbiddenPeers,
          requiredProtocol,
          attributeConstraints,
          mode == SelectionMode.REQUIRE_ABSENT);
    }

    public NodeSelectionDirective(
        SelectionMode mode,
        Collection<String> preferredPeers,
        Collection<String> forbiddenPeers,
        @Nullable RoutingProtocol requiredProtocol,
        Collection<SymbolicConstraint> attributeConstraints,
        boolean ribAbsenceRequired) {
      this.mode = requireNonNull(mode, "mode");
      this.preferredPeers = ImmutableSortedSet.copyOf(preferredPeers);
      this.forbiddenPeers = ImmutableSortedSet.copyOf(forbiddenPeers);
      this.requiredProtocol = requiredProtocol;
      this.attributeConstraints = ImmutableList.copyOf(attributeConstraints);
      this.ribAbsenceRequired = ribAbsenceRequired;
    }
  }

  @Nonnull private final ImmutableSortedSet<String> _localizedTargets;
  @Nonnull private final ImmutableSortedSet<Prefix> _targetPrefixes;
  @Nonnull private final ImmutableList<SymbolicBgpSession> _symbolicSessions;
  @Nonnull private final ImmutableList<SymbolicOrigination> _symbolicOriginations;
  @Nonnull private final ImmutableList<SymbolicIgpOverride> _symbolicIgpOverrides;
  @Nonnull private final ImmutableList<SymbolicRedistribution> _symbolicRedistributions;
  @Nonnull private final ImmutableList<SymbolicGeneratedRoute> _symbolicGeneratedRoutes;
  @Nonnull private final ImmutableSortedMap<String, SymbolicEdgeDirective> _edgeDirectives;
  @Nonnull private final ImmutableSortedMap<String, Boolean> _aclOverrides;
  @Nonnull private final ImmutableSortedMap<String, NodeSelectionDirective> _nodeSelections;
  @Nonnull private final Map<String, Set<Integer>> _skippedClauses;
  @Nonnull private final Map<String, Set<Integer>> _flippedClauses;
  @Nonnull private final Map<String, Map<Integer, Map<String, String>>> _reboundObjects;
  @Nonnull private final Map<String, Map<Integer, Map<String, String>>> _clauseAttrOverrides;
  @Nonnull private final Map<String, List<RouteFilterLine>> _addedPrefixListLines;
  @Nonnull private final Map<String, List<RouteFilterLine>> _syntheticPrefixListLines;
  @Nonnull private final Map<String, List<SymbolicCommunityLine>> _addedCommunityListLines;
  @Nonnull private final Map<String, List<SymbolicCommunityLine>> _syntheticCommunityListLines;
  @Nonnull private final Map<String, Set<Prefix>> _prependedPermitPrefixes;
  @Nonnull private final Map<String, List<SyntheticClause>> _syntheticRouteMaps;
  @Nonnull private final Map<String, List<SyntheticClause>> _insertedClauses;
  @Nonnull private final ImmutableSortedMap<String, String> _attachedPeerPolicies;
  @Nonnull private final Map<String, List<SymbolicAclLineEdit>> _aclLineEdits;
  @Nonnull private final ImmutableSortedMap<String, String> _ifaceAclBindings;
  @Nonnull private final ImmutableSortedMap<Prefix, SymbolicFlowSpec> _flowSpecs;

  private SymbolicRepairPlan(Builder b) {
    _localizedTargets = ImmutableSortedSet.copyOf(b._localizedTargets);
    _targetPrefixes = ImmutableSortedSet.copyOf(b._targetPrefixes);
    _symbolicSessions = ImmutableList.copyOf(b._symbolicSessions);
    _symbolicOriginations = ImmutableList.copyOf(b._symbolicOriginations);
    _symbolicIgpOverrides = ImmutableList.copyOf(b._symbolicIgpOverrides);
    _symbolicRedistributions = ImmutableList.copyOf(b._symbolicRedistributions);
    _symbolicGeneratedRoutes = ImmutableList.copyOf(b._symbolicGeneratedRoutes);
    _edgeDirectives = ImmutableSortedMap.copyOf(b._edgeDirectives);
    _aclOverrides = ImmutableSortedMap.copyOf(b._aclOverrides);
    _nodeSelections = ImmutableSortedMap.copyOf(b._nodeSelections);
    _skippedClauses = deepCopyIntSets(b._skippedClauses);
    _flippedClauses = deepCopyIntSets(b._flippedClauses);
    _reboundObjects = deepCopyNestedStringMaps(b._reboundObjects);
    _clauseAttrOverrides = deepCopyNestedStringMaps(b._clauseAttrOverrides);
    _addedPrefixListLines = deepCopyPrefixLineLists(b._addedPrefixListLines);
    _syntheticPrefixListLines = deepCopyPrefixLineLists(b._syntheticPrefixListLines);
    _addedCommunityListLines = deepCopyCommLineLists(b._addedCommunityListLines);
    _syntheticCommunityListLines = deepCopyCommLineLists(b._syntheticCommunityListLines);
    _prependedPermitPrefixes = deepCopyPrefixSets(b._prependedPermitPrefixes);
    _syntheticRouteMaps = deepCopyClauseLists(b._syntheticRouteMaps);
    _insertedClauses = deepCopyClauseLists(b._insertedClauses);
    _attachedPeerPolicies = ImmutableSortedMap.copyOf(b._attachedPeerPolicies);
    _aclLineEdits = deepCopyAclEditLists(b._aclLineEdits);
    _ifaceAclBindings = ImmutableSortedMap.copyOf(b._ifaceAclBindings);
    _flowSpecs = ImmutableSortedMap.copyOf(b._flowSpecs);
  }

  private static Map<String, List<RouteFilterLine>> deepCopyPrefixLineLists(
      Map<String, List<RouteFilterLine>> src) {
    Map<String, List<RouteFilterLine>> out = new TreeMap<>();
    for (Map.Entry<String, List<RouteFilterLine>> e : src.entrySet()) {
      out.put(e.getKey(), ImmutableList.copyOf(e.getValue()));
    }
    return Collections.unmodifiableMap(out);
  }

  private static Map<String, List<SymbolicCommunityLine>> deepCopyCommLineLists(
      Map<String, List<SymbolicCommunityLine>> src) {
    Map<String, List<SymbolicCommunityLine>> out = new TreeMap<>();
    for (Map.Entry<String, List<SymbolicCommunityLine>> e : src.entrySet()) {
      out.put(e.getKey(), ImmutableList.copyOf(e.getValue()));
    }
    return Collections.unmodifiableMap(out);
  }

  private static Map<String, List<SyntheticClause>> deepCopyClauseLists(
      Map<String, List<SyntheticClause>> src) {
    Map<String, List<SyntheticClause>> out = new TreeMap<>();
    for (Map.Entry<String, List<SyntheticClause>> e : src.entrySet()) {
      out.put(e.getKey(), ImmutableList.copyOf(e.getValue()));
    }
    return Collections.unmodifiableMap(out);
  }

  private static Map<String, List<SymbolicAclLineEdit>> deepCopyAclEditLists(
      Map<String, List<SymbolicAclLineEdit>> src) {
    Map<String, List<SymbolicAclLineEdit>> out = new TreeMap<>();
    for (Map.Entry<String, List<SymbolicAclLineEdit>> e : src.entrySet()) {
      out.put(e.getKey(), ImmutableList.copyOf(e.getValue()));
    }
    return Collections.unmodifiableMap(out);
  }

  private static Map<String, Set<Integer>> deepCopyIntSets(Map<String, Set<Integer>> src) {
    Map<String, Set<Integer>> out = new TreeMap<>();
    for (Map.Entry<String, Set<Integer>> e : src.entrySet()) {
      out.put(e.getKey(), ImmutableSortedSet.copyOf(e.getValue()));
    }
    return Collections.unmodifiableMap(out);
  }

  private static Map<String, Set<Prefix>> deepCopyPrefixSets(Map<String, Set<Prefix>> src) {
    Map<String, Set<Prefix>> out = new TreeMap<>();
    for (Map.Entry<String, Set<Prefix>> e : src.entrySet()) {
      out.put(e.getKey(), ImmutableSortedSet.copyOf(e.getValue()));
    }
    return Collections.unmodifiableMap(out);
  }

  private static Map<String, Map<Integer, Map<String, String>>> deepCopyNestedStringMaps(
      Map<String, Map<Integer, Map<String, String>>> src) {
    Map<String, Map<Integer, Map<String, String>>> out = new TreeMap<>();
    for (Map.Entry<String, Map<Integer, Map<String, String>>> e : src.entrySet()) {
      Map<Integer, Map<String, String>> bySeq = new TreeMap<>();
      for (Map.Entry<Integer, Map<String, String>> se : e.getValue().entrySet()) {
        bySeq.put(se.getKey(), ImmutableSortedMap.copyOf(se.getValue()));
      }
      out.put(e.getKey(), Collections.unmodifiableMap(bySeq));
    }
    return Collections.unmodifiableMap(out);
  }

  public static String edgeKey(String vrf, String sender, String receiver, Prefix prefix) {
    return vrf + "|" + sender + "|" + receiver + "|" + prefix;
  }

  public static String nodeKey(String device, String vrf, Prefix prefix) {
    return device + "|" + vrf + "|" + prefix;
  }

  public static String aclKey(String device, String vrf, String iface, Prefix prefix) {
    return device + "|" + vrf + "|" + iface + "|" + prefix;
  }

  /** Normalizes a config object identifier to canonical pipe-delimited {@code dev|kind|name}. */
  public static String normalizeTarget(String objId) {
    return objId.replace(':', '|');
  }

  @Nonnull
  public SortedSet<String> getLocalizedTargets() {
    return _localizedTargets;
  }

  public boolean isLocalizedTarget(String objId) {
    return _localizedTargets.contains(normalizeTarget(objId));
  }

  @Nonnull
  public SortedSet<Prefix> getTargetPrefixes() {
    return _targetPrefixes;
  }

  @Nonnull
  public List<SymbolicBgpSession> getSymbolicSessions() {
    return _symbolicSessions;
  }

  @Nonnull
  public List<SymbolicOrigination> getSymbolicOriginations() {
    return _symbolicOriginations;
  }

  @Nonnull
  public List<SymbolicIgpOverride> getSymbolicIgpOverrides() {
    return _symbolicIgpOverrides;
  }

  @Nonnull
  public List<SymbolicRedistribution> getSymbolicRedistributions() {
    return _symbolicRedistributions;
  }

  @Nonnull
  public List<SymbolicGeneratedRoute> getSymbolicGeneratedRoutes() {
    return _symbolicGeneratedRoutes;
  }

  public static String peerPolicyKey(String vrf, String owner, String peer, String direction) {
    return vrf + "|" + owner + "|" + peer + "|" + direction;
  }

  public static String ifaceAclKey(String device, String iface, String direction) {
    return device + "|" + iface + "|" + direction;
  }

  @Nullable
  public String getAttachedPeerPolicy(String vrf, String owner, String peer, String direction) {
    return _attachedPeerPolicies.get(peerPolicyKey(vrf, owner, peer, direction));
  }

  @Nonnull
  public SortedMap<String, String> getAttachedPeerPolicies() {
    return _attachedPeerPolicies;
  }

  public boolean hasAnyIfaceAclBinding(String device, String iface) {
    return _ifaceAclBindings.containsKey(ifaceAclKey(device, iface, "in"))
        || _ifaceAclBindings.containsKey(ifaceAclKey(device, iface, "out"));
  }

  @Nonnull
  public SortedMap<String, String> getIfaceAclBindings() {
    return _ifaceAclBindings;
  }

  public boolean hasSyntheticRouteMap(String owner, String rmName) {
    return _syntheticRouteMaps.containsKey(
        PolicySliceInspector.configKey(owner, "route_map", rmName));
  }

  @Nonnull
  public List<SyntheticClause> getSyntheticRouteMapClauses(String owner, String rmName) {
    return _syntheticRouteMaps.getOrDefault(
        PolicySliceInspector.configKey(owner, "route_map", rmName), Collections.emptyList());
  }

  @Nonnull
  public List<SyntheticClause> getInsertedClauses(String owner, String rmName) {
    return _insertedClauses.getOrDefault(
        PolicySliceInspector.configKey(owner, "route_map", rmName), Collections.emptyList());
  }

  @Nonnull
  public Set<StandardCommunity> getExtraCommunityListEntries(String owner, String clName) {
    String k = PolicySliceInspector.configKey(owner, "community_list", clName);
    Set<StandardCommunity> out = new TreeSet<>();
    for (SymbolicCommunityLine line :
        _addedCommunityListLines.getOrDefault(k, Collections.emptyList())) {
      if (line.action == LineAction.PERMIT) {
        out.add(line.community);
      }
    }
    for (SymbolicCommunityLine line :
        _syntheticCommunityListLines.getOrDefault(k, Collections.emptyList())) {
      if (line.action == LineAction.PERMIT) {
        out.add(line.community);
      }
    }
    return out;
  }

  public boolean isCommunityAddedToCommunityList(
      String owner, String clName, StandardCommunity comm) {
    String k = PolicySliceInspector.configKey(owner, "community_list", clName);
    for (SymbolicCommunityLine line :
        _addedCommunityListLines.getOrDefault(k, Collections.emptyList())) {
      if (line.community.equals(comm)) {
        return line.action == LineAction.PERMIT;
      }
    }
    for (SymbolicCommunityLine line :
        _syntheticCommunityListLines.getOrDefault(k, Collections.emptyList())) {
      if (line.community.equals(comm)) {
        return line.action == LineAction.PERMIT;
      }
    }
    return false;
  }

  public boolean hasAnyAclLineEdits() {
    return !_aclLineEdits.isEmpty();
  }

  public boolean hasAclLineEdits(String owner, String aclName) {
    return _aclLineEdits.containsKey(PolicySliceInspector.configKey(owner, "acl", aclName));
  }

  @Nonnull
  public List<SymbolicAclLineEdit> getAclLineEdits(String owner, String aclName) {
    return _aclLineEdits.getOrDefault(
        PolicySliceInspector.configKey(owner, "acl", aclName), Collections.emptyList());
  }

  public boolean hasIfaceAclBinding(String device, String iface, String direction) {
    return _ifaceAclBindings.containsKey(ifaceAclKey(device, iface, direction));
  }

  /**
   * Returns attached ACL name, or {@code ""} when explicitly detached, or {@code null} if unset.
   */
  @Nullable
  public String getIfaceAclBinding(String device, String iface, String direction) {
    return _ifaceAclBindings.get(ifaceAclKey(device, iface, direction));
  }

  public boolean hasFlowSpecs() {
    return !_flowSpecs.isEmpty();
  }

  @Nullable
  public SymbolicFlowSpec getFlowSpec(Prefix prefix) {
    return _flowSpecs.get(prefix);
  }

  @Nonnull
  public SortedMap<String, SymbolicEdgeDirective> getEdgeDirectives() {
    return _edgeDirectives;
  }

  @Nullable
  public SymbolicEdgeDirective getEdgeDirective(
      String vrf, String sender, String receiver, Prefix prefix) {
    return _edgeDirectives.get(edgeKey(vrf, sender, receiver, prefix));
  }

  @Nonnull
  public SortedMap<String, Boolean> getAclOverrides() {
    return _aclOverrides;
  }

  @Nullable
  public Boolean getAclOverride(String device, String vrf, String iface, Prefix prefix) {
    return _aclOverrides.get(aclKey(device, vrf, iface, prefix));
  }

  @Nonnull
  public SortedMap<String, NodeSelectionDirective> getNodeSelections() {
    return _nodeSelections;
  }

  @Nullable
  public NodeSelectionDirective getNodeSelection(String device, String vrf, Prefix prefix) {
    return _nodeSelections.get(nodeKey(device, vrf, prefix));
  }

  public boolean hasClauseOverlay(String owner, String rmName) {
    String k = PolicySliceInspector.configKey(owner, "route_map", rmName);
    return _skippedClauses.containsKey(k)
        || _flippedClauses.containsKey(k)
        || _reboundObjects.containsKey(k)
        || _clauseAttrOverrides.containsKey(k)
        || _prependedPermitPrefixes.containsKey(k)
        || _syntheticRouteMaps.containsKey(k)
        || _insertedClauses.containsKey(k);
  }

  public boolean isClauseSkipped(String owner, String rmName, int seq) {
    String k = PolicySliceInspector.configKey(owner, "route_map", rmName);
    return _skippedClauses.getOrDefault(k, Collections.emptySet()).contains(seq);
  }

  public boolean isClauseFlipped(String owner, String rmName, int seq) {
    String k = PolicySliceInspector.configKey(owner, "route_map", rmName);
    return _flippedClauses.getOrDefault(k, Collections.emptySet()).contains(seq);
  }

  @Nonnull
  public Map<String, String> getReboundObjects(String owner, String rmName, int seq) {
    String k = PolicySliceInspector.configKey(owner, "route_map", rmName);
    return _reboundObjects
        .getOrDefault(k, Collections.emptyMap())
        .getOrDefault(seq, Collections.emptyMap());
  }

  @Nonnull
  public Map<String, String> getClauseAttributeOverrides(String owner, String rmName, int seq) {
    String k = PolicySliceInspector.configKey(owner, "route_map", rmName);
    return _clauseAttrOverrides
        .getOrDefault(k, Collections.emptyMap())
        .getOrDefault(seq, Collections.emptyMap());
  }

  public boolean hasPrefixListOverlay(String owner, String plName) {
    String k = PolicySliceInspector.configKey(owner, "prefix_list", plName);
    return _addedPrefixListLines.containsKey(k) || _syntheticPrefixListLines.containsKey(k);
  }

  @Nonnull
  public List<RouteFilterLine> getAddedPrefixListLines(String owner, String plName) {
    String k = PolicySliceInspector.configKey(owner, "prefix_list", plName);
    return _addedPrefixListLines.getOrDefault(k, Collections.emptyList());
  }

  @Nonnull
  public List<RouteFilterLine> getSyntheticPrefixListLines(String owner, String plName) {
    String k = PolicySliceInspector.configKey(owner, "prefix_list", plName);
    return _syntheticPrefixListLines.getOrDefault(k, Collections.emptyList());
  }

  public boolean hasSyntheticPrefixList(String owner, String plName) {
    String k = PolicySliceInspector.configKey(owner, "prefix_list", plName);
    return _syntheticPrefixListLines.containsKey(k);
  }

  public boolean hasCommunityListOverlay(String owner, String clName) {
    String k = PolicySliceInspector.configKey(owner, "community_list", clName);
    return _addedCommunityListLines.containsKey(k) || _syntheticCommunityListLines.containsKey(k);
  }

  @Nonnull
  public List<SymbolicCommunityLine> getAddedCommunityListLines(String owner, String clName) {
    String k = PolicySliceInspector.configKey(owner, "community_list", clName);
    return _addedCommunityListLines.getOrDefault(k, Collections.emptyList());
  }

  @Nonnull
  public List<SymbolicCommunityLine> getSyntheticCommunityListLines(String owner, String clName) {
    String k = PolicySliceInspector.configKey(owner, "community_list", clName);
    return _syntheticCommunityListLines.getOrDefault(k, Collections.emptyList());
  }

  public boolean hasSyntheticCommunityList(String owner, String clName) {
    String k = PolicySliceInspector.configKey(owner, "community_list", clName);
    return _syntheticCommunityListLines.containsKey(k);
  }

  public boolean isPrefixPrependedPermit(String owner, String rmName, Prefix prefix) {
    String k = PolicySliceInspector.configKey(owner, "route_map", rmName);
    return _prependedPermitPrefixes.getOrDefault(k, Collections.emptySet()).contains(prefix);
  }

  @Nonnull
  public static Builder builder() {
    return new Builder();
  }

  /**
   * Builds a {@link SymbolicRepairPlan} directly from the outcome of distributed {@code REQUEST /
   * OFFER / REPLY} communication ({@link DerivationStep}s / {@link Option}s) and violated {@link
   * NetworkIntent}s without applying concrete edits to {@code baseSnapshot}.
   */
  @Nonnull
  public static SymbolicRepairPlan fromReactivePlan(
      SimulationSnapshot baseSnapshot,
      PolicySliceInspector baseInspector,
      Collection<NetworkIntent> violatedIntents,
      Collection<Option> options,
      Collection<DerivationStep> derivationSteps) {
    return fromReactivePlan(
        baseSnapshot, baseInspector, violatedIntents, options, derivationSteps, null);
  }

  /**
   * Builds a {@link SymbolicRepairPlan} from distributed reactive {@link Option}s / {@link
   * DerivationStep}s and an optional deduplicated {@code normalizedEdits} bundle.
   */
  @Nonnull
  public static SymbolicRepairPlan fromReactivePlan(
      SimulationSnapshot baseSnapshot,
      PolicySliceInspector baseInspector,
      Collection<NetworkIntent> violatedIntents,
      Collection<Option> options,
      Collection<DerivationStep> derivationSteps,
      @Nullable Collection<StarLoomEdit> normalizedEdits) {
    requireNonNull(baseSnapshot, "baseSnapshot");
    requireNonNull(baseInspector, "baseInspector");
    Builder b = builder();
    Map<String, Set<String>> preferredByNode = new LinkedHashMap<>();
    Map<String, Set<String>> forbiddenByNode = new LinkedHashMap<>();
    Map<String, SelectionMode> modeByNode = new LinkedHashMap<>();
    Map<String, Boolean> ribAbsenceByNode = new LinkedHashMap<>();
    Map<String, RoutingProtocol> protoByNode = new LinkedHashMap<>();
    Map<String, List<SymbolicConstraint>> attrByNode = new LinkedHashMap<>();

    // 1. Seed target prefixes and selection directives from violated intents.
    Set<Prefix> inferredPrefixes = new TreeSet<>();
    for (NetworkIntent intent : violatedIntents) {
      for (Prefix p : intent.getTarget().getMembers()) {
        b.addTargetPrefix(p);
        inferredPrefixes.add(p);
        String nk = nodeKey(intent.getDevice(), intent.getVrf(), p);
        for (SymbolicConstraint g : intent.getGoalConstraints()) {
          ingestConstraintDirective(
              nk,
              g,
              modeByNode,
              ribAbsenceByNode,
              preferredByNode,
              forbiddenByNode,
              protoByNode,
              attrByNode);
        }
      }
    }

    // 2. Collect all Options (from both direct options and derivation steps).
    List<Option> allOpts = new ArrayList<>(options);
    for (DerivationStep step : derivationSteps) {
      if (!allOpts.contains(step.getOption())) {
        allOpts.add(step.getOption());
      }
    }

    // 3. Extract localizedTargets, symbolic channels, and symbolic edge/node directives.
    for (Option opt : allOpts) {
      for (String w : opt.getWrittenObjects()) {
        b.addLocalizedTarget(w);
      }
      for (NetworkIntent residual : opt.getResidualViolations()) {
        for (Prefix p : residual.getTarget().getMembers()) {
          b.addTargetPrefix(p);
          inferredPrefixes.add(p);
        }
      }
      for (SymbolicConstraint c : opt.getObserved()) {
        for (Prefix p : c.getLhs().getTarget().getMembers()) {
          b.addTargetPrefix(p);
          inferredPrefixes.add(p);
          String nk = nodeKey(c.getLhs().getDevice(), c.getLhs().getVrf(), p);
          ingestConstraintDirective(
              nk,
              c,
              modeByNode,
              ribAbsenceByNode,
              preferredByNode,
              forbiddenByNode,
              protoByNode,
              attrByNode);
        }
      }
      for (SymbolicConstraint a : opt.getAssume()) {
        for (Prefix p : a.getLhs().getTarget().getMembers()) {
          b.addTargetPrefix(p);
          inferredPrefixes.add(p);
        }
      }
      if (normalizedEdits == null) {
        ingestOptionEdits(baseSnapshot, opt, b);
      }
    }
    if (normalizedEdits != null) {
      ingestEdits(baseSnapshot, normalizedEdits, inferredPrefixes, b);
    }

    // 4. Materialize merged per-node selection directives.
    Set<String> allNodeKeys = new TreeSet<>();
    allNodeKeys.addAll(modeByNode.keySet());
    allNodeKeys.addAll(preferredByNode.keySet());
    allNodeKeys.addAll(forbiddenByNode.keySet());
    allNodeKeys.addAll(protoByNode.keySet());
    allNodeKeys.addAll(attrByNode.keySet());
    for (String nk : allNodeKeys) {
      SelectionMode mode = modeByNode.getOrDefault(nk, SelectionMode.FREE);
      Set<String> pref = preferredByNode.getOrDefault(nk, Collections.emptySet());
      if (!pref.isEmpty() && mode != SelectionMode.REQUIRE_ABSENT) {
        mode = SelectionMode.PREFER_PEERS;
      }
      b.putNodeSelectionKey(
          nk,
          new NodeSelectionDirective(
              mode,
              pref,
              forbiddenByNode.getOrDefault(nk, Collections.emptySet()),
              protoByNode.get(nk),
              attrByNode.getOrDefault(nk, Collections.emptyList()),
              Boolean.TRUE.equals(ribAbsenceByNode.get(nk))));
    }
    return b.build();
  }

  private static RouteFilterLine buildPrefixFilterLine(
      LineAction action, Prefix prefix, Map<String, String> params) {
    String geStr = params.get("ge");
    String leStr = params.get("le");
    Integer ge = geStr != null && !geStr.trim().isEmpty() ? Integer.parseInt(geStr.trim()) : null;
    Integer le = leStr != null && !leStr.trim().isEmpty() ? Integer.parseInt(leStr.trim()) : null;
    int minLen = ge != null ? ge : prefix.getPrefixLength();
    int maxLen = le != null ? le : (ge != null ? Prefix.MAX_PREFIX_LENGTH : minLen);
    return new RouteFilterLine(action, IpWildcard.create(prefix), new SubRange(minLen, maxLen));
  }

  private static void ingestConstraintDirective(
      String nk,
      SymbolicConstraint g,
      Map<String, SelectionMode> modeByNode,
      Map<String, Boolean> ribAbsenceByNode,
      Map<String, Set<String>> preferredByNode,
      Map<String, Set<String>> forbiddenByNode,
      Map<String, RoutingProtocol> protoByNode,
      Map<String, List<SymbolicConstraint>> attrByNode) {
    RouteField field = g.getLhs().getField();
    ConstraintOp op = g.getOp();
    ConstraintValue rhs = g.getRhs();
    if (field == RouteField.PRESENT && rhs.getKind() == ConstraintValue.Kind.BOOLEAN) {
      boolean want = (op == ConstraintOp.EQ) == Boolean.TRUE.equals(rhs.getBoolValue());
      if (want) {
        modeByNode.putIfAbsent(nk, SelectionMode.REQUIRE_PRESENT);
      } else {
        if (g.getLhs().getStage() == ObservationStage.BEST_ROUTE) {
          ribAbsenceByNode.put(nk, true);
          modeByNode.put(nk, SelectionMode.REQUIRE_ABSENT);
        } else {
          // Forwarding-stage isolation allows a control-plane RIB entry blocked by a data-plane
          // ACL; keep REQUIRE_PRESENT if a control-plane goal also demands RIB presence.
          modeByNode.putIfAbsent(nk, SelectionMode.REQUIRE_ABSENT);
        }
      }
    } else if (field == RouteField.WAYPOINT_ALL_PATHS
        && rhs.getKind() == ConstraintValue.Kind.BOOLEAN) {
      boolean want = (op == ConstraintOp.EQ) == Boolean.TRUE.equals(rhs.getBoolValue());
      if (want) {
        modeByNode.putIfAbsent(nk, SelectionMode.REQUIRE_PRESENT);
      }
    } else if (field == RouteField.PROTOCOL
        && op == ConstraintOp.EQ
        && rhs.getKind() == ConstraintValue.Kind.PROTOCOL) {
      protoByNode.put(nk, rhs.getProtocolValue());
      modeByNode.putIfAbsent(nk, SelectionMode.REQUIRE_PRESENT);
    } else if (field == RouteField.NEXT_HOPS) {
      if ((op == ConstraintOp.CONTAINS || op == ConstraintOp.EQ)
          && rhs.getKind() == ConstraintValue.Kind.STRING) {
        preferredByNode.computeIfAbsent(nk, k -> new TreeSet<>()).add(rhs.getStringValue());
      } else if ((op == ConstraintOp.EQ || op == ConstraintOp.CONTAINS_ALL)
          && rhs.getKind() == ConstraintValue.Kind.STRING_SET) {
        preferredByNode.computeIfAbsent(nk, k -> new TreeSet<>()).addAll(rhs.getStringSet());
      } else if (op == ConstraintOp.NOT_CONTAINS && rhs.getKind() == ConstraintValue.Kind.STRING) {
        forbiddenByNode.computeIfAbsent(nk, k -> new TreeSet<>()).add(rhs.getStringValue());
      } else if (op == ConstraintOp.DISJOINT_FROM
          && rhs.getKind() == ConstraintValue.Kind.STRING_SET) {
        forbiddenByNode.computeIfAbsent(nk, k -> new TreeSet<>()).addAll(rhs.getStringSet());
      }
    } else if (g.getLhs().getStage() == ObservationStage.BEST_ROUTE) {
      attrByNode.computeIfAbsent(nk, k -> new ArrayList<>()).add(g);
    }
  }

  private static void ingestOptionEdits(SimulationSnapshot baseSnapshot, Option opt, Builder b) {
    // Infer target prefixes for this option from observed goals and assumes.
    Set<Prefix> optPrefixes = new TreeSet<>();
    for (SymbolicConstraint c : opt.getObserved()) {
      optPrefixes.addAll(c.getLhs().getTarget().getMembers());
    }
    if (optPrefixes.isEmpty()) {
      for (SymbolicConstraint a : opt.getAssume()) {
        optPrefixes.addAll(a.getLhs().getTarget().getMembers());
      }
    }
    ingestEdits(baseSnapshot, opt.getEdits(), optPrefixes, b);
  }

  private static String resolveEditVrf(
      SimulationSnapshot baseSnapshot, StarLoomEdit edit, @Nullable String ifaceName) {
    String explicitVrf = edit.getParams().get("vrf");
    if (explicitVrf != null && !explicitVrf.trim().isEmpty()) {
      return explicitVrf.trim();
    }
    if (ifaceName != null) {
      Configuration cfg = baseSnapshot.getConfigurations().get(edit.getDevice());
      Interface iface = cfg == null ? null : cfg.getAllInterfaces().get(ifaceName);
      if (iface != null && iface.getVrfName() != null) {
        return iface.getVrfName();
      }
    }
    return Configuration.DEFAULT_VRF_NAME;
  }

  private static void ingestEdits(
      SimulationSnapshot baseSnapshot,
      Collection<StarLoomEdit> edits,
      Set<Prefix> optPrefixes,
      Builder b) {
    // Track newly created route-maps and peer policy attachments.
    Set<String> createdRouteMaps = new TreeSet<>();
    for (StarLoomEdit edit : edits) {
      b.addLocalizedTarget(editToTargetId(edit));
      String vrf = resolveEditVrf(baseSnapshot, edit, null);
      switch (edit.getKind()) {
        case ADD_EBGP_PEER:
        case ADD_IBGP_PEER:
          {
            String peer = edit.getParams().get("peerDevice");
            if (peer == null) {
              peer = edit.getTargetObject();
            }
            boolean isIbgp = edit.getKind() == StarLoomEdit.Kind.ADD_IBGP_PEER;
            boolean nhs = "true".equalsIgnoreCase(edit.getParams().get("nextHopSelf"));
            b.addSymbolicSession(
                new SymbolicBgpSession(vrf, edit.getDevice(), peer, isIbgp, nhs, nhs));
            break;
          }
        case ADD_BGP_NETWORK:
          {
            String pStr = edit.getParams().get("prefix");
            if (pStr != null) {
              Prefix p = Prefix.parse(pStr);
              b.addTargetPrefix(p);
              b.addSymbolicOrigination(
                  new SymbolicOrigination(
                      edit.getDevice(), vrf, p, RoutingProtocol.BGP, null, null, 20L, 0L, false));
            }
            break;
          }
        case ADD_STATIC_ROUTE:
        case DELETE_STATIC_ROUTE:
          {
            String pStr = edit.getParams().get("prefix");
            if (pStr != null) {
              Prefix p = Prefix.parse(pStr);
              b.addTargetPrefix(p);
              String nhPeer = edit.getParams().get("nextHopDevice");
              String nhIpStr = edit.getParams().get("nextHopIp");
              Ip nhIp = nhIpStr == null || nhIpStr.trim().isEmpty() ? null : Ip.parse(nhIpStr);
              String nhIface = edit.getParams().get("nextHopInterface");
              if (nhIface != null && nhIface.trim().isEmpty()) {
                nhIface = null;
              }
              boolean discard =
                  Boolean.parseBoolean(edit.getParams().getOrDefault("discard", "false"));
              String adminStr = edit.getParams().get("admin");
              if (adminStr == null || adminStr.trim().isEmpty()) {
                adminStr = edit.getParams().get("adminDistance");
              }
              Long explicitAdmin =
                  adminStr != null && !adminStr.trim().isEmpty()
                      ? Long.parseLong(adminStr.trim())
                      : null;
              long ad = explicitAdmin != null ? explicitAdmin : 1L;
              boolean isDelete = edit.getKind() == StarLoomEdit.Kind.DELETE_STATIC_ROUTE;
              b.addSymbolicOrigination(
                  new SymbolicOrigination(
                      edit.getDevice(),
                      vrf,
                      p,
                      RoutingProtocol.STATIC,
                      nhPeer,
                      nhIp,
                      nhIface,
                      ad,
                      isDelete ? explicitAdmin : null,
                      0L,
                      isDelete,
                      discard));
            }
            break;
          }
        case SET_OSPF_COST:
        case SET_OSPF_PASSIVE:
        case SET_ISIS_METRIC:
          {
            String iface = edit.getParams().getOrDefault("interface", edit.getTargetObject());
            String igpVrf = resolveEditVrf(baseSnapshot, edit, iface);
            RoutingProtocol proto =
                edit.getKind() == StarLoomEdit.Kind.SET_ISIS_METRIC
                    ? RoutingProtocol.ISIS_L2
                    : RoutingProtocol.OSPF;
            Long cost = null;
            Boolean passive = null;
            if (edit.getKind() == StarLoomEdit.Kind.SET_OSPF_COST
                || edit.getKind() == StarLoomEdit.Kind.SET_ISIS_METRIC) {
              String val = edit.getParams().getOrDefault("cost", edit.getParams().get("metric"));
              if (val != null && !val.isEmpty()) {
                cost = Long.parseLong(val.trim());
              }
            } else {
              passive = Boolean.parseBoolean(edit.getParams().getOrDefault("passive", "false"));
            }
            b.addSymbolicIgpOverride(
                new SymbolicIgpOverride(edit.getDevice(), igpVrf, iface, proto, cost, passive));
            break;
          }
        case CREATE_ROUTE_MAP:
          {
            String rmKey =
                PolicySliceInspector.configKey(
                    edit.getDevice(), "route_map", edit.getTargetObject());
            createdRouteMaps.add(rmKey);
            b.createSyntheticRouteMap(rmKey);
            break;
          }
        case ATTACH_PEER_POLICY:
          {
            String peer = edit.getParams().get("peerDevice");
            String dir = edit.getParams().get("direction");
            String rm = edit.getParams().getOrDefault("routeMap", edit.getTargetObject());
            if (peer != null && dir != null && rm != null) {
              String normDir =
                  "out".equalsIgnoreCase(dir) || "export".equalsIgnoreCase(dir)
                      ? "export"
                      : "import";
              b.putAttachedPeerPolicy(vrf, edit.getDevice(), peer, normDir, rm);
            }
            break;
          }
        case DETACH_PEER_POLICY:
          {
            String peer = edit.getParams().get("peerDevice");
            String dir = edit.getParams().get("direction");
            if (peer != null && dir != null) {
              String normDir =
                  "out".equalsIgnoreCase(dir) || "export".equalsIgnoreCase(dir)
                      ? "export"
                      : "import";
              b.putAttachedPeerPolicy(vrf, edit.getDevice(), peer, normDir, "");
            }
            break;
          }
        case CREATE_ACL:
          {
            String aclKey =
                PolicySliceInspector.configKey(edit.getDevice(), "acl", edit.getTargetObject());
            b.addAclLineEdit(
                aclKey,
                new SymbolicAclLineEdit(
                    SymbolicAclLineEdit.Op.CREATE, null, null, null, null, null, null, null, null));
            break;
          }
        case ATTACH_INTERFACE_ACL:
          {
            String dir = normalizeAclDir(edit.getParams().get("direction"));
            String aclName = edit.getParams().get("aclName");
            if (dir != null && aclName != null) {
              b.putIfaceAclBinding(edit.getDevice(), edit.getTargetObject(), dir, aclName);
            }
            break;
          }
        case DETACH_INTERFACE_ACL:
          {
            String dir = normalizeAclDir(edit.getParams().get("direction"));
            if (dir != null) {
              b.putIfaceAclBinding(edit.getDevice(), edit.getTargetObject(), dir, "");
            } else {
              b.putIfaceAclBinding(edit.getDevice(), edit.getTargetObject(), "in", "");
              b.putIfaceAclBinding(edit.getDevice(), edit.getTargetObject(), "out", "");
            }
            break;
          }
        case ADD_ACL_LINE:
          {
            String aclKey =
                PolicySliceInspector.configKey(edit.getDevice(), "acl", edit.getTargetObject());
            Map<String, String> ep = edit.getParams();
            Integer idx =
                ep.containsKey("index") && !ep.get("index").trim().isEmpty()
                    ? Integer.parseInt(ep.get("index").trim())
                    : null;
            LineAction act =
                LineAction.valueOf(
                    ep.getOrDefault("action", "PERMIT").trim().toUpperCase(Locale.ROOT));
            b.addAclLineEdit(
                aclKey,
                new SymbolicAclLineEdit(
                    SymbolicAclLineEdit.Op.ADD,
                    idx,
                    act,
                    ep.get("srcPrefix"),
                    ep.get("dstPrefix"),
                    ep.get("ipProtocol"),
                    ep.get("srcPort"),
                    ep.get("dstPort"),
                    ep.get("name")));
            break;
          }
        case DELETE_ACL_LINE:
          {
            String aclKey =
                PolicySliceInspector.configKey(edit.getDevice(), "acl", edit.getTargetObject());
            String idxStr = edit.getParams().get("index");
            if (idxStr != null && !idxStr.trim().isEmpty()) {
              b.addAclLineEdit(
                  aclKey,
                  new SymbolicAclLineEdit(
                      SymbolicAclLineEdit.Op.DELETE,
                      Integer.parseInt(idxStr.trim()),
                      null,
                      null,
                      null,
                      null,
                      null,
                      null,
                      null));
            }
            break;
          }
        case FLIP_ACL_LINE:
          {
            String aclKey =
                PolicySliceInspector.configKey(edit.getDevice(), "acl", edit.getTargetObject());
            String idxStr = edit.getParams().get("index");
            if (idxStr != null && !idxStr.trim().isEmpty()) {
              b.addAclLineEdit(
                  aclKey,
                  new SymbolicAclLineEdit(
                      SymbolicAclLineEdit.Op.FLIP,
                      Integer.parseInt(idxStr.trim()),
                      null,
                      null,
                      null,
                      null,
                      null,
                      null,
                      null));
            }
            break;
          }
        default:
          break;
      }
    }

    // Translate policy edits into exact clause-level overlays (both existing and synthetic RMs).
    for (StarLoomEdit edit : edits) {
      String rmKey =
          PolicySliceInspector.configKey(edit.getDevice(), "route_map", edit.getTargetObject());
      switch (edit.getKind()) {
        case CREATE_PREFIX_LIST:
          {
            String plKey =
                PolicySliceInspector.configKey(
                    edit.getDevice(), "prefix_list", edit.getTargetObject());
            LineAction act =
                LineAction.valueOf(
                    edit.getParams()
                        .getOrDefault("action", "PERMIT")
                        .trim()
                        .toUpperCase(Locale.ROOT));
            String pfxs = edit.getParams().getOrDefault("prefixes", "");
            b.ensureSyntheticPrefixList(plKey);
            for (String tok : pfxs.split(",")) {
              if (!tok.trim().isEmpty()) {
                Prefix pfx = Prefix.parse(tok.trim());
                b.addSyntheticPrefixListLine(
                    plKey, buildPrefixFilterLine(act, pfx, edit.getParams()));
              }
            }
            break;
          }
        case ADD_PREFIX_LIST_ENTRY:
          {
            String plKey =
                PolicySliceInspector.configKey(
                    edit.getDevice(), "prefix_list", edit.getTargetObject());
            LineAction act =
                LineAction.valueOf(
                    edit.getParams()
                        .getOrDefault("action", "PERMIT")
                        .trim()
                        .toUpperCase(Locale.ROOT));
            String pStr = edit.getParams().get("prefix");
            if (pStr != null && !pStr.trim().isEmpty()) {
              Prefix pfx = Prefix.parse(pStr.trim());
              b.addPrefixListLine(plKey, buildPrefixFilterLine(act, pfx, edit.getParams()));
            }
            break;
          }
        case CREATE_COMMUNITY_LIST:
          {
            String clKey =
                PolicySliceInspector.configKey(
                    edit.getDevice(), "community_list", edit.getTargetObject());
            LineAction act =
                LineAction.valueOf(
                    edit.getParams()
                        .getOrDefault("action", "PERMIT")
                        .trim()
                        .toUpperCase(Locale.ROOT));
            String comms = edit.getParams().getOrDefault("communities", "");
            b.ensureSyntheticCommunityList(clKey);
            for (String tok : comms.split(",")) {
              if (!tok.trim().isEmpty()) {
                b.addSyntheticCommunityListLine(
                    clKey, new SymbolicCommunityLine(act, StandardCommunity.parse(tok.trim())));
              }
            }
            break;
          }
        case ADD_COMMUNITY_LIST_ENTRY:
          {
            String clKey =
                PolicySliceInspector.configKey(
                    edit.getDevice(), "community_list", edit.getTargetObject());
            LineAction act =
                LineAction.valueOf(
                    edit.getParams()
                        .getOrDefault("action", "PERMIT")
                        .trim()
                        .toUpperCase(Locale.ROOT));
            String cStr =
                edit.getParams()
                    .getOrDefault("community", edit.getParams().getOrDefault("communities", ""));
            for (String tok : cStr.split(",")) {
              if (!tok.trim().isEmpty()) {
                b.addCommunityListLine(
                    clKey, new SymbolicCommunityLine(act, StandardCommunity.parse(tok.trim())));
              }
            }
            break;
          }
        case SET_RM_ATTRIBUTE:
          {
            String seqStr = edit.getParams().get("seq");
            String attr = edit.getParams().getOrDefault("attribute", "").toLowerCase(Locale.ROOT);
            String val = edit.getParams().getOrDefault("value", "").trim();
            if (seqStr != null && !seqStr.isEmpty()) {
              b.putClauseAttrOverride(rmKey, Integer.parseInt(seqStr.trim()), attr, val);
            }
            break;
          }
        case ADD_RM_CLAUSE:
          {
            String seqStr = edit.getParams().get("seq");
            LineAction act =
                LineAction.valueOf(
                    edit.getParams()
                        .getOrDefault("action", "PERMIT")
                        .trim()
                        .toUpperCase(Locale.ROOT));
            List<String> pls = splitCsv(edit.getParams().get("matchPrefixLists"));
            List<String> cls = splitCsv(edit.getParams().get("matchCommunityLists"));
            List<String> apls = splitCsv(edit.getParams().get("matchAsPathLists"));
            if (seqStr != null && !seqStr.trim().isEmpty()) {
              SyntheticClause clause =
                  new SyntheticClause(Integer.parseInt(seqStr.trim()), act, pls, cls, apls);
              if (createdRouteMaps.contains(rmKey)) {
                b.addSyntheticRouteMapClause(rmKey, clause);
              } else {
                b.addInsertedClause(rmKey, clause);
              }
            } else if (act == LineAction.PERMIT) {
              for (Prefix p : optPrefixes) {
                b.addPrependedPermitPrefix(rmKey, p);
              }
            }
            break;
          }
        case DELETE_RM_CLAUSE:
          {
            String seqStr = edit.getParams().get("seq");
            if (seqStr != null && !seqStr.isEmpty()) {
              b.addSkippedClause(rmKey, Integer.parseInt(seqStr.trim()));
            }
            break;
          }
        case FLIP_RM_CLAUSE:
          {
            String seqStr = edit.getParams().get("seq");
            if (seqStr != null && !seqStr.isEmpty()) {
              b.addFlippedClause(rmKey, Integer.parseInt(seqStr.trim()));
            }
            break;
          }
        case REBIND_RM_OBJECT:
          {
            String seqStr = edit.getParams().get("seq");
            String oldName =
                edit.getParams().getOrDefault("oldObject", edit.getParams().get("oldName"));
            String newName =
                edit.getParams().getOrDefault("newObject", edit.getParams().get("newName"));
            if (seqStr != null && oldName != null && newName != null) {
              b.putReboundObject(rmKey, Integer.parseInt(seqStr.trim()), oldName, newName);
            }
            break;
          }
        default:
          break;
      }
    }
  }

  @Nullable
  private static String normalizeAclDir(@Nullable String dir) {
    if (dir == null || dir.trim().isEmpty()) {
      return null;
    }
    String low = dir.trim().toLowerCase(Locale.ROOT);
    if ("in".equals(low) || "incoming".equals(low)) {
      return "in";
    }
    if ("out".equals(low) || "outgoing".equals(low)) {
      return "out";
    }
    return null;
  }

  private static List<String> splitCsv(@Nullable String raw) {
    if (raw == null || raw.trim().isEmpty()) {
      return Collections.emptyList();
    }
    List<String> out = new ArrayList<>();
    for (String tok : raw.split(",")) {
      String t = tok.trim();
      if (!t.isEmpty()) {
        out.add(t);
      }
    }
    return out;
  }

  private static String editToTargetId(StarLoomEdit edit) {
    switch (edit.getKind()) {
      case CREATE_PREFIX_LIST:
      case ADD_PREFIX_LIST_ENTRY:
        return PolicySliceInspector.configKey(
            edit.getDevice(), "prefix_list", edit.getTargetObject());
      case CREATE_COMMUNITY_LIST:
      case ADD_COMMUNITY_LIST_ENTRY:
        return PolicySliceInspector.configKey(
            edit.getDevice(), "community_list", edit.getTargetObject());
      case CREATE_ROUTE_MAP:
      case ADD_RM_CLAUSE:
      case DELETE_RM_CLAUSE:
      case FLIP_RM_CLAUSE:
      case REBIND_RM_OBJECT:
      case SET_RM_ATTRIBUTE:
        return PolicySliceInspector.configKey(
            edit.getDevice(), "route_map", edit.getTargetObject());
      case CREATE_ACL:
      case ADD_ACL_LINE:
      case DELETE_ACL_LINE:
      case FLIP_ACL_LINE:
        return PolicySliceInspector.configKey(edit.getDevice(), "acl", edit.getTargetObject());
      case ATTACH_INTERFACE_ACL:
      case DETACH_INTERFACE_ACL:
        return PolicySliceInspector.configKey(
            edit.getDevice(), "iface_acl", edit.getTargetObject());
      case ADD_STATIC_ROUTE:
      case DELETE_STATIC_ROUTE:
        return PolicySliceInspector.configKey(
            edit.getDevice(),
            "static",
            edit.getParams().getOrDefault("vrf", Configuration.DEFAULT_VRF_NAME));
      case SET_OSPF_COST:
      case SET_OSPF_PASSIVE:
        return PolicySliceInspector.configKey(
            edit.getDevice(),
            "ospf",
            edit.getParams().getOrDefault("vrf", Configuration.DEFAULT_VRF_NAME));
      case SET_ISIS_METRIC:
        return PolicySliceInspector.configKey(
            edit.getDevice(),
            "isis",
            edit.getParams().getOrDefault("vrf", Configuration.DEFAULT_VRF_NAME));
      default:
        return PolicySliceInspector.configKey(
            edit.getDevice(),
            "bgp",
            edit.getParams().getOrDefault("vrf", Configuration.DEFAULT_VRF_NAME));
    }
  }

  /** Fluent builder for {@link SymbolicRepairPlan}. */
  public static final class Builder {
    private final SortedSet<String> _localizedTargets = new TreeSet<>();
    private final SortedSet<Prefix> _targetPrefixes = new TreeSet<>();
    private final List<SymbolicBgpSession> _symbolicSessions = new ArrayList<>();
    private final List<SymbolicOrigination> _symbolicOriginations = new ArrayList<>();
    private final List<SymbolicIgpOverride> _symbolicIgpOverrides = new ArrayList<>();
    private final List<SymbolicRedistribution> _symbolicRedistributions = new ArrayList<>();
    private final List<SymbolicGeneratedRoute> _symbolicGeneratedRoutes = new ArrayList<>();
    private final Map<String, SymbolicEdgeDirective> _edgeDirectives = new TreeMap<>();
    private final Map<String, Boolean> _aclOverrides = new TreeMap<>();
    private final Map<String, NodeSelectionDirective> _nodeSelections = new TreeMap<>();
    private final Map<String, Set<Integer>> _skippedClauses = new TreeMap<>();
    private final Map<String, Set<Integer>> _flippedClauses = new TreeMap<>();
    private final Map<String, Map<Integer, Map<String, String>>> _reboundObjects = new TreeMap<>();
    private final Map<String, Map<Integer, Map<String, String>>> _clauseAttrOverrides =
        new TreeMap<>();
    private final Map<String, List<RouteFilterLine>> _addedPrefixListLines = new TreeMap<>();
    private final Map<String, List<RouteFilterLine>> _syntheticPrefixListLines = new TreeMap<>();
    private final Map<String, List<SymbolicCommunityLine>> _addedCommunityListLines =
        new TreeMap<>();
    private final Map<String, List<SymbolicCommunityLine>> _syntheticCommunityListLines =
        new TreeMap<>();
    private final Map<String, Set<Prefix>> _prependedPermitPrefixes = new TreeMap<>();
    private final Map<String, List<SyntheticClause>> _syntheticRouteMaps = new TreeMap<>();
    private final Map<String, List<SyntheticClause>> _insertedClauses = new TreeMap<>();
    private final Map<String, String> _attachedPeerPolicies = new TreeMap<>();
    private final Map<String, List<SymbolicAclLineEdit>> _aclLineEdits = new TreeMap<>();
    private final Map<String, String> _ifaceAclBindings = new TreeMap<>();
    private final Map<Prefix, SymbolicFlowSpec> _flowSpecs = new TreeMap<>();

    public Builder addSkippedClause(String rmKey, int seq) {
      _skippedClauses.computeIfAbsent(normalizeTarget(rmKey), k -> new TreeSet<>()).add(seq);
      return this;
    }

    public Builder addFlippedClause(String rmKey, int seq) {
      _flippedClauses.computeIfAbsent(normalizeTarget(rmKey), k -> new TreeSet<>()).add(seq);
      return this;
    }

    public Builder putReboundObject(String rmKey, int seq, String oldName, String newName) {
      _reboundObjects
          .computeIfAbsent(normalizeTarget(rmKey), k -> new TreeMap<>())
          .computeIfAbsent(seq, k -> new TreeMap<>())
          .put(oldName, newName);
      return this;
    }

    public Builder putClauseAttrOverride(String rmKey, int seq, String attr, String value) {
      _clauseAttrOverrides
          .computeIfAbsent(normalizeTarget(rmKey), k -> new TreeMap<>())
          .computeIfAbsent(seq, k -> new TreeMap<>())
          .put(attr, value);
      return this;
    }

    public Builder addPrefixListEntry(String plKey, Prefix prefix) {
      return addPrefixListLine(
          plKey,
          new RouteFilterLine(
              LineAction.PERMIT,
              IpWildcard.create(prefix),
              SubRange.singleton(prefix.getPrefixLength())));
    }

    public Builder addPrefixListLine(String plKey, RouteFilterLine line) {
      _addedPrefixListLines
          .computeIfAbsent(normalizeTarget(plKey), k -> new ArrayList<>())
          .add(requireNonNull(line, "line"));
      return this;
    }

    public Builder ensureSyntheticPrefixList(String plKey) {
      _syntheticPrefixListLines.computeIfAbsent(normalizeTarget(plKey), k -> new ArrayList<>());
      return this;
    }

    public Builder addSyntheticPrefixListEntry(String plKey, Prefix prefix) {
      return addSyntheticPrefixListLine(
          plKey,
          new RouteFilterLine(
              LineAction.PERMIT,
              IpWildcard.create(prefix),
              SubRange.singleton(prefix.getPrefixLength())));
    }

    public Builder addSyntheticPrefixListLine(String plKey, RouteFilterLine line) {
      _syntheticPrefixListLines
          .computeIfAbsent(normalizeTarget(plKey), k -> new ArrayList<>())
          .add(requireNonNull(line, "line"));
      return this;
    }

    public Builder addCommunityListEntry(String clKey, StandardCommunity comm) {
      return addCommunityListLine(clKey, new SymbolicCommunityLine(LineAction.PERMIT, comm));
    }

    public Builder addCommunityListLine(String clKey, SymbolicCommunityLine line) {
      _addedCommunityListLines
          .computeIfAbsent(normalizeTarget(clKey), k -> new ArrayList<>())
          .add(requireNonNull(line, "line"));
      return this;
    }

    public Builder ensureSyntheticCommunityList(String clKey) {
      _syntheticCommunityListLines.computeIfAbsent(normalizeTarget(clKey), k -> new ArrayList<>());
      return this;
    }

    public Builder addSyntheticCommunityListEntry(String clKey, StandardCommunity comm) {
      return addSyntheticCommunityListLine(
          clKey, new SymbolicCommunityLine(LineAction.PERMIT, comm));
    }

    public Builder addSyntheticCommunityListLine(String clKey, SymbolicCommunityLine line) {
      _syntheticCommunityListLines
          .computeIfAbsent(normalizeTarget(clKey), k -> new ArrayList<>())
          .add(requireNonNull(line, "line"));
      return this;
    }

    public Builder createSyntheticRouteMap(String rmKey) {
      _syntheticRouteMaps.computeIfAbsent(normalizeTarget(rmKey), k -> new ArrayList<>());
      return this;
    }

    public Builder addSyntheticRouteMapClause(String rmKey, SyntheticClause clause) {
      _syntheticRouteMaps
          .computeIfAbsent(normalizeTarget(rmKey), k -> new ArrayList<>())
          .add(requireNonNull(clause, "clause"));
      return this;
    }

    public Builder addInsertedClause(String rmKey, SyntheticClause clause) {
      _insertedClauses
          .computeIfAbsent(normalizeTarget(rmKey), k -> new ArrayList<>())
          .add(requireNonNull(clause, "clause"));
      return this;
    }

    public Builder putAttachedPeerPolicy(
        String vrf, String owner, String peer, String direction, String rmName) {
      _attachedPeerPolicies.put(
          peerPolicyKey(vrf, owner, peer, direction), requireNonNull(rmName, "rmName"));
      return this;
    }

    public Builder addAclLineEdit(String aclKey, SymbolicAclLineEdit edit) {
      _aclLineEdits
          .computeIfAbsent(normalizeTarget(aclKey), k -> new ArrayList<>())
          .add(requireNonNull(edit, "edit"));
      return this;
    }

    public Builder putIfaceAclBinding(
        String device, String iface, String direction, String aclNameOrEmpty) {
      _ifaceAclBindings.put(
          ifaceAclKey(device, iface, direction), requireNonNull(aclNameOrEmpty, "aclNameOrEmpty"));
      return this;
    }

    public Builder putFlowSpec(Prefix prefix, SymbolicFlowSpec spec) {
      _flowSpecs.put(requireNonNull(prefix, "prefix"), requireNonNull(spec, "spec"));
      return this;
    }

    public Builder addSymbolicRedistribution(SymbolicRedistribution redist) {
      _symbolicRedistributions.add(requireNonNull(redist, "redist"));
      return this;
    }

    public Builder addSymbolicGeneratedRoute(SymbolicGeneratedRoute gen) {
      _symbolicGeneratedRoutes.add(requireNonNull(gen, "gen"));
      return this;
    }

    public Builder addPrependedPermitPrefix(String rmKey, Prefix prefix) {
      _prependedPermitPrefixes
          .computeIfAbsent(normalizeTarget(rmKey), k -> new TreeSet<>())
          .add(prefix);
      return this;
    }

    public Builder addLocalizedTarget(String objId) {
      _localizedTargets.add(normalizeTarget(requireNonNull(objId, "objId")));
      return this;
    }

    public Builder addLocalizedTargets(Collection<String> objIds) {
      for (String id : objIds) {
        addLocalizedTarget(id);
      }
      return this;
    }

    public Builder addTargetPrefix(Prefix prefix) {
      _targetPrefixes.add(requireNonNull(prefix, "prefix"));
      return this;
    }

    public Builder addTargetPrefixes(Collection<Prefix> prefixes) {
      _targetPrefixes.addAll(prefixes);
      return this;
    }

    public Builder addSymbolicSession(SymbolicBgpSession session) {
      if (!_symbolicSessions.contains(session)) {
        _symbolicSessions.add(requireNonNull(session, "session"));
      }
      return this;
    }

    public Builder addSymbolicOrigination(SymbolicOrigination origination) {
      _symbolicOriginations.add(requireNonNull(origination, "origination"));
      return this;
    }

    public Builder addSymbolicIgpOverride(SymbolicIgpOverride igpOverride) {
      _symbolicIgpOverrides.add(requireNonNull(igpOverride, "igpOverride"));
      return this;
    }

    public Builder putEdgeDirective(
        String vrf,
        String sender,
        String receiver,
        Prefix prefix,
        SymbolicEdgeDirective directive) {
      _edgeDirectives.put(edgeKey(vrf, sender, receiver, prefix), directive);
      return this;
    }

    public Builder putAclOverride(
        String device, String vrf, String iface, Prefix prefix, boolean permit) {
      _aclOverrides.put(aclKey(device, vrf, iface, prefix), permit);
      return this;
    }

    public Builder putNodeSelection(
        String device, String vrf, Prefix prefix, NodeSelectionDirective directive) {
      return putNodeSelectionKey(nodeKey(device, vrf, prefix), directive);
    }

    Builder putNodeSelectionKey(String key, NodeSelectionDirective directive) {
      _nodeSelections.put(key, requireNonNull(directive, "directive"));
      return this;
    }

    @Nonnull
    public SymbolicRepairPlan build() {
      return new SymbolicRepairPlan(this);
    }
  }
}
