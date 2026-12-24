package org.batfish.starloom.core;

import static java.util.Objects.requireNonNull;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableMap;
import com.google.common.collect.ImmutableSet;
import com.google.common.collect.ImmutableSortedMap;
import com.google.common.collect.ImmutableSortedSet;
import java.util.ArrayList;
import java.util.Collection;
import java.util.Collections;
import java.util.Comparator;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.Objects;
import java.util.PriorityQueue;
import java.util.Set;
import java.util.TreeMap;
import java.util.TreeSet;
import java.util.regex.Pattern;
import javax.annotation.Nonnull;
import javax.annotation.Nullable;
import org.batfish.datamodel.AbstractRoute;
import org.batfish.datamodel.AsPath;
import org.batfish.datamodel.BgpProcess;
import org.batfish.datamodel.Bgpv4Route;
import org.batfish.datamodel.CommunityList;
import org.batfish.datamodel.CommunityListLine;
import org.batfish.datamodel.Configuration;
import org.batfish.datamodel.Edge;
import org.batfish.datamodel.Interface;
import org.batfish.datamodel.Ip;
import org.batfish.datamodel.LineAction;
import org.batfish.datamodel.MultipathEquivalentAsPathMatchMode;
import org.batfish.datamodel.OriginType;
import org.batfish.datamodel.Prefix;
import org.batfish.datamodel.RegexCommunitySet;
import org.batfish.datamodel.Route;
import org.batfish.datamodel.RoutingProtocol;
import org.batfish.datamodel.StaticRoute;
import org.batfish.datamodel.Vrf;
import org.batfish.datamodel.bgp.community.StandardCommunity;
import org.batfish.datamodel.routing_policy.Environment;
import org.batfish.datamodel.routing_policy.RoutingPolicy;
import org.batfish.datamodel.routing_policy.expr.CommunitySetExpr;
import org.batfish.starloom.core.BgpAttributeRules.BgpRouteAttrs;
import org.batfish.starloom.core.LocalDeviceView.ForwardingAdjacency;
import org.batfish.starloom.core.ObservationRef.ChannelKind;
import org.batfish.starloom.core.SymbolicExpr.AffineProvenance;
import org.batfish.starloom.edit.PolicyEditApplier;
import org.batfish.starloom.edit.PolicyEditApplier.ClauseView;
import org.batfish.starloom.refine.CommunityPathConditionExtractor;
import org.batfish.starloom.sim.PolicySliceInspector;
import org.batfish.starloom.sim.PolicySliceInspector.CheckedCommunityList;
import org.batfish.starloom.sim.PolicySliceInspector.ClauseTrace;

/**
 * Single Source of Truth for per-device routing protocol semantics, policy evaluation traces,
 * selection/multipath rules, unified LPM, recursive next-hop resolution, structured one-way
 * redistribution, and local LSDB SPF distances.
 *
 * <p>Shared by {@link SymbolicRouteSimulator}, {@link SymbolicNegotiator}, {@link
 * CertifiedContract}, and {@link ContractVerifier} so that candidate generation, execution, and
 * proof checking NEVER drift apart on protocol semantics.
 */
public final class DeviceSemantics {

  private static final String DEFAULT_VRF = Configuration.DEFAULT_VRF_NAME;
  private static final Pattern EXACT_STD_COMM_REGEX =
      Pattern.compile("^(?:\\^)?(?:\\(\\^\\| \\))?(\\d+):(\\d+)(?:\\(\\$\\| \\))?(?:\\$)?$");

  private DeviceSemantics() {}

  // =========================================================================
  // 1. BGP Selection Configuration & Semantic Trace
  // =========================================================================

  /** Immutable per-router BGP selection and multipath configuration extracted from Batfish. */
  public static final class BgpSelectionConfig {
    private final boolean _ebgpMultipath;
    private final boolean _ibgpMultipath;
    private final int _maxPaths;
    @Nonnull private final MultipathEquivalentAsPathMatchMode _asPathMatchMode;
    private final boolean _alwaysCompareMed;

    public BgpSelectionConfig(
        boolean ebgpMultipath,
        boolean ibgpMultipath,
        int maxPaths,
        @Nonnull MultipathEquivalentAsPathMatchMode asPathMatchMode,
        boolean alwaysCompareMed) {
      _ebgpMultipath = ebgpMultipath;
      _ibgpMultipath = ibgpMultipath;
      _maxPaths = Math.max(1, maxPaths);
      _asPathMatchMode = requireNonNull(asPathMatchMode, "asPathMatchMode");
      _alwaysCompareMed = alwaysCompareMed;
    }

    @Nonnull
    public static BgpSelectionConfig fromConfiguration(@Nullable Configuration cfg) {
      if (cfg == null) {
        return defaults();
      }
      Vrf v = cfg.getVrfs().get(DEFAULT_VRF);
      BgpProcess proc = v == null ? null : v.getBgpProcess();
      if (proc == null) {
        return defaults();
      }
      boolean ebgpMp = proc.getMultipathEbgp();
      boolean ibgpMp = proc.getMultipathIbgp();
      MultipathEquivalentAsPathMatchMode mode =
          proc.getMultipathEquivalentAsPathMatchMode() != null
              ? proc.getMultipathEquivalentAsPathMatchMode()
              : MultipathEquivalentAsPathMatchMode.EXACT_PATH;
      // Batfish BgpProcess enables multipath via booleans without a fixed cap field; use unlimited
      // (64) when enabled, or strictly 1 when disabled.
      int maxPaths = (ebgpMp || ibgpMp) ? 64 : 1;
      return new BgpSelectionConfig(ebgpMp, ibgpMp, maxPaths, mode, false);
    }

    @Nonnull
    public static BgpSelectionConfig defaults() {
      return new BgpSelectionConfig(false, false, 1, MultipathEquivalentAsPathMatchMode.EXACT_PATH, false);
    }

    public boolean isEbgpMultipath() {
      return _ebgpMultipath;
    }

    public boolean isIbgpMultipath() {
      return _ibgpMultipath;
    }

    public int getMaxPaths() {
      return _maxPaths;
    }

    @Nonnull
    public MultipathEquivalentAsPathMatchMode getAsPathMatchMode() {
      return _asPathMatchMode;
    }

    public boolean isAlwaysCompareMed() {
      return _alwaysCompareMed;
    }
  }

  /** Reason why a non-selected BGP candidate lost to the elected best path. */
  public enum DefeatReason {
    LOWER_WEIGHT,
    LOWER_LP,
    LOCAL_ORIGINATION_PREFERRED,
    LONGER_AS_PATH,
    WORSE_ORIGIN,
    HIGHER_MED,
    IBGP_VS_EBGP,
    HIGHER_IGP_COST,
    AS_PATH_MISMATCH_FOR_MULTIPATH,
    MULTIPATH_DISABLED_OR_CAPPED,
    TIE_BREAK_ROUTER_ID_OR_PEER_IP
  }

  /** Immutable candidate record for BGP selection with full value semantics ({@code equals/hashCode}). */
  public static final class BgpCandidate {
    @Nonnull public final String sender;
    @Nonnull public final ChannelKind channelKind;
    @Nullable public final String sessionId;
    @Nonnull public final BgpRouteAttrs wireAdv;
    @Nonnull public final BgpRouteAttrs importedAttrs;
    public final long igpCostToNextHop;
    @Nullable public final Ip senderRouterId;
    @Nullable public final Ip peerIp;
    @Nonnull public final PolicyEvalTrace importTrace;

    public BgpCandidate(
        @Nonnull String sender,
        @Nonnull ChannelKind channelKind,
        @Nullable String sessionId,
        @Nonnull BgpRouteAttrs wireAdv,
        @Nonnull BgpRouteAttrs importedAttrs,
        long igpCostToNextHop,
        @Nullable Ip senderRouterId,
        @Nullable Ip peerIp,
        @Nonnull PolicyEvalTrace importTrace) {
      this.sender = requireNonNull(sender, "sender");
      this.channelKind = requireNonNull(channelKind, "channelKind");
      this.sessionId = sessionId;
      this.wireAdv = requireNonNull(wireAdv, "wireAdv");
      this.importedAttrs = requireNonNull(importedAttrs, "importedAttrs");
      this.igpCostToNextHop = igpCostToNextHop;
      this.senderRouterId = senderRouterId;
      this.peerIp = peerIp;
      this.importTrace = requireNonNull(importTrace, "importTrace");
    }

    @Override
    public boolean equals(Object o) {
      if (this == o) {
        return true;
      }
      if (!(o instanceof BgpCandidate)) {
        return false;
      }
      BgpCandidate that = (BgpCandidate) o;
      return igpCostToNextHop == that.igpCostToNextHop
          && sender.equals(that.sender)
          && channelKind == that.channelKind
          && Objects.equals(sessionId, that.sessionId)
          && wireAdv.equals(that.wireAdv)
          && importedAttrs.equals(that.importedAttrs)
          && Objects.equals(senderRouterId, that.senderRouterId)
          && Objects.equals(peerIp, that.peerIp);
    }

    @Override
    public int hashCode() {
      return Objects.hash(
          sender,
          channelKind,
          sessionId,
          wireAdv,
          importedAttrs,
          igpCostToNextHop,
          senderRouterId,
          peerIp);
    }
  }

  /** Record of one defeated BGP competitor paired with the exact decisive criterion (and eliminator for MED). */
  public static final class DefeatedCompetitor {
    @Nonnull public final BgpCandidate candidate;
    @Nonnull public final DefeatReason reason;
    @Nullable public final String defeatedBySender;

    public DefeatedCompetitor(@Nonnull BgpCandidate candidate, @Nonnull DefeatReason reason) {
      this(candidate, reason, null);
    }

    public DefeatedCompetitor(
        @Nonnull BgpCandidate candidate,
        @Nonnull DefeatReason reason,
        @Nullable String defeatedBySender) {
      this.candidate = requireNonNull(candidate, "candidate");
      this.reason = requireNonNull(reason, "reason");
      this.defeatedBySender = defeatedBySender;
    }
  }

  /** Complete semantic trace of BGP best-path and multipath selection on a single router/prefix. */
  public static final class BgpSelectionResult {
    @Nullable public final BgpRouteAttrs bestForExport;
    public final boolean originatedSelected;
    @Nonnull public final ImmutableList<BgpCandidate> multipathWinners;
    @Nonnull public final ImmutableList<DefeatedCompetitor> defeated;

    public BgpSelectionResult(
        @Nullable BgpRouteAttrs bestForExport,
        boolean originatedSelected,
        @Nonnull List<BgpCandidate> multipathWinners,
        @Nonnull List<DefeatedCompetitor> defeated) {
      this.bestForExport = bestForExport;
      this.originatedSelected = originatedSelected;
      this.multipathWinners = ImmutableList.copyOf(multipathWinners);
      this.defeated = ImmutableList.copyOf(defeated);
    }
  }

  /**
   * Executes exact RFC 4271 §9.1.2.2 + Batfish BGP staged candidate-set elimination and multipath
   * selection (NEVER passing non-transitive MED comparisons into {@code List.sort}!).
   */
  @Nonnull
  public static BgpSelectionResult selectBgpBestAndMultipath(
      @Nullable BgpRouteAttrs originated,
      @Nonnull Collection<BgpCandidate> imported,
      @Nonnull BgpSelectionConfig cfg) {
    requireNonNull(imported, "imported");
    requireNonNull(cfg, "cfg");

    List<BgpCandidate> survivors = new ArrayList<>(imported);
    List<DefeatedCompetitor> defeated = new ArrayList<>();

    if (originated != null) {
      int origWeight = originated.getWeight();
      long origLp = effectiveLp(originated);
      boolean localWins = true;
      for (BgpCandidate c : survivors) {
        int cw = c.importedAttrs.getWeight();
        long clp = effectiveLp(c.importedAttrs);
        if (cw > origWeight || (cw == origWeight && clp > origLp)) {
          localWins = false;
          break;
        }
      }
      if (localWins) {
        for (BgpCandidate c : survivors) {
          if (c.importedAttrs.getWeight() < origWeight) {
            defeated.add(new DefeatedCompetitor(c, DefeatReason.LOWER_WEIGHT));
          } else if (effectiveLp(c.importedAttrs) < origLp) {
            defeated.add(new DefeatedCompetitor(c, DefeatReason.LOWER_LP));
          } else {
            defeated.add(new DefeatedCompetitor(c, DefeatReason.LOCAL_ORIGINATION_PREFERRED));
          }
        }
        return new BgpSelectionResult(originated, true, Collections.emptyList(), defeated);
      }
    }

    if (survivors.isEmpty()) {
      return new BgpSelectionResult(null, false, Collections.emptyList(), Collections.emptyList());
    }

    // Stage 1: Highest Weight.
    int maxWeight = Integer.MIN_VALUE;
    for (BgpCandidate c : survivors) {
      maxWeight = Math.max(maxWeight, c.importedAttrs.getWeight());
    }
    List<BgpCandidate> next = new ArrayList<>();
    for (BgpCandidate c : survivors) {
      if (c.importedAttrs.getWeight() == maxWeight) {
        next.add(c);
      } else {
        defeated.add(new DefeatedCompetitor(c, DefeatReason.LOWER_WEIGHT));
      }
    }
    survivors = next;

    // Stage 2: Highest Local Preference.
    long maxLp = Long.MIN_VALUE;
    for (BgpCandidate c : survivors) {
      maxLp = Math.max(maxLp, effectiveLp(c.importedAttrs));
    }
    next = new ArrayList<>();
    for (BgpCandidate c : survivors) {
      if (effectiveLp(c.importedAttrs) == maxLp) {
        next.add(c);
      } else {
        defeated.add(new DefeatedCompetitor(c, DefeatReason.LOWER_LP));
      }
    }
    survivors = next;

    // Stage 3: Shortest AS_PATH length.
    long minAs = Long.MAX_VALUE;
    for (BgpCandidate c : survivors) {
      minAs = Math.min(minAs, c.importedAttrs.getAsPathLen().getConcreteWitness());
    }
    next = new ArrayList<>();
    for (BgpCandidate c : survivors) {
      if (c.importedAttrs.getAsPathLen().getConcreteWitness() == minAs) {
        next.add(c);
      } else {
        defeated.add(new DefeatedCompetitor(c, DefeatReason.LONGER_AS_PATH));
      }
    }
    survivors = next;

    // Stage 4: Best Origin type (IGP > EGP > INCOMPLETE).
    int maxOrigin = Integer.MIN_VALUE;
    for (BgpCandidate c : survivors) {
      maxOrigin = Math.max(maxOrigin, c.importedAttrs.getOriginType().getPreference());
    }
    next = new ArrayList<>();
    for (BgpCandidate c : survivors) {
      if (c.importedAttrs.getOriginType().getPreference() == maxOrigin) {
        next.add(c);
      } else {
        defeated.add(new DefeatedCompetitor(c, DefeatReason.WORSE_ORIGIN));
      }
    }
    survivors = next;

    // Stage 5: RFC 4271 §9.1.2.2(c) MED elimination — per neighboring-AS group unless alwaysCompareMed!
    // Guaranteed order-independent and cycle-free (eliminates non-transitive Comparator bugs!), and
    // records the exact same-AS eliminator sender so CertifiedContract builds sound MED proofs.
    if (cfg.isAlwaysCompareMed()) {
      long minMed = Long.MAX_VALUE;
      String minMedSender = null;
      for (BgpCandidate c : survivors) {
        long med = c.importedAttrs.getMed().getConcreteWitness();
        if (med < minMed
            || (med == minMed && (minMedSender == null || c.sender.compareTo(minMedSender) < 0))) {
          minMed = med;
          minMedSender = c.sender;
        }
      }
      next = new ArrayList<>();
      for (BgpCandidate c : survivors) {
        if (c.importedAttrs.getMed().getConcreteWitness() == minMed) {
          next.add(c);
        } else {
          defeated.add(new DefeatedCompetitor(c, DefeatReason.HIGHER_MED, minMedSender));
        }
      }
      survivors = next;
    } else {
      Map<String, Long> minMedByNas = new HashMap<>();
      Map<String, String> minMedSenderByNas = new HashMap<>();
      for (BgpCandidate c : survivors) {
        String nasKey = Objects.toString(c.importedAttrs.getNeighboringAs(), "<INTERNAL>");
        long med = c.importedAttrs.getMed().getConcreteWitness();
        Long cur = minMedByNas.get(nasKey);
        if (cur == null
            || med < cur
            || (med == cur && c.sender.compareTo(minMedSenderByNas.get(nasKey)) < 0)) {
          minMedByNas.put(nasKey, med);
          minMedSenderByNas.put(nasKey, c.sender);
        }
      }
      next = new ArrayList<>();
      for (BgpCandidate c : survivors) {
        String nasKey = Objects.toString(c.importedAttrs.getNeighboringAs(), "<INTERNAL>");
        long med = c.importedAttrs.getMed().getConcreteWitness();
        if (med == minMedByNas.get(nasKey)) {
          next.add(c);
        } else {
          defeated.add(
              new DefeatedCompetitor(c, DefeatReason.HIGHER_MED, minMedSenderByNas.get(nasKey)));
        }
      }
      survivors = next;
    }

    // Stage 6: eBGP preferred over iBGP.
    boolean hasEbgp = false;
    for (BgpCandidate c : survivors) {
      if (c.channelKind == ChannelKind.EBGP) {
        hasEbgp = true;
        break;
      }
    }
    if (hasEbgp) {
      next = new ArrayList<>();
      for (BgpCandidate c : survivors) {
        if (c.channelKind == ChannelKind.EBGP) {
          next.add(c);
        } else {
          defeated.add(new DefeatedCompetitor(c, DefeatReason.IBGP_VS_EBGP));
        }
      }
      survivors = next;
    }

    // Stage 7: Lowest IGP cost to BGP next-hop.
    long minIgp = Long.MAX_VALUE;
    for (BgpCandidate c : survivors) {
      minIgp = Math.min(minIgp, c.igpCostToNextHop);
    }
    next = new ArrayList<>();
    for (BgpCandidate c : survivors) {
      if (c.igpCostToNextHop == minIgp) {
        next.add(c);
      } else {
        defeated.add(new DefeatedCompetitor(c, DefeatReason.HIGHER_IGP_COST));
      }
    }
    survivors = next;

    // Stage 8: Strictly total, MED-free deterministic tie-break (Router-ID -> Cluster-List -> Peer IP -> sender).
    survivors.sort(DeviceSemantics::compareDeterministicTieBreak);

    BgpCandidate best = survivors.get(0);
    List<BgpCandidate> winners = new ArrayList<>();
    winners.add(best);

    boolean mpAllowedForBest =
        (best.channelKind == ChannelKind.EBGP && cfg.isEbgpMultipath())
            || (best.channelKind == ChannelKind.IBGP && cfg.isIbgpMultipath());

    for (int i = 1; i < survivors.size(); i++) {
      BgpCandidate cand = survivors.get(i);
      if (!mpAllowedForBest || winners.size() >= cfg.getMaxPaths()) {
        defeated.add(new DefeatedCompetitor(cand, DefeatReason.MULTIPATH_DISABLED_OR_CAPPED));
        continue;
      }
      if (!asPathsMultipathEquivalent(
          best.importedAttrs.getAsPath(),
          cand.importedAttrs.getAsPath(),
          cfg.getAsPathMatchMode())) {
        defeated.add(new DefeatedCompetitor(cand, DefeatReason.AS_PATH_MISMATCH_FOR_MULTIPATH));
        continue;
      }
      winners.add(cand);
    }

    return new BgpSelectionResult(best.importedAttrs, false, winners, defeated);
  }

  /** Strictly total, transitive tie-breaker used ONLY after staged elimination (NO MED!). */
  private static int compareDeterministicTieBreak(BgpCandidate a, BgpCandidate b) {
    Ip ridA = effectiveTieBreakRouterId(a);
    Ip ridB = effectiveTieBreakRouterId(b);
    int c = ridA.compareTo(ridB);
    if (c != 0) {
      return c;
    }
    c =
        Integer.compare(
            a.importedAttrs.getClusterList().size(), b.importedAttrs.getClusterList().size());
    if (c != 0) {
      return c;
    }
    Ip ipA = a.peerIp != null ? a.peerIp : Ip.MAX;
    Ip ipB = b.peerIp != null ? b.peerIp : Ip.MAX;
    c = ipA.compareTo(ipB);
    if (c != 0) {
      return c;
    }
    return a.sender.compareTo(b.sender);
  }

  /**
   * Compares two BGP candidates on multipath-decisive criteria. Returns {@code null} iff they tie
   * on Weight, LP, AS_PATH_LEN, Origin, comparable MED, eBGP/iBGP, and IGP cost.
   */
  @Nullable
  public static DefeatReason compareMultipathCore(
      @Nonnull BgpCandidate best, @Nonnull BgpCandidate cand, @Nonnull BgpSelectionConfig cfg) {
    if (best.importedAttrs.getWeight() != cand.importedAttrs.getWeight()) {
      return DefeatReason.LOWER_WEIGHT;
    }
    long lpBest = effectiveLp(best.importedAttrs);
    long lpCand = effectiveLp(cand.importedAttrs);
    if (lpBest != lpCand) {
      return DefeatReason.LOWER_LP;
    }
    long asBest = best.importedAttrs.getAsPathLen().getConcreteWitness();
    long asCand = cand.importedAttrs.getAsPathLen().getConcreteWitness();
    if (asBest != asCand) {
      return DefeatReason.LONGER_AS_PATH;
    }
    int origBest = best.importedAttrs.getOriginType().getPreference();
    int origCand = cand.importedAttrs.getOriginType().getPreference();
    if (origBest != origCand) {
      return DefeatReason.WORSE_ORIGIN;
    }
    if (medComparable(best, cand, cfg)) {
      long medBest = best.importedAttrs.getMed().getConcreteWitness();
      long medCand = cand.importedAttrs.getMed().getConcreteWitness();
      if (medBest != medCand) {
        return DefeatReason.HIGHER_MED;
      }
    }
    if (best.channelKind != cand.channelKind) {
      return DefeatReason.IBGP_VS_EBGP;
    }
    if (best.igpCostToNextHop != cand.igpCostToNextHop) {
      return DefeatReason.HIGHER_IGP_COST;
    }
    return null;
  }

  /** Full deterministic RFC 4271 best-path comparator (including Router-ID, Cluster-List, Peer IP). */
  public static int compareBgpBestPath(
      @Nonnull BgpCandidate a, @Nonnull BgpCandidate b, @Nonnull BgpSelectionConfig cfg) {
    int c = Integer.compare(b.importedAttrs.getWeight(), a.importedAttrs.getWeight());
    if (c != 0) {
      return c;
    }
    c = Long.compare(effectiveLp(b.importedAttrs), effectiveLp(a.importedAttrs));
    if (c != 0) {
      return c;
    }
    c =
        Long.compare(
            a.importedAttrs.getAsPathLen().getConcreteWitness(),
            b.importedAttrs.getAsPathLen().getConcreteWitness());
    if (c != 0) {
      return c;
    }
    c =
        Integer.compare(
            b.importedAttrs.getOriginType().getPreference(),
            a.importedAttrs.getOriginType().getPreference());
    if (c != 0) {
      return c;
    }
    if (medComparable(a, b, cfg)) {
      c =
          Long.compare(
              a.importedAttrs.getMed().getConcreteWitness(),
              b.importedAttrs.getMed().getConcreteWitness());
      if (c != 0) {
        return c;
      }
    }
    int protoA = a.channelKind == ChannelKind.EBGP ? 0 : 1;
    int protoB = b.channelKind == ChannelKind.EBGP ? 0 : 1;
    c = Integer.compare(protoA, protoB);
    if (c != 0) {
      return c;
    }
    c = Long.compare(a.igpCostToNextHop, b.igpCostToNextHop);
    if (c != 0) {
      return c;
    }
    // RFC 4456 / 4271 final deterministic tie-breakers (independent of device naming!).
    Ip ridA = effectiveTieBreakRouterId(a);
    Ip ridB = effectiveTieBreakRouterId(b);
    c = ridA.compareTo(ridB);
    if (c != 0) {
      return c;
    }
    c =
        Integer.compare(
            a.importedAttrs.getClusterList().size(), b.importedAttrs.getClusterList().size());
    if (c != 0) {
      return c;
    }
    Ip ipA = a.peerIp != null ? a.peerIp : Ip.MAX;
    Ip ipB = b.peerIp != null ? b.peerIp : Ip.MAX;
    c = ipA.compareTo(ipB);
    if (c != 0) {
      return c;
    }
    return a.sender.compareTo(b.sender);
  }

  private static boolean medComparable(BgpCandidate a, BgpCandidate b, BgpSelectionConfig cfg) {
    if (cfg.isAlwaysCompareMed()) {
      return true;
    }
    // RFC 4271 §9.1.2.2(c): MED is comparable only when both routes have the same neighboring AS
    // (or both are internal/empty AS_PATH).
    Long nasA = a.importedAttrs.getNeighboringAs();
    Long nasB = b.importedAttrs.getNeighboringAs();
    return Objects.equals(nasA, nasB);
  }

  private static boolean asPathsMultipathEquivalent(
      AsPath a, AsPath b, MultipathEquivalentAsPathMatchMode mode) {
    switch (mode) {
      case PATH_LENGTH:
        return a.length() == b.length();
      case FIRST_AS:
        if (a.length() != b.length()) {
          return false;
        }
        if (a.getAsSets().isEmpty() && b.getAsSets().isEmpty()) {
          return true;
        }
        if (a.getAsSets().isEmpty() || b.getAsSets().isEmpty()) {
          return false;
        }
        return a.getAsSets().get(0).equals(b.getAsSets().get(0));
      case EXACT_PATH:
      default:
        return a.equals(b);
    }
  }

  private static long effectiveLp(BgpRouteAttrs attrs) {
    return attrs.getLocalPref() != null
        ? attrs.getLocalPref().getConcreteWitness()
        : BgpAttributeRules.DEFAULT_LOCAL_PREF;
  }

  private static Ip effectiveTieBreakRouterId(BgpCandidate c) {
    if (c.importedAttrs.getOriginatorId() != null) {
      return c.importedAttrs.getOriginatorId();
    }
    return c.senderRouterId != null ? c.senderRouterId : Ip.MAX;
  }

  // =========================================================================
  // 2. Unified BGP Policy Evaluation + Semantic Trace (Import & Export, Permit & Deny)
  // =========================================================================

  /** Complete semantic trace of evaluating one BGP import or export policy (baseline + overrides). */
  public static final class PolicyEvalTrace {
    public final boolean permitted;
    @Nullable public final BgpRouteAttrs outputAttrs;
    public final boolean overwroteLocalPref;
    public final boolean overwroteMed;
    public final boolean overwroteNextHop;
    public final long effectivePrependDelta;
    public final long effectiveMedShift;
    public final long effectiveLpShift;
    @Nonnull public final ImmutableSortedSet<StandardCommunity> matchedCommunities;
    @Nonnull public final ImmutableSortedSet<StandardCommunity> excludedBypassedCommunities;
    @Nonnull public final ImmutableSortedSet<StandardCommunity> addedCommunities;
    @Nonnull public final ImmutableSortedSet<StandardCommunity> removedCommunities;
    public final boolean replacedAllCommunities;
    @Nonnull public final ImmutableList<TransferRouteDiff> appliedOverrides;
    public final boolean hasUnenumerableBypassedGuard;
    public final boolean hasUnsupportedAttributeTransform;
    public final boolean baselineEvaluated;

    public PolicyEvalTrace(
        boolean permitted,
        @Nullable BgpRouteAttrs outputAttrs,
        boolean overwroteLocalPref,
        boolean overwroteMed,
        boolean overwroteNextHop,
        long effectivePrependDelta,
        @Nonnull Collection<StandardCommunity> matchedCommunities,
        @Nonnull Collection<StandardCommunity> excludedBypassedCommunities,
        boolean hasUnenumerableBypassedGuard,
        boolean baselineEvaluated) {
      this(
          permitted,
          outputAttrs,
          overwroteLocalPref,
          overwroteMed,
          overwroteNextHop,
          effectivePrependDelta,
          0L,
          0L,
          matchedCommunities,
          excludedBypassedCommunities,
          Collections.emptySet(),
          Collections.emptySet(),
          false,
          Collections.emptyList(),
          hasUnenumerableBypassedGuard,
          false,
          baselineEvaluated);
    }

    public PolicyEvalTrace(
        boolean permitted,
        @Nullable BgpRouteAttrs outputAttrs,
        boolean overwroteLocalPref,
        boolean overwroteMed,
        boolean overwroteNextHop,
        long effectivePrependDelta,
        long effectiveMedShift,
        long effectiveLpShift,
        @Nonnull Collection<StandardCommunity> matchedCommunities,
        @Nonnull Collection<StandardCommunity> excludedBypassedCommunities,
        boolean hasUnenumerableBypassedGuard,
        boolean hasUnsupportedAttributeTransform,
        boolean baselineEvaluated) {
      this(
          permitted,
          outputAttrs,
          overwroteLocalPref,
          overwroteMed,
          overwroteNextHop,
          effectivePrependDelta,
          effectiveMedShift,
          effectiveLpShift,
          matchedCommunities,
          excludedBypassedCommunities,
          Collections.emptySet(),
          Collections.emptySet(),
          false,
          Collections.emptyList(),
          hasUnenumerableBypassedGuard,
          hasUnsupportedAttributeTransform,
          baselineEvaluated);
    }

    public PolicyEvalTrace(
        boolean permitted,
        @Nullable BgpRouteAttrs outputAttrs,
        boolean overwroteLocalPref,
        boolean overwroteMed,
        boolean overwroteNextHop,
        long effectivePrependDelta,
        long effectiveMedShift,
        long effectiveLpShift,
        @Nonnull Collection<StandardCommunity> matchedCommunities,
        @Nonnull Collection<StandardCommunity> excludedBypassedCommunities,
        @Nonnull Collection<StandardCommunity> addedCommunities,
        @Nonnull Collection<StandardCommunity> removedCommunities,
        boolean replacedAllCommunities,
        @Nonnull List<TransferRouteDiff> appliedOverrides,
        boolean hasUnenumerableBypassedGuard,
        boolean hasUnsupportedAttributeTransform,
        boolean baselineEvaluated) {
      this.permitted = permitted;
      this.outputAttrs = outputAttrs;
      this.overwroteLocalPref = overwroteLocalPref;
      this.overwroteMed = overwroteMed;
      this.overwroteNextHop = overwroteNextHop;
      this.effectivePrependDelta = effectivePrependDelta;
      this.effectiveMedShift = effectiveMedShift;
      this.effectiveLpShift = effectiveLpShift;
      this.matchedCommunities = ImmutableSortedSet.copyOf(matchedCommunities);
      this.excludedBypassedCommunities = ImmutableSortedSet.copyOf(excludedBypassedCommunities);
      this.addedCommunities = ImmutableSortedSet.copyOf(addedCommunities);
      this.removedCommunities = ImmutableSortedSet.copyOf(removedCommunities);
      this.replacedAllCommunities = replacedAllCommunities;
      this.appliedOverrides = ImmutableList.copyOf(appliedOverrides);
      this.hasUnenumerableBypassedGuard = hasUnenumerableBypassedGuard;
      this.hasUnsupportedAttributeTransform = hasUnsupportedAttributeTransform;
      this.baselineEvaluated = baselineEvaluated;
    }

    @Nonnull
    public static PolicyEvalTrace identityPermitted(@Nonnull BgpRouteAttrs attrs) {
      return new PolicyEvalTrace(
          true,
          attrs,
          false,
          false,
          false,
          0L,
          0L,
          0L,
          Collections.emptySet(),
          Collections.emptySet(),
          Collections.emptySet(),
          Collections.emptySet(),
          false,
          Collections.emptyList(),
          false,
          false,
          false);
    }
  }

  /** Classification of a policy's numeric attribute transfer (LP or MED). */
  private enum AttrTransferKind {
    CONSTANT,
    AFFINE_SHIFT,
    UNSUPPORTED_NON_AFFINE
  }

  private static final class AttrTransferClass {
    final AttrTransferKind kind;
    final long constantOrShift;

    AttrTransferClass(AttrTransferKind kind, long constantOrShift) {
      this.kind = kind;
      this.constantOrShift = constantOrShift;
    }
  }

  /**
   * Evaluates one BGP policy (baseline Batfish {@link RoutingPolicy} + guarded {@link
   * TransferRouteDiff} overrides) with full semantic tracing:
   *
   * <ul>
   *   <li>Preserves exact ordered {@link AsPath} and policy-modified {@code nextHopIp};
   *   <li>Uses a fast pure perturbation probe ({@code inLp+1 / inMed+1}) to distinguish explicit
   *       {@code set} overwrite from passthrough even when {@code set C} equals the witness value;
   *   <li>Extracts positive matched AND negative bypassed community guards for BOTH import &amp;
   *       export, BOTH permitted &amp; denied routes, and even when attribute overrides ran on top
   *       of baseline; and
   *   <li>Flags {@code hasUnenumerableBypassedGuard} if any bypassed community regex cannot be
   *       finitely enumerated.
   * </ul>
   */
  @Nonnull
  public static PolicyEvalTrace evaluateBgpPolicy(
      @Nullable Configuration ownerCfg,
      @Nullable String policyName,
      @Nonnull String peerDevice,
      @Nonnull Prefix prefix,
      @Nonnull BgpRouteAttrs in,
      @Nonnull String dir,
      boolean isEbgp,
      long ownerAsn,
      @Nonnull List<TransferRouteDiff> overrides) {
    // 1. Check explicit BLOCK_PREFIX override first.
    for (TransferRouteDiff d : overrides) {
      if (d.getOperation() == TransferRouteDiff.OperationKind.BLOCK_ROUTE) {
        return new PolicyEvalTrace(
            false,
            null,
            false,
            false,
            false,
            0L,
            0L,
            0L,
            Collections.emptySet(),
            Collections.emptySet(),
            Collections.emptySet(),
            Collections.emptySet(),
            false,
            overrides,
            false,
            false,
            false);
      }
    }

    // 2. Evaluate baseline policy (if present) and extract exact community path conditions &
    //    true constant-overwrite vs affine-shift vs non-affine attribute classification!
    boolean baselinePermitted = true;
    BgpRouteAttrs baseOut = in;
    boolean baseOverwroteLp = false;
    boolean baseOverwroteMed = false;
    boolean baseOverwroteNh = false;
    long basePrependDelta = 0L;
    long baseMedShift = 0L;
    long baseLpShift = 0L;
    Set<StandardCommunity> matchedComms = new TreeSet<>();
    Set<StandardCommunity> excludedComms = new TreeSet<>();
    Set<StandardCommunity> baseAddedComms = new TreeSet<>();
    Set<StandardCommunity> baseRemovedComms = new TreeSet<>();
    boolean baseReplacedAllComms = false;
    boolean unenumerableBypass = false;
    boolean unsupportedAttrTransform = false;
    boolean baselineEvaluated = false;

    // Detect if overrides mutate route attributes on top of baseline (which invalidates baseline
    // semantic-equivalence skipping of earlier bypassed permit clauses!).
    boolean overridesMutateAttrs = false;
    for (TransferRouteDiff d : overrides) {
      switch (d.getOperation()) {
        case SET_AS_PATH_PREPEND:
        case SET_LOCAL_PREF:
        case SET_MED:
        case MODIFY_COMMUNITIES:
          overridesMutateAttrs = true;
          break;
        default:
          break;
      }
    }

    RoutingPolicy policy =
        (ownerCfg != null && policyName != null)
            ? ownerCfg.getRoutingPolicies().get(policyName)
            : null;
    if (policy != null) {
      baselineEvaluated = true;
      Environment.Direction envDir =
          "out".equalsIgnoreCase(dir) ? Environment.Direction.OUT : Environment.Direction.IN;

      Bgpv4Route inRoute = buildBatfishRoute(prefix, in);
      Bgpv4Route.Builder outBuilder = inRoute.toBuilder();
      if (envDir == Environment.Direction.OUT) {
        outBuilder.setNextHopIp(Route.UNSET_ROUTE_NEXT_HOP_IP);
      }
      baselinePermitted = policy.process(inRoute, outBuilder, envDir);

      // Extract community path conditions for BOTH permitted AND denied baseline executions!
      ClauseTrace clauseTrace =
          PolicySliceInspector.traceRouteMap(
              ownerCfg, policyName, inRoute, peerDevice, dir, envDir);
      if (clauseTrace != null) {
        matchedComms.addAll(
            CommunityPathConditionExtractor.extractPositiveMatchedCommunities(
                ownerCfg, clauseTrace, in.getCommunities()));
        if (overridesMutateAttrs && baselinePermitted) {
          excludedComms.addAll(
              extractAllBypassedCommunitiesAfterMutation(
                  ownerCfg, clauseTrace, in.getCommunities()));
        } else {
          excludedComms.addAll(
              CommunityPathConditionExtractor.extractNegativeBypassedCommunities(
                  ownerCfg, clauseTrace, in.getCommunities()));
        }
        unenumerableBypass = hasUnenumerableBypassedCommunityGuard(ownerCfg, clauseTrace);
      }

      if (baselinePermitted) {
        Ip policyNh = outBuilder.getNextHopIp();
        if (envDir == Environment.Direction.OUT
            && Route.UNSET_ROUTE_NEXT_HOP_IP.equals(policyNh)) {
          outBuilder.setNextHopIp(inRoute.getNextHopIp());
        } else if (policyNh != null
            && !Route.UNSET_ROUTE_NEXT_HOP_IP.equals(policyNh)
            && !Objects.equals(policyNh, in.getNextHopIp())) {
          baseOverwroteNh = true;
        }
        Bgpv4Route outRoute = outBuilder.build();
        basePrependDelta = outRoute.getAsPath().length() - inRoute.getAsPath().length();

        // Exact community transformation provenance (detects unconditional add/remove/replace even
        // when the witness input already carries the added community!).
        CommunityTransformClass commClass =
            classifyCommunityTransform(policy, inRoute, outRoute, envDir, matchedComms);
        baseAddedComms.addAll(commClass.added);
        baseRemovedComms.addAll(commClass.removed);
        baseReplacedAllComms = commClass.replacedAll;

        // Exact 3-point linearity + constant classification (distinguishes `set metric 50` from
        // `set metric +10` AND flags non-affine conditional transforms as UNSUPPORTED!).
        if (!(isEbgp && "out".equalsIgnoreCase(dir))) {
          AttrTransferClass lpClass = classifyNumericTransfer(policy, inRoute, outRoute, envDir, true);
          if (lpClass.kind == AttrTransferKind.CONSTANT) {
            baseOverwroteLp = true;
          } else if (lpClass.kind == AttrTransferKind.AFFINE_SHIFT) {
            baseLpShift = lpClass.constantOrShift;
          } else {
            unsupportedAttrTransform = true;
          }
        }
        AttrTransferClass medClass = classifyNumericTransfer(policy, inRoute, outRoute, envDir, false);
        if (medClass.kind == AttrTransferKind.CONSTANT) {
          baseOverwroteMed = true;
        } else if (medClass.kind == AttrTransferKind.AFFINE_SHIFT) {
          baseMedShift = medClass.constantOrShift;
        } else {
          unsupportedAttrTransform = true;
        }

        AffineProvenance outAs =
            basePrependDelta == 0L ? in.getAsPathLen() : in.getAsPathLen().shift(basePrependDelta);
        AffineProvenance outLp =
            (isEbgp && "out".equalsIgnoreCase(dir))
                ? null
                : (baseOverwroteLp
                    ? AffineProvenance.constant(outRoute.getLocalPreference())
                    : (baseLpShift == 0L || in.getLocalPref() == null
                        ? in.getLocalPref()
                        : in.getLocalPref().shift(baseLpShift)));
        AffineProvenance outMed =
            baseOverwroteMed
                ? AffineProvenance.constant(outRoute.getMetric())
                : (baseMedShift == 0L ? in.getMed() : in.getMed().shift(baseMedShift));
        Ip resolvedNh =
            outRoute.getNextHopIp() != null
                    && !Route.UNSET_ROUTE_NEXT_HOP_IP.equals(outRoute.getNextHopIp())
                ? outRoute.getNextHopIp()
                : in.getNextHopIp();

        baseOut =
            new BgpRouteAttrs(
                in.getSourceProtocol(),
                outLp,
                outAs,
                outMed,
                outRoute.getOriginType(),
                outRoute.getAsPath(),
                outRoute.getStandardCommunities(),
                resolvedNh,
                in.isOriginatedLocally(),
                in.isReceivedFromRrClient(),
                in.getOriginatorId(),
                in.getClusterList(),
                outRoute.getWeight());
      }
    }

    if (overrides.isEmpty()) {
      return new PolicyEvalTrace(
          baselinePermitted,
          baselinePermitted ? baseOut : null,
          baseOverwroteLp,
          baseOverwroteMed,
          baseOverwroteNh,
          basePrependDelta,
          baseMedShift,
          baseLpShift,
          matchedComms,
          excludedComms,
          baseAddedComms,
          baseRemovedComms,
          baseReplacedAllComms,
          Collections.emptyList(),
          unenumerableBypass,
          unsupportedAttrTransform,
          baselineEvaluated);
    }

    // 3. Apply guarded overrides M(x; theta*).
    boolean hasAllow = false;
    Long prependOverride = null;
    Long lpOverride = null;
    Long medOverride = null;
    Set<StandardCommunity> addComms = new TreeSet<>();
    Set<StandardCommunity> delComms = new TreeSet<>();
    for (TransferRouteDiff d : overrides) {
      switch (d.getOperation()) {
        case ALLOW_ROUTE:
          hasAllow = true;
          break;
        case SET_AS_PATH_PREPEND:
          prependOverride = d.getWitnessParam();
          break;
        case SET_LOCAL_PREF:
          lpOverride = d.getWitnessParam();
          break;
        case SET_MED:
          medOverride = d.getWitnessParam();
          break;
        case MODIFY_COMMUNITIES:
          addComms.addAll(d.getAddedCommunities());
          delComms.addAll(d.getRemovedCommunities());
          break;
        default:
          break;
      }
    }
    if (!baselinePermitted && !hasAllow) {
      return new PolicyEvalTrace(
          false,
          null,
          false,
          false,
          false,
          0L,
          0L,
          0L,
          matchedComms,
          excludedComms,
          Collections.emptySet(),
          Collections.emptySet(),
          false,
          overrides,
          unenumerableBypass,
          false,
          baselineEvaluated);
    }

    BgpRouteAttrs work = baselinePermitted ? baseOut : in;
    boolean finalOverwroteLp = baseOverwroteLp;
    boolean finalOverwroteMed = baseOverwroteMed;
    long finalLpShift = baselinePermitted ? baseLpShift : 0L;
    long finalMedShift = baselinePermitted ? baseMedShift : 0L;
    AffineProvenance outLp = work.getLocalPref();
    if (lpOverride != null && !(isEbgp && "out".equalsIgnoreCase(dir))) {
      outLp = AffineProvenance.constant(lpOverride);
      finalOverwroteLp = true;
      finalLpShift = 0L;
    }
    // Prepend override acts strictly on policy INPUT (`in.asPathLen + prependOverride`).
    AffineProvenance outAs = work.getAsPathLen();
    AsPath outPath = work.getAsPath();
    long finalPrependDelta = baselinePermitted ? basePrependDelta : 0L;
    if (prependOverride != null) {
      outAs = in.getAsPathLen().shift(prependOverride);
      outPath =
          BgpAttributeRules.prependAsPath(
              in.getAsPath(), ownerAsn > 0 ? ownerAsn : 65000L, prependOverride.intValue());
      finalPrependDelta = prependOverride;
    }
    AffineProvenance outMed = work.getMed();
    if (medOverride != null) {
      outMed = AffineProvenance.constant(medOverride);
      finalOverwroteMed = true;
      finalMedShift = 0L;
    }
    Set<StandardCommunity> outComms = new TreeSet<>(work.getCommunities());
    outComms.removeAll(delComms);
    outComms.addAll(addComms);

    Set<StandardCommunity> finalAdded = new TreeSet<>(baselinePermitted ? baseAddedComms : Collections.emptySet());
    finalAdded.removeAll(delComms);
    finalAdded.addAll(addComms);
    Set<StandardCommunity> finalRemoved = new TreeSet<>(baselinePermitted ? baseRemovedComms : Collections.emptySet());
    finalRemoved.removeAll(addComms);
    finalRemoved.addAll(delComms);
    boolean finalReplacedAll = baselinePermitted && baseReplacedAllComms;

    // If ALLOW_ROUTE bypassed a denied baseline, baseline guards do not apply to the allow branch.
    Set<StandardCommunity> finalMatched = baselinePermitted ? matchedComms : Collections.emptySet();
    Set<StandardCommunity> finalExcluded = baselinePermitted ? excludedComms : Collections.emptySet();
    boolean finalUnenum = baselinePermitted && unenumerableBypass;
    boolean finalUnsupAttr = baselinePermitted && unsupportedAttrTransform;

    BgpRouteAttrs finalAttrs =
        new BgpRouteAttrs(
            work.getSourceProtocol(),
            outLp,
            outAs,
            outMed,
            work.getOriginType(),
            outPath,
            outComms,
            work.getNextHopIp(),
            work.isOriginatedLocally(),
            work.isReceivedFromRrClient(),
            work.getOriginatorId(),
            work.getClusterList(),
            work.getWeight());

    return new PolicyEvalTrace(
        true,
        finalAttrs,
        finalOverwroteLp,
        finalOverwroteMed,
        baseOverwroteNh,
        finalPrependDelta,
        finalMedShift,
        finalLpShift,
        finalMatched,
        finalExcluded,
        finalAdded,
        finalRemoved,
        finalReplacedAll,
        overrides,
        finalUnenum,
        finalUnsupAttr,
        baselineEvaluated);
  }

  private static final StandardCommunity PROBE_COMMUNITY = StandardCommunity.of(65534, 65534);

  private static final class CommunityTransformClass {
    final Set<StandardCommunity> added;
    final Set<StandardCommunity> removed;
    final boolean replacedAll;

    CommunityTransformClass(
        Set<StandardCommunity> added, Set<StandardCommunity> removed, boolean replacedAll) {
      this.added = added;
      this.removed = removed;
      this.replacedAll = replacedAll;
    }
  }

  /**
   * Probes a permitted baseline {@link RoutingPolicy} to classify exact community additions,
   * deletions, and full-set replacements without relying on witness input==output equality.
   */
  private static CommunityTransformClass classifyCommunityTransform(
      RoutingPolicy policy,
      Bgpv4Route baseIn,
      Bgpv4Route baseOut,
      Environment.Direction dir,
      Set<StandardCommunity> matchedComms) {
    Set<StandardCommunity> inComms = baseIn.getStandardCommunities();
    Set<StandardCommunity> outComms = baseOut.getStandardCommunities();
    Set<StandardCommunity> added = new TreeSet<>();
    Set<StandardCommunity> removed = new TreeSet<>();

    for (StandardCommunity c : outComms) {
      if (!inComms.contains(c)) {
        added.add(c);
      }
    }
    for (StandardCommunity c : inComms) {
      if (!outComms.contains(c)) {
        removed.add(c);
      }
    }

    boolean replacedAll = false;
    // Probe 1: add sentinel community to test whether the policy replaces the whole community set.
    if (!inComms.contains(PROBE_COMMUNITY)) {
      Set<org.batfish.datamodel.bgp.community.Community> withProbe =
          new java.util.HashSet<>(baseIn.getCommunities().getCommunities());
      withProbe.add(PROBE_COMMUNITY);
      Bgpv4Route probeIn = baseIn.toBuilder().setCommunities(withProbe).build();
      Bgpv4Route.Builder probeOut = probeIn.toBuilder();
      if (dir == Environment.Direction.OUT) {
        probeOut.setNextHopIp(Route.UNSET_ROUTE_NEXT_HOP_IP);
      }
      if (policy.process(probeIn, probeOut, dir)) {
        if (!probeOut.build().getStandardCommunities().contains(PROBE_COMMUNITY)) {
          replacedAll = true;
          added.addAll(outComms);
        }
      }
    }

    // Probe 2: for communities present in BOTH input and output that were not matched as a guard,
    // probe removing `c` from input to distinguish `set community c additive` from passthrough!
    if (!replacedAll) {
      for (StandardCommunity c : inComms) {
        if (!outComms.contains(c) || matchedComms.contains(c)) {
          continue;
        }
        Set<org.batfish.datamodel.bgp.community.Community> withoutC =
            new java.util.HashSet<>(baseIn.getCommunities().getCommunities());
        withoutC.remove(c);
        Bgpv4Route probeIn = baseIn.toBuilder().setCommunities(withoutC).build();
        Bgpv4Route.Builder probeOut = probeIn.toBuilder();
        if (dir == Environment.Direction.OUT) {
          probeOut.setNextHopIp(Route.UNSET_ROUTE_NEXT_HOP_IP);
        }
        if (policy.process(probeIn, probeOut, dir)
            && probeOut.build().getStandardCommunities().contains(c)) {
          added.add(c);
        }
      }
    }
    return new CommunityTransformClass(added, removed, replacedAll);
  }

  /**
   * Classifies a Batfish {@link RoutingPolicy}'s LP or MED transfer using 3 distinct input probe
   * points ({@code x, x+d1, x+d2}) so constant overwrites (`set metric 50`), affine shifts (`set
   * metric +10`), and unsupported non-affine/conditional transforms are distinguished with zero
   * false constant classifications!
   */
  private static AttrTransferClass classifyNumericTransfer(
      RoutingPolicy policy,
      Bgpv4Route baseIn,
      Bgpv4Route baseOut,
      Environment.Direction dir,
      boolean isLp) {
    long x0 = isLp ? baseIn.getLocalPreference() : baseIn.getMetric();
    long y0 = isLp ? baseOut.getLocalPreference() : baseOut.getMetric();
    long d1 = x0 <= 1_000_000L ? 1L : -1L;
    long d2 = x0 <= 1_000_000L ? 17L : -17L;
    Long y1 = evalPerturbedAttr(policy, baseIn, dir, isLp, x0 + d1);
    Long y2 = evalPerturbedAttr(policy, baseIn, dir, isLp, x0 + d2);
    if (y1 == null || y2 == null) {
      return new AttrTransferClass(AttrTransferKind.UNSUPPORTED_NON_AFFINE, 0L);
    }
    if (y1 == y0 && y2 == y0) {
      return new AttrTransferClass(AttrTransferKind.CONSTANT, y0);
    }
    long shift0 = y0 - x0;
    long shift1 = y1 - (x0 + d1);
    long shift2 = y2 - (x0 + d2);
    if (shift0 == shift1 && shift0 == shift2) {
      return new AttrTransferClass(AttrTransferKind.AFFINE_SHIFT, shift0);
    }
    return new AttrTransferClass(AttrTransferKind.UNSUPPORTED_NON_AFFINE, 0L);
  }

  @Nullable
  private static Long evalPerturbedAttr(
      RoutingPolicy policy,
      Bgpv4Route baseIn,
      Environment.Direction dir,
      boolean isLp,
      long newVal) {
    Bgpv4Route.Builder perturbedInB = baseIn.toBuilder();
    if (isLp) {
      perturbedInB.setLocalPreference(newVal);
    } else {
      perturbedInB.setMetric(newVal);
    }
    Bgpv4Route perturbedIn = perturbedInB.build();
    Bgpv4Route.Builder outB = perturbedIn.toBuilder();
    if (dir == Environment.Direction.OUT) {
      outB.setNextHopIp(Route.UNSET_ROUTE_NEXT_HOP_IP);
    }
    if (!policy.process(perturbedIn, outB, dir)) {
      return null;
    }
    return isLp ? outB.getLocalPreference() : outB.getMetric();
  }

  /**
   * Extracts ALL negative community guards on earlier bypassed clauses when a guarded attribute
   * override mutated the matched clause (so baseline semantic-equivalence skipping no longer holds!).
   */
  private static Set<StandardCommunity> extractAllBypassedCommunitiesAfterMutation(
      Configuration ownerCfg, ClauseTrace trace, Set<StandardCommunity> inputComms) {
    Set<StandardCommunity> out = new TreeSet<>();
    if (trace.policyName == null || trace.checkedCommunityLists.isEmpty()) {
      return out;
    }
    RoutingPolicy pol = ownerCfg.getRoutingPolicies().get(trace.policyName);
    if (pol == null) {
      return out;
    }
    Map<Integer, ClauseView> bySeq = new TreeMap<>();
    for (ClauseView cv : PolicyEditApplier.extractClauses(pol)) {
      bySeq.put(cv.seq, cv);
    }
    Set<Integer> prefixCheckedSeqs = new java.util.HashSet<>();
    Set<Integer> prefixMatchedSeqs = new java.util.HashSet<>();
    for (PolicySliceInspector.CheckedPrefixList cpl : trace.checkedPrefixLists) {
      prefixCheckedSeqs.add(cpl.seq);
      if (cpl.matched) {
        prefixMatchedSeqs.add(cpl.seq);
      }
    }
    for (CheckedCommunityList ccl : trace.checkedCommunityLists) {
      if (ccl.matched) {
        continue;
      }
      if (trace.matchedSeq != null && ccl.seq >= trace.matchedSeq) {
        continue;
      }
      ClauseView cv = bySeq.get(ccl.seq);
      if (cv != null
          && prefixCheckedSeqs.contains(ccl.seq)
          && !prefixMatchedSeqs.contains(ccl.seq)
          && !(cv.ifStmt.getGuard() instanceof org.batfish.datamodel.routing_policy.expr.Disjunction)) {
        continue;
      }
      CommunityList cl = ownerCfg.getCommunityLists().get(ccl.name);
      out.addAll(
          CommunityPathConditionExtractor.extractTriggeringCommunitiesToExclude(
              cl, inputComms, null));
    }
    return out;
  }

  /**
   * Returns {@code true} iff an earlier bypassed community-list clause contains an unenumerable
   * regex (e.g. {@code ^65000:.*$}) that cannot be represented as finite {@code NOT_CONTAINS}
   * standard community literals.
   */
  public static boolean hasUnenumerableBypassedCommunityGuard(
      @Nonnull Configuration ownerCfg, @Nonnull ClauseTrace trace) {
    if (trace.policyName == null || trace.checkedCommunityLists.isEmpty()) {
      return false;
    }
    RoutingPolicy pol = ownerCfg.getRoutingPolicies().get(trace.policyName);
    if (pol == null) {
      return false;
    }
    Map<Integer, ClauseView> bySeq = new TreeMap<>();
    for (ClauseView cv : PolicyEditApplier.extractClauses(pol)) {
      bySeq.put(cv.seq, cv);
    }
    for (CheckedCommunityList ccl : trace.checkedCommunityLists) {
      if (ccl.matched) {
        continue;
      }
      if (trace.matchedSeq != null && ccl.seq >= trace.matchedSeq) {
        continue;
      }
      CommunityList cl = ownerCfg.getCommunityLists().get(ccl.name);
      if (cl == null) {
        continue;
      }
      for (CommunityListLine line : cl.getLines()) {
        if (line.getAction() != LineAction.PERMIT) {
          continue;
        }
        CommunitySetExpr expr = line.getMatchCondition();
        if (expr instanceof RegexCommunitySet) {
          String regex = ((RegexCommunitySet) expr).getRegex().trim();
          if (!EXACT_STD_COMM_REGEX.matcher(regex).matches()) {
            return true;
          }
        }
      }
    }
    return false;
  }

  @Nonnull
  public static Bgpv4Route buildBatfishRoute(@Nonnull Prefix prefix, @Nonnull BgpRouteAttrs attrs) {
    return Bgpv4Route.testBuilder()
        .setNetwork(prefix)
        .setProtocol(attrs.getSourceProtocol())
        .setAsPath(attrs.getAsPath())
        .setLocalPreference(effectiveLp(attrs))
        .setMetric(attrs.getMed().getConcreteWitness())
        .setOriginType(attrs.getOriginType())
        .setOriginatorIp(attrs.getOriginatorId() != null ? attrs.getOriginatorId() : Ip.ZERO)
        .setReceivedFromIp(Ip.ZERO)
        .setNextHopIp(
            attrs.getNextHopIp() != null ? attrs.getNextHopIp() : Route.UNSET_ROUTE_NEXT_HOP_IP)
        .setCommunities(attrs.getCommunities())
        .setWeight(attrs.getWeight())
        .build();
  }

  // =========================================================================
  // 3. Structured One-Way Redistribution (Connected / Static / IGP -> BGP)
  // =========================================================================

  /**
   * Evaluates Batfish's actual BGP origination / redistribution policy ({@code
   * ~BGP_COMMON_EXPORT_POLICY:default~}) on a real source route (Connected / Static / OSPF /
   * IS-IS), returning the permitted redistributed {@link BgpRouteAttrs} or {@code null} if denied.
   */
  @Nullable
  public static BgpRouteAttrs evaluateStructuredRedistribution(
      @Nullable Configuration cfg,
      @Nonnull AbstractRoute sourceRoute,
      @Nonnull ObservationRef rootRef) {
    if (cfg == null) {
      return null;
    }
    Vrf v = cfg.getVrfs().get(DEFAULT_VRF);
    if (v == null || v.getBgpProcess() == null) {
      return null;
    }
    RoutingPolicy commonExp = null;
    for (Map.Entry<String, RoutingPolicy> e : cfg.getRoutingPolicies().entrySet()) {
      if (e.getKey().startsWith("~BGP_COMMON_EXPORT_POLICY:" + DEFAULT_VRF)) {
        commonExp = e.getValue();
        break;
      }
    }
    if (commonExp == null) {
      for (Map.Entry<String, RoutingPolicy> e : cfg.getRoutingPolicies().entrySet()) {
        if (e.getKey().startsWith("~BGP_COMMON_EXPORT_POLICY")) {
          commonExp = e.getValue();
          break;
        }
      }
    }
    if (commonExp == null) {
      return null;
    }
    Ip rid = v.getBgpProcess().getRouterId();
    Bgpv4Route.Builder outBuilder =
        Bgpv4Route.testBuilder()
            .setNetwork(sourceRoute.getNetwork())
            .setProtocol(RoutingProtocol.BGP)
            .setOriginType(OriginType.INCOMPLETE)
            .setOriginatorIp(rid != null ? rid : Ip.ZERO)
            .setReceivedFromIp(Ip.ZERO)
            .setNextHopIp(Route.UNSET_ROUTE_NEXT_HOP_IP)
            .setLocalPreference(BgpAttributeRules.DEFAULT_LOCAL_PREF)
            .setMetric(sourceRoute.getMetric() != null ? sourceRoute.getMetric() : 0L)
            .setAsPath(AsPath.empty());
    boolean permitted = commonExp.process(sourceRoute, outBuilder, Environment.Direction.OUT);
    if (!permitted) {
      return null;
    }
    Bgpv4Route out = outBuilder.build();
    return new BgpRouteAttrs(
        RoutingProtocol.BGP,
        AffineProvenance.constant(out.getLocalPreference()),
        AffineProvenance.freeRoot(rootRef, out.getAsPath().length()),
        AffineProvenance.constant(out.getMetric()),
        out.getOriginType(),
        out.getAsPath(),
        out.getStandardCommunities(),
        rid != null ? rid : Ip.ZERO,
        true,
        false,
        rid,
        Collections.emptySet(),
        32768);
  }

  // =========================================================================
  // 4. Unified LPM + Static AD/Metric + Recursive Next-Hop Resolution
  // =========================================================================

  /** Resolution status for a local FIB entry. */
  public enum FibStatus {
    FORWARDING,
    LOCAL_ACCEPT,
    DISCARD,
    UNRESOLVED
  }

  /** Immutable resolved FIB entry for one prefix on one device. */
  public static final class ResolvedFibEntry {
    @Nonnull public final Prefix matchedPrefix;
    @Nonnull public final FibStatus status;
    @Nonnull public final ImmutableSortedSet<ForwardingAdjacency> adjacencies;

    public ResolvedFibEntry(
        @Nonnull Prefix matchedPrefix,
        @Nonnull FibStatus status,
        @Nonnull Collection<ForwardingAdjacency> adjacencies) {
      this.matchedPrefix = requireNonNull(matchedPrefix, "matchedPrefix");
      this.status = requireNonNull(status, "status");
      this.adjacencies = ImmutableSortedSet.copyOf(adjacencies);
    }
  }

  /**
   * Unified Longest-Prefix-Match lookup over a device's Main RIB map ({@code prefix -> route}):
   * finds the most specific prefix covering {@code target} (matching {@code p.containsPrefix(target)}).
   */
  @Nullable
  public static <T> Map.Entry<Prefix, T> lpmLookupPrefix(
      @Nonnull Map<Prefix, T> deviceRib, @Nonnull Prefix target) {
    Map.Entry<Prefix, T> best = null;
    int bestLen = -1;
    for (Map.Entry<Prefix, T> e : deviceRib.entrySet()) {
      Prefix p = e.getKey();
      if (p.containsPrefix(target) && p.getPrefixLength() > bestLen) {
        best = e;
        bestLen = p.getPrefixLength();
      }
    }
    return best;
  }

  /** Unified LPM lookup for a single {@link Ip} address over a device's Main RIB. */
  @Nullable
  public static <T> Map.Entry<Prefix, T> lpmLookupIp(
      @Nonnull Map<Prefix, T> deviceRib, @Nonnull Ip ip) {
    Map.Entry<Prefix, T> best = null;
    int bestLen = -1;
    for (Map.Entry<Prefix, T> e : deviceRib.entrySet()) {
      Prefix p = e.getKey();
      if (p.containsIp(ip) && p.getPrefixLength() > bestLen) {
        best = e;
        bestLen = p.getPrefixLength();
      }
    }
    return best;
  }

  /** Normalized static route candidate preserving exact AD, metric, and discard status. */
  public static final class StaticCandidate {
    @Nonnull public final Prefix network;
    public final int adminDistance;
    public final long metric;
    @Nullable public final Ip nextHopIp;
    @Nullable public final String nextHopInterface;
    public final boolean discard;

    public StaticCandidate(
        @Nonnull Prefix network,
        int adminDistance,
        long metric,
        @Nullable Ip nextHopIp,
        @Nullable String nextHopInterface,
        boolean discard) {
      this.network = requireNonNull(network, "network");
      this.adminDistance = adminDistance;
      this.metric = metric;
      this.nextHopIp = nextHopIp;
      this.nextHopInterface = nextHopInterface;
      this.discard = discard;
    }

    @Nonnull
    public static StaticCandidate fromBatfish(@Nonnull StaticRoute sr) {
      boolean isNull =
          "null_interface".equalsIgnoreCase(sr.getNextHopInterface())
              || (sr.getNextHop() != null
                  && sr.getNextHop().getClass().getSimpleName().contains("Discard"));
      Ip nhIp =
          sr.getNextHopIp() != null && !Route.UNSET_ROUTE_NEXT_HOP_IP.equals(sr.getNextHopIp())
              ? sr.getNextHopIp()
              : null;
      return new StaticCandidate(
          sr.getNetwork(),
          sr.getAdministrativeCost(),
          sr.getMetric(),
          nhIp,
          sr.getNextHopInterface(),
          isNull);
    }
  }

  /**
   * Selects the best static route candidates for a prefix on one router (lowest AD first, then
   * lowest metric; multiple equal-AD equal-metric entries form static ECMP).
   */
  @Nonnull
  public static List<StaticCandidate> selectBestStaticCandidates(
      @Nonnull Collection<StaticCandidate> candidates) {
    if (candidates.isEmpty()) {
      return Collections.emptyList();
    }
    List<StaticCandidate> sorted = new ArrayList<>(candidates);
    sorted.sort(
        Comparator.comparingInt((StaticCandidate s) -> s.adminDistance)
            .thenComparingLong(s -> s.metric));
    StaticCandidate best = sorted.get(0);
    List<StaticCandidate> winners = new ArrayList<>();
    for (StaticCandidate s : sorted) {
      if (s.adminDistance == best.adminDistance && s.metric == best.metric) {
        winners.add(s);
      } else {
        break;
      }
    }
    return winners;
  }

  /**
   * Resolves a static route's next-hop strictly using local interface subnets and recursive LPM
   * lookup in {@code deviceUnderlayRib} (with cycle detection — NEVER teleporting across a
   * disconnected topology via global IP ownership!).
   */
  @Nonnull
  public static Set<ForwardingAdjacency> resolveStaticCandidate(
      @Nonnull String device,
      @Nonnull StaticCandidate cand,
      @Nonnull Configuration cfg,
      @Nonnull Map<String, Edge> l3EdgeByLocalIface,
      @Nonnull Map<Prefix, ResolvedFibEntry> underlayFib) {
    if (cand.discard) {
      return Collections.emptySet();
    }
    // 1. Explicit outgoing interface (if active & L3 connected).
    if (cand.nextHopInterface != null
        && !"dynamic".equalsIgnoreCase(cand.nextHopInterface)
        && !"null_interface".equalsIgnoreCase(cand.nextHopInterface)) {
      Interface iface = cfg.getAllInterfaces(DEFAULT_VRF).get(cand.nextHopInterface);
      if (iface == null || !iface.getActive()) {
        return Collections.emptySet();
      }
      Edge edge = l3EdgeByLocalIface.get(cand.nextHopInterface);
      String nhDev = edge != null ? edge.getNode2() : null;
      return ImmutableSet.of(new ForwardingAdjacency(cand.nextHopInterface, cand.nextHopIp, nhDev));
    }
    // 2. Next-hop IP: check directly connected active interfaces first (verifying on-link peer!).
    if (cand.nextHopIp != null) {
      for (Map.Entry<String, Interface> ie : cfg.getAllInterfaces(DEFAULT_VRF).entrySet()) {
        Interface iface = ie.getValue();
        if (!iface.getActive() || iface.getConcreteAddress() == null) {
          continue;
        }
        Prefix ifacePfx = iface.getConcreteAddress().getPrefix();
        if (ifacePfx.containsIp(cand.nextHopIp)
            && !iface.getConcreteAddress().getIp().equals(cand.nextHopIp)) {
          Edge edge = l3EdgeByLocalIface.get(ie.getKey());
          String nhDev = edge != null ? edge.getNode2() : null;
          return ImmutableSet.of(new ForwardingAdjacency(ie.getKey(), cand.nextHopIp, nhDev));
        }
      }
      // 3. Otherwise resolve recursively via local underlay FIB LPM (skipping self-prefix to avoid
      //    trivially resolving a static route through itself!).
      Map.Entry<Prefix, ResolvedFibEntry> lpm =
          lpmLookupIpExcluding(underlayFib, cand.nextHopIp, cand.network);
      if (lpm != null && lpm.getValue().status == FibStatus.FORWARDING) {
        return lpm.getValue().adjacencies;
      }
    }
    return Collections.emptySet();
  }

  /** Overload verifying that an on-link next-hop IP is actually owned by the connected neighbor. */
  @Nonnull
  public static Set<ForwardingAdjacency> resolveStaticCandidate(
      @Nonnull String device,
      @Nonnull StaticCandidate cand,
      @Nonnull Configuration cfg,
      @Nonnull Map<String, Edge> l3EdgeByLocalIface,
      @Nonnull Map<Prefix, ResolvedFibEntry> underlayFib,
      @Nonnull Map<String, Configuration> allConfigs) {
    if (cand.discard) {
      return Collections.emptySet();
    }
    if (cand.nextHopIp != null
        && (cand.nextHopInterface == null
            || "dynamic".equalsIgnoreCase(cand.nextHopInterface))) {
      for (Map.Entry<String, Interface> ie : cfg.getAllInterfaces(DEFAULT_VRF).entrySet()) {
        Interface iface = ie.getValue();
        if (!iface.getActive() || iface.getConcreteAddress() == null) {
          continue;
        }
        Prefix ifacePfx = iface.getConcreteAddress().getPrefix();
        if (ifacePfx.containsIp(cand.nextHopIp)
            && !iface.getConcreteAddress().getIp().equals(cand.nextHopIp)) {
          Edge edge = l3EdgeByLocalIface.get(ie.getKey());
          if (edge == null) {
            return Collections.emptySet();
          }
          Configuration remoteCfg = allConfigs.get(edge.getNode2());
          Interface remoteIf =
              remoteCfg == null ? null : remoteCfg.getAllInterfaces(DEFAULT_VRF).get(edge.getInt2());
          boolean remoteOwnsIp =
              remoteIf != null
                  && remoteIf.getActive()
                  && remoteIf.getAllConcreteAddresses().stream()
                      .anyMatch(a -> cand.nextHopIp.equals(a.getIp()));
          if (!remoteOwnsIp) {
            return Collections.emptySet();
          }
          return ImmutableSet.of(
              new ForwardingAdjacency(ie.getKey(), cand.nextHopIp, edge.getNode2()));
        }
      }
    }
    return resolveStaticCandidate(device, cand, cfg, l3EdgeByLocalIface, underlayFib);
  }

  @Nullable
  private static Map.Entry<Prefix, ResolvedFibEntry> lpmLookupIpExcluding(
      Map<Prefix, ResolvedFibEntry> deviceRib, Ip ip, Prefix excludePrefix) {
    Map.Entry<Prefix, ResolvedFibEntry> best = null;
    int bestLen = -1;
    for (Map.Entry<Prefix, ResolvedFibEntry> e : deviceRib.entrySet()) {
      Prefix p = e.getKey();
      if (p.equals(excludePrefix)) {
        continue;
      }
      if (p.containsIp(ip) && p.getPrefixLength() > bestLen) {
        best = e;
        bestLen = p.getPrefixLength();
      }
    }
    return best;
  }

  // =========================================================================
  // 5. Strict Local LSDB SPF Distance Summary (Zero Remote Private RIB Peek!)
  // =========================================================================

  /** Directed link inside a router's flooded intra-area OSPF or single-level IS-IS LSDB. */
  public static final class LsdbLink {
    @Nonnull public final String from;
    @Nonnull public final String to;
    @Nonnull public final String fromInterface;
    public final long cost;

    public LsdbLink(
        @Nonnull String from,
        @Nonnull String to,
        @Nonnull String fromInterface,
        long cost) {
      this.from = requireNonNull(from, "from");
      this.to = requireNonNull(to, "to");
      this.fromInterface = requireNonNull(fromInterface, "fromInterface");
      this.cost = cost;
    }
  }

  /**
   * Computes neighbor-to-prefix shortest-path distances strictly from the flooded link-state graph
   * (LSDB LSAs/LSPs) that every router in the single OSPF area / IS-IS level legitimately receives
   * per RFC 2328 §16.1 — NEVER reading any neighbor's private Main RIB or static routes!
   *
   * @return {@code neighborDevice -> (prefix -> shortestDistanceFromNeighbor)}
   */
  @Nonnull
  public static ImmutableSortedMap<String, ImmutableSortedMap<Prefix, Long>>
      computeLocalLsdbNeighborDistances(
          @Nonnull String selfDevice,
          @Nonnull Collection<String> directIgpNeighbors,
          @Nonnull List<LsdbLink> floodedLinks,
          @Nonnull Map<Prefix, Map<String, Long>> floodedPrefixSeeds) {
    Map<String, List<LsdbLink>> adj = new HashMap<>();
    for (LsdbLink link : floodedLinks) {
      adj.computeIfAbsent(link.from, k -> new ArrayList<>()).add(link);
    }

    // Reverse graph lets us compute shortest path FROM every node TO each flooded prefix seed,
    // or simply run Dijkstra forward from each direct neighbor (typically 2-8 neighbors!).
    Map<String, ImmutableSortedMap<Prefix, Long>> out = new TreeMap<>();
    for (String nbr : new TreeSet<>(directIgpNeighbors)) {
      if (nbr.equals(selfDevice)) {
        continue;
      }
      Map<String, Long> dist = dijkstraForward(nbr, adj);
      Map<Prefix, Long> pfxDist = new TreeMap<>();
      for (Map.Entry<Prefix, Map<String, Long>> pe : floodedPrefixSeeds.entrySet()) {
        long best = Long.MAX_VALUE;
        for (Map.Entry<String, Long> se : pe.getValue().entrySet()) {
          Long dToOrigin = dist.get(se.getKey());
          if (dToOrigin != null) {
            long total = dToOrigin + se.getValue();
            if (total < best) {
              best = total;
            }
          }
        }
        if (best < Long.MAX_VALUE) {
          pfxDist.put(pe.getKey(), best);
        }
      }
      out.put(nbr, ImmutableSortedMap.copyOf(pfxDist));
    }
    return ImmutableSortedMap.copyOf(out);
  }

  private static Map<String, Long> dijkstraForward(String src, Map<String, List<LsdbLink>> adj) {
    Map<String, Long> dist = new HashMap<>();
    PriorityQueue<Map.Entry<String, Long>> pq =
        new PriorityQueue<>(Comparator.comparingLong(Map.Entry::getValue));
    dist.put(src, 0L);
    pq.add(new java.util.AbstractMap.SimpleImmutableEntry<>(src, 0L));
    while (!pq.isEmpty()) {
      Map.Entry<String, Long> cur = pq.poll();
      String u = cur.getKey();
      long d = cur.getValue();
      if (d > dist.getOrDefault(u, Long.MAX_VALUE)) {
        continue;
      }
      for (LsdbLink e : adj.getOrDefault(u, Collections.emptyList())) {
        long nd = d + e.cost;
        if (nd < dist.getOrDefault(e.to, Long.MAX_VALUE)) {
          dist.put(e.to, nd);
          pq.add(new java.util.AbstractMap.SimpleImmutableEntry<>(e.to, nd));
        }
      }
    }
    return dist;
  }

  /** Utility to return an immutable copy of a nested string->prefix->T map. */
  @Nonnull
  public static <K extends Comparable<K>, V> ImmutableMap<K, V> copyMap(@Nonnull Map<K, V> m) {
    return ImmutableMap.copyOf(m);
  }
}
