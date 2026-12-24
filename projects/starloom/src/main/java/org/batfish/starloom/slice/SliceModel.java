package org.batfish.starloom.slice;

import static java.util.Objects.requireNonNull;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableSortedMap;
import com.google.common.collect.ImmutableSortedSet;
import java.util.Collection;
import java.util.Collections;
import java.util.Map;
import java.util.Objects;
import java.util.Set;
import java.util.SortedSet;
import java.util.TreeSet;
import javax.annotation.Nonnull;
import javax.annotation.Nullable;
import org.batfish.datamodel.AsPath;
import org.batfish.datamodel.Ip;
import org.batfish.datamodel.OriginType;
import org.batfish.datamodel.Prefix;
import org.batfish.datamodel.RoutingProtocol;
import org.batfish.datamodel.bgp.community.StandardCommunity;
import org.batfish.starloom.core.BgpAttributeRules.BgpRouteAttrs;
import org.batfish.starloom.core.ObservationRef;
import org.batfish.starloom.core.ObservationRef.Field;
import org.batfish.starloom.core.SymbolicExpr.AffineProvenance;
import org.batfish.starloom.model.SpecPredicate;

/**
 * Minimal, self-contained data model for the eBGP {@code SlicePE + REQUEST | OFFER(side-effect) |
 * REPLY} negotiation core.
 *
 * <p>Every processing element corresponds 1-to-1 with a router slice {@code Slice(R) = {P_OUT_TO_R}
 * U {R_IN_FROM_P} U {R.OVERALL_BEST}}, keeping StarLoom strictly at the routing-protocol causality
 * level while leaving configuration-object synthesis completely free for SpecLoom.
 */
public final class SliceModel {

  public static final long DEFAULT_LOCAL_PREF = 100L;
  public static final long DEFAULT_MED = 0L;
  public static final int LOCAL_ORIGINATION_WEIGHT = 32768;

  private SliceModel() {}

  /** One symbolic eBGP route with affine AS-path provenance {@code root(origin) + offset}. */
  public static final class SymbolicRoute {
    @Nonnull public final Prefix prefix;
    @Nonnull public final String originRouter;
    public final long rootAsPathLen;
    public final long affineOffset;
    @Nonnull public final AsPath asPath;
    public final long localPref;
    public final long med;
    public final int weight;
    @Nonnull public final ImmutableSortedSet<StandardCommunity> communities;
    @Nonnull public final ImmutableSortedSet<String> originChain;

    public SymbolicRoute(
        @Nonnull Prefix prefix,
        @Nonnull String originRouter,
        long rootAsPathLen,
        long affineOffset,
        @Nonnull AsPath asPath,
        long localPref,
        long med,
        int weight,
        @Nonnull Collection<StandardCommunity> communities,
        @Nonnull Collection<String> originChain) {
      this.prefix = requireNonNull(prefix, "prefix");
      this.originRouter = requireNonNull(originRouter, "originRouter");
      this.rootAsPathLen = rootAsPathLen;
      this.affineOffset = affineOffset;
      this.asPath = requireNonNull(asPath, "asPath");
      this.localPref = localPref;
      this.med = med;
      this.weight = weight;
      this.communities = ImmutableSortedSet.copyOf(communities);
      this.originChain = ImmutableSortedSet.copyOf(originChain);
    }

    public static SymbolicRoute originated(@Nonnull Prefix prefix, @Nonnull String originRouter) {
      return new SymbolicRoute(
          prefix,
          originRouter,
          0L,
          0L,
          AsPath.empty(),
          DEFAULT_LOCAL_PREF,
          DEFAULT_MED,
          LOCAL_ORIGINATION_WEIGHT,
          Collections.emptySet(),
          Collections.singleton(originRouter));
    }

    public long asPathLen() {
      return rootAsPathLen + affineOffset;
    }

    /** Converts to {@link BgpRouteAttrs} for exact Batfish policy evaluation. */
    @Nonnull
    public BgpRouteAttrs toBgpRouteAttrs(@Nullable Ip nextHopIp) {
      ObservationRef rootRef = ObservationRef.bestRoute(originRouter, prefix, Field.AS_PATH_LEN);
      AffineProvenance lenProv = AffineProvenance.freeRoot(rootRef, rootAsPathLen).shift(affineOffset);
      return new BgpRouteAttrs(
          RoutingProtocol.BGP,
          AffineProvenance.constant(localPref),
          lenProv,
          AffineProvenance.constant(med),
          OriginType.IGP,
          asPath,
          communities,
          nextHopIp,
          weight == LOCAL_ORIGINATION_WEIGHT,
          false,
          null,
          Collections.emptySet(),
          weight);
    }

    /** Reconstructs from a post-policy {@link BgpRouteAttrs}, preserving symbolic provenance. */
    @Nonnull
    public static SymbolicRoute fromBgpRouteAttrs(
        @Nonnull Prefix prefix,
        @Nonnull SymbolicRoute base,
        @Nonnull BgpRouteAttrs attrs,
        @Nullable String appendRouter) {
      long newLen = attrs.getAsPathLen().getConcreteWitness();
      long newOffset = newLen - base.rootAsPathLen;
      long newLp =
          attrs.getLocalPref() != null
              ? attrs.getLocalPref().getConcreteWitness()
              : DEFAULT_LOCAL_PREF;
      long newMed = attrs.getMed().getConcreteWitness();
      Set<String> chain = new TreeSet<>(base.originChain);
      if (appendRouter != null) {
        chain.add(appendRouter);
      }
      return new SymbolicRoute(
          prefix,
          base.originRouter,
          base.rootAsPathLen,
          newOffset,
          attrs.getAsPath(),
          newLp,
          newMed,
          attrs.getWeight(),
          attrs.getCommunities(),
          chain);
    }

    @Override
    public boolean equals(Object o) {
      if (this == o) {
        return true;
      }
      if (!(o instanceof SymbolicRoute)) {
        return false;
      }
      SymbolicRoute that = (SymbolicRoute) o;
      return rootAsPathLen == that.rootAsPathLen
          && affineOffset == that.affineOffset
          && localPref == that.localPref
          && med == that.med
          && weight == that.weight
          && prefix.equals(that.prefix)
          && originRouter.equals(that.originRouter)
          && asPath.equals(that.asPath)
          && communities.equals(that.communities)
          && originChain.equals(that.originChain);
    }

    @Override
    public int hashCode() {
      return Objects.hash(
          prefix,
          originRouter,
          rootAsPathLen,
          affineOffset,
          asPath,
          localPref,
          med,
          weight,
          communities,
          originChain);
    }

    @Override
    public String toString() {
      return "Route("
          + prefix
          + ", orig="
          + originRouter
          + ", len="
          + asPathLen()
          + "(+"
          + affineOffset
          + "), lp="
          + localPref
          + ", med="
          + med
          + ", comm="
          + communities
          + ")";
    }
  }

  /** Converged {@code OVERALL_BEST} state of one router on one prefix (supports k-way ECMP). */
  public static final class BestRoute {
    @Nonnull public final Prefix prefix;
    public final boolean locallyOriginated;
    @Nullable public final SymbolicRoute localRoute;
    @Nonnull public final ImmutableSortedMap<String, SymbolicRoute> winnersByPeer;
    @Nullable public final SymbolicRoute exportBest;

    private BestRoute(
        @Nonnull Prefix prefix,
        boolean locallyOriginated,
        @Nullable SymbolicRoute localRoute,
        @Nonnull Map<String, SymbolicRoute> winnersByPeer,
        @Nullable SymbolicRoute exportBest) {
      this.prefix = requireNonNull(prefix, "prefix");
      this.locallyOriginated = locallyOriginated;
      this.localRoute = localRoute;
      this.winnersByPeer = ImmutableSortedMap.copyOf(winnersByPeer);
      this.exportBest = exportBest;
    }

    public static BestRoute absent(@Nonnull Prefix prefix) {
      return new BestRoute(prefix, false, null, Collections.emptyMap(), null);
    }

    public static BestRoute local(@Nonnull SymbolicRoute route) {
      return new BestRoute(route.prefix, true, route, Collections.emptyMap(), route);
    }

    public static BestRoute learned(
        @Nonnull Prefix prefix,
        @Nonnull Map<String, SymbolicRoute> winnersByPeer,
        @Nonnull SymbolicRoute exportBest) {
      return new BestRoute(prefix, false, null, winnersByPeer, exportBest);
    }

    public boolean isPresent() {
      return exportBest != null;
    }

    @Nonnull
    public SortedSet<String> selectedPeers() {
      return winnersByPeer.keySet();
    }

    @Override
    public boolean equals(Object o) {
      if (this == o) {
        return true;
      }
      if (!(o instanceof BestRoute)) {
        return false;
      }
      BestRoute that = (BestRoute) o;
      return locallyOriginated == that.locallyOriginated
          && prefix.equals(that.prefix)
          && Objects.equals(localRoute, that.localRoute)
          && winnersByPeer.equals(that.winnersByPeer)
          && Objects.equals(exportBest, that.exportBest);
    }

    @Override
    public int hashCode() {
      return Objects.hash(prefix, locallyOriginated, localRoute, winnersByPeer, exportBest);
    }

    @Override
    public String toString() {
      if (!isPresent()) {
        return "ABSENT(" + prefix + ")";
      }
      if (locallyOriginated) {
        return "LOCAL(" + localRoute + ")";
      }
      return "BEST(" + prefix + ", via=" + winnersByPeer.keySet() + ", rep=" + exportBest + ")";
    }
  }

  /** Local intent attached to a router slice. */
  public static final class LocalIntent implements Comparable<LocalIntent> {
    public enum Kind {
      REACHABLE,
      ISOLATED,
      LOAD_BALANCING,
      NEXT_HOPS_EQUAL,
      WAYPOINT
    }

    @Nonnull public final String id;
    @Nonnull public final String device;
    @Nonnull public final Prefix prefix;
    @Nonnull public final Kind kind;
    public final int expectedCount;
    @Nonnull public final ImmutableSortedSet<String> expectedPeers;
    @Nullable public final String waypoint;
    @Nullable public final SpecPredicate sourcePredicate;

    public LocalIntent(
        @Nonnull String id,
        @Nonnull String device,
        @Nonnull Prefix prefix,
        @Nonnull Kind kind,
        int expectedCount,
        @Nonnull Collection<String> expectedPeers,
        @Nullable String waypoint,
        @Nullable SpecPredicate sourcePredicate) {
      this.id = requireNonNull(id, "id");
      this.device = requireNonNull(device, "device");
      this.prefix = requireNonNull(prefix, "prefix");
      this.kind = requireNonNull(kind, "kind");
      this.expectedCount = expectedCount;
      this.expectedPeers = ImmutableSortedSet.copyOf(expectedPeers);
      this.waypoint = waypoint;
      this.sourcePredicate = sourcePredicate;
    }

    public static LocalIntent reachable(String device, Prefix prefix) {
      return new LocalIntent(
          "reachability(" + device + "," + prefix + ")",
          device,
          prefix,
          Kind.REACHABLE,
          0,
          Collections.emptySet(),
          null,
          null);
    }

    public static LocalIntent isolated(String device, Prefix prefix) {
      return new LocalIntent(
          "isolation(" + device + "," + prefix + ")",
          device,
          prefix,
          Kind.ISOLATED,
          0,
          Collections.emptySet(),
          null,
          null);
    }

    public static LocalIntent loadBalancing(String device, Prefix prefix, int k) {
      return new LocalIntent(
          "load_balancing(" + device + "," + prefix + ",k=" + k + ")",
          device,
          prefix,
          Kind.LOAD_BALANCING,
          k,
          Collections.emptySet(),
          null,
          null);
    }

    public static LocalIntent nextHopsEqual(String device, Prefix prefix, Collection<String> peers) {
      return new LocalIntent(
          "next_hops(" + device + "," + prefix + "," + new TreeSet<>(peers) + ")",
          device,
          prefix,
          Kind.NEXT_HOPS_EQUAL,
          peers.size(),
          peers,
          null,
          null);
    }

    public static LocalIntent fromSpecPredicate(@Nonnull SpecPredicate pred) {
      String node = pred.getNode();
      Prefix prefix = pred.getPrefix();
      boolean wantTrue = pred.expectedInRepaired();
      switch (pred.getType()) {
        case REACHABILITY:
          return new LocalIntent(
              (wantTrue ? "" : "not_") + "reachability(" + node + "," + prefix + ")",
              node,
              prefix,
              wantTrue ? Kind.REACHABLE : Kind.ISOLATED,
              0,
              Collections.emptySet(),
              null,
              pred);
        case ISOLATION:
          return new LocalIntent(
              (wantTrue ? "" : "not_") + "isolation(" + node + "," + prefix + ")",
              node,
              prefix,
              wantTrue ? Kind.ISOLATED : Kind.REACHABLE,
              0,
              Collections.emptySet(),
              null,
              pred);
        case LOAD_BALANCING:
          int k = requireNonNull(pred.getNumRoutes(), "numRoutes");
          if (!wantTrue) {
            throw new IllegalArgumentException("Negated LOAD_BALANCING not supported in eBGP slice core");
          }
          return new LocalIntent(
              "load_balancing(" + node + "," + prefix + ",k=" + k + ")",
              node,
              prefix,
              Kind.LOAD_BALANCING,
              k,
              Collections.emptySet(),
              null,
              pred);
        case WAYPOINTING:
          String wp = requireNonNull(pred.getWaypoint(), "waypoint");
          if (!wantTrue) {
            throw new IllegalArgumentException("Negated WAYPOINTING not supported in eBGP slice core");
          }
          return new LocalIntent(
              "waypointing(" + node + "," + prefix + ",w=" + wp + ")",
              node,
              prefix,
              Kind.WAYPOINT,
              0,
              Collections.emptySet(),
              wp,
              pred);
        default:
          throw new IllegalArgumentException("Unsupported SpecPredicate: " + pred.getType());
      }
    }

    @Override
    public int compareTo(@Nonnull LocalIntent o) {
      return id.compareTo(o.id);
    }

    @Override
    public boolean equals(Object o) {
      if (this == o) {
        return true;
      }
      if (!(o instanceof LocalIntent)) {
        return false;
      }
      LocalIntent that = (LocalIntent) o;
      return id.equals(that.id);
    }

    @Override
    public int hashCode() {
      return id.hashCode();
    }

    @Override
    public String toString() {
      return id;
    }
  }

  /** Universal eBGP symbolic goals used both locally and inside upstream {@code REQUEST}s. */
  public static final class Goal {
    public enum Kind {
      ABSENT,
      REACHABLE,
      SELECT_EXACT_PEERS,
      SELECT_K_PATHS,
      AVOID_PEER,
      INCREASE_AS_PATH_LEN,
      CARRY_COMMUNITY
    }

    @Nonnull public final Kind kind;
    public final long numericParam;
    @Nonnull public final ImmutableSortedSet<String> peers;
    @Nullable public final StandardCommunity community;

    private Goal(
        @Nonnull Kind kind,
        long numericParam,
        @Nonnull Collection<String> peers,
        @Nullable StandardCommunity community) {
      this.kind = requireNonNull(kind, "kind");
      this.numericParam = numericParam;
      this.peers = ImmutableSortedSet.copyOf(peers);
      this.community = community;
    }

    public static Goal absent() {
      return new Goal(Kind.ABSENT, 0L, Collections.emptySet(), null);
    }

    public static Goal reachable() {
      return new Goal(Kind.REACHABLE, 0L, Collections.emptySet(), null);
    }

    public static Goal selectExactPeers(Collection<String> peers) {
      return new Goal(Kind.SELECT_EXACT_PEERS, peers.size(), peers, null);
    }

    public static Goal selectKPaths(int k) {
      return new Goal(Kind.SELECT_K_PATHS, k, Collections.emptySet(), null);
    }

    public static Goal avoidPeer(String badPeer) {
      return new Goal(Kind.AVOID_PEER, 0L, Collections.singleton(badPeer), null);
    }

    public static Goal increaseAsPathLen(long delta) {
      return new Goal(Kind.INCREASE_AS_PATH_LEN, delta, Collections.emptySet(), null);
    }

    public static Goal carryCommunity(StandardCommunity comm) {
      return new Goal(Kind.CARRY_COMMUNITY, 0L, Collections.emptySet(), requireNonNull(comm));
    }

    @Override
    public boolean equals(Object o) {
      if (this == o) {
        return true;
      }
      if (!(o instanceof Goal)) {
        return false;
      }
      Goal that = (Goal) o;
      return kind == that.kind
          && numericParam == that.numericParam
          && peers.equals(that.peers)
          && Objects.equals(community, that.community);
    }

    @Override
    public int hashCode() {
      return Objects.hash(kind, numericParam, peers, community);
    }

    @Override
    public String toString() {
      switch (kind) {
        case ABSENT:
          return "ABSENT";
        case REACHABLE:
          return "REACHABLE";
        case SELECT_EXACT_PEERS:
          return "SELECT_PEERS" + peers;
        case SELECT_K_PATHS:
          return "SELECT_K_PATHS(" + numericParam + ")";
        case AVOID_PEER:
          return "AVOID_PEER" + peers;
        case INCREASE_AS_PATH_LEN:
          return "INCREASE_AS_PATH_LEN(+" + numericParam + ")";
        case CARRY_COMMUNITY:
          return "CARRY_COMMUNITY(" + community + ")";
        default:
          return kind.name();
      }
    }
  }

  /** Atomic eBGP protocol action owned by a single {@code Slice(R)}. */
  public static final class SliceAction implements Comparable<SliceAction> {
    public enum Kind {
      MODIFY_EDGE_TRANSFER,
      OPEN_NEIGHBOR,
      SET_MULTIPATH,
      ORIGINATE_PREFIX
    }

    public enum EdgeOp {
      PERMIT,
      DENY,
      PREPEND,
      SET_LP,
      SET_MED,
      ADD_COMMUNITY,
      REMOVE_COMMUNITY
    }

    @Nonnull public final Kind kind;
    @Nonnull public final String sliceOwner;
    @Nullable public final String peer;
    @Nullable public final Prefix prefix;
    @Nullable public final EdgeOp edgeOp;
    public final long numericParam;
    @Nullable public final StandardCommunity communityParam;
    public final boolean missingPolicySlot;

    private SliceAction(
        @Nonnull Kind kind,
        @Nonnull String sliceOwner,
        @Nullable String peer,
        @Nullable Prefix prefix,
        @Nullable EdgeOp edgeOp,
        long numericParam,
        @Nullable StandardCommunity communityParam,
        boolean missingPolicySlot) {
      this.kind = requireNonNull(kind, "kind");
      this.sliceOwner = requireNonNull(sliceOwner, "sliceOwner");
      this.peer = peer;
      this.prefix = prefix;
      this.edgeOp = edgeOp;
      this.numericParam = numericParam;
      this.communityParam = communityParam;
      this.missingPolicySlot = missingPolicySlot;
    }

    public static SliceAction edgeTransfer(
        @Nonnull String sliceOwner,
        @Nonnull String peer,
        @Nonnull Prefix prefix,
        @Nonnull EdgeOp op,
        long numericParam,
        @Nullable StandardCommunity communityParam,
        boolean missingPolicySlot) {
      return new SliceAction(
          Kind.MODIFY_EDGE_TRANSFER,
          sliceOwner,
          requireNonNull(peer, "peer"),
          requireNonNull(prefix, "prefix"),
          requireNonNull(op, "op"),
          numericParam,
          communityParam,
          missingPolicySlot);
    }

    public static SliceAction openNeighbor(@Nonnull String sliceOwner, @Nonnull String candidatePeer) {
      return new SliceAction(
          Kind.OPEN_NEIGHBOR,
          sliceOwner,
          requireNonNull(candidatePeer, "candidatePeer"),
          null,
          null,
          0L,
          null,
          true);
    }

    public static SliceAction enableMultipath(@Nonnull String sliceOwner) {
      return new SliceAction(Kind.SET_MULTIPATH, sliceOwner, null, null, null, 1L, null, true);
    }

    public static SliceAction originatePrefix(@Nonnull String sliceOwner, @Nonnull Prefix prefix) {
      return new SliceAction(
          Kind.ORIGINATE_PREFIX,
          sliceOwner,
          null,
          requireNonNull(prefix, "prefix"),
          null,
          0L,
          null,
          true);
    }

    /** Principled structural cost: per-edge policy/knob = 1, missing neighbor = 2. */
    public int cost() {
      return kind == Kind.OPEN_NEIGHBOR ? 2 : 1;
    }

    @Nonnull
    public String canonicalKey() {
      return kind
          + "|"
          + sliceOwner
          + "|"
          + (peer == null ? "-" : peer)
          + "|"
          + (prefix == null ? "-" : prefix)
          + "|"
          + (edgeOp == null ? "-" : edgeOp)
          + "|"
          + numericParam
          + "|"
          + (communityParam == null ? "-" : communityParam);
    }

    @Override
    public int compareTo(@Nonnull SliceAction o) {
      return canonicalKey().compareTo(o.canonicalKey());
    }

    @Override
    public boolean equals(Object o) {
      if (this == o) {
        return true;
      }
      if (!(o instanceof SliceAction)) {
        return false;
      }
      SliceAction that = (SliceAction) o;
      return canonicalKey().equals(that.canonicalKey());
    }

    @Override
    public int hashCode() {
      return canonicalKey().hashCode();
    }

    @Override
    public String toString() {
      switch (kind) {
        case MODIFY_EDGE_TRANSFER:
          String slot = missingPolicySlot ? " [missing-policy-slot]" : "";
          String extra =
              edgeOp == EdgeOp.PREPEND
                  ? "(+" + numericParam + ")"
                  : (edgeOp == EdgeOp.SET_LP || edgeOp == EdgeOp.SET_MED)
                      ? "(" + numericParam + ")"
                      : communityParam != null ? "(" + communityParam + ")" : "";
          return "Slice("
              + sliceOwner
              + "): "
              + peer
              + "->"
              + sliceOwner
              + " ["
              + prefix
              + "] "
              + edgeOp
              + extra
              + slot;
        case OPEN_NEIGHBOR:
          return "Slice(" + sliceOwner + "): OPEN_NEIGHBOR(" + peer + "<->" + sliceOwner + ")";
        case SET_MULTIPATH:
          return "Slice(" + sliceOwner + "): SET_MULTIPATH(enabled)";
        case ORIGINATE_PREFIX:
          return "Slice(" + sliceOwner + "): ORIGINATE_PREFIX(" + prefix + ")";
        default:
          return canonicalKey();
      }
    }
  }

  /** Exact 1-hop input guard extracted from an {@code UNCHANGED} slice's executed policy/selection. */
  public static final class GuardRequirement implements Comparable<GuardRequirement> {
    public enum Kind {
      PRESENT,
      ABSENT,
      COMMUNITY_CONTAINS,
      COMMUNITY_NOT_CONTAINS,
      AS_PATH_LEN_EQ_OTHER_PLUS,
      AS_PATH_LEN_LT_OTHER_PLUS
    }

    @Nonnull public final String peer;
    @Nonnull public final Prefix prefix;
    @Nonnull public final Kind kind;
    @Nullable public final StandardCommunity community;
    @Nullable public final String otherPeer;
    public final long offset;

    private GuardRequirement(
        @Nonnull String peer,
        @Nonnull Prefix prefix,
        @Nonnull Kind kind,
        @Nullable StandardCommunity community,
        @Nullable String otherPeer,
        long offset) {
      this.peer = requireNonNull(peer, "peer");
      this.prefix = requireNonNull(prefix, "prefix");
      this.kind = requireNonNull(kind, "kind");
      this.community = community;
      this.otherPeer = otherPeer;
      this.offset = offset;
    }

    public static GuardRequirement present(String peer, Prefix prefix) {
      return new GuardRequirement(peer, prefix, Kind.PRESENT, null, null, 0L);
    }

    public static GuardRequirement absent(String peer, Prefix prefix) {
      return new GuardRequirement(peer, prefix, Kind.ABSENT, null, null, 0L);
    }

    public static GuardRequirement communityContains(
        String peer, Prefix prefix, StandardCommunity comm) {
      return new GuardRequirement(peer, prefix, Kind.COMMUNITY_CONTAINS, comm, null, 0L);
    }

    public static GuardRequirement communityNotContains(
        String peer, Prefix prefix, StandardCommunity comm) {
      return new GuardRequirement(peer, prefix, Kind.COMMUNITY_NOT_CONTAINS, comm, null, 0L);
    }

    public static GuardRequirement asPathLenEqOtherPlus(
        String peer, Prefix prefix, String otherPeer, long offset) {
      return new GuardRequirement(
          peer, prefix, Kind.AS_PATH_LEN_EQ_OTHER_PLUS, null, otherPeer, offset);
    }

    public static GuardRequirement asPathLenLtOtherPlus(
        String peer, Prefix prefix, String otherPeer, long offset) {
      return new GuardRequirement(
          peer, prefix, Kind.AS_PATH_LEN_LT_OTHER_PLUS, null, otherPeer, offset);
    }

    @Nonnull
    public String canonicalKey() {
      return peer
          + "|"
          + prefix
          + "|"
          + kind
          + "|"
          + (community == null ? "-" : community)
          + "|"
          + (otherPeer == null ? "-" : otherPeer)
          + "|"
          + offset;
    }

    @Override
    public int compareTo(@Nonnull GuardRequirement o) {
      return canonicalKey().compareTo(o.canonicalKey());
    }

    @Override
    public boolean equals(Object o) {
      if (this == o) {
        return true;
      }
      if (!(o instanceof GuardRequirement)) {
        return false;
      }
      return canonicalKey().equals(((GuardRequirement) o).canonicalKey());
    }

    @Override
    public int hashCode() {
      return canonicalKey().hashCode();
    }

    @Override
    public String toString() {
      switch (kind) {
        case PRESENT:
          return peer + ".best[" + prefix + "].present == true";
        case ABSENT:
          return peer + ".best[" + prefix + "].present == false";
        case COMMUNITY_CONTAINS:
          return peer + ".best[" + prefix + "].comm contains " + community;
        case COMMUNITY_NOT_CONTAINS:
          return peer + ".best[" + prefix + "].comm !contains " + community;
        case AS_PATH_LEN_EQ_OTHER_PLUS:
          return peer + ".best[" + prefix + "].len == " + otherPeer + ".best.len + " + offset;
        case AS_PATH_LEN_LT_OTHER_PLUS:
          return peer + ".best[" + prefix + "].len < " + otherPeer + ".best.len + " + offset;
        default:
          return canonicalKey();
      }
    }
  }

  /** Upstream REQUEST message: {@code from} asks direct neighbor {@code to} to change {@code to.best[prefix]}. */
  public static final class RequestMessage {
    @Nonnull public final String from;
    @Nonnull public final String to;
    @Nonnull public final Prefix prefix;
    @Nonnull public final Goal goal;
    @Nonnull public final String reason;

    public RequestMessage(
        @Nonnull String from,
        @Nonnull String to,
        @Nonnull Prefix prefix,
        @Nonnull Goal goal,
        @Nonnull String reason) {
      this.from = requireNonNull(from, "from");
      this.to = requireNonNull(to, "to");
      this.prefix = requireNonNull(prefix, "prefix");
      this.goal = requireNonNull(goal, "goal");
      this.reason = requireNonNull(reason, "reason");
    }

    @Override
    public String toString() {
      return "REQUEST(" + from + " -> " + to + ", " + prefix + ", " + goal + " | " + reason + ")";
    }
  }

  /** Downstream OFFER message: propagates primary changes AND unavoidable fan-out side-effects. */
  public static final class OfferMessage {
    @Nonnull public final String from;
    @Nonnull public final String to;
    @Nonnull public final Prefix prefix;
    @Nonnull public final BestRoute oldRoute;
    @Nonnull public final BestRoute newRoute;
    public final boolean isSideEffect;

    public OfferMessage(
        @Nonnull String from,
        @Nonnull String to,
        @Nonnull Prefix prefix,
        @Nonnull BestRoute oldRoute,
        @Nonnull BestRoute newRoute,
        boolean isSideEffect) {
      this.from = requireNonNull(from, "from");
      this.to = requireNonNull(to, "to");
      this.prefix = requireNonNull(prefix, "prefix");
      this.oldRoute = requireNonNull(oldRoute, "oldRoute");
      this.newRoute = requireNonNull(newRoute, "newRoute");
      this.isSideEffect = isSideEffect;
    }

    @Override
    public String toString() {
      return "OFFER"
          + (isSideEffect ? "[side-effect]" : "[primary]")
          + "("
          + from
          + " -> "
          + to
          + ", "
          + prefix
          + ": "
          + (oldRoute.isPresent() ? "len=" + oldRoute.exportBest.asPathLen() : "ABSENT")
          + " => "
          + (newRoute.isPresent() ? "len=" + newRoute.exportBest.asPathLen() : "ABSENT")
          + ")";
    }
  }

  /** Backward REPLY message: either ACCEPT with exact local guards or REJECT with conflict witness. */
  public static final class ReplyMessage {
    @Nonnull public final String from;
    @Nonnull public final String to;
    @Nonnull public final Prefix prefix;
    public final boolean accepted;
    @Nullable public final String conflictReason;
    @Nonnull public final ImmutableList<GuardRequirement> requiredGuards;

    private ReplyMessage(
        @Nonnull String from,
        @Nonnull String to,
        @Nonnull Prefix prefix,
        boolean accepted,
        @Nullable String conflictReason,
        @Nonnull Collection<GuardRequirement> requiredGuards) {
      this.from = requireNonNull(from, "from");
      this.to = requireNonNull(to, "to");
      this.prefix = requireNonNull(prefix, "prefix");
      this.accepted = accepted;
      this.conflictReason = conflictReason;
      this.requiredGuards = ImmutableList.copyOf(requiredGuards);
    }

    public static ReplyMessage accept(
        String from, String to, Prefix prefix, Collection<GuardRequirement> guards) {
      return new ReplyMessage(from, to, prefix, true, null, guards);
    }

    public static ReplyMessage reject(String from, String to, Prefix prefix, String reason) {
      return new ReplyMessage(from, to, prefix, false, requireNonNull(reason), Collections.emptyList());
    }

    @Override
    public String toString() {
      return accepted
          ? "REPLY[ACCEPT](" + from + " -> " + to + ", " + prefix + ", guards=" + requiredGuards + ")"
          : "REPLY[REJECT](" + from + " -> " + to + ", " + prefix + ", conflict=" + conflictReason + ")";
    }
  }
}
