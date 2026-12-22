package org.batfish.starloom.core;

import static java.util.Objects.requireNonNull;

import com.google.common.collect.ImmutableSortedSet;
import java.util.ArrayList;
import java.util.Collection;
import java.util.Collections;
import java.util.List;
import java.util.Objects;
import java.util.Set;
import java.util.SortedSet;
import java.util.TreeSet;
import javax.annotation.Nonnull;
import javax.annotation.Nullable;
import org.batfish.datamodel.AsPath;
import org.batfish.datamodel.AsSet;
import org.batfish.datamodel.Ip;
import org.batfish.datamodel.OriginType;
import org.batfish.datamodel.RoutingProtocol;
import org.batfish.datamodel.bgp.community.StandardCommunity;
import org.batfish.starloom.core.SymbolicExpr.AffineProvenance;

/**
 * Single source of truth for RFC 4271 / RFC 4456 / Batfish {@code BgpProtocolHelper} eBGP vs iBGP
 * route attribute propagation rules.
 *
 * <p>Models the exact three-stage pipeline:
 *
 * <pre>
 *   S.BEST_ROUTE -> (1) Pre-Export Reset -> (2) S Export Policy -> ADVERTISEMENT(S->R) -> (3) R Import Policy
 * </pre>
 *
 * <ul>
 *   <li><b>eBGP</b>: Pre-export resets {@code LOCAL_PREF := 100} (non-transitive, never sent on
 *       wire) and resets {@code MED := 0} (non-transitive from {@code S.BEST_ROUTE}; only carried
 *       on wire if {@code S}'s export policy explicitly sets MED). Prepends sender ASN onto the
 *       real ordered {@link AsPath} ({@code AS_PATH_LEN + 1}), updates {@code NEXT_HOP_IP} to
 *       sender link IP, drops {@code NO_EXPORT} / {@code NO_ADVERTISE}, and preserves communities
 *       iff {@code send-community} is enabled.
 *   <li><b>iBGP</b>: Pre-export preserves {@code LOCAL_PREF}, {@code MED}, {@code AS_PATH} (+0),
 *       {@code NEXT_HOP_IP} (unless {@code next-hop-self} or locally originated {@code Ip.ZERO}),
 *       {@code ORIGIN}, and communities (if {@code send-community} and not {@code NO_ADVERTISE}),
 *       while enforcing RFC 4456 Route Reflector split-horizon and {@code ORIGINATOR_ID} / {@code
 *       CLUSTER_LIST} loop prevention. Crucially, {@code receivedFromRrClient} on import is
 *       determined strictly by whether the <b>receiver</b> configured the <b>sender</b> as an RR
 *       client ({@link BgpEdgeParams#isReceivingFromRrClient()}).
 * </ul>
 */
public final class BgpAttributeRules {

  public static final long DEFAULT_LOCAL_PREF = 100L;
  public static final long DEFAULT_EBGP_MED = 0L;

  private BgpAttributeRules() {}

  /** Immutable protocol session parameters for one directed BGP edge {@code sender -> receiver}. */
  public static final class BgpEdgeParams {
    private final boolean _ebgp;
    private final long _senderAsn;
    private final long _receiverAsn;
    private final boolean _sendCommunity;
    private final boolean _nextHopSelf;
    @Nullable private final Ip _senderLinkIp;
    @Nullable private final Ip _senderRouterId;
    @Nullable private final Ip _receiverRouterId;
    private final boolean _sendingToRrClient;
    private final boolean _receivingFromRrClient;
    @Nullable private final Long _senderClusterId;
    @Nonnull private final ImmutableSortedSet<Long> _receiverClusterIds;

    public BgpEdgeParams(
        boolean ebgp,
        long senderAsn,
        long receiverAsn,
        boolean sendCommunity,
        boolean nextHopSelf,
        @Nullable Ip senderLinkIp,
        @Nullable Ip senderRouterId,
        @Nullable Ip receiverRouterId,
        boolean sendingToRrClient,
        @Nullable Long senderClusterId,
        @Nonnull Collection<Long> receiverClusterIds) {
      this(
          ebgp,
          senderAsn,
          receiverAsn,
          sendCommunity,
          nextHopSelf,
          senderLinkIp,
          senderRouterId,
          receiverRouterId,
          sendingToRrClient,
          false,
          senderClusterId,
          receiverClusterIds);
    }

    public BgpEdgeParams(
        boolean ebgp,
        long senderAsn,
        long receiverAsn,
        boolean sendCommunity,
        boolean nextHopSelf,
        @Nullable Ip senderLinkIp,
        @Nullable Ip senderRouterId,
        @Nullable Ip receiverRouterId,
        boolean sendingToRrClient,
        boolean receivingFromRrClient,
        @Nullable Long senderClusterId,
        @Nonnull Collection<Long> receiverClusterIds) {
      _ebgp = ebgp;
      _senderAsn = senderAsn;
      _receiverAsn = receiverAsn;
      _sendCommunity = sendCommunity;
      _nextHopSelf = nextHopSelf;
      _senderLinkIp = senderLinkIp;
      _senderRouterId = senderRouterId;
      _receiverRouterId = receiverRouterId;
      _sendingToRrClient = sendingToRrClient;
      _receivingFromRrClient = receivingFromRrClient;
      _senderClusterId = senderClusterId;
      _receiverClusterIds = ImmutableSortedSet.copyOf(receiverClusterIds);
    }

    public boolean isEbgp() {
      return _ebgp;
    }

    public boolean isIbgp() {
      return !_ebgp;
    }

    public long getSenderAsn() {
      return _senderAsn;
    }

    public long getReceiverAsn() {
      return _receiverAsn;
    }

    public boolean isSendCommunity() {
      return _sendCommunity;
    }

    public boolean isNextHopSelf() {
      return _nextHopSelf;
    }

    @Nullable
    public Ip getSenderLinkIp() {
      return _senderLinkIp;
    }

    @Nullable
    public Ip getSenderRouterId() {
      return _senderRouterId;
    }

    @Nullable
    public Ip getReceiverRouterId() {
      return _receiverRouterId;
    }

    /** True iff sender has configured receiver as a route-reflector client. */
    public boolean isSendingToRrClient() {
      return _sendingToRrClient;
    }

    /** True iff receiver has configured sender as a route-reflector client (RFC 4456). */
    public boolean isReceivingFromRrClient() {
      return _receivingFromRrClient;
    }

    @Nullable
    public Long getSenderClusterId() {
      return _senderClusterId;
    }

    @Nonnull
    public SortedSet<Long> getReceiverClusterIds() {
      return _receiverClusterIds;
    }
  }

  /**
   * Symbolic + concrete BGP route attribute bundle carrying affine provenance for {@code LP},
   * {@code AS_PATH_LEN}, and {@code MED}, together with the exact ordered {@link AsPath} and RFC
   * 4456 RR metadata.
   */
  public static final class BgpRouteAttrs {
    @Nonnull private final RoutingProtocol _sourceProtocol;
    @Nullable private final AffineProvenance _localPref;
    @Nonnull private final AffineProvenance _asPathLen;
    @Nonnull private final AffineProvenance _med;
    @Nonnull private final OriginType _originType;
    @Nonnull private final AsPath _asPath;
    @Nonnull private final ImmutableSortedSet<Long> _asPathAsns;
    @Nonnull private final ImmutableSortedSet<StandardCommunity> _communities;
    @Nullable private final Ip _nextHopIp;
    private final boolean _originatedLocally;
    private final boolean _receivedFromRrClient;
    @Nullable private final Ip _originatorId;
    @Nonnull private final ImmutableSortedSet<Long> _clusterList;
    private final int _weight;

    public BgpRouteAttrs(
        @Nonnull RoutingProtocol sourceProtocol,
        @Nullable AffineProvenance localPref,
        @Nonnull AffineProvenance asPathLen,
        @Nonnull AffineProvenance med,
        @Nonnull OriginType originType,
        @Nonnull Collection<Long> asPathAsns,
        @Nonnull Collection<StandardCommunity> communities,
        @Nullable Ip nextHopIp,
        boolean originatedLocally,
        boolean receivedFromRrClient,
        @Nullable Ip originatorId,
        @Nonnull Collection<Long> clusterList) {
      this(
          sourceProtocol,
          localPref,
          asPathLen,
          med,
          originType,
          synthesizeAsPathFromAsns(asPathAsns, asPathLen.getConcreteWitness()),
          communities,
          nextHopIp,
          originatedLocally,
          receivedFromRrClient,
          originatorId,
          clusterList,
          0);
    }

    public BgpRouteAttrs(
        @Nonnull RoutingProtocol sourceProtocol,
        @Nullable AffineProvenance localPref,
        @Nonnull AffineProvenance asPathLen,
        @Nonnull AffineProvenance med,
        @Nonnull OriginType originType,
        @Nonnull AsPath asPath,
        @Nonnull Collection<StandardCommunity> communities,
        @Nullable Ip nextHopIp,
        boolean originatedLocally,
        boolean receivedFromRrClient,
        @Nullable Ip originatorId,
        @Nonnull Collection<Long> clusterList,
        int weight) {
      _sourceProtocol = requireNonNull(sourceProtocol, "sourceProtocol");
      _localPref = localPref;
      _asPathLen = requireNonNull(asPathLen, "asPathLen");
      _med = requireNonNull(med, "med");
      _originType = requireNonNull(originType, "originType");
      _asPath = requireNonNull(asPath, "asPath");
      Set<Long> asns = new TreeSet<>();
      for (AsSet s : _asPath.getAsSets()) {
        asns.addAll(s.getAsns());
      }
      _asPathAsns = ImmutableSortedSet.copyOf(asns);
      _communities = ImmutableSortedSet.copyOf(communities);
      _nextHopIp = nextHopIp;
      _originatedLocally = originatedLocally;
      _receivedFromRrClient = receivedFromRrClient;
      _originatorId = originatorId;
      _clusterList = ImmutableSortedSet.copyOf(clusterList);
      _weight = weight;
    }

    private static AsPath synthesizeAsPathFromAsns(Collection<Long> asns, long witnessLen) {
      List<AsSet> sets = new ArrayList<>();
      for (Long asn : asns) {
        sets.add(AsSet.of(asn));
      }
      if (!sets.isEmpty()) {
        long last = sets.get(sets.size() - 1).getAsns().first();
        while (sets.size() < witnessLen) {
          sets.add(AsSet.of(last));
        }
      }
      return AsPath.of(sets);
    }

    @Nonnull
    public RoutingProtocol getSourceProtocol() {
      return _sourceProtocol;
    }

    /** Returns {@code null} on an eBGP wire advertisement (LOCAL_PREF is not sent over eBGP). */
    @Nullable
    public AffineProvenance getLocalPref() {
      return _localPref;
    }

    @Nonnull
    public AffineProvenance getAsPathLen() {
      return _asPathLen;
    }

    @Nonnull
    public AffineProvenance getMed() {
      return _med;
    }

    @Nonnull
    public OriginType getOriginType() {
      return _originType;
    }

    @Nonnull
    public AsPath getAsPath() {
      return _asPath;
    }

    @Nonnull
    public SortedSet<Long> getAsPathAsns() {
      return _asPathAsns;
    }

    /** Returns the first (neighboring) AS in {@link #getAsPath()}, or {@code null} if empty. */
    @Nullable
    public Long getNeighboringAs() {
      if (_asPath.getAsSets().isEmpty()) {
        return null;
      }
      AsSet first = _asPath.getAsSets().get(0);
      return first.getAsns().isEmpty() ? null : first.getAsns().first();
    }

    @Nonnull
    public SortedSet<StandardCommunity> getCommunities() {
      return _communities;
    }

    @Nullable
    public Ip getNextHopIp() {
      return _nextHopIp;
    }

    public boolean isOriginatedLocally() {
      return _originatedLocally;
    }

    public boolean isReceivedFromRrClient() {
      return _receivedFromRrClient;
    }

    @Nullable
    public Ip getOriginatorId() {
      return _originatorId;
    }

    @Nonnull
    public SortedSet<Long> getClusterList() {
      return _clusterList;
    }

    public int getWeight() {
      return _weight;
    }

    @Override
    public boolean equals(Object o) {
      if (this == o) {
        return true;
      }
      if (!(o instanceof BgpRouteAttrs)) {
        return false;
      }
      BgpRouteAttrs that = (BgpRouteAttrs) o;
      return _originatedLocally == that._originatedLocally
          && _receivedFromRrClient == that._receivedFromRrClient
          && _weight == that._weight
          && _sourceProtocol == that._sourceProtocol
          && Objects.equals(_localPref, that._localPref)
          && _asPathLen.equals(that._asPathLen)
          && _med.equals(that._med)
          && _originType == that._originType
          && _asPath.equals(that._asPath)
          && _communities.equals(that._communities)
          && Objects.equals(_nextHopIp, that._nextHopIp)
          && Objects.equals(_originatorId, that._originatorId)
          && _clusterList.equals(that._clusterList);
    }

    @Override
    public int hashCode() {
      return Objects.hash(
          _sourceProtocol,
          _localPref,
          _asPathLen,
          _med,
          _originType,
          _asPath,
          _communities,
          _nextHopIp,
          _originatedLocally,
          _receivedFromRrClient,
          _originatorId,
          _clusterList,
          _weight);
    }
  }

  /** Result of applying protocol pre-export checks and non-transitive attribute resets. */
  public static final class PreExportResult {
    @Nullable private final BgpRouteAttrs _attrs;
    @Nullable private final String _rejectReason;

    private PreExportResult(@Nullable BgpRouteAttrs attrs, @Nullable String rejectReason) {
      _attrs = attrs;
      _rejectReason = rejectReason;
    }

    public static PreExportResult permitted(@Nonnull BgpRouteAttrs attrs) {
      return new PreExportResult(requireNonNull(attrs, "attrs"), null);
    }

    public static PreExportResult rejected(@Nonnull String reason) {
      return new PreExportResult(null, requireNonNull(reason, "reason"));
    }

    public boolean isPermitted() {
      return _attrs != null;
    }

    @Nullable
    public BgpRouteAttrs getAttrs() {
      return _attrs;
    }

    @Nullable
    public String getRejectReason() {
      return _rejectReason;
    }
  }

  /** Prepends {@code asn} {@code count} times to the front of {@code base} (preserving order). */
  @Nonnull
  public static AsPath prependAsPath(@Nonnull AsPath base, long asn, int count) {
    if (count <= 0) {
      return base;
    }
    List<AsSet> sets = new ArrayList<>(count + base.getAsSets().size());
    for (int i = 0; i < count; i++) {
      sets.add(AsSet.of(asn));
    }
    sets.addAll(base.getAsSets());
    return AsPath.of(sets);
  }

  /**
   * Executes Batfish-faithful Pre-Export protocol checks (well-known communities, AS-loop, iBGP
   * split-horizon / RR reflection, ORIGINATOR_ID, CLUSTER_LIST) and non-transitive resets before
   * the sender's export routing policy runs.
   */
  @Nonnull
  public static PreExportResult preExportTransform(
      @Nonnull BgpRouteAttrs senderBest, @Nonnull BgpEdgeParams edge) {
    requireNonNull(senderBest, "senderBest");
    requireNonNull(edge, "edge");

    // 1. Well-known non-advertisement communities.
    if (senderBest.getCommunities().contains(StandardCommunity.NO_ADVERTISE)) {
      return PreExportResult.rejected("NO_ADVERTISE community");
    }
    if (edge.isEbgp() && senderBest.getCommunities().contains(StandardCommunity.NO_EXPORT)) {
      return PreExportResult.rejected("NO_EXPORT community on eBGP session");
    }

    // 2. eBGP AS-loop prevention on export.
    if (edge.isEbgp() && senderBest.getAsPathAsns().contains(edge.getReceiverAsn())) {
      return PreExportResult.rejected("AS_PATH loop for receiver ASN " + edge.getReceiverAsn());
    }

    // 3. iBGP split-horizon, RR reflection, ORIGINATOR_ID, and CLUSTER_LIST loop checks.
    Set<Long> outClusterList = new TreeSet<>();
    Ip outOriginatorId = senderBest.getOriginatorId();
    if (edge.isEbgp() || senderBest.getSourceProtocol() != RoutingProtocol.IBGP) {
      outOriginatorId = edge.getSenderRouterId();
    }
    if (edge.isIbgp()) {
      if (edge.getReceiverRouterId() != null
          && edge.getReceiverRouterId().equals(senderBest.getOriginatorId())) {
        return PreExportResult.rejected("iBGP ORIGINATOR_ID matches receiver router-id");
      }
      if (senderBest.getSourceProtocol() == RoutingProtocol.IBGP) {
        if (!senderBest.isOriginatedLocally()
            && !senderBest.isReceivedFromRrClient()
            && !edge.isSendingToRrClient()) {
          return PreExportResult.rejected("iBGP split-horizon (neither client nor RR reflection)");
        }
        outClusterList.addAll(senderBest.getClusterList());
        if (!senderBest.isOriginatedLocally() && edge.getSenderClusterId() != null) {
          outClusterList.add(edge.getSenderClusterId());
        }
        for (Long cid : outClusterList) {
          if (edge.getReceiverClusterIds().contains(cid)) {
            return PreExportResult.rejected("iBGP CLUSTER_LIST loop on cluster " + cid);
          }
        }
      }
    }

    // 4. Communities propagation.
    Set<StandardCommunity> outComms =
        edge.isSendCommunity() ? senderBest.getCommunities() : Collections.emptySet();

    // 5. eBGP vs iBGP attribute transitivity and wire transformations.
    if (edge.isEbgp()) {
      AsPath outPath = prependAsPath(senderBest.getAsPath(), edge.getSenderAsn(), 1);
      // eBGP resets LOCAL_PREF (not carried on wire) and resets MED := 0 (before export policy),
      // shifts AS_PATH_LEN by +1, and sets NEXT_HOP_IP to sender's link IP.
      return PreExportResult.permitted(
          new BgpRouteAttrs(
              RoutingProtocol.BGP,
              null,
              senderBest.getAsPathLen().shift(1L),
              AffineProvenance.constant(DEFAULT_EBGP_MED),
              senderBest.getOriginType(),
              outPath,
              outComms,
              edge.getSenderLinkIp(),
              false,
              false,
              outOriginatorId,
              Collections.emptySet(),
              0));
    } else {
      // iBGP preserves LOCAL_PREF, MED, AS_PATH (+0), and NEXT_HOP_IP (unless next-hop-self or
      // locally originated with UNSET / Ip.ZERO next-hop).
      AffineProvenance outLp =
          senderBest.getLocalPref() != null
              ? senderBest.getLocalPref()
              : AffineProvenance.constant(DEFAULT_LOCAL_PREF);
      boolean needsSelfNh =
          edge.isNextHopSelf()
              || senderBest.isOriginatedLocally()
              || senderBest.getNextHopIp() == null
              || Ip.ZERO.equals(senderBest.getNextHopIp());
      Ip outNh =
          needsSelfNh && edge.getSenderLinkIp() != null
              ? edge.getSenderLinkIp()
              : senderBest.getNextHopIp();
      return PreExportResult.permitted(
          new BgpRouteAttrs(
              RoutingProtocol.IBGP,
              outLp,
              senderBest.getAsPathLen(),
              senderBest.getMed(),
              senderBest.getOriginType(),
              senderBest.getAsPath(),
              outComms,
              outNh,
              false,
              false, // wire does not carry receiver's RR-client classification
              outOriginatorId,
              outClusterList,
              0));
    }
  }

  /**
   * Initializes receiver-side pre-import attributes from a wire advertisement: for eBGP, restores
   * receiver's default {@code LOCAL_PREF = 100}; for iBGP, sets {@code receivedFromRrClient} from
   * {@link BgpEdgeParams#isReceivingFromRrClient()} (RFC 4456 §6 receiver-side client check!).
   */
  @Nonnull
  public static BgpRouteAttrs preImportTransform(
      @Nonnull BgpRouteAttrs wireAdv, @Nonnull BgpEdgeParams edge) {
    requireNonNull(wireAdv, "wireAdv");
    requireNonNull(edge, "edge");
    AffineProvenance importLp =
        edge.isEbgp()
            ? AffineProvenance.constant(DEFAULT_LOCAL_PREF)
            : (wireAdv.getLocalPref() != null
                ? wireAdv.getLocalPref()
                : AffineProvenance.constant(DEFAULT_LOCAL_PREF));
    return new BgpRouteAttrs(
        edge.isEbgp() ? RoutingProtocol.BGP : RoutingProtocol.IBGP,
        importLp,
        wireAdv.getAsPathLen(),
        wireAdv.getMed(),
        wireAdv.getOriginType(),
        wireAdv.getAsPath(),
        wireAdv.getCommunities(),
        wireAdv.getNextHopIp(),
        false,
        edge.isIbgp() && edge.isReceivingFromRrClient(),
        wireAdv.getOriginatorId(),
        wireAdv.getClusterList(),
        0);
  }
}
