package org.batfish.starloom.model;

import static com.google.common.base.Preconditions.checkArgument;
import static java.util.Objects.requireNonNull;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableSortedMap;
import com.google.common.collect.ImmutableSortedSet;
import java.util.Collection;
import java.util.List;
import java.util.Map;
import java.util.Objects;
import java.util.SortedMap;
import java.util.SortedSet;
import javax.annotation.Nonnull;
import javax.annotation.Nullable;
import org.batfish.datamodel.Configuration;
import org.batfish.datamodel.Ip;
import org.batfish.datamodel.Prefix;
import org.batfish.datamodel.RoutingProtocol;
import org.batfish.datamodel.bgp.community.StandardCommunity;

/**
 * Distributed reactive analysis protocol messages: {@code REQUEST}, {@code OFFER}, and {@code
 * REPLY}.
 *
 * <p>All messages bind to an immutable snapshot {@code branchId} (fencing token), carry sorted
 * canonical keys independent of map/set insertion order, and track both read and written object
 * identities on candidate {@link Option}s so cross-slice optimistic concurrency hazards can be
 * detected before Stage 3 IBDP re-propagation.
 */
public final class ReactiveMessage {

  private ReactiveMessage() {}

  /** Query direction and semantics. */
  public enum QueryMode {
    /** Consumer -> provider demand over the provider's {@code BEST_ROUTE}. */
    REQUEST,
    /** Provider -> consumer supply probe carrying pre-export {@code BEST_ROUTE} profiles. */
    OFFER
  }

  /** Channel classification for {@link QueryMode#OFFER} probes. */
  public enum ChannelKind {
    EXISTING_PEER,
    CANDIDATE_EBGP_PEER,
    CANDIDATE_IBGP_PEER,
    CANDIDATE_IGP_ADJACENCY,
    CANDIDATE_STATIC_ROUTE,
    CANDIDATE_ORIGINATE,
    CANDIDATE_ACL_CHANGE
  }

  /** Response status for a {@link ReactiveReply}. */
  public enum ReplyStatus {
    /** Target constraints already hold on {@code branchId} with zero edits or assumptions. */
    OBSERVED,
    /** One or more candidate {@link Option}s satisfy the query under edits/assumptions. */
    CONDITIONAL,
    /** No witness produced; {@link FailureReason} distinguishes exhaustion from cutoff. */
    UNKNOWN,
    /** Malformed request, fencing mismatch, or protocol violation. */
    INVALID
  }

  /**
   * Structured failure or truncation reason when a reply is {@link ReplyStatus#UNKNOWN} or {@link
   * ReplyStatus#INVALID}.
   */
  public enum FailureReason {
    /** Declared local candidate space was exhausted with no valid witness. */
    NO_WITNESS,
    NO_INPUT,
    SHARED_OBJECT_CONFLICT,
    CYCLE,
    DEPTH_LIMIT,
    BUDGET_EXCEEDED,
    PRECONDITION_UNMET,
    UNSUPPORTED_EDIT,
    STALE_BRANCH,
    INVALID_REQUEST;

    /**
     * Returns {@code true} if this failure depends on the current call path or transient budget and
     * must never poison the cross-path deduplication cache.
     */
    public boolean isTransientOrPathDependent() {
      return this == CYCLE || this == DEPTH_LIMIT || this == BUDGET_EXCEEDED;
    }
  }

  /** Routing scope of a reactive query (VRF, address family, and target prefixes/PECs). */
  public static final class MessageScope {
    @Nonnull private final String _vrf;
    @Nonnull private final String _addressFamily;
    @Nonnull private final ImmutableSortedSet<PrefixTarget> _targets;

    public MessageScope(
        @Nonnull String vrf,
        @Nonnull String addressFamily,
        @Nonnull Collection<PrefixTarget> targets) {
      _vrf = requireNonNull(vrf, "vrf");
      _addressFamily = requireNonNull(addressFamily, "addressFamily");
      _targets = ImmutableSortedSet.copyOf(requireNonNull(targets, "targets"));
      checkArgument(!_vrf.trim().isEmpty(), "vrf must not be blank");
      checkArgument(!_addressFamily.trim().isEmpty(), "addressFamily must not be blank");
      checkArgument(!_targets.isEmpty(), "MessageScope must contain at least one PrefixTarget");
    }

    public static MessageScope ipv4Default(@Nonnull Collection<PrefixTarget> targets) {
      return new MessageScope(Configuration.DEFAULT_VRF_NAME, "ipv4-unicast", targets);
    }

    @Nonnull
    public String getVrf() {
      return _vrf;
    }

    @Nonnull
    public String getAddressFamily() {
      return _addressFamily;
    }

    @Nonnull
    public SortedSet<PrefixTarget> getTargets() {
      return _targets;
    }

    /** Returns the union of all concrete member prefixes covered by this scope's targets. */
    @Nonnull
    public SortedSet<Prefix> getAllMemberPrefixes() {
      ImmutableSortedSet.Builder<Prefix> builder = ImmutableSortedSet.naturalOrder();
      for (PrefixTarget t : _targets) {
        builder.addAll(t.getMembers());
      }
      return builder.build();
    }

    @Nonnull
    public String canonicalKey() {
      StringBuilder sb = new StringBuilder();
      sb.append(_vrf).append('|').append(_addressFamily).append("|[");
      for (PrefixTarget t : _targets) {
        sb.append(t.canonicalKey()).append(',');
      }
      sb.append(']');
      return sb.toString();
    }

    @Override
    public boolean equals(Object o) {
      if (this == o) {
        return true;
      }
      if (!(o instanceof MessageScope)) {
        return false;
      }
      MessageScope that = (MessageScope) o;
      return _vrf.equals(that._vrf)
          && _addressFamily.equals(that._addressFamily)
          && _targets.equals(that._targets);
    }

    @Override
    public int hashCode() {
      return Objects.hash(_vrf, _addressFamily, _targets);
    }
  }

  /**
   * Sender's pre-export {@code BEST_ROUTE} summary offered across a channel.
   *
   * <p>Every field applies universally to all member prefixes of the associated {@link
   * PrefixTarget}.
   */
  public static final class RouteProfile {
    private final boolean _present;
    @Nullable private final RoutingProtocol _protocol;
    @Nullable private final Long _asPathLen;
    @Nullable private final Long _localPref;
    @Nullable private final Long _med;
    @Nullable private final Long _metric;
    @Nullable private final Long _adminDistance;
    @Nullable private final Long _tag;
    @Nonnull private final ImmutableSortedSet<StandardCommunity> _communities;
    @Nullable private final Ip _nextHopIp;
    private final boolean _learnedFromIbgp;
    @Nullable private final String _routeSubtype;

    public RouteProfile(
        boolean present,
        @Nullable RoutingProtocol protocol,
        @Nullable Long asPathLen,
        @Nullable Long localPref,
        @Nullable Long med,
        @Nullable Long metric,
        @Nonnull Collection<StandardCommunity> communities,
        @Nullable Ip nextHopIp,
        boolean learnedFromIbgp,
        @Nullable String routeSubtype) {
      this(
          present,
          protocol,
          asPathLen,
          localPref,
          med,
          metric,
          null,
          null,
          communities,
          nextHopIp,
          learnedFromIbgp,
          routeSubtype);
    }

    public RouteProfile(
        boolean present,
        @Nullable RoutingProtocol protocol,
        @Nullable Long asPathLen,
        @Nullable Long localPref,
        @Nullable Long med,
        @Nullable Long metric,
        @Nullable Long adminDistance,
        @Nullable Long tag,
        @Nonnull Collection<StandardCommunity> communities,
        @Nullable Ip nextHopIp,
        boolean learnedFromIbgp,
        @Nullable String routeSubtype) {
      _present = present;
      _protocol = protocol;
      _asPathLen = asPathLen;
      _localPref = localPref;
      _med = med;
      _metric = metric;
      _adminDistance = adminDistance;
      _tag = tag;
      _communities = ImmutableSortedSet.copyOf(requireNonNull(communities, "communities"));
      _nextHopIp = nextHopIp;
      _learnedFromIbgp = learnedFromIbgp;
      _routeSubtype = routeSubtype;
    }

    public static RouteProfile absent() {
      return new RouteProfile(
          false,
          null,
          null,
          null,
          null,
          null,
          null,
          null,
          ImmutableSortedSet.of(),
          null,
          false,
          null);
    }

    public boolean isPresent() {
      return _present;
    }

    @Nullable
    public RoutingProtocol getProtocol() {
      return _protocol;
    }

    @Nullable
    public Long getAsPathLen() {
      return _asPathLen;
    }

    @Nullable
    public Long getLocalPref() {
      return _localPref;
    }

    @Nullable
    public Long getMed() {
      return _med;
    }

    @Nullable
    public Long getMetric() {
      return _metric;
    }

    @Nullable
    public Long getAdminDistance() {
      return _adminDistance;
    }

    @Nullable
    public Long getTag() {
      return _tag;
    }

    @Nonnull
    public SortedSet<StandardCommunity> getCommunities() {
      return _communities;
    }

    @Nullable
    public Ip getNextHopIp() {
      return _nextHopIp;
    }

    public boolean isLearnedFromIbgp() {
      return _learnedFromIbgp;
    }

    @Nullable
    public String getRouteSubtype() {
      return _routeSubtype;
    }

    @Nonnull
    public String canonicalKey() {
      return _present
          + "|"
          + _protocol
          + "|"
          + _asPathLen
          + "|"
          + _localPref
          + "|"
          + _med
          + "|"
          + _metric
          + "|"
          + _adminDistance
          + "|"
          + _tag
          + "|"
          + _communities
          + "|"
          + _nextHopIp
          + "|"
          + _learnedFromIbgp
          + "|"
          + _routeSubtype;
    }

    @Override
    public boolean equals(Object o) {
      if (this == o) {
        return true;
      }
      if (!(o instanceof RouteProfile)) {
        return false;
      }
      RouteProfile that = (RouteProfile) o;
      return _present == that._present
          && _learnedFromIbgp == that._learnedFromIbgp
          && _protocol == that._protocol
          && Objects.equals(_asPathLen, that._asPathLen)
          && Objects.equals(_localPref, that._localPref)
          && Objects.equals(_med, that._med)
          && Objects.equals(_metric, that._metric)
          && Objects.equals(_adminDistance, that._adminDistance)
          && Objects.equals(_tag, that._tag)
          && _communities.equals(that._communities)
          && Objects.equals(_nextHopIp, that._nextHopIp)
          && Objects.equals(_routeSubtype, that._routeSubtype);
    }

    @Override
    public int hashCode() {
      return Objects.hash(
          _present,
          _protocol,
          _asPathLen,
          _localPref,
          _med,
          _metric,
          _adminDistance,
          _tag,
          _communities,
          _nextHopIp,
          _learnedFromIbgp,
          _routeSubtype);
    }
  }

  /** Supply payload attached to {@link QueryMode#OFFER} queries. */
  public static final class OfferPayload {
    @Nonnull private final ChannelKind _channelKind;
    @Nonnull private final ImmutableList<StarLoomEdit> _channelEdits;
    @Nonnull private final ImmutableSortedMap<PrefixTarget, RouteProfile> _offeredRoutes;
    @Nonnull private final ImmutableSortedSet<SymbolicConstraint> _prerequisiteAssumes;

    public OfferPayload(
        @Nonnull ChannelKind channelKind,
        @Nonnull List<StarLoomEdit> channelEdits,
        @Nonnull Map<PrefixTarget, RouteProfile> offeredRoutes,
        @Nonnull Collection<SymbolicConstraint> prerequisiteAssumes) {
      _channelKind = requireNonNull(channelKind, "channelKind");
      _channelEdits = ImmutableList.copyOf(StarLoomEdit.normalize(channelEdits));
      _offeredRoutes = ImmutableSortedMap.copyOf(requireNonNull(offeredRoutes, "offeredRoutes"));
      _prerequisiteAssumes =
          ImmutableSortedSet.copyOf(requireNonNull(prerequisiteAssumes, "prerequisiteAssumes"));
    }

    @Nonnull
    public ChannelKind getChannelKind() {
      return _channelKind;
    }

    @Nonnull
    public List<StarLoomEdit> getChannelEdits() {
      return _channelEdits;
    }

    @Nonnull
    public SortedMap<PrefixTarget, RouteProfile> getOfferedRoutes() {
      return _offeredRoutes;
    }

    @Nonnull
    public SortedSet<SymbolicConstraint> getPrerequisiteAssumes() {
      return _prerequisiteAssumes;
    }

    @Nonnull
    public String canonicalKey() {
      StringBuilder sb = new StringBuilder();
      sb.append(_channelKind.name())
          .append('|')
          .append(StarLoomEdit.bundleKey(_channelEdits))
          .append("|{");
      for (Map.Entry<PrefixTarget, RouteProfile> e : _offeredRoutes.entrySet()) {
        sb.append(e.getKey().canonicalKey())
            .append('=')
            .append(e.getValue().canonicalKey())
            .append(';');
      }
      sb.append("}|[");
      for (SymbolicConstraint c : _prerequisiteAssumes) {
        sb.append(c.canonicalKey()).append(';');
      }
      sb.append(']');
      return sb.toString();
    }

    @Override
    public boolean equals(Object o) {
      if (this == o) {
        return true;
      }
      if (!(o instanceof OfferPayload)) {
        return false;
      }
      OfferPayload that = (OfferPayload) o;
      return _channelKind == that._channelKind
          && _channelEdits.equals(that._channelEdits)
          && _offeredRoutes.equals(that._offeredRoutes)
          && _prerequisiteAssumes.equals(that._prerequisiteAssumes);
    }

    @Override
    public int hashCode() {
      return Objects.hash(_channelKind, _channelEdits, _offeredRoutes, _prerequisiteAssumes);
    }
  }

  /** Immutable {@code REQUEST} or {@code OFFER} query between two analysis endpoints. */
  public static final class ReactiveQuery {
    @Nonnull private final String _queryId;
    @Nonnull private final String _branchId;
    @Nonnull private final String _from;
    @Nonnull private final String _to;
    @Nonnull private final QueryMode _mode;
    @Nonnull private final MessageScope _scope;
    @Nullable private final OfferPayload _offerPayload;
    @Nonnull private final ImmutableSortedSet<SymbolicConstraint> _prove;
    private final int _hopDepth;

    public ReactiveQuery(
        @Nonnull String queryId,
        @Nonnull String branchId,
        @Nonnull String from,
        @Nonnull String to,
        @Nonnull QueryMode mode,
        @Nonnull MessageScope scope,
        @Nullable OfferPayload offerPayload,
        @Nonnull Collection<SymbolicConstraint> prove,
        int hopDepth) {
      _queryId = requireNonNull(queryId, "queryId");
      _branchId = requireNonNull(branchId, "branchId");
      _from = requireNonNull(from, "from");
      _to = requireNonNull(to, "to");
      _mode = requireNonNull(mode, "mode");
      _scope = requireNonNull(scope, "scope");
      _offerPayload = offerPayload;
      _prove = ImmutableSortedSet.copyOf(requireNonNull(prove, "prove"));
      _hopDepth = hopDepth;
      checkArgument(!_queryId.trim().isEmpty(), "queryId must not be blank");
      checkArgument(!_branchId.trim().isEmpty(), "branchId must not be blank");
      checkArgument(!_from.trim().isEmpty() && !_to.trim().isEmpty(), "from/to must not be blank");
      checkArgument(!_prove.isEmpty(), "prove constraints must not be empty");
      checkArgument(_hopDepth >= 0, "hopDepth must be >= 0");
      if (_mode == QueryMode.REQUEST) {
        checkArgument(_offerPayload == null, "REQUEST must not carry an OfferPayload");
      } else {
        checkArgument(_offerPayload != null, "OFFER must carry a non-null OfferPayload");
      }
    }

    public static ReactiveQuery request(
        @Nonnull String queryId,
        @Nonnull String branchId,
        @Nonnull String from,
        @Nonnull String to,
        @Nonnull MessageScope scope,
        @Nonnull Collection<SymbolicConstraint> prove,
        int hopDepth) {
      return new ReactiveQuery(
          queryId, branchId, from, to, QueryMode.REQUEST, scope, null, prove, hopDepth);
    }

    public static ReactiveQuery offer(
        @Nonnull String queryId,
        @Nonnull String branchId,
        @Nonnull String from,
        @Nonnull String to,
        @Nonnull MessageScope scope,
        @Nonnull OfferPayload offerPayload,
        @Nonnull Collection<SymbolicConstraint> prove,
        int hopDepth) {
      return new ReactiveQuery(
          queryId, branchId, from, to, QueryMode.OFFER, scope, offerPayload, prove, hopDepth);
    }

    @Nonnull
    public String getQueryId() {
      return _queryId;
    }

    @Nonnull
    public String getBranchId() {
      return _branchId;
    }

    @Nonnull
    public String getFrom() {
      return _from;
    }

    @Nonnull
    public String getTo() {
      return _to;
    }

    @Nonnull
    public QueryMode getMode() {
      return _mode;
    }

    @Nonnull
    public MessageScope getScope() {
      return _scope;
    }

    @Nullable
    public OfferPayload getOfferPayload() {
      return _offerPayload;
    }

    @Nonnull
    public SortedSet<SymbolicConstraint> getProve() {
      return _prove;
    }

    public int getHopDepth() {
      return _hopDepth;
    }

    /**
     * Order-independent, call-stack-independent cache key for same-branch deduplication.
     *
     * <p>Deliberately excludes {@code queryId} and {@code hopDepth} so identical subqueries
     * arriving via different paths reuse cached non-transient replies.
     */
    @Nonnull
    public String canonicalKey() {
      StringBuilder sb = new StringBuilder();
      sb.append(_branchId)
          .append('|')
          .append(_from)
          .append("->")
          .append(_to)
          .append('|')
          .append(_mode.name())
          .append('|')
          .append(_scope.canonicalKey())
          .append('|')
          .append(_offerPayload == null ? "NONE" : _offerPayload.canonicalKey())
          .append("|[");
      for (SymbolicConstraint c : _prove) {
        sb.append(c.canonicalKey()).append(';');
      }
      sb.append(']');
      return sb.toString();
    }

    /**
     * Branch-independent deduplication key for cross-trigger memoization on the same immutable
     * expansion state. {@link QueryMode#REQUEST} queries depend only on {@code (to, scope, prove)}
     * whereas {@link QueryMode#OFFER} queries additionally include the offering provider {@code
     * from} and {@code offerPayload}.
     */
    @Nonnull
    public String sharedCacheKey() {
      StringBuilder sb = new StringBuilder();
      sb.append(_mode.name()).append('|');
      if (_mode == QueryMode.OFFER) {
        sb.append(_from).append("->");
      }
      sb.append(_to)
          .append('|')
          .append(_scope.canonicalKey())
          .append('|')
          .append(_offerPayload == null ? "NONE" : _offerPayload.canonicalKey())
          .append("|[");
      for (SymbolicConstraint c : _prove) {
        sb.append(c.canonicalKey()).append(';');
      }
      sb.append(']');
      return sb.toString();
    }

    @Override
    public boolean equals(Object o) {
      if (this == o) {
        return true;
      }
      if (!(o instanceof ReactiveQuery)) {
        return false;
      }
      ReactiveQuery that = (ReactiveQuery) o;
      return _hopDepth == that._hopDepth
          && _queryId.equals(that._queryId)
          && _branchId.equals(that._branchId)
          && _from.equals(that._from)
          && _to.equals(that._to)
          && _mode == that._mode
          && _scope.equals(that._scope)
          && Objects.equals(_offerPayload, that._offerPayload)
          && _prove.equals(that._prove);
    }

    @Override
    public int hashCode() {
      return Objects.hash(
          _queryId, _branchId, _from, _to, _mode, _scope, _offerPayload, _prove, _hopDepth);
    }
  }

  /**
   * Candidate repair or proof option returned inside a {@link ReactiveReply}.
   *
   * <p>Multiple options in a reply may share identical {@code assume} constraints so competing
   * repair strategies can be ranked by total normalized edit cost.
   */
  public static final class Option {
    @Nonnull private final String _trialId;
    @Nonnull private final ImmutableSortedSet<SymbolicConstraint> _assume;
    @Nonnull private final ImmutableSortedSet<SymbolicConstraint> _observed;
    @Nonnull private final ImmutableList<StarLoomEdit> _edits;
    @Nonnull private final ImmutableSortedSet<String> _readObjects;
    @Nonnull private final ImmutableSortedSet<String> _writtenObjects;
    @Nonnull private final ImmutableSortedSet<NetworkIntent> _residualViolations;

    public Option(
        @Nonnull String trialId,
        @Nonnull Collection<SymbolicConstraint> assume,
        @Nonnull Collection<SymbolicConstraint> observed,
        @Nonnull List<StarLoomEdit> edits,
        @Nonnull Collection<String> readObjects,
        @Nonnull Collection<String> writtenObjects,
        @Nonnull Collection<NetworkIntent> residualViolations) {
      _trialId = requireNonNull(trialId, "trialId");
      checkArgument(!_trialId.trim().isEmpty(), "trialId must not be blank");
      _assume = ImmutableSortedSet.copyOf(requireNonNull(assume, "assume"));
      _observed = ImmutableSortedSet.copyOf(requireNonNull(observed, "observed"));
      _edits = ImmutableList.copyOf(StarLoomEdit.normalize(edits));
      _readObjects = ImmutableSortedSet.copyOf(requireNonNull(readObjects, "readObjects"));
      _writtenObjects = ImmutableSortedSet.copyOf(requireNonNull(writtenObjects, "writtenObjects"));
      _residualViolations =
          ImmutableSortedSet.copyOf(requireNonNull(residualViolations, "residuals"));
    }

    @Nonnull
    public String getTrialId() {
      return _trialId;
    }

    @Nonnull
    public SortedSet<SymbolicConstraint> getAssume() {
      return _assume;
    }

    @Nonnull
    public SortedSet<SymbolicConstraint> getObserved() {
      return _observed;
    }

    @Nonnull
    public List<StarLoomEdit> getEdits() {
      return _edits;
    }

    /** Configuration objects read by this trial (e.g., {@code device|kind|name}). */
    @Nonnull
    public SortedSet<String> getReadObjects() {
      return _readObjects;
    }

    /** Configuration objects mutated by this trial's edits (e.g., {@code device|kind|name}). */
    @Nonnull
    public SortedSet<String> getWrittenObjects() {
      return _writtenObjects;
    }

    @Nonnull
    public SortedSet<NetworkIntent> getResidualViolations() {
      return _residualViolations;
    }

    public int getEditCost() {
      return StarLoomEdit.totalCost(_edits);
    }

    @Override
    public boolean equals(Object o) {
      if (this == o) {
        return true;
      }
      if (!(o instanceof Option)) {
        return false;
      }
      Option that = (Option) o;
      return _trialId.equals(that._trialId)
          && _assume.equals(that._assume)
          && _observed.equals(that._observed)
          && _edits.equals(that._edits)
          && _readObjects.equals(that._readObjects)
          && _writtenObjects.equals(that._writtenObjects)
          && _residualViolations.equals(that._residualViolations);
    }

    @Override
    public int hashCode() {
      return Objects.hash(
          _trialId, _assume, _observed, _edits, _readObjects, _writtenObjects, _residualViolations);
    }
  }

  /**
   * Immutable {@code REPLY} message echoing the originating {@code queryId} and {@code branchId}.
   */
  public static final class ReactiveReply {
    @Nonnull private final String _queryId;
    @Nonnull private final String _branchId;
    @Nonnull private final String _from;
    @Nonnull private final String _to;
    @Nonnull private final ReplyStatus _status;
    @Nullable private final FailureReason _reason;
    @Nonnull private final ImmutableList<Option> _options;

    public ReactiveReply(
        @Nonnull String queryId,
        @Nonnull String branchId,
        @Nonnull String from,
        @Nonnull String to,
        @Nonnull ReplyStatus status,
        @Nullable FailureReason reason,
        @Nonnull List<Option> options) {
      _queryId = requireNonNull(queryId, "queryId");
      _branchId = requireNonNull(branchId, "branchId");
      _from = requireNonNull(from, "from");
      _to = requireNonNull(to, "to");
      _status = requireNonNull(status, "status");
      _reason = reason;
      _options = ImmutableList.copyOf(requireNonNull(options, "options"));
      if (_status == ReplyStatus.CONDITIONAL) {
        checkArgument(!_options.isEmpty(), "CONDITIONAL reply must contain at least one Option");
      }
      if (_status == ReplyStatus.UNKNOWN || _status == ReplyStatus.INVALID) {
        checkArgument(_reason != null, "%s reply must include a FailureReason", _status);
      }
    }

    public static ReactiveReply observed(
        @Nonnull ReactiveQuery query, @Nonnull Collection<SymbolicConstraint> observedFacts) {
      Option witness =
          new Option(
              "observed",
              ImmutableList.of(),
              observedFacts,
              ImmutableList.of(),
              ImmutableList.of(),
              ImmutableList.of(),
              ImmutableList.of());
      return new ReactiveReply(
          query.getQueryId(),
          query.getBranchId(),
          query.getTo(),
          query.getFrom(),
          ReplyStatus.OBSERVED,
          null,
          ImmutableList.of(witness));
    }

    public static ReactiveReply conditional(
        @Nonnull ReactiveQuery query, @Nonnull List<Option> options) {
      return new ReactiveReply(
          query.getQueryId(),
          query.getBranchId(),
          query.getTo(),
          query.getFrom(),
          ReplyStatus.CONDITIONAL,
          null,
          options);
    }

    public static ReactiveReply unknown(
        @Nonnull ReactiveQuery query, @Nonnull FailureReason reason) {
      return new ReactiveReply(
          query.getQueryId(),
          query.getBranchId(),
          query.getTo(),
          query.getFrom(),
          ReplyStatus.UNKNOWN,
          reason,
          ImmutableList.of());
    }

    public static ReactiveReply invalid(
        @Nonnull ReactiveQuery query, @Nonnull FailureReason reason) {
      return new ReactiveReply(
          query.getQueryId(),
          query.getBranchId(),
          query.getTo(),
          query.getFrom(),
          ReplyStatus.INVALID,
          reason,
          ImmutableList.of());
    }

    /** Re-binds a cached reply to a new caller's {@code queryId} and endpoints. */
    @Nonnull
    public ReactiveReply reboundTo(@Nonnull ReactiveQuery callerQuery) {
      return new ReactiveReply(
          callerQuery.getQueryId(),
          callerQuery.getBranchId(),
          callerQuery.getTo(),
          callerQuery.getFrom(),
          _status,
          _reason,
          _options);
    }

    @Nonnull
    public String getQueryId() {
      return _queryId;
    }

    @Nonnull
    public String getBranchId() {
      return _branchId;
    }

    @Nonnull
    public String getFrom() {
      return _from;
    }

    @Nonnull
    public String getTo() {
      return _to;
    }

    @Nonnull
    public ReplyStatus getStatus() {
      return _status;
    }

    @Nullable
    public FailureReason getReason() {
      return _reason;
    }

    @Nonnull
    public List<Option> getOptions() {
      return _options;
    }

    public boolean isCacheable() {
      return _status != ReplyStatus.INVALID
          && (_reason == null || !_reason.isTransientOrPathDependent());
    }

    @Override
    public boolean equals(Object o) {
      if (this == o) {
        return true;
      }
      if (!(o instanceof ReactiveReply)) {
        return false;
      }
      ReactiveReply that = (ReactiveReply) o;
      return _queryId.equals(that._queryId)
          && _branchId.equals(that._branchId)
          && _from.equals(that._from)
          && _to.equals(that._to)
          && _status == that._status
          && _reason == that._reason
          && _options.equals(that._options);
    }

    @Override
    public int hashCode() {
      return Objects.hash(_queryId, _branchId, _from, _to, _status, _reason, _options);
    }
  }
}
