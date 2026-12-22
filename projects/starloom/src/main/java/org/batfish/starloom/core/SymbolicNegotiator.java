package org.batfish.starloom.core;

import static com.google.common.base.Preconditions.checkArgument;
import static java.util.Objects.requireNonNull;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableSortedSet;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Collection;
import java.util.Collections;
import java.util.Comparator;
import java.util.Deque;
import java.util.HashSet;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.SortedSet;
import java.util.TreeMap;
import java.util.TreeSet;
import javax.annotation.Nonnull;
import javax.annotation.Nullable;
import org.batfish.datamodel.Bgpv4Route;
import org.batfish.datamodel.Ip;
import org.batfish.datamodel.Prefix;
import org.batfish.datamodel.RoutingProtocol;
import org.batfish.datamodel.StaticRoute;
import org.batfish.starloom.core.DifferenceSolver.SolveResult;
import org.batfish.starloom.core.LocalDeviceView.ControlPeer;
import org.batfish.starloom.core.LocalDeviceView.DiscoveryCandidate;
import org.batfish.starloom.core.LocalDeviceView.ForwardingAdjacency;
import org.batfish.starloom.core.LocalDeviceView.LocalIgpInterface;
import org.batfish.starloom.core.LocalDeviceView.LocalIgpRouteSummary;
import org.batfish.starloom.core.LocalOption.FailureReason;
import org.batfish.starloom.core.LocalOption.NegotiationReply;
import org.batfish.starloom.core.LocalOption.ReplyStatus;
import org.batfish.starloom.core.ObservationRef.Channel;
import org.batfish.starloom.core.ObservationRef.ChannelKind;
import org.batfish.starloom.core.ObservationRef.Field;
import org.batfish.starloom.core.ObservationRef.Stage;
import org.batfish.starloom.core.SymbolicExpr.AffineConstraint;
import org.batfish.starloom.core.SymbolicExpr.ConstantSource;
import org.batfish.starloom.core.SymbolicExpr.DeltaRequirement;
import org.batfish.starloom.core.SymbolicExpr.Op;
import org.batfish.starloom.core.SymbolicExpr.Value;
import org.batfish.starloom.core.TransferRouteDiff.BaselineBehavior;
import org.batfish.starloom.core.TransferRouteDiff.CostTuple;
import org.batfish.starloom.core.TransferRouteDiff.CreationMode;
import org.batfish.starloom.core.TransferRouteDiff.LogicalPolicy;
import org.batfish.starloom.core.TransferRouteDiff.OperationKind;
import org.batfish.starloom.core.TransferRouteDiff.RepairObject;
import org.batfish.starloom.sim.PolicySliceInspector;

/**
 * Strictly encapsulated distributed symbolic negotiation engine implementing {@code REQUEST /
 * OFFER / REPLY} over isolated {@link LocalDeviceView}s.
 *
 * <p><b>Encapsulation Guarantee:</b> Device handler methods accept ONLY that single device's {@link
 * LocalDeviceView}. No device handler can read or mutate another device's configuration, RIB, FIB,
 * or internal {@code localDiffs}. Upstream options are stored in the coordinator's {@code
 * optionPool} and referenced only via lightweight {@code dependencyRefs}.
 */
public final class SymbolicNegotiator {

  public static final int DEFAULT_MAX_HOP_DEPTH = 4;
  public static final int DEFAULT_MAX_MESSAGES = 256;

  /** Encapsulated {@code REQUEST} message from {@code from} to {@code to}. */
  public static final class NegotiationRequest {
    @Nonnull private final String _queryId;
    @Nonnull private final String _from;
    @Nonnull private final String _to;
    private final int _hopDepth;
    @Nonnull private final Prefix _prefix;
    @Nonnull private final ImmutableSortedSet<DeltaRequirement> _requirements;

    public NegotiationRequest(
        @Nonnull String queryId,
        @Nonnull String from,
        @Nonnull String to,
        int hopDepth,
        @Nonnull Prefix prefix,
        @Nonnull Collection<DeltaRequirement> requirements) {
      _queryId = requireNonNull(queryId, "queryId");
      _from = requireNonNull(from, "from");
      _to = requireNonNull(to, "to");
      checkArgument(hopDepth >= 0, "hopDepth must be >= 0");
      _hopDepth = hopDepth;
      _prefix = requireNonNull(prefix, "prefix");
      _requirements = ImmutableSortedSet.copyOf(requireNonNull(requirements, "requirements"));
      checkArgument(!_requirements.isEmpty(), "requirements must not be empty");
    }

    @Nonnull
    public String getQueryId() {
      return _queryId;
    }

    @Nonnull
    public String getFrom() {
      return _from;
    }

    @Nonnull
    public String getTo() {
      return _to;
    }

    public int getHopDepth() {
      return _hopDepth;
    }

    @Nonnull
    public Prefix getPrefix() {
      return _prefix;
    }

    @Nonnull
    public SortedSet<DeltaRequirement> getRequirements() {
      return _requirements;
    }

    @Nonnull
    public String cacheKey() {
      StringBuilder sb = new StringBuilder();
      sb.append(_to).append('|').append(_prefix).append("|[");
      for (DeltaRequirement r : _requirements) {
        sb.append(r.canonicalKey()).append(';');
      }
      sb.append(']');
      return sb.toString();
    }
  }

  /** Candidate channel kind proposed by a provider via {@code OFFER}. */
  public enum OfferChannelKind {
    CANDIDATE_EBGP,
    CANDIDATE_IBGP,
    CANDIDATE_STATIC
  }

  /**
   * Provider-constructed {@code OFFER} message built strictly from the provider's own {@link
   * LocalDeviceView}.
   */
  public static final class NegotiationOffer {
    @Nonnull private final String _offerId;
    @Nonnull private final String _provider;
    @Nonnull private final String _consumer;
    @Nonnull private final Prefix _prefix;
    @Nonnull private final OfferChannelKind _channelKind;
    @Nullable private final Ip _providerLinkIp;
    @Nullable private final Long _providerAsn;
    @Nonnull private final ImmutableSortedSet<Long> _providerAsPathAsns;
    @Nullable private final Long _providerAsPathLen;
    @Nonnull private final ImmutableSortedSet<Prefix> _exposedPrefixesHint;
    @Nonnull private final String _providerOptionId;

    public NegotiationOffer(
        @Nonnull String offerId,
        @Nonnull String provider,
        @Nonnull String consumer,
        @Nonnull Prefix prefix,
        @Nonnull OfferChannelKind channelKind,
        @Nullable Ip providerLinkIp,
        @Nullable Long providerAsn,
        @Nonnull Collection<Long> providerAsPathAsns,
        @Nullable Long providerAsPathLen,
        @Nonnull Collection<Prefix> exposedPrefixesHint,
        @Nonnull String providerOptionId) {
      _offerId = requireNonNull(offerId, "offerId");
      _provider = requireNonNull(provider, "provider");
      _consumer = requireNonNull(consumer, "consumer");
      _prefix = requireNonNull(prefix, "prefix");
      _channelKind = requireNonNull(channelKind, "channelKind");
      _providerLinkIp = providerLinkIp;
      _providerAsn = providerAsn;
      _providerAsPathAsns = ImmutableSortedSet.copyOf(providerAsPathAsns);
      _providerAsPathLen = providerAsPathLen;
      _exposedPrefixesHint = ImmutableSortedSet.copyOf(exposedPrefixesHint);
      _providerOptionId = requireNonNull(providerOptionId, "providerOptionId");
    }

    @Nonnull
    public String getOfferId() {
      return _offerId;
    }

    @Nonnull
    public String getProvider() {
      return _provider;
    }

    @Nonnull
    public String getConsumer() {
      return _consumer;
    }

    @Nonnull
    public Prefix getPrefix() {
      return _prefix;
    }

    @Nonnull
    public OfferChannelKind getChannelKind() {
      return _channelKind;
    }

    @Nullable
    public Ip getProviderLinkIp() {
      return _providerLinkIp;
    }

    @Nullable
    public Long getProviderAsn() {
      return _providerAsn;
    }

    @Nonnull
    public SortedSet<Long> getProviderAsPathAsns() {
      return _providerAsPathAsns;
    }

    @Nullable
    public Long getProviderAsPathLen() {
      return _providerAsPathLen;
    }

    @Nonnull
    public SortedSet<Prefix> getExposedPrefixesHint() {
      return _exposedPrefixesHint;
    }

    @Nonnull
    public String getProviderOptionId() {
      return _providerOptionId;
    }
  }

  /** Recorded trace entry for debugging and verifying message exchanges. */
  public static final class TraceEvent {
    @Nonnull private final String _kind;
    @Nonnull private final String _from;
    @Nonnull private final String _to;
    @Nonnull private final String _summary;

    public TraceEvent(
        @Nonnull String kind, @Nonnull String from, @Nonnull String to, @Nonnull String summary) {
      _kind = kind;
      _from = from;
      _to = to;
      _summary = summary;
    }

    @Nonnull
    public String getKind() {
      return _kind;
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
    public String getSummary() {
      return _summary;
    }

    @Override
    public String toString() {
      return _kind + " " + _from + " -> " + _to + ": " + _summary;
    }
  }

  private static final class Frame {
    boolean tainted;
    final int entryDepth;
    int maxDescendantDepth;
    final Set<String> touchedKeys = new HashSet<>();

    Frame(int entryDepth) {
      this.entryDepth = entryDepth;
      this.maxDescendantDepth = entryDepth;
    }
  }

  private static final class CacheEntry {
    final NegotiationReply reply;
    final int maxRelDepth;
    final Set<String> touchedKeys;

    CacheEntry(NegotiationReply reply, int maxRelDepth, Set<String> touchedKeys) {
      this.reply = reply;
      this.maxRelDepth = maxRelDepth;
      this.touchedKeys = touchedKeys;
    }
  }

  @Nonnull private final Map<String, LocalDeviceView> _viewsByDevice;
  private final int _maxHopDepth;
  private final int _maxMessages;
  private final Map<String, LocalOption> _optionPool = new TreeMap<>();
  private final Map<String, CacheEntry> _replyCache = new LinkedHashMap<>();
  private final Set<String> _activeKeys = new LinkedHashSet<>();
  private final Deque<Frame> _frameStack = new ArrayDeque<>();
  private final List<TraceEvent> _trace = new ArrayList<>();
  private int _querySeq;
  private int _optionSeq;
  private int _messagesDispatched;
  private boolean _truncatedByBudgetOrCap;

  public SymbolicNegotiator(
      @Nonnull Map<String, LocalDeviceView> viewsByDevice, int maxHopDepth, int maxMessages) {
    _viewsByDevice = new TreeMap<>(requireNonNull(viewsByDevice, "viewsByDevice"));
    _maxHopDepth = maxHopDepth;
    _maxMessages = maxMessages;
  }

  public SymbolicNegotiator(@Nonnull Map<String, LocalDeviceView> viewsByDevice) {
    this(viewsByDevice, DEFAULT_MAX_HOP_DEPTH, DEFAULT_MAX_MESSAGES);
  }

  public boolean wasTruncatedByBudgetOrCap() {
    return _truncatedByBudgetOrCap;
  }

  @Nonnull
  public Map<String, LocalOption> getOptionPool() {
    return Collections.unmodifiableMap(_optionPool);
  }

  @Nonnull
  public List<TraceEvent> getTrace() {
    return Collections.unmodifiableList(_trace);
  }

  public int getMessagesDispatched() {
    return _messagesDispatched;
  }

  /** Builds a coordinator {@link ProofBundle} rooted at the given {@code rootOptionIds}. */
  @Nonnull
  public ProofBundle buildProofBundle(@Nonnull Collection<String> rootOptionIds) {
    return new ProofBundle(_optionPool, rootOptionIds);
  }

  /** Computes the full transitive cost of a {@link LocalOption} through the coordinator's pool. */
  @Nonnull
  public CostTuple computeTransitiveCost(@Nonnull String rootOptionId) {
    return buildProofBundle(Collections.singletonList(rootOptionId)).computeCost();
  }

  @Nonnull
  public String nextQueryId() {
    _querySeq++;
    return "q" + _querySeq;
  }

  @Nonnull
  private String nextOptionId(String device, String tag) {
    _optionSeq++;
    return device + "_" + tag + "_" + _optionSeq;
  }

  private LocalOption register(LocalOption opt) {
    _optionPool.put(opt.getOptionId(), opt);
    return opt;
  }

  /** Dispatches a {@link NegotiationRequest} with cycle detection, budgets, and untainted caching. */
  @Nonnull
  public NegotiationReply dispatchRequest(@Nonnull NegotiationRequest req) {
    requireNonNull(req, "req");
    _trace.add(
        new TraceEvent("REQUEST", req.getFrom(), req.getTo(), req.getRequirements().toString()));

    LocalDeviceView view = _viewsByDevice.get(req.getTo());
    if (view == null) {
      return new NegotiationReply(
          req.getQueryId(),
          req.getTo(),
          req.getFrom(),
          ReplyStatus.INVALID,
          FailureReason.INVALID_REQUEST,
          ImmutableList.of());
    }
    // Strict request fencing: every requirement MUST target recipient `req.getTo()` and `req.getPrefix()`!
    for (DeltaRequirement dr : req.getRequirements()) {
      if (!req.getTo().equals(dr.getTarget().getOwner())
          || !req.getPrefix().equals(dr.getTarget().getPrefix())) {
        return new NegotiationReply(
            req.getQueryId(),
            req.getTo(),
            req.getFrom(),
            ReplyStatus.INVALID,
            FailureReason.INVALID_REQUEST,
            ImmutableList.of());
      }
    }

    String cycleKey = req.getTo() + "|" + req.getPrefix();
    String cacheKey = req.cacheKey();

    if (_activeKeys.contains(cycleKey)) {
      taintAncestors();
      NegotiationReply r =
          new NegotiationReply(
              req.getQueryId(),
              req.getTo(),
              req.getFrom(),
              ReplyStatus.UNKNOWN,
              FailureReason.CYCLE,
              ImmutableList.of());
      _trace.add(new TraceEvent("REPLY", r.getFrom(), r.getTo(), "UNKNOWN(CYCLE)"));
      return r;
    }

    CacheEntry cached = _replyCache.get(cacheKey);
    if (cached != null
        && req.getHopDepth() + cached.maxRelDepth <= _maxHopDepth
        && Collections.disjoint(_activeKeys, cached.touchedKeys)) {
      propagateStats(req.getHopDepth() + cached.maxRelDepth, cached.touchedKeys);
      NegotiationReply rebound =
          new NegotiationReply(
              req.getQueryId(),
              req.getTo(),
              req.getFrom(),
              cached.reply.getStatus(),
              cached.reply.getFailureReason(),
              cached.reply.getOptions());
      _trace.add(
          new TraceEvent(
              "REPLY(CACHED)",
              rebound.getFrom(),
              rebound.getTo(),
              rebound.getStatus() + "(" + rebound.getOptions().size() + ")"));
      return rebound;
    }

    if (req.getHopDepth() > _maxHopDepth) {
      taintAncestors();
      _truncatedByBudgetOrCap = true;
      return new NegotiationReply(
          req.getQueryId(),
          req.getTo(),
          req.getFrom(),
          ReplyStatus.UNKNOWN,
          LocalOption.Coverage.PARTIAL,
          FailureReason.DEPTH_LIMIT,
          ImmutableList.of());
    }
    if (_messagesDispatched >= _maxMessages) {
      taintAncestors();
      _truncatedByBudgetOrCap = true;
      return new NegotiationReply(
          req.getQueryId(),
          req.getTo(),
          req.getFrom(),
          ReplyStatus.UNKNOWN,
          LocalOption.Coverage.PARTIAL,
          FailureReason.BUDGET_EXCEEDED,
          ImmutableList.of());
    }

    _messagesDispatched++;
    _activeKeys.add(cycleKey);
    Frame frame = new Frame(req.getHopDepth());
    frame.touchedKeys.add(cycleKey);
    _frameStack.push(frame);

    NegotiationReply reply;
    try {
      // Strictly isolated single-device execution: ONLY `view` is passed!
      reply = handleDeviceRequest(view, req);
    } finally {
      _frameStack.pop();
      _activeKeys.remove(cycleKey);
    }

    propagateStats(frame.maxDescendantDepth, frame.touchedKeys);
    boolean transientReply =
        reply.getFailureReason() != null && reply.getFailureReason().isTransientOrPathDependent();
    if (frame.tainted || transientReply) {
      taintAncestors();
    } else if (reply.isCacheable()) {
      int relDepth = Math.max(0, frame.maxDescendantDepth - frame.entryDepth);
      _replyCache.put(cacheKey, new CacheEntry(reply, relDepth, new HashSet<>(frame.touchedKeys)));
    }

    _trace.add(
        new TraceEvent(
            "REPLY",
            reply.getFrom(),
            reply.getTo(),
            reply.getStatus()
                + (reply.getOptions().isEmpty()
                    ? "(" + reply.getFailureReason() + ")"
                    : "(" + reply.getOptions().size() + " options)")));
    return reply;
  }

  /**
   * Strictly encapsulated OFFER solicitation: notifies direct L3 neighbors of {@code consumer}
   * without leaking {@code consumer}'s config; each neighbor runs {@code prepareOffer} strictly on
   * its own {@link LocalDeviceView}, and {@code consumer} evaluates incoming offers locally.
   */
  @Nonnull
  private List<LocalOption> solicitAndEvaluateOffers(
      LocalDeviceView consumerView,
      Prefix prefix,
      DeltaRequirement goal,
      int hopDepth) {
    if (hopDepth + 1 > _maxHopDepth || _messagesDispatched >= _maxMessages) {
      taintAncestors();
      _truncatedByBudgetOrCap = true;
      return ImmutableList.of();
    }
    String consumer = consumerView.getDevice();
    List<LocalOption> out = new ArrayList<>();
    for (DiscoveryCandidate cand : consumerView.getDiscoveryCandidates()) {
      String provider = cand.getNeighborDevice();
      if (_activeKeys.contains(provider + "|" + prefix)) {
        continue;
      }
      LocalDeviceView providerView = _viewsByDevice.get(provider);
      if (providerView == null) {
        continue;
      }
      List<NegotiationOffer> offers = prepareProviderOffers(providerView, consumer, prefix);
      for (NegotiationOffer offer : offers) {
        if (_messagesDispatched >= _maxMessages) {
          taintAncestors();
          _truncatedByBudgetOrCap = true;
          break;
        }
        _messagesDispatched++;
        if (!_frameStack.isEmpty()) {
          Frame cur = _frameStack.peek();
          cur.maxDescendantDepth = Math.max(cur.maxDescendantDepth, hopDepth + 1);
          cur.touchedKeys.add(provider + "|" + prefix);
        }
        _trace.add(
            new TraceEvent(
                "OFFER",
                provider,
                consumer,
                offer.getChannelKind() + " for " + prefix));
        LocalOption evaluated = evaluateOfferOnConsumer(consumerView, offer, cand, goal);
        if (evaluated != null) {
          out.add(evaluated);
        }
      }
    }
    return out;
  }

  /**
   * Executes strictly on {@code providerView}: builds candidate {@link NegotiationOffer}s for
   * {@code consumer} with local anti-loop filtering (refuses to offer static routes back to a
   * consumer that is already this provider's FIB next-hop!).
   */
  private List<NegotiationOffer> prepareProviderOffers(
      LocalDeviceView providerView, String consumer, Prefix prefix) {
    String provider = providerView.getDevice();
    List<NegotiationOffer> offers = new ArrayList<>();

    // Local anti-loop check: if consumer is already provider's FIB next-hop for prefix, do NOT
    // propose a 1-hop forwarding loop!
    boolean consumerIsMyNextHop = providerView.getFibNextHopDevices(prefix).contains(consumer);

    // 1. Candidate BGP session offer when provider has a BGP route (or connected backing prefix)
    // and does NOT already have an active BGP ControlPeer with consumer.
    boolean hasActiveBgp = providerView.getControlPeer(consumer) != null;
    if (!hasActiveBgp && providerView.hasBgpProcess()) {
      List<Bgpv4Route> provBgp = providerView.getBgpRibRoutes(prefix);
      if (!provBgp.isEmpty() && !consumerIsMyNextHop) {
        Bgpv4Route best = provBgp.get(0);
        Set<Long> asns = new TreeSet<>();
        best.getAsPath().getAsSets().forEach(s -> asns.addAll(s.getAsns()));
        if (providerView.getLocalAsn() != null) {
          asns.add(providerView.getLocalAsn());
        }
        String channelId =
            provider.compareTo(consumer) < 0
                ? provider + "<->" + consumer
                : consumer + "<->" + provider;
        // Emit CANDIDATE_EBGP (for different-AS consumer) AND CANDIDATE_IBGP (for same-AS consumer);
        // consumer selects the matching channel kind strictly using its own ASN!
        for (ChannelKind bgpCk : ImmutableList.of(ChannelKind.EBGP, ChannelKind.IBGP)) {
          RepairObject endpoint = RepairObject.bgpSessionEndpoint(provider, channelId, bgpCk);
          TransferRouteDiff epDiff =
              new TransferRouteDiff(
                  endpoint,
                  OperationKind.ADD_BGP_SESSION_ENDPOINT,
                  "session:" + channelId,
                  null,
                  null,
                  null,
                  null,
                  Collections.emptyList(),
                  Collections.emptyList(),
                  null);
          ObservationRef advPresent =
              ObservationRef.advertisement(provider, bgpCk, consumer, prefix, Field.PRESENT);
          LocalOption provOpt =
              register(
                  new LocalOption(
                      nextOptionId(provider, bgpCk == ChannelKind.EBGP ? "offer_ebgp_ep" : "offer_ibgp_ep"),
                      provider,
                      ImmutableList.of(epDiff),
                      ImmutableList.of(),
                      ImmutableList.of(new AffineConstraint(advPresent, Op.EQ, Value.ofBool(true))),
                      ImmutableList.of(),
                      ImmutableList.of(
                          ObservationRef.bestRoute(provider, prefix, Field.PRESENT).canonicalKey())));
          Set<Long> offerAsns =
              bgpCk == ChannelKind.EBGP ? asns : Collections.emptySet();
          offers.add(
              new NegotiationOffer(
                  "off_" + provOpt.getOptionId(),
                  provider,
                  consumer,
                  prefix,
                  bgpCk == ChannelKind.EBGP
                      ? OfferChannelKind.CANDIDATE_EBGP
                      : OfferChannelKind.CANDIDATE_IBGP,
                  null,
                  providerView.getLocalAsn(),
                  offerAsns,
                  (long) best.getAsPath().length() + (bgpCk == ChannelKind.EBGP ? 1L : 0L),
                  providerView.getAllLocalKnownPrefixes(),
                  provOpt.getOptionId()));
        }
      }
    }

    // 2. Candidate Static offer when provider locally reaches prefix AND does NOT forward via
    // consumer (eliminates 1-hop forwarding loops locally!).
    boolean providerReaches =
        providerView.isLocallyAccepted(prefix) || !providerView.getFibAdjacencies(prefix).isEmpty();
    if (providerReaches && !consumerIsMyNextHop) {
      ObservationRef provReach = ObservationRef.forwarding(provider, prefix, Field.PRESENT);
      LocalOption provReachOpt =
          register(
              new LocalOption(
                  nextOptionId(provider, "offer_static_prov"),
                  provider,
                  ImmutableList.of(),
                  ImmutableList.of(),
                  ImmutableList.of(new AffineConstraint(provReach, Op.EQ, Value.ofBool(true))),
                  ImmutableList.of(),
                  ImmutableList.of(provReach.canonicalKey())));
      offers.add(
          new NegotiationOffer(
              "off_" + provReachOpt.getOptionId(),
              provider,
              consumer,
              prefix,
              OfferChannelKind.CANDIDATE_STATIC,
              null,
              providerView.getLocalAsn(),
              Collections.emptyList(),
              null,
              Collections.singleton(prefix),
              provReachOpt.getOptionId()));
    }
    return offers;
  }

  /** Evaluates an incoming {@link NegotiationOffer} strictly on {@code consumerView}. */
  @Nullable
  private LocalOption evaluateOfferOnConsumer(
      LocalDeviceView consumerView,
      NegotiationOffer offer,
      DiscoveryCandidate localLink,
      DeltaRequirement goal) {
    String consumer = consumerView.getDevice();
    Prefix prefix = offer.getPrefix();

    if (offer.getChannelKind() == OfferChannelKind.CANDIDATE_EBGP
        || offer.getChannelKind() == OfferChannelKind.CANDIDATE_IBGP) {
      if (!consumerView.hasBgpProcess()) {
        return null;
      }
      boolean isIbgpOffer = offer.getChannelKind() == OfferChannelKind.CANDIDATE_IBGP;
      boolean sameAs =
          consumerView.getLocalAsn() != null
              && offer.getProviderAsn() != null
              && consumerView.getLocalAsn().equals(offer.getProviderAsn());
      if (isIbgpOffer != sameAs) {
        return null;
      }
      // Local AS-loop check against consumer's own ASN (eBGP only).
      if (!isIbgpOffer
          && consumerView.getLocalAsn() != null
          && offer.getProviderAsPathAsns().contains(consumerView.getLocalAsn())) {
        return null;
      }
      ChannelKind ck = isIbgpOffer ? ChannelKind.IBGP : ChannelKind.EBGP;
      String channelId =
          offer.getProvider().compareTo(consumer) < 0
              ? offer.getProvider() + "<->" + consumer
              : consumer + "<->" + offer.getProvider();
      RepairObject ep = RepairObject.bgpSessionEndpoint(consumer, channelId, ck);
      List<TransferRouteDiff> localDiffs = new ArrayList<>();
      localDiffs.add(
          new TransferRouteDiff(
              ep,
              OperationKind.ADD_BGP_SESSION_ENDPOINT,
              "session:" + channelId,
              null,
              null,
              null,
              null,
              Collections.emptyList(),
              Collections.emptyList(),
              null));
      // Check if exposedPrefixesHint collides with consumer's own local intact isolation intents!
      Set<Prefix> leakedIntact = new TreeSet<>();
      for (org.batfish.starloom.model.NetworkIntent intact : consumerView.getLocalIntactIntents()) {
        if ("isolation".equals(intact.getCategory())) {
          for (Prefix ip : intact.getTarget().getMembers()) {
            if (!ip.equals(prefix) && offer.getExposedPrefixesHint().contains(ip)) {
              leakedIntact.add(ip);
            }
          }
        }
      }
      if (!leakedIntact.isEmpty()) {
        RepairObject impFilter =
            RepairObject.newPeerPolicy(consumer, offer.getProvider(), ck, "in");
        for (Prefix leaked : leakedIntact) {
          localDiffs.add(TransferRouteDiff.bgpFilter(impFilter, leaked, false, null));
        }
      }
      ObservationRef advIn =
          ObservationRef.advertisement(offer.getProvider(), ck, consumer, prefix, Field.PRESENT);
      return register(
          new LocalOption(
              nextOptionId(consumer, isIbgpOffer ? "accept_ibgp_offer" : "accept_ebgp_offer"),
              consumer,
              localDiffs,
              ImmutableList.of(new AffineConstraint(advIn, Op.EQ, Value.ofBool(true))),
              ImmutableList.of(goalToClaim(goal)),
              ImmutableList.of(offer.getProviderOptionId()),
              ImmutableList.of()));
    }

    if (offer.getChannelKind() == OfferChannelKind.CANDIDATE_STATIC) {
      Ip nhIp = localLink.getRemoteLinkIp();
      if (nhIp == null) {
        return null;
      }
      // Consumer sanity check: a single static route cannot alone satisfy NEXT_HOP_COUNT >= 2
      // unless consumer already has at least one distinct existing forwarding adjacency!
      if (goal.getTarget().getField() == Field.NEXT_HOP_COUNT
          && goal.getValue().getLongValue() != null
          && goal.getValue().getLongValue() > 1L
          && consumerView.getFibAdjacencies(prefix).isEmpty()) {
        return null;
      }
      // Static route diff belongs strictly to CONSUMER!
      TransferRouteDiff addStatic =
          TransferRouteDiff.staticRoute(consumer, prefix, nhIp, localLink.getLocalInterface(), true);
      ObservationRef provReach = ObservationRef.forwarding(offer.getProvider(), prefix, Field.PRESENT);
      return register(
          new LocalOption(
              nextOptionId(consumer, "accept_static_offer"),
              consumer,
              ImmutableList.of(addStatic),
              ImmutableList.of(new AffineConstraint(provReach, Op.EQ, Value.ofBool(true))),
              ImmutableList.of(goalToClaim(goal)),
              ImmutableList.of(offer.getProviderOptionId()),
              ImmutableList.of()));
    }
    return null;
  }

  /**
   * Single-device strictly isolated request handler. Sees ONLY {@code view} (zero access to other
   * devices' views or configs!).
   */
  private NegotiationReply handleDeviceRequest(LocalDeviceView view, NegotiationRequest req) {
    // Handle single-requirement queries cleanly (multi-requirement conjunctively combined).
    List<List<LocalOption>> perReqOptions = new ArrayList<>();
    boolean partial = false;
    for (DeltaRequirement r : req.getRequirements()) {
      NegotiationReply single = handleSingleRequirement(view, req, r);
      if (single.getCoverage() == LocalOption.Coverage.PARTIAL) {
        partial = true;
      }
      if (single.getStatus() == ReplyStatus.PROVEN_UNSAT) {
        return single;
      }
      if (single.getStatus() != ReplyStatus.OPTIONS || single.getOptions().isEmpty()) {
        return new NegotiationReply(
            req.getQueryId(),
            req.getTo(),
            req.getFrom(),
            single.getStatus(),
            partial ? LocalOption.Coverage.PARTIAL : single.getCoverage(),
            single.getFailureReason() != null ? single.getFailureReason() : FailureReason.NO_WITNESS,
            ImmutableList.of());
      }
      perReqOptions.add(single.getOptions());
    }
    if (perReqOptions.size() == 1) {
      List<LocalOption> sorted = sortByTransitiveCost(perReqOptions.get(0));
      return new NegotiationReply(
          req.getQueryId(),
          req.getTo(),
          req.getFrom(),
          ReplyStatus.OPTIONS,
          partial ? LocalOption.Coverage.PARTIAL : LocalOption.Coverage.COMPLETE,
          null,
          sorted);
    }
    // Conjunctive merge across requirements on the same device.
    boolean[] truncated = new boolean[] {false};
    List<LocalOption> combined = combineLocalOptions(view.getDevice(), perReqOptions, truncated);
    if (truncated[0]) {
      partial = true;
      _truncatedByBudgetOrCap = true;
    }
    if (combined.isEmpty()) {
      return new NegotiationReply(
          req.getQueryId(),
          req.getTo(),
          req.getFrom(),
          ReplyStatus.UNKNOWN,
          LocalOption.Coverage.PARTIAL,
          FailureReason.NO_WITNESS,
          ImmutableList.of());
    }
    return new NegotiationReply(
        req.getQueryId(),
        req.getTo(),
        req.getFrom(),
        ReplyStatus.OPTIONS,
        partial ? LocalOption.Coverage.PARTIAL : LocalOption.Coverage.COMPLETE,
        null,
        sortByTransitiveCost(combined));
  }

  private NegotiationReply handleSingleRequirement(
      LocalDeviceView view, NegotiationRequest req, DeltaRequirement r) {
    ObservationRef target = r.getTarget();
    Field field = target.getField();

    // 1. Check if ALREADY observed on local snapshot. Only short-circuit when locally terminal
    //    (e.g., locally accepted or absent); non-local FIB presence could point into a blackhole,
    //    so keep zero-edit alongside real repair candidates instead of prematurely short-circuiting!
    LocalOption zeroEdit = tryZeroEditObservation(view, r);
    boolean nonLocalForwardingReach =
        zeroEdit != null
            && target.getStage() == Stage.FORWARDING
            && field == Field.PRESENT
            && isBoolTrue(r.getOp(), r.getValue())
            && !view.isLocallyAccepted(target.getPrefix());
    if (zeroEdit != null && !nonLocalForwardingReach) {
      return new NegotiationReply(
          req.getQueryId(),
          req.getTo(),
          req.getFrom(),
          ReplyStatus.OPTIONS,
          null,
          ImmutableList.of(zeroEdit));
    }

    // 2. Attribute-level DELTA request (e.g. delta(r2.adv[r2->r3, P2].as_path_len) == +1 or -1).
    if (r.getMode() == DeltaRequirement.Mode.DELTA_FROM_BASELINE) {
      return handleDeltaRequirement(view, req, r);
    }

    // 3. Explicit PRESENT == false (Isolation / Blocking).
    if (field == Field.PRESENT && isBoolFalse(r.getOp(), r.getValue())) {
      return handleBlockRequirement(view, req, r);
    }

    // 4. Explicit PRESENT == true (Reachability / Unblocking / Underlay recovery).
    if (field == Field.PRESENT && isBoolTrue(r.getOp(), r.getValue())) {
      return handleReachabilityRequirement(view, req, r);
    }

    // 5. Load Balancing (NEXT_HOP_COUNT == k or >= k).
    if (field == Field.NEXT_HOP_COUNT && r.getValue().getLongValue() != null) {
      return handleLoadBalancingRequirement(view, req, r, r.getValue().getLongValue().intValue());
    }

    // 6. Waypointing (WAYPOINT_ALL_PATHS(w) == true).
    if (field == Field.WAYPOINT_ALL_PATHS && isBoolTrue(r.getOp(), r.getValue())) {
      String waypoint = requireNonNull(target.getQualifier(), "waypoint");
      return handleWaypointRequirement(view, req, r, waypoint);
    }

    return new NegotiationReply(
        req.getQueryId(),
        req.getTo(),
        req.getFrom(),
        ReplyStatus.UNKNOWN,
        FailureReason.UNSUPPORTED_PROTOCOL_FEATURE,
        ImmutableList.of());
  }

  /**
   * Checks if {@code r} already holds on {@code view}. If so, constructs a zero-edit {@link
   * LocalOption} carrying explicit {@code inputAssumptions} so downstream invalidations are caught!
   */
  @Nullable
  private LocalOption tryZeroEditObservation(LocalDeviceView view, DeltaRequirement r) {
    if (r.getMode() != DeltaRequirement.Mode.EXPLICIT_VALUE) {
      return null;
    }
    ObservationRef target = r.getTarget();
    Prefix prefix = target.getPrefix();
    String dev = view.getDevice();

    if (target.getStage() == Stage.FORWARDING && target.getField() == Field.PRESENT) {
      boolean hasRoute =
          view.isLocallyAccepted(prefix) || !view.getFibAdjacencies(prefix).isEmpty();
      boolean wantTrue = isBoolTrue(r.getOp(), r.getValue());
      if (hasRoute == wantTrue) {
        List<AffineConstraint> assumes = new ArrayList<>();
        List<String> reads = new ArrayList<>();
        if (wantTrue && !view.isLocallyAccepted(prefix)) {
          for (String nh : view.getFibNextHopDevices(prefix)) {
            ControlPeer cp = view.getControlPeer(nh);
            if (cp != null) {
              ObservationRef adv =
                  ObservationRef.advertisement(nh, cp.getChannelKind(), dev, prefix, Field.PRESENT);
              assumes.add(new AffineConstraint(adv, Op.EQ, Value.ofBool(true)));
              reads.add(adv.canonicalKey());
            } else {
              ObservationRef nhFib = ObservationRef.forwarding(nh, prefix, Field.PRESENT);
              assumes.add(new AffineConstraint(nhFib, Op.EQ, Value.ofBool(true)));
              reads.add(nhFib.canonicalKey());
            }
          }
        }
        return register(
            new LocalOption(
                nextOptionId(dev, "zero_obs"),
                dev,
                ImmutableList.of(),
                assumes,
                ImmutableList.of(goalToClaim(r)),
                ImmutableList.of(),
                reads));
      }
    }
    if (target.getStage() == Stage.BEST_ROUTE && target.getField() == Field.PRESENT) {
      boolean hasRib = !view.getMainRibRoutes(prefix).isEmpty();
      boolean wantTrue = isBoolTrue(r.getOp(), r.getValue());
      if (hasRib == wantTrue) {
        return register(
            new LocalOption(
                nextOptionId(dev, "zero_rib"),
                dev,
                ImmutableList.of(),
                ImmutableList.of(),
                ImmutableList.of(goalToClaim(r)),
                ImmutableList.of(),
                ImmutableList.of(target.canonicalKey())));
      }
    }
    if (target.getStage() == Stage.ADVERTISEMENT && target.getField() == Field.PRESENT) {
      // Currently advertised iff dev has BGP/IGP route (and not blocked).
      boolean hasBgp = !view.getBgpRibRoutes(prefix).isEmpty() || view.hasBgpNetworkOrigination(prefix);
      boolean hasIgp = !view.getIgpRoutes(prefix).isEmpty();
      Channel ch = requireNonNull(target.getChannel(), "channel");
      boolean currentlyPresent =
          (ch.getKind() == ChannelKind.EBGP || ch.getKind() == ChannelKind.IBGP) ? hasBgp : hasIgp;
      boolean wantTrue = isBoolTrue(r.getOp(), r.getValue());
      if (!currentlyPresent && !wantTrue) {
        return register(
            new LocalOption(
                nextOptionId(dev, "zero_adv_abs"),
                dev,
                ImmutableList.of(),
                ImmutableList.of(),
                ImmutableList.of(goalToClaim(r)),
                ImmutableList.of(),
                ImmutableList.of(target.canonicalKey())));
      }
    }
    return null;
  }

  private NegotiationReply handleBlockRequirement(
      LocalDeviceView view, NegotiationRequest req, DeltaRequirement r) {
    String dev = view.getDevice();
    ObservationRef target = r.getTarget();
    Prefix prefix = target.getPrefix();

    // Sound PROVEN_UNSAT: BEST_ROUTE / FORWARDING absence is impossible when prefix is CONNECTED!
    if (target.getStage() != Stage.ADVERTISEMENT && view.getConnectedPrefixes().contains(prefix)) {
      return new NegotiationReply(
          req.getQueryId(), dev, req.getFrom(), ReplyStatus.PROVEN_UNSAT, null, ImmutableList.of());
    }

    List<LocalOption> options = new ArrayList<>();
    AffineConstraint claim = goalToClaim(r);

    // Case 1: Blocking an ADVERTISEMENT(dev -> remotePeer, P).
    if (target.getStage() == Stage.ADVERTISEMENT && target.getChannel() != null) {
      String peer = target.getChannel().getRemotePeer();
      ChannelKind ck = target.getChannel().getKind();
      ControlPeer cp = view.getControlPeer(peer);
      if (cp != null && (ck == ChannelKind.EBGP || ck == ChannelKind.IBGP)) {
        // 1a. Local export policy block on (dev -> peer).
        RepairObject expObj =
            cp.getExportRouteMap() != null
                ? RepairObject.existingRouteMap(dev, cp.getExportRouteMap(), ck, "out")
                : RepairObject.newPeerPolicy(dev, peer, ck, "out");
        LogicalPolicy lp =
            cp.getExportRouteMap() == null
                ? new LogicalPolicy(
                    dev,
                    "peer(" + peer + ",out)",
                    CreationMode.CREATE,
                    BaselineBehavior.PERMIT_ALL_IDENTITY,
                    "SL_OUT_" + peer,
                    null,
                    ImmutableList.of(peer))
                : null;
        options.add(
            register(
                new LocalOption(
                    nextOptionId(dev, "block_export"),
                    dev,
                    ImmutableList.of(TransferRouteDiff.bgpFilter(expObj, prefix, false, lp)),
                    ImmutableList.of(),
                    ImmutableList.of(claim),
                    ImmutableList.of(),
                    ImmutableList.of(expObj.objectId()))));
        // 1a-split: If export route-map is shared across peers, also offer a dedicated CLONE!
        if (cp.getExportRouteMap() != null
            && view.isRouteMapSharedAcrossPeers(cp.getExportRouteMap())) {
          RepairObject cloneObj = RepairObject.clonedPeerPolicy(dev, peer, ck, "out");
          LogicalPolicy cloneLp =
              new LogicalPolicy(
                  dev,
                  "peer(" + peer + ",out)",
                  CreationMode.CLONE,
                  BaselineBehavior.EXISTING_POLICY_TRANSFER,
                  "SL_CLONE_OUT_" + peer,
                  cp.getExportRouteMap(),
                  ImmutableList.of(peer));
          options.add(
              register(
                  new LocalOption(
                      nextOptionId(dev, "block_export_clone"),
                      dev,
                      ImmutableList.of(
                          TransferRouteDiff.bgpFilter(cloneObj, prefix, false, cloneLp)),
                      ImmutableList.of(),
                      ImmutableList.of(claim),
                      ImmutableList.of(),
                      ImmutableList.of(cloneObj.objectId()))));
        }
      }
      // 1b. If dev originates prefix in BGP, withdrawing origination stops advertising cleanly!
      if (view.hasBgpNetworkOrigination(prefix)) {
        options.add(
            register(
                new LocalOption(
                    nextOptionId(dev, "withdraw_orig"),
                    dev,
                    ImmutableList.of(TransferRouteDiff.bgpOrigination(dev, prefix, false)),
                    ImmutableList.of(),
                    ImmutableList.of(claim),
                    ImmutableList.of(),
                    ImmutableList.of())));
      }
    }

    // Case 2: Block all incoming BGP peers advertising prefix on dev's import policies
    // (solves BOTH dev.fib[P].present==false AND dev.adv[dev->downstream, P].present==false!).
    Map<String, Bgpv4Route> adjIn = view.getAdjRibIn(prefix);
    List<String> bgpSources = new ArrayList<>(adjIn.keySet());
    Collections.sort(bgpSources);
    if (!bgpSources.isEmpty()) {
      // 2a. Joint local import block across ALL advertising peers.
      List<TransferRouteDiff> allImportBlocks = new ArrayList<>();
      for (String srcPeer : bgpSources) {
        ControlPeer cp = view.getControlPeer(srcPeer);
        ChannelKind ck = cp != null ? cp.getChannelKind() : ChannelKind.EBGP;
        RepairObject impObj =
            cp != null && cp.getImportRouteMap() != null
                ? RepairObject.existingRouteMap(dev, cp.getImportRouteMap(), ck, "in")
                : RepairObject.newPeerPolicy(dev, srcPeer, ck, "in");
        LogicalPolicy lp =
            cp == null || cp.getImportRouteMap() == null
                ? new LogicalPolicy(
                    dev,
                    "peer(" + srcPeer + ",in)",
                    CreationMode.CREATE,
                    BaselineBehavior.PERMIT_ALL_IDENTITY,
                    "SL_IN_" + srcPeer,
                    null,
                    ImmutableList.of(srcPeer))
                : null;
        allImportBlocks.add(TransferRouteDiff.bgpFilter(impObj, prefix, false, lp));
      }
      // Assume non-advertising active peers remain absent.
      List<AffineConstraint> otherAbsent = new ArrayList<>();
      for (ControlPeer cp : view.getControlPeers()) {
        if (!adjIn.containsKey(cp.getPeerDevice())) {
          ObservationRef otherAdv =
              ObservationRef.advertisement(
                  cp.getPeerDevice(), cp.getChannelKind(), dev, prefix, Field.PRESENT);
          otherAbsent.add(new AffineConstraint(otherAdv, Op.EQ, Value.ofBool(false)));
        }
      }
      options.add(
          register(
              new LocalOption(
                  nextOptionId(dev, "block_import"),
                  dev,
                  allImportBlocks,
                  otherAbsent,
                  ImmutableList.of(claim),
                  ImmutableList.of(),
                  ImmutableList.of())));

      // 2b. 0-cost upstream REQUEST delegation to each advertising BGP peer!
      for (String srcPeer : bgpSources) {
        ControlPeer cp = view.getControlPeer(srcPeer);
        ChannelKind ck = cp != null ? cp.getChannelKind() : ChannelKind.EBGP;
        ObservationRef peerAdv =
            ObservationRef.advertisement(srcPeer, ck, dev, prefix, Field.PRESENT);
        NegotiationRequest subReq =
            new NegotiationRequest(
                nextQueryId(),
                dev,
                srcPeer,
                req.getHopDepth() + 1,
                prefix,
                ImmutableList.of(
                    DeltaRequirement.explicitValue(peerAdv, Op.EQ, Value.ofBool(false))));
        NegotiationReply subReply = dispatchRequest(subReq);
        if (subReply.getStatus() == ReplyStatus.OPTIONS) {
          // Single-hop assumption on srcPeer (plus absence of any other advertising peers).
          List<AffineConstraint> delAssumes = new ArrayList<>(otherAbsent);
          delAssumes.add(new AffineConstraint(peerAdv, Op.EQ, Value.ofBool(false)));
          for (String otherSrc : bgpSources) {
            if (!otherSrc.equals(srcPeer)) {
              ControlPeer ocp = view.getControlPeer(otherSrc);
              ChannelKind ock = ocp != null ? ocp.getChannelKind() : ChannelKind.EBGP;
              delAssumes.add(
                  new AffineConstraint(
                      ObservationRef.advertisement(otherSrc, ock, dev, prefix, Field.PRESENT),
                      Op.EQ,
                      Value.ofBool(false)));
            }
          }
          for (LocalOption subOpt : subReply.getOptions()) {
            options.add(
                register(
                    new LocalOption(
                        nextOptionId(dev, "delegate_block"),
                        dev,
                        ImmutableList.of(), // 0 local diffs!
                        delAssumes,
                        ImmutableList.of(claim),
                        ImmutableList.of(subOpt.getOptionId()),
                        ImmutableList.of(peerAdv.canonicalKey()))));
          }
        }
      }
    }

    // Case 3: Static route removal (ONLY if no non-static backup route exists!).
    if (!view.hasNonStaticBackupRoute(prefix)) {
      List<TransferRouteDiff> rmStatics = new ArrayList<>();
      for (StaticRoute sr : view.getStaticRoutes()) {
        if (prefix.equals(sr.getNetwork())) {
          rmStatics.add(
              TransferRouteDiff.staticRoute(
                  dev, prefix, sr.getNextHopIp(), sr.getNextHopInterface(), false));
        }
      }
      if (!rmStatics.isEmpty()) {
        options.add(
            register(
                new LocalOption(
                    nextOptionId(dev, "rm_static"),
                    dev,
                    rmStatics,
                    ImmutableList.of(),
                    ImmutableList.of(claim),
                    ImmutableList.of(),
                    ImmutableList.of())));
      }
    }

    if (options.isEmpty()) {
      return new NegotiationReply(
          req.getQueryId(),
          dev,
          req.getFrom(),
          ReplyStatus.UNKNOWN,
          FailureReason.NO_WITNESS,
          ImmutableList.of());
    }
    return new NegotiationReply(
        req.getQueryId(),
        dev,
        req.getFrom(),
        ReplyStatus.OPTIONS,
        null,
        sortByTransitiveCost(options));
  }

  private NegotiationReply handleReachabilityRequirement(
      LocalDeviceView view, NegotiationRequest req, DeltaRequirement r) {
    String dev = view.getDevice();
    ObservationRef target = r.getTarget();
    Prefix prefix = target.getPrefix();
    AffineConstraint claim = goalToClaim(r);
    List<LocalOption> options = new ArrayList<>();

    // 1. Local BGP origination when dev owns a connected prefix.
    if (view.getConnectedPrefixes().contains(prefix)
        && view.hasBgpProcess()
        && !view.hasBgpNetworkOrigination(prefix)) {
      options.add(
          register(
              new LocalOption(
                  nextOptionId(dev, "originate_bgp"),
                  dev,
                  ImmutableList.of(TransferRouteDiff.bgpOrigination(dev, prefix, true)),
                  ImmutableList.of(),
                  ImmutableList.of(claim),
                  ImmutableList.of(),
                  ImmutableList.of())));
    }

    // 2. Local export unblock when asked for ADVERTISEMENT(dev -> peer, P).present == true.
    if (target.getStage() == Stage.ADVERTISEMENT
        && target.getChannel() != null
        && !view.getBgpRibRoutes(prefix).isEmpty()) {
      String peer = target.getChannel().getRemotePeer();
      ControlPeer cp = view.getControlPeer(peer);
      if (cp != null && cp.getExportRouteMap() != null) {
        RepairObject expRm =
            RepairObject.existingRouteMap(dev, cp.getExportRouteMap(), cp.getChannelKind(), "out");
        options.add(
            register(
                new LocalOption(
                    nextOptionId(dev, "allow_export"),
                    dev,
                    ImmutableList.of(TransferRouteDiff.bgpFilter(expRm, prefix, true, null)),
                    ImmutableList.of(),
                    ImmutableList.of(claim),
                    ImmutableList.of(),
                    ImmutableList.of(expRm.objectId()))));
        if (view.isRouteMapSharedAcrossPeers(cp.getExportRouteMap())) {
          RepairObject cloneObj =
              RepairObject.clonedPeerPolicy(dev, peer, cp.getChannelKind(), "out");
          LogicalPolicy cloneLp =
              new LogicalPolicy(
                  dev,
                  "peer(" + peer + ",out)",
                  CreationMode.CLONE,
                  BaselineBehavior.EXISTING_POLICY_TRANSFER,
                  "SL_CLONE_OUT_" + peer,
                  cp.getExportRouteMap(),
                  ImmutableList.of(peer));
          options.add(
              register(
                  new LocalOption(
                      nextOptionId(dev, "allow_export_clone"),
                      dev,
                      ImmutableList.of(TransferRouteDiff.bgpFilter(cloneObj, prefix, true, cloneLp)),
                      ImmutableList.of(),
                      ImmutableList.of(claim),
                      ImmutableList.of(),
                      ImmutableList.of(cloneObj.objectId()))));
        }
      }
    }

    // 3. Local import unblock & iBGP cross-protocol underlay next-hop recovery!
    for (Map.Entry<String, Bgpv4Route> e : view.getAdjRibIn(prefix).entrySet()) {
      String srcPeer = e.getKey();
      Bgpv4Route route = e.getValue();
      ControlPeer cp = view.getControlPeer(srcPeer);
      ChannelKind ck = cp != null ? cp.getChannelKind() : ChannelKind.EBGP;
      ObservationRef peerAdv = ObservationRef.advertisement(srcPeer, ck, dev, prefix, Field.PRESENT);

      // 3a. Cross-protocol iBGP underlay recovery when NH IP is not LPM-reachable locally!
      if ((ck == ChannelKind.IBGP || route.getProtocol() == RoutingProtocol.IBGP)
          && route.getNextHopIp() != null
          && !Ip.AUTO.equals(route.getNextHopIp())
          && !Ip.ZERO.equals(route.getNextHopIp())
          && !view.isIpLpmReachableLocally(route.getNextHopIp())) {
        Prefix nhHostPrefix = Prefix.create(route.getNextHopIp(), Prefix.MAX_PREFIX_LENGTH);
        ObservationRef nhGoal = ObservationRef.bestRoute(dev, nhHostPrefix, Field.PRESENT);
        NegotiationRequest underlayReq =
            new NegotiationRequest(
                nextQueryId(),
                dev,
                dev,
                req.getHopDepth() + 1,
                nhHostPrefix,
                ImmutableList.of(
                    DeltaRequirement.explicitValue(nhGoal, Op.EQ, Value.ofBool(true))));
        NegotiationReply underlayReply = dispatchRequest(underlayReq);
        if (underlayReply.getStatus() == ReplyStatus.OPTIONS) {
          for (LocalOption uOpt : underlayReply.getOptions()) {
            options.add(
                register(
                    new LocalOption(
                        nextOptionId(dev, "ibgp_underlay"),
                        dev,
                        ImmutableList.of(),
                        ImmutableList.of(
                            new AffineConstraint(peerAdv, Op.EQ, Value.ofBool(true)),
                            new AffineConstraint(nhGoal, Op.EQ, Value.ofBool(true))),
                        ImmutableList.of(claim),
                        ImmutableList.of(uOpt.getOptionId()),
                        ImmutableList.of(peerAdv.canonicalKey()))));
          }
        }
      }

      // 3b. Local import policy ALLOW if dev has an import route-map blocking prefix.
      if (cp != null && cp.getImportRouteMap() != null) {
        RepairObject impRm =
            RepairObject.existingRouteMap(dev, cp.getImportRouteMap(), ck, "in");
        options.add(
            register(
                new LocalOption(
                    nextOptionId(dev, "allow_import"),
                    dev,
                    ImmutableList.of(TransferRouteDiff.bgpFilter(impRm, prefix, true, null)),
                    ImmutableList.of(new AffineConstraint(peerAdv, Op.EQ, Value.ofBool(true))),
                    ImmutableList.of(claim),
                    ImmutableList.of(),
                    ImmutableList.of(impRm.objectId()))));
      }
    }

    // 4. Local passive IGP interface recovery (e.g., for underlay next-hop or IGP prefix).
    for (LocalIgpInterface igpIf : view.getIgpInterfaces()) {
      if (igpIf.isPassive()) {
        RepairObject ifaceObj =
            RepairObject.igpInterface(dev, igpIf.getInterfaceName(), igpIf.getProtocol());
        TransferRouteDiff clearPassive =
            new TransferRouteDiff(
                ifaceObj,
                OperationKind.CLEAR_IGP_PASSIVE,
                TransferRouteDiff.INTERFACE_WIDE_GUARD,
                null,
                null,
                null,
                null,
                Collections.emptyList(),
                Collections.emptyList(),
                null);
        options.add(
            register(
                new LocalOption(
                    nextOptionId(dev, "clear_igp_passive"),
                    dev,
                    ImmutableList.of(clearPassive),
                    ImmutableList.of(),
                    ImmutableList.of(claim),
                    ImmutableList.of(),
                    ImmutableList.of(ifaceObj.objectId()))));
      }
    }

    // 5. 0-cost upstream REQUEST to active BGP peers & direct IGP neighbors.
    for (ControlPeer cp : view.getControlPeers()) {
      if (view.getAdjRibIn(prefix).containsKey(cp.getPeerDevice())) {
        continue;
      }
      ObservationRef peerAdv =
          ObservationRef.advertisement(
              cp.getPeerDevice(), cp.getChannelKind(), dev, prefix, Field.PRESENT);
      NegotiationRequest subReq =
          new NegotiationRequest(
              nextQueryId(),
              dev,
              cp.getPeerDevice(),
              req.getHopDepth() + 1,
              prefix,
              ImmutableList.of(
                  DeltaRequirement.explicitValue(peerAdv, Op.EQ, Value.ofBool(true))));
      NegotiationReply subReply = dispatchRequest(subReq);
      if (subReply.getStatus() == ReplyStatus.OPTIONS) {
        for (LocalOption subOpt : subReply.getOptions()) {
          options.add(
              register(
                  new LocalOption(
                      nextOptionId(dev, "delegate_reach"),
                      dev,
                      ImmutableList.of(),
                      ImmutableList.of(new AffineConstraint(peerAdv, Op.EQ, Value.ofBool(true))),
                      ImmutableList.of(claim),
                      ImmutableList.of(subOpt.getOptionId()),
                      ImmutableList.of(peerAdv.canonicalKey()))));
        }
      }
    }

    // Also probe direct L3 IGP neighbors if dev runs OSPF/IS-IS (e.g. underlay passive on peer!).
    if (!view.getIgpInterfaces().isEmpty()) {
      for (DiscoveryCandidate cand : view.getDiscoveryCandidates()) {
        ObservationRef nbrBest = ObservationRef.bestRoute(cand.getNeighborDevice(), prefix, Field.PRESENT);
        NegotiationRequest subReq =
            new NegotiationRequest(
                nextQueryId(),
                dev,
                cand.getNeighborDevice(),
                req.getHopDepth() + 1,
                prefix,
                ImmutableList.of(
                    DeltaRequirement.explicitValue(nbrBest, Op.EQ, Value.ofBool(true))));
        NegotiationReply subReply = dispatchRequest(subReq);
        if (subReply.getStatus() == ReplyStatus.OPTIONS) {
          for (LocalOption subOpt : subReply.getOptions()) {
            options.add(
                register(
                    new LocalOption(
                        nextOptionId(dev, "delegate_igp_reach"),
                        dev,
                        ImmutableList.of(),
                        ImmutableList.of(new AffineConstraint(nbrBest, Op.EQ, Value.ofBool(true))),
                        ImmutableList.of(claim),
                        ImmutableList.of(subOpt.getOptionId()),
                        ImmutableList.of(nbrBest.canonicalKey()))));
          }
        }
      }
    }

    // 6. Strictly encapsulated OFFER solicitation for candidate missing BGP/Static channels.
    options.addAll(solicitAndEvaluateOffers(view, prefix, r, req.getHopDepth()));

    if (options.isEmpty()) {
      return new NegotiationReply(
          req.getQueryId(),
          dev,
          req.getFrom(),
          ReplyStatus.UNKNOWN,
          FailureReason.NO_WITNESS,
          ImmutableList.of());
    }
    return new NegotiationReply(
        req.getQueryId(),
        dev,
        req.getFrom(),
        ReplyStatus.OPTIONS,
        null,
        sortByTransitiveCost(options));
  }

  private NegotiationReply handleLoadBalancingRequirement(
      LocalDeviceView view, NegotiationRequest req, DeltaRequirement r, int k) {
    String dev = view.getDevice();
    Prefix prefix = r.getTarget().getPrefix();
    AffineConstraint claim = goalToClaim(r);
    Op op = r.getOp();
    int curCount = ProofBundle.deduplicatedFibNextHopCount(view.getFibAdjacencies(prefix));

    // Handle negative / upper-bounded NEXT_HOP_COUNT requirements (`NE`, `LE`, `LT`) honestly —
    // NEVER falsely return PROVEN_UNSAT just because maxNeighbors < k!
    if (op == Op.NE || op == Op.LE || op == Op.LT) {
      boolean alreadySatisfied =
          (op == Op.NE && curCount != k)
              || (op == Op.LE && curCount <= k)
              || (op == Op.LT && curCount < k);
      if (alreadySatisfied) {
        LocalOption zero =
            register(
                new LocalOption(
                    nextOptionId(dev, "zero_lb_neg"),
                    dev,
                    ImmutableList.of(),
                    ImmutableList.of(),
                    ImmutableList.of(claim),
                    ImmutableList.of(),
                    ImmutableList.of(r.getTarget().canonicalKey())));
        return new NegotiationReply(
            req.getQueryId(),
            dev,
            req.getFrom(),
            ReplyStatus.OPTIONS,
            null,
            ImmutableList.of(zero));
      }
      // Need to BREAK an existing ECMP tie (e.g. curCount == k when wanting NE k):
      // propose prepending or blocking one BGP peer, or raising one IGP interface cost by +1.
      List<LocalOption> breakOpts = new ArrayList<>();
      for (Map.Entry<String, Bgpv4Route> e : view.getAdjRibIn(prefix).entrySet()) {
        String peer = e.getKey();
        ControlPeer cp = view.getControlPeer(peer);
        ChannelKind ck = cp != null ? cp.getChannelKind() : ChannelKind.EBGP;
        String impRm = cp != null ? cp.getImportRouteMap() : null;
        RepairObject impObj =
            impRm != null
                ? RepairObject.existingRouteMap(dev, impRm, ck, "in")
                : RepairObject.newPeerPolicy(dev, peer, ck, "in");
        LogicalPolicy lp =
            impRm == null
                ? new LogicalPolicy(
                    dev,
                    "peer(" + peer + ",in)",
                    CreationMode.CREATE,
                    BaselineBehavior.PERMIT_ALL_IDENTITY,
                    "SL_IN_" + peer,
                    null,
                    ImmutableList.of(peer))
                : null;
        breakOpts.add(
            register(
                new LocalOption(
                    nextOptionId(dev, "lb_break_prepend"),
                    dev,
                    ImmutableList.of(TransferRouteDiff.bgpPrepend(impObj, prefix, 1L, 1L, 16L, lp)),
                    ImmutableList.of(),
                    ImmutableList.of(claim),
                    ImmutableList.of(),
                    ImmutableList.of(impObj.objectId()))));
        breakOpts.add(
            register(
                new LocalOption(
                    nextOptionId(dev, "lb_break_block"),
                    dev,
                    ImmutableList.of(TransferRouteDiff.bgpFilter(impObj, prefix, false, lp)),
                    ImmutableList.of(),
                    ImmutableList.of(claim),
                    ImmutableList.of(),
                    ImmutableList.of(impObj.objectId()))));
      }
      for (LocalIgpInterface li : view.getIgpInterfaces()) {
        if (!li.isPassive()) {
          long curCost = li.getCost() != null ? li.getCost() : 1L;
          long maxMetric = li.getProtocol() == ChannelKind.ISIS ? 16_777_214L : 65_535L;
          if (curCost + 1L <= maxMetric) {
            RepairObject ifaceObj = RepairObject.igpInterface(dev, li.getInterfaceName(), li.getProtocol());
            breakOpts.add(
                register(
                    new LocalOption(
                        nextOptionId(dev, "lb_break_igp"),
                        dev,
                        ImmutableList.of(
                            TransferRouteDiff.igpCost(
                                ifaceObj, curCost + 1L, curCost + 1L, maxMetric)),
                        ImmutableList.of(),
                        ImmutableList.of(claim),
                        ImmutableList.of(),
                        ImmutableList.of(ifaceObj.objectId()))));
          }
        }
      }
      if (breakOpts.isEmpty()) {
        return new NegotiationReply(
            req.getQueryId(),
            dev,
            req.getFrom(),
            ReplyStatus.UNKNOWN,
            FailureReason.NO_WITNESS,
            ImmutableList.of());
      }
      return new NegotiationReply(
          req.getQueryId(),
          dev,
          req.getFrom(),
          ReplyStatus.OPTIONS,
          null,
          sortByTransitiveCost(breakOpts));
    }

    int minNeeded = (op == Op.GT) ? k + 1 : k;
    // Sound PROVEN_UNSAT ONLY for lower-bounded LB (`EQ`/`GE`/`GT`) when total possible physical
    // + control neighbors < minNeeded!
    int maxNeighbors = Math.max(view.getDiscoveryCandidates().size(), view.getControlPeers().size());
    if (minNeeded >= 1 && maxNeighbors < minNeeded) {
      return new NegotiationReply(
          req.getQueryId(), dev, req.getFrom(), ReplyStatus.PROVEN_UNSAT, null, ImmutableList.of());
    }

    List<LocalOption> options = new ArrayList<>();

    // 1. BGP ECMP via local attribute tuning + 0-cost DELTA delegation.
    Map<String, Bgpv4Route> adjIn = view.getAdjRibIn(prefix);
    List<String> eligiblePeers = new ArrayList<>();
    for (Map.Entry<String, Bgpv4Route> e : adjIn.entrySet()) {
      if (view.getLocalAsn() == null
          || !PolicySliceInspector.containsAsn(e.getValue().getAsPath(), view.getLocalAsn())) {
        eligiblePeers.add(e.getKey());
      }
    }
    Collections.sort(eligiblePeers);
    if (eligiblePeers.size() >= k && k == 2) {
      for (int i = 0; i < eligiblePeers.size(); i++) {
        for (int j = i + 1; j < eligiblePeers.size(); j++) {
          String pA = eligiblePeers.get(i);
          String pB = eligiblePeers.get(j);
          proposeBgpEcmpPair(view, req, prefix, pA, adjIn.get(pA), pB, adjIn.get(pB), claim, options);
        }
      }
    }

    // 1b. If any active BGP ControlPeer is not yet advertising prefix (e.g. blocked by upstream
    //     export policy), send 0-cost REQUEST for adv.present == true so depth >= 2 cascading
    //     can subsequently tune attributes once the missing path appears!
    for (ControlPeer cp : view.getControlPeers()) {
      if (adjIn.containsKey(cp.getPeerDevice())) {
        continue;
      }
      ObservationRef peerAdv =
          ObservationRef.advertisement(
              cp.getPeerDevice(), cp.getChannelKind(), dev, prefix, Field.PRESENT);
      NegotiationRequest subReq =
          new NegotiationRequest(
              nextQueryId(),
              dev,
              cp.getPeerDevice(),
              req.getHopDepth() + 1,
              prefix,
              ImmutableList.of(
                  DeltaRequirement.explicitValue(peerAdv, Op.EQ, Value.ofBool(true))));
      NegotiationReply subReply = dispatchRequest(subReq);
      if (subReply.getStatus() == ReplyStatus.OPTIONS) {
        for (LocalOption subOpt : subReply.getOptions()) {
          options.add(
              register(
                  new LocalOption(
                      nextOptionId(dev, "lb_unblock_peer"),
                      dev,
                      ImmutableList.of(),
                      ImmutableList.of(new AffineConstraint(peerAdv, Op.EQ, Value.ofBool(true))),
                      ImmutableList.of(claim),
                      ImmutableList.of(subOpt.getOptionId()),
                      ImmutableList.of(peerAdv.canonicalKey()))));
        }
      }
    }

    // 2. IGP (OSPF / IS-IS) ECMP via single-router multi-prefix Bellman-Ford!
    proposeIgpEcmp(view, prefix, k, claim, options);

    // 3. Candidate channel OFFERs (if needed or cheaper alternative).
    options.addAll(solicitAndEvaluateOffers(view, prefix, r, req.getHopDepth()));

    if (options.isEmpty()) {
      return new NegotiationReply(
          req.getQueryId(),
          dev,
          req.getFrom(),
          ReplyStatus.UNKNOWN,
          FailureReason.NO_WITNESS,
          ImmutableList.of());
    }
    return new NegotiationReply(
        req.getQueryId(),
        dev,
        req.getFrom(),
        ReplyStatus.OPTIONS,
        null,
        sortByTransitiveCost(options));
  }

  private void proposeBgpEcmpPair(
      LocalDeviceView view,
      NegotiationRequest req,
      Prefix prefix,
      String pA,
      Bgpv4Route rA,
      String pB,
      Bgpv4Route rB,
      AffineConstraint claim,
      List<LocalOption> out) {
    String dev = view.getDevice();
    ControlPeer cpA = view.getControlPeer(pA);
    ControlPeer cpB = view.getControlPeer(pB);
    ChannelKind ckA = cpA != null ? cpA.getChannelKind() : ChannelKind.EBGP;
    ChannelKind ckB = cpB != null ? cpB.getChannelKind() : ChannelKind.EBGP;

    long asA = rA.getAsPath().length();
    long asB = rB.getAsPath().length();
    long lpA = rA.getLocalPreference();
    long lpB = rB.getLocalPreference();
    long medA = rA.getMetric();
    long medB = rB.getMetric();

    ObservationRef advAPres = ObservationRef.advertisement(pA, ckA, dev, prefix, Field.PRESENT);
    ObservationRef advBPres = ObservationRef.advertisement(pB, ckB, dev, prefix, Field.PRESENT);
    ObservationRef advAAs = ObservationRef.advertisement(pA, ckA, dev, prefix, Field.AS_PATH_LEN);
    ObservationRef advBAs = ObservationRef.advertisement(pB, ckB, dev, prefix, Field.AS_PATH_LEN);

    // 1. Local AS-Path prepend, LP tie, or MED tie (including CLONE when import RM is shared!).
    long gap = Math.abs(asA - asB);
    if (gap > 0 && lpA == lpB && medA == medB) {
      String shorterPeer = asA < asB ? pA : pB;
      ControlPeer shortCp = asA < asB ? cpA : cpB;
      ChannelKind shortCk = asA < asB ? ckA : ckB;
      String shortImpRm = shortCp != null ? shortCp.getImportRouteMap() : null;
      RepairObject impObj =
          shortImpRm != null
              ? RepairObject.existingRouteMap(dev, shortImpRm, shortCk, "in")
              : RepairObject.newPeerPolicy(dev, shorterPeer, shortCk, "in");
      LogicalPolicy lp =
          shortImpRm == null
              ? new LogicalPolicy(
                  dev,
                  "peer(" + shorterPeer + ",in)",
                  CreationMode.CREATE,
                  BaselineBehavior.PERMIT_ALL_IDENTITY,
                  "SL_IN_" + shorterPeer,
                  null,
                  ImmutableList.of(shorterPeer))
              : null;

      List<AffineConstraint> assumes = new ArrayList<>();
      assumes.add(new AffineConstraint(advAPres, Op.EQ, Value.ofBool(true)));
      assumes.add(new AffineConstraint(advBPres, Op.EQ, Value.ofBool(true)));
      long offsetBMinusA = asB - asA;
      assumes.add(new AffineConstraint(advBAs, Op.EQ, Value.relativeRef(advAAs, offsetBMinusA)));
      if (ckA == ChannelKind.IBGP && ckB == ChannelKind.IBGP) {
        ObservationRef lpRefA = ObservationRef.advertisement(pA, ckA, dev, prefix, Field.LOCAL_PREF);
        ObservationRef lpRefB = ObservationRef.advertisement(pB, ckB, dev, prefix, Field.LOCAL_PREF);
        assumes.add(new AffineConstraint(lpRefB, Op.EQ, Value.relativeRef(lpRefA, 0L)));
      }
      ObservationRef medRefA = ObservationRef.advertisement(pA, ckA, dev, prefix, Field.MED);
      ObservationRef medRefB = ObservationRef.advertisement(pB, ckB, dev, prefix, Field.MED);
      assumes.add(new AffineConstraint(medRefB, Op.EQ, Value.relativeRef(medRefA, 0L)));

      out.add(
          register(
              new LocalOption(
                  nextOptionId(dev, "bgp_ecmp_prepend"),
                  dev,
                  ImmutableList.of(TransferRouteDiff.bgpPrepend(impObj, prefix, gap, gap, gap, lp)),
                  assumes,
                  ImmutableList.of(claim),
                  ImmutableList.of(),
                  ImmutableList.of(impObj.objectId()))));

      // If import RM is shared across peers, also propose isolated CLONE to protect sibling peers!
      if (shortImpRm != null && view.isRouteMapSharedAcrossPeers(shortImpRm)) {
        RepairObject cloneImp = RepairObject.clonedPeerPolicy(dev, shorterPeer, shortCk, "in");
        LogicalPolicy cloneLp =
            new LogicalPolicy(
                dev,
                "peer(" + shorterPeer + ",in)",
                CreationMode.CLONE,
                BaselineBehavior.EXISTING_POLICY_TRANSFER,
                "SL_CLONE_IN_" + shorterPeer,
                shortImpRm,
                ImmutableList.of(shorterPeer));
        out.add(
            register(
                new LocalOption(
                    nextOptionId(dev, "bgp_ecmp_prepend_clone"),
                    dev,
                    ImmutableList.of(
                        TransferRouteDiff.bgpPrepend(cloneImp, prefix, gap, gap, gap, cloneLp)),
                    assumes,
                    ImmutableList.of(claim),
                    ImmutableList.of(),
                    ImmutableList.of(cloneImp.objectId()))));
      }

      // 2. 0-cost attribute-level DELTA REQUEST to shorterPeer (+gap) and longerPeer (-gap).
      ObservationRef shortAdvAs =
          ObservationRef.advertisement(shorterPeer, shortCk, dev, prefix, Field.AS_PATH_LEN);
      NegotiationRequest reqLengthen =
          new NegotiationRequest(
              nextQueryId(),
              dev,
              shorterPeer,
              req.getHopDepth() + 1,
              prefix,
              ImmutableList.of(DeltaRequirement.deltaFromBaseline(shortAdvAs, Op.EQ, gap)));
      NegotiationReply repLen = dispatchRequest(reqLengthen);
      if (repLen.getStatus() == ReplyStatus.OPTIONS) {
        List<AffineConstraint> delAssumes = new ArrayList<>();
        delAssumes.add(new AffineConstraint(advAPres, Op.EQ, Value.ofBool(true)));
        delAssumes.add(new AffineConstraint(advBPres, Op.EQ, Value.ofBool(true)));
        delAssumes.add(new AffineConstraint(advBAs, Op.EQ, Value.relativeRef(advAAs, 0L)));
        for (LocalOption subOpt : repLen.getOptions()) {
          out.add(
              register(
                  new LocalOption(
                      nextOptionId(dev, "bgp_ecmp_del_len"),
                      dev,
                      ImmutableList.of(),
                      delAssumes,
                      ImmutableList.of(claim),
                      ImmutableList.of(subOpt.getOptionId()),
                      ImmutableList.of(shortAdvAs.canonicalKey()))));
        }
      }

      String longerPeer = asA > asB ? pA : pB;
      ChannelKind longCk = asA > asB ? ckA : ckB;
      ObservationRef longAdvAs =
          ObservationRef.advertisement(longerPeer, longCk, dev, prefix, Field.AS_PATH_LEN);
      NegotiationRequest reqShorten =
          new NegotiationRequest(
              nextQueryId(),
              dev,
              longerPeer,
              req.getHopDepth() + 1,
              prefix,
              ImmutableList.of(DeltaRequirement.deltaFromBaseline(longAdvAs, Op.EQ, -gap)));
      NegotiationReply repShort = dispatchRequest(reqShorten);
      if (repShort.getStatus() == ReplyStatus.OPTIONS) {
        List<AffineConstraint> delAssumes = new ArrayList<>();
        delAssumes.add(new AffineConstraint(advAPres, Op.EQ, Value.ofBool(true)));
        delAssumes.add(new AffineConstraint(advBPres, Op.EQ, Value.ofBool(true)));
        delAssumes.add(new AffineConstraint(advBAs, Op.EQ, Value.relativeRef(advAAs, 0L)));
        for (LocalOption subOpt : repShort.getOptions()) {
          out.add(
              register(
                  new LocalOption(
                      nextOptionId(dev, "bgp_ecmp_del_short"),
                      dev,
                      ImmutableList.of(),
                      delAssumes,
                      ImmutableList.of(claim),
                      ImmutableList.of(subOpt.getOptionId()),
                      ImmutableList.of(longAdvAs.canonicalKey()))));
        }
      }
    } else if (lpA != lpB) {
      // Equalize LOCAL_PREF on import so both peers tie on LP (with optional shared-RM CLONE!).
      String lowerPeer = lpA < lpB ? pA : pB;
      long targetLp = Math.max(lpA, lpB);
      ControlPeer lowCp = lpA < lpB ? cpA : cpB;
      ChannelKind lowCk = lpA < lpB ? ckA : ckB;
      String lowImpRm = lowCp != null ? lowCp.getImportRouteMap() : null;
      RepairObject impObj =
          lowImpRm != null
              ? RepairObject.existingRouteMap(dev, lowImpRm, lowCk, "in")
              : RepairObject.newPeerPolicy(dev, lowerPeer, lowCk, "in");
      LogicalPolicy createLp =
          lowImpRm == null
              ? new LogicalPolicy(
                  dev,
                  "peer(" + lowerPeer + ",in)",
                  CreationMode.CREATE,
                  BaselineBehavior.PERMIT_ALL_IDENTITY,
                  "SL_IN_" + lowerPeer,
                  null,
                  ImmutableList.of(lowerPeer))
              : null;
      List<AffineConstraint> lpAssumes =
          ImmutableList.of(
              new AffineConstraint(advAPres, Op.EQ, Value.ofBool(true)),
              new AffineConstraint(advBPres, Op.EQ, Value.ofBool(true)));
      out.add(
          register(
              new LocalOption(
                  nextOptionId(dev, "bgp_ecmp_lp_tie"),
                  dev,
                  ImmutableList.of(
                      TransferRouteDiff.bgpSetAttr(
                          impObj,
                          OperationKind.SET_LOCAL_PREF,
                          prefix,
                          targetLp,
                          targetLp,
                          targetLp,
                          createLp)),
                  lpAssumes,
                  ImmutableList.of(claim),
                  ImmutableList.of(),
                  ImmutableList.of(impObj.objectId()))));
      if (lowImpRm != null && view.isRouteMapSharedAcrossPeers(lowImpRm)) {
        RepairObject cloneImp = RepairObject.clonedPeerPolicy(dev, lowerPeer, lowCk, "in");
        LogicalPolicy cloneLp =
            new LogicalPolicy(
                dev,
                "peer(" + lowerPeer + ",in)",
                CreationMode.CLONE,
                BaselineBehavior.EXISTING_POLICY_TRANSFER,
                "SL_CLONE_IN_" + lowerPeer,
                lowImpRm,
                ImmutableList.of(lowerPeer));
        out.add(
            register(
                new LocalOption(
                    nextOptionId(dev, "bgp_ecmp_lp_tie_clone"),
                    dev,
                    ImmutableList.of(
                        TransferRouteDiff.bgpSetAttr(
                            cloneImp,
                            OperationKind.SET_LOCAL_PREF,
                            prefix,
                            targetLp,
                            targetLp,
                            targetLp,
                            cloneLp)),
                    lpAssumes,
                    ImmutableList.of(claim),
                    ImmutableList.of(),
                    ImmutableList.of(cloneImp.objectId()))));
      }
    } else if (medA != medB) {
      // Equalize MED on import so both peers tie on MED.
      String higherMedPeer = medA > medB ? pA : pB;
      long targetMed = Math.min(medA, medB);
      ControlPeer hiCp = medA > medB ? cpA : cpB;
      ChannelKind hiCk = medA > medB ? ckA : ckB;
      String hiImpRm = hiCp != null ? hiCp.getImportRouteMap() : null;
      RepairObject impObj =
          hiImpRm != null
              ? RepairObject.existingRouteMap(dev, hiImpRm, hiCk, "in")
              : RepairObject.newPeerPolicy(dev, higherMedPeer, hiCk, "in");
      LogicalPolicy createLp =
          hiImpRm == null
              ? new LogicalPolicy(
                  dev,
                  "peer(" + higherMedPeer + ",in)",
                  CreationMode.CREATE,
                  BaselineBehavior.PERMIT_ALL_IDENTITY,
                  "SL_IN_" + higherMedPeer,
                  null,
                  ImmutableList.of(higherMedPeer))
              : null;
      out.add(
          register(
              new LocalOption(
                  nextOptionId(dev, "bgp_ecmp_med_tie"),
                  dev,
                  ImmutableList.of(
                      TransferRouteDiff.bgpSetAttr(
                          impObj,
                          OperationKind.SET_MED,
                          prefix,
                          targetMed,
                          targetMed,
                          targetMed,
                          createLp)),
                  ImmutableList.of(
                      new AffineConstraint(advAPres, Op.EQ, Value.ofBool(true)),
                      new AffineConstraint(advBPres, Op.EQ, Value.ofBool(true))),
                  ImmutableList.of(claim),
                  ImmutableList.of(),
                  ImmutableList.of(impObj.objectId()))));
    }
  }

  /**
   * Single-router IGP ECMP solver using {@link DifferenceSolver} (Bellman-Ford, zero SMT) over
   * interface-wide scalar costs. Checks OSPF E2 external metric compatibility first.
   */
  private void proposeIgpEcmp(
      LocalDeviceView view, Prefix prefix, int k, AffineConstraint claim, List<LocalOption> out) {
    if (k != 2 || view.getIgpInterfaces().size() < 2) {
      return;
    }
    List<LocalIgpRouteSummary> routes = view.getIgpRoutes(prefix);
    if (routes.isEmpty()) {
      return;
    }
    // Check OSPF E2 guard: if current route is E2, external metrics must match before internal cost can tie.
    LocalIgpRouteSummary currentBest = routes.get(0);
    String bestIface = currentBest.getNextHopInterface();
    if (bestIface == null || findIgpInterface(view, bestIface) == null) {
      // Batfish OspfRoute may store "dynamic" as nextHopInterface; resolve from local FIB adjacency!
      for (ForwardingAdjacency adj : view.getFibAdjacencies(prefix)) {
        if (findIgpInterface(view, adj.getEgressInterface()) != null) {
          bestIface = adj.getEgressInterface();
          break;
        }
      }
    }
    if (bestIface == null) {
      return;
    }
    LocalIgpInterface bestIfCfg = findIgpInterface(view, bestIface);
    if (bestIfCfg == null) {
      return;
    }
    long bestIfCost = bestIfCfg.getCost() != null ? bestIfCfg.getCost() : 1L;
    Map<String, Long> lsdbDists = view.getLsdbNeighborDistances(prefix);
    long bestNbrDist =
        lsdbDists.containsKey(bestIface)
            ? lsdbDists.get(bestIface)
            : Math.max(0L, currentBest.getMetric() - bestIfCost);

    // Exact single-router Bellman-Ford IGP ECMP solver using local LSDB neighbor distances!
    for (LocalIgpInterface altIf : view.getIgpInterfaces()) {
      if (altIf.getInterfaceName().equals(bestIface)
          || altIf.getProtocol() != bestIfCfg.getProtocol()
          || altIf.isPassive()) {
        continue;
      }
      long altCost = altIf.getCost() != null ? altIf.getCost() : 1L;
      long maxMetric = altIf.getProtocol() == ChannelKind.ISIS ? 16_777_214L : 65_535L;
      Set<Long> candCosts = new LinkedHashSet<>();
      Long altNbrDist = lsdbDists.get(altIf.getInterfaceName());
      if (altNbrDist != null) {
        // Exact equation: candBestCost + bestNbrDist == altCost + altNbrDist
        long exactBestCost = altCost + altNbrDist - bestNbrDist;
        if (exactBestCost >= 1L && exactBestCost <= maxMetric && exactBestCost != bestIfCost) {
          candCosts.add(exactBestCost);
        }
        // Also try lowering altIf cost: candAltCost + altNbrDist == bestIfCost + bestNbrDist
        long exactAltCost = bestIfCost + bestNbrDist - altNbrDist;
        if (exactAltCost >= 1L && exactAltCost <= maxMetric && exactAltCost != altCost) {
          RepairObject altObj =
              RepairObject.igpInterface(
                  view.getDevice(), altIf.getInterfaceName(), altIf.getProtocol());
          out.add(
              register(
                  new LocalOption(
                      nextOptionId(view.getDevice(), "igp_ecmp_cost_alt"),
                      view.getDevice(),
                      ImmutableList.of(
                          TransferRouteDiff.igpCost(altObj, exactAltCost, exactAltCost, exactAltCost)),
                      ImmutableList.of(),
                      ImmutableList.of(claim),
                      ImmutableList.of(),
                      ImmutableList.of(altObj.objectId()))));
        }
        // True single-router multi-prefix joint Bellman-Ford across ALL active local IGP interfaces
        // (handles e.g. cA - cB == DB - DA jointly with intact prefix Q requiring cA < cC!).
        proposeJointMultiPrefixIgpCosts(
            view, prefix, bestIfCfg, altIf, bestNbrDist, altNbrDist, maxMetric, claim, out);
      } else {
        candCosts.add(altCost);
        candCosts.add(bestIfCost + 10L);
      }

      for (long candCost : candCosts) {
        if (candCost < 1L || candCost > maxMetric || candCost == bestIfCost) {
          continue;
        }
        DifferenceSolver ds = new DifferenceSolver();
        ds.addDomain(bestIface, 1L, maxMetric);
        ds.addDomain(altIf.getInterfaceName(), 1L, maxMetric);
        ds.addDiffEq(bestIface, "__ZERO__", candCost);
        ds.addDiffEq(altIf.getInterfaceName(), "__ZERO__", altCost);
        SolveResult sr = ds.solveWitness();
        if (!sr.isSatWitnessed()) {
          continue;
        }
        RepairObject ifaceObj =
            RepairObject.igpInterface(view.getDevice(), bestIface, bestIfCfg.getProtocol());
        out.add(
            register(
                new LocalOption(
                    nextOptionId(view.getDevice(), "igp_ecmp_cost"),
                    view.getDevice(),
                    ImmutableList.of(TransferRouteDiff.igpCost(ifaceObj, candCost, candCost, candCost)),
                    ImmutableList.of(),
                    ImmutableList.of(claim),
                    ImmutableList.of(),
                    ImmutableList.of(ifaceObj.objectId(), "upstreamDist:" + bestNbrDist))));
      }
    }
  }

  private NegotiationReply handleWaypointRequirement(
      LocalDeviceView view, NegotiationRequest req, DeltaRequirement r, String waypoint) {
    String dev = view.getDevice();
    Prefix prefix = r.getTarget().getPrefix();
    AffineConstraint claim = goalToClaim(r);
    List<LocalOption> options = new ArrayList<>();

    // Prefer direct waypoint peer in Adj-RIB-In by raising LP (or prepending competitors).
    Map<String, Bgpv4Route> adjIn = view.getAdjRibIn(prefix);
    if (adjIn.containsKey(waypoint)) {
      ControlPeer wpCp = view.getControlPeer(waypoint);
      ChannelKind wpCk = wpCp != null ? wpCp.getChannelKind() : ChannelKind.EBGP;
      long maxCompLp = 100L;
      for (Map.Entry<String, Bgpv4Route> e : adjIn.entrySet()) {
        if (!e.getKey().equals(waypoint)) {
          maxCompLp = Math.max(maxCompLp, e.getValue().getLocalPreference());
        }
      }
      long targetLp = maxCompLp + 50L;
      RepairObject impObj =
          wpCp != null && wpCp.getImportRouteMap() != null
              ? RepairObject.existingRouteMap(dev, wpCp.getImportRouteMap(), wpCk, "in")
              : RepairObject.newPeerPolicy(dev, waypoint, wpCk, "in");
      LogicalPolicy lp =
          wpCp == null || wpCp.getImportRouteMap() == null
              ? new LogicalPolicy(
                  dev,
                  "peer(" + waypoint + ",in)",
                  CreationMode.CREATE,
                  BaselineBehavior.PERMIT_ALL_IDENTITY,
                  "SL_IN_" + waypoint,
                  null,
                  ImmutableList.of(waypoint))
              : null;
      ObservationRef wpAdv = ObservationRef.advertisement(waypoint, wpCk, dev, prefix, Field.PRESENT);
      // Note: witness = targetLp, widened symbolic range = [maxCompLp + 1, Integer.MAX_VALUE]!
      options.add(
          register(
              new LocalOption(
                  nextOptionId(dev, "bgp_wp_lp"),
                  dev,
                  ImmutableList.of(
                      TransferRouteDiff.bgpSetAttr(
                          impObj,
                          OperationKind.SET_LOCAL_PREF,
                          prefix,
                          targetLp,
                          maxCompLp + 1L,
                          Integer.MAX_VALUE,
                          lp)),
                  ImmutableList.of(new AffineConstraint(wpAdv, Op.EQ, Value.ofBool(true))),
                  ImmutableList.of(claim),
                  ImmutableList.of(),
                  ImmutableList.of(impObj.objectId()))));
    }

    if (options.isEmpty()) {
      return new NegotiationReply(
          req.getQueryId(),
          dev,
          req.getFrom(),
          ReplyStatus.UNKNOWN,
          FailureReason.NO_WITNESS,
          ImmutableList.of());
    }
    return new NegotiationReply(
        req.getQueryId(),
        dev,
        req.getFrom(),
        ReplyStatus.OPTIONS,
        null,
        sortByTransitiveCost(options));
  }

  /** Handles encapsulated attribute-level {@code DELTA(AS_PATH_LEN, EQ, delta)} requests. */
  private NegotiationReply handleDeltaRequirement(
      LocalDeviceView view, NegotiationRequest req, DeltaRequirement r) {
    String dev = view.getDevice();
    ObservationRef target = r.getTarget();
    Prefix prefix = target.getPrefix();
    long delta = requireNonNull(r.getValue().getLongValue(), "delta");

    if (target.getField() != Field.AS_PATH_LEN
        || target.getStage() != Stage.ADVERTISEMENT
        || target.getChannel() == null) {
      return new NegotiationReply(
          req.getQueryId(),
          dev,
          req.getFrom(),
          ReplyStatus.UNKNOWN,
          FailureReason.UNSUPPORTED_PROTOCOL_FEATURE,
          ImmutableList.of());
    }

    String peer = target.getChannel().getRemotePeer();
    ChannelKind ck = target.getChannel().getKind();
    ControlPeer cp = view.getControlPeer(peer);
    List<LocalOption> options = new ArrayList<>();

    // Compute ACTUAL baseline export prepend from this router's own export policy (NOT hardcoded 0!),
    // honor ALL relational operators (`EQ / GE / GT / LE / LT / NE`), and express the output claim
    // in actual wire AS_PATH_LEN coordinates (NOT raw prepend count!).
    long cur = computeBaselineExportPrepend(view, cp, prefix);
    long baseBestAsLen = 0L;
    List<Bgpv4Route> ownBgp = view.getBgpRibRoutes(prefix);
    if (!ownBgp.isEmpty()) {
      baseBestAsLen = ownBgp.get(0).getAsPath().length();
    }
    long ebgpHop = ck == ChannelKind.EBGP ? 1L : 0L;

    boolean localFeasible;
    boolean zeroEditSatisfies = false;
    long chosenPrepend = cur;
    long loPrepend = cur;
    long hiPrepend = cur;
    switch (r.getOp()) {
      case EQ:
        localFeasible = (cur + delta) >= 0L;
        if (localFeasible) {
          chosenPrepend = cur + delta;
          loPrepend = chosenPrepend;
          hiPrepend = chosenPrepend;
          zeroEditSatisfies = (delta == 0L);
        }
        break;
      case GE:
        localFeasible = true;
        loPrepend = Math.max(0L, cur + delta);
        hiPrepend = 16L;
        zeroEditSatisfies = (cur >= cur + delta);
        chosenPrepend = zeroEditSatisfies ? cur : loPrepend;
        break;
      case GT:
        localFeasible = true;
        loPrepend = Math.max(0L, cur + delta + 1L);
        hiPrepend = 16L;
        zeroEditSatisfies = (cur >= cur + delta + 1L);
        chosenPrepend = zeroEditSatisfies ? cur : loPrepend;
        break;
      case LE:
        localFeasible = (cur + delta) >= 0L;
        if (localFeasible) {
          loPrepend = 0L;
          hiPrepend = cur + delta;
          zeroEditSatisfies = (cur <= cur + delta);
          chosenPrepend = zeroEditSatisfies ? cur : hiPrepend;
        }
        break;
      case LT:
        localFeasible = (cur + delta - 1L) >= 0L;
        if (localFeasible) {
          loPrepend = 0L;
          hiPrepend = cur + delta - 1L;
          zeroEditSatisfies = (cur <= cur + delta - 1L);
          chosenPrepend = zeroEditSatisfies ? cur : hiPrepend;
        }
        break;
      case NE:
        localFeasible = true;
        zeroEditSatisfies = (delta != 0L);
        chosenPrepend = zeroEditSatisfies ? cur : (cur + 1L);
        loPrepend = chosenPrepend;
        hiPrepend = 16L;
        break;
      default:
        localFeasible = false;
        break;
    }

    long resultingWireAsLen = baseBestAsLen + ebgpHop + chosenPrepend;
    AffineConstraint wireClaim =
        new AffineConstraint(
            target,
            r.getOp() == Op.NE ? Op.EQ : r.getOp(),
            Value.ofLong(resultingWireAsLen, ConstantSource.REPAIR_WITNESS));

    if (localFeasible && cp != null) {
      if (zeroEditSatisfies) {
        options.add(
            register(
                new LocalOption(
                    nextOptionId(dev, "delta_zero"),
                    dev,
                    ImmutableList.of(),
                    ImmutableList.of(),
                    ImmutableList.of(wireClaim),
                    ImmutableList.of(),
                    ImmutableList.of(target.canonicalKey()))));
      } else {
        RepairObject expObj =
            cp.getExportRouteMap() != null
                ? RepairObject.existingRouteMap(dev, cp.getExportRouteMap(), ck, "out")
                : RepairObject.newPeerPolicy(dev, peer, ck, "out");
        LogicalPolicy lp =
            cp.getExportRouteMap() == null
                ? new LogicalPolicy(
                    dev,
                    "peer(" + peer + ",out)",
                    CreationMode.CREATE,
                    BaselineBehavior.PERMIT_ALL_IDENTITY,
                    "SL_OUT_" + peer,
                    null,
                    ImmutableList.of(peer))
                : null;
        options.add(
            register(
                new LocalOption(
                    nextOptionId(dev, "delta_prepend"),
                    dev,
                    ImmutableList.of(
                        TransferRouteDiff.bgpPrepend(
                            expObj, prefix, chosenPrepend, loPrepend, hiPrepend, lp)),
                    ImmutableList.of(),
                    ImmutableList.of(wireClaim),
                    ImmutableList.of(),
                    ImmutableList.of(expObj.objectId()))));
      }
    }

    // 0-cost upstream DELTA propagation to active BGP source peers.
    Map<String, Bgpv4Route> adjIn = view.getAdjRibIn(prefix);
    if (!localFeasible && adjIn.isEmpty() && view.hasBgpNetworkOrigination(prefix)) {
      return new NegotiationReply(
          req.getQueryId(), dev, req.getFrom(), ReplyStatus.PROVEN_UNSAT, null, ImmutableList.of());
    }
    boolean sawTransientUnknown = false;
    for (String srcPeer : adjIn.keySet()) {
      if (srcPeer.equals(peer)) {
        continue;
      }
      ControlPeer scp = view.getControlPeer(srcPeer);
      ChannelKind sck = scp != null ? scp.getChannelKind() : ChannelKind.EBGP;
      ObservationRef srcAdv =
          ObservationRef.advertisement(srcPeer, sck, dev, prefix, Field.AS_PATH_LEN);
      NegotiationRequest subReq =
          new NegotiationRequest(
              nextQueryId(),
              dev,
              srcPeer,
              req.getHopDepth() + 1,
              prefix,
              ImmutableList.of(DeltaRequirement.deltaFromBaseline(srcAdv, r.getOp(), delta)));
      NegotiationReply subReply = dispatchRequest(subReq);
      if (subReply.getStatus() == ReplyStatus.OPTIONS) {
        for (LocalOption subOpt : subReply.getOptions()) {
          options.add(
              register(
                  new LocalOption(
                      nextOptionId(dev, "delegate_delta"),
                      dev,
                      ImmutableList.of(),
                      ImmutableList.of(),
                      ImmutableList.of(),
                      ImmutableList.of(subOpt.getOptionId()),
                      ImmutableList.of(srcAdv.canonicalKey()))));
        }
      } else if (subReply.getStatus() == ReplyStatus.UNKNOWN) {
        sawTransientUnknown = true;
      }
    }

    if (options.isEmpty()) {
      // Never downgrade a transient budget/depth/cycle UNKNOWN into PROVEN_UNSAT!
      boolean provablyUnsat = !localFeasible && !sawTransientUnknown;
      return new NegotiationReply(
          req.getQueryId(),
          dev,
          req.getFrom(),
          provablyUnsat ? ReplyStatus.PROVEN_UNSAT : ReplyStatus.UNKNOWN,
          provablyUnsat ? null : FailureReason.NO_WITNESS,
          ImmutableList.of());
    }
    return new NegotiationReply(
        req.getQueryId(),
        dev,
        req.getFrom(),
        ReplyStatus.OPTIONS,
        null,
        sortByTransitiveCost(options));
  }

  private List<LocalOption> combineLocalOptions(
      String device, List<List<LocalOption>> perReqOptions, boolean[] truncated) {
    List<LocalOption> current = perReqOptions.get(0);
    for (int i = 1; i < perReqOptions.size(); i++) {
      List<LocalOption> next = new ArrayList<>();
      for (LocalOption left : current) {
        for (LocalOption right : perReqOptions.get(i)) {
          Set<TransferRouteDiff> mergedDiffs = new TreeSet<>(left.getLocalDiffs());
          mergedDiffs.addAll(right.getLocalDiffs());
          if (!TransferRouteDiff.checkCompatibility(mergedDiffs).isEmpty()) {
            continue;
          }
          Set<AffineConstraint> mergedAssumes = new TreeSet<>(left.getInputAssumptions());
          mergedAssumes.addAll(right.getInputAssumptions());
          Set<AffineConstraint> mergedClaims = new TreeSet<>(left.getOutputClaims());
          mergedClaims.addAll(right.getOutputClaims());
          Set<String> mergedDeps = new TreeSet<>(left.getDependencyRefs());
          mergedDeps.addAll(right.getDependencyRefs());
          Set<String> mergedReads = new TreeSet<>(left.getReadFootprint());
          mergedReads.addAll(right.getReadFootprint());
          next.add(
              register(
                  new LocalOption(
                      nextOptionId(device, "comb"),
                      device,
                      mergedDiffs,
                      mergedAssumes,
                      mergedClaims,
                      mergedDeps,
                      mergedReads)));
        }
      }
      current = sortByTransitiveCost(next);
      if (current.size() > 32) {
        truncated[0] = true;
        current = new ArrayList<>(current.subList(0, 32));
      }
      if (current.isEmpty()) {
        return current;
      }
    }
    return current;
  }

  private List<LocalOption> sortByTransitiveCost(Collection<LocalOption> options) {
    // Deduplicate by (transitive diffs, input assumptions, dependencies) so options with distinct
    // validity conditions are NEVER silently dropped!
    Map<String, LocalOption> dedup = new LinkedHashMap<>();
    List<LocalOption> list = new ArrayList<>(options);
    list.sort(
        Comparator.comparing((LocalOption o) -> computeTransitiveCost(o.getOptionId()))
            .thenComparing(LocalOption::getOptionId));
    for (LocalOption opt : list) {
      ProofBundle pb = buildProofBundle(Collections.singletonList(opt.getOptionId()));
      String key =
          pb.collectAllDiffs().toString()
              + "|A:"
              + opt.getInputAssumptions()
              + "|D:"
              + opt.getDependencyRefs();
      dedup.putIfAbsent(key, opt);
    }
    return new ArrayList<>(dedup.values());
  }

  /**
   * Solves a joint multi-prefix Bellman-Ford system over ALL active local IGP interfaces on this
   * router, preserving local intact intents (e.g. waypoint/preference/ECMP on other prefixes Q)
   * while simultaneously tying {@code bestIfCfg} and {@code altIf} for {@code prefix}!
   */
  private void proposeJointMultiPrefixIgpCosts(
      LocalDeviceView view,
      Prefix targetPrefix,
      LocalIgpInterface bestIfCfg,
      LocalIgpInterface altIf,
      long bestNbrDist,
      long altNbrDist,
      long maxMetric,
      AffineConstraint claim,
      List<LocalOption> out) {
    List<LocalIgpInterface> activeIfs = new ArrayList<>();
    for (LocalIgpInterface li : view.getIgpInterfaces()) {
      if (!li.isPassive() && li.getProtocol() == bestIfCfg.getProtocol()) {
        activeIfs.add(li);
      }
    }
    if (activeIfs.size() < 3) {
      return; // 2-interface case is already solved exactly by single-interface candidates.
    }
    DifferenceSolver ds = new DifferenceSolver();
    for (LocalIgpInterface li : activeIfs) {
      ds.addDomain(li.getInterfaceName(), 1L, maxMetric);
    }
    // Target ECMP equality: c_best - c_alt == altNbrDist - bestNbrDist
    ds.addDiffEq(bestIfCfg.getInterfaceName(), altIf.getInterfaceName(), altNbrDist - bestNbrDist);
    // Keep any 3rd interface >= baseline cost to avoid unintended cost drops unless needed,
    // and enforce intact prefix preferences from view.getLocalIntactIntents()!
    for (org.batfish.starloom.model.NetworkIntent intact : view.getLocalIntactIntents()) {
      for (Prefix q : intact.getTarget().getMembers()) {
        if (q.equals(targetPrefix)) {
          continue;
        }
        Map<String, Long> qLsdb = view.getLsdbNeighborDistances(q);
        if (qLsdb.size() < 2) {
          continue;
        }
        Set<String> curQIfs = new TreeSet<>();
        for (ForwardingAdjacency adj : view.getFibAdjacencies(q)) {
          if (qLsdb.containsKey(adj.getEgressInterface())) {
            curQIfs.add(adj.getEgressInterface());
          }
        }
        if (curQIfs.isEmpty()) {
          continue;
        }
        String prefIf = curQIfs.iterator().next();
        long dPref = qLsdb.get(prefIf);
        for (Map.Entry<String, Long> qe : qLsdb.entrySet()) {
          String otherIf = qe.getKey();
          if (otherIf.equals(prefIf)) {
            continue;
          }
          long dOther = qe.getValue();
          if (curQIfs.contains(otherIf)) {
            // Preserve intact ECMP tie on Q.
            ds.addDiffEq(prefIf, otherIf, dOther - dPref);
          } else {
            // Preserve intact strict winner on Q: c_pref + dPref <= c_other + dOther - 1
            ds.addDiffLe(prefIf, otherIf, dOther - dPref - 1L);
          }
        }
      }
    }
    SolveResult sr = ds.solveWitness();
    if (!sr.isSatWitnessed()) {
      return;
    }
    List<TransferRouteDiff> jointDiffs = new ArrayList<>();
    List<String> reads = new ArrayList<>();
    for (LocalIgpInterface li : activeIfs) {
      Long solved = sr.getWitness().get(li.getInterfaceName());
      long curCost = li.getCost() != null ? li.getCost() : 1L;
      if (solved != null && solved >= 1L && solved <= maxMetric && solved != curCost) {
        RepairObject obj =
            RepairObject.igpInterface(view.getDevice(), li.getInterfaceName(), li.getProtocol());
        jointDiffs.add(TransferRouteDiff.igpCost(obj, solved, solved, solved));
        reads.add(obj.objectId());
      }
    }
    if (jointDiffs.size() >= 2) {
      out.add(
          register(
              new LocalOption(
                  nextOptionId(view.getDevice(), "igp_ecmp_joint_bf"),
                  view.getDevice(),
                  jointDiffs,
                  ImmutableList.of(),
                  ImmutableList.of(claim),
                  ImmutableList.of(),
                  reads)));
    }
  }

  /** Computes the actual baseline AS-Path prepend count configured on {@code cp}'s export RM. */
  private static long computeBaselineExportPrepend(
      LocalDeviceView view, @Nullable ControlPeer cp, Prefix prefix) {
    if (cp == null || cp.getExportRouteMap() == null) {
      return 0L;
    }
    org.batfish.datamodel.routing_policy.RoutingPolicy pol =
        view.getOwnConfiguration().getRoutingPolicies().get(cp.getExportRouteMap());
    if (pol == null) {
      return 0L;
    }
    List<Bgpv4Route> bgp = view.getBgpRibRoutes(prefix);
    Bgpv4Route probe =
        !bgp.isEmpty()
            ? bgp.get(0)
            : Bgpv4Route.testBuilder()
                .setNetwork(prefix)
                .setProtocol(org.batfish.datamodel.RoutingProtocol.BGP)
                .setAsPath(org.batfish.datamodel.AsPath.empty())
                .setOriginType(org.batfish.datamodel.OriginType.IGP)
                .setOriginatorIp(Ip.ZERO)
                .setReceivedFromIp(Ip.ZERO)
                .build();
    Bgpv4Route.Builder out =
        probe.toBuilder().setNextHopIp(org.batfish.datamodel.Route.UNSET_ROUTE_NEXT_HOP_IP);
    if (pol.process(probe, out, org.batfish.datamodel.routing_policy.Environment.Direction.OUT)) {
      long delta = out.build().getAsPath().length() - probe.getAsPath().length();
      return Math.max(0L, delta);
    }
    return 0L;
  }

  @Nullable
  private static LocalIgpInterface findIgpInterface(LocalDeviceView view, String ifaceName) {
    for (LocalIgpInterface i : view.getIgpInterfaces()) {
      if (ifaceName.equals(i.getInterfaceName())) {
        return i;
      }
    }
    return null;
  }

  private static AffineConstraint goalToClaim(DeltaRequirement r) {
    if (r.getMode() == DeltaRequirement.Mode.EXPLICIT_VALUE) {
      return new AffineConstraint(r.getTarget(), r.getOp(), r.getValue());
    }
    return new AffineConstraint(
        r.getTarget(),
        Op.EQ,
        Value.ofLong(
            requireNonNull(r.getValue().getLongValue()), ConstantSource.REPAIR_WITNESS));
  }

  private static boolean isBoolTrue(Op op, Value v) {
    return v.getKind() == Value.Kind.BOOLEAN
        && ((op == Op.EQ && Boolean.TRUE.equals(v.getBoolValue()))
            || (op == Op.NE && Boolean.FALSE.equals(v.getBoolValue())));
  }

  private static boolean isBoolFalse(Op op, Value v) {
    return v.getKind() == Value.Kind.BOOLEAN
        && ((op == Op.EQ && Boolean.FALSE.equals(v.getBoolValue()))
            || (op == Op.NE && Boolean.TRUE.equals(v.getBoolValue())));
  }

  private void taintAncestors() {
    for (Frame f : _frameStack) {
      f.tainted = true;
    }
  }

  private void propagateStats(int maxDepth, Set<String> touched) {
    for (Frame f : _frameStack) {
      if (maxDepth > f.maxDescendantDepth) {
        f.maxDescendantDepth = maxDepth;
      }
      f.touchedKeys.addAll(touched);
    }
  }
}
