package org.batfish.starloom.core;

import static java.util.Objects.requireNonNull;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableMap;
import com.google.common.collect.ImmutableSortedMap;
import java.util.Collections;
import java.util.List;
import java.util.Map;
import java.util.SortedMap;
import javax.annotation.Nonnull;
import javax.annotation.Nullable;
import org.batfish.datamodel.Prefix;
import org.batfish.starloom.core.BgpAttributeRules.BgpRouteAttrs;
import org.batfish.starloom.core.DeviceSemantics.BgpCandidate;
import org.batfish.starloom.core.DeviceSemantics.BgpSelectionResult;
import org.batfish.starloom.core.DeviceSemantics.PolicyEvalTrace;
import org.batfish.starloom.core.DeviceSemantics.ResolvedFibEntry;
import org.batfish.starloom.core.ObservationRef.ChannelKind;

/**
 * Unified, deeply immutable per-device staged routing state shared across baseline initialization,
 * {@link SymbolicRouteSimulator}, {@link LocalDeviceView}, {@link SymbolicNegotiator}, and {@link
 * CertifiedContract} / {@link ContractVerifier}.
 *
 * <p>Explicitly separates every protocol stage:
 *
 * <pre>
 *   preImportBgpAds (ALL received wire ads, incl. import-denied!)
 *     -> importPolicyTraces -> postImportBgpCandidates -> bgpSelections
 *     -> mainRib -> resolvedFib (FORWARDING | LOCAL_ACCEPT | DISCARD | UNRESOLVED)
 *     -> exportPolicyTraces -> emittedBgpAds
 * </pre>
 */
public final class DeviceState {

  /** Network-level simulation convergence status (never silently treats max-rounds truncation as converged!). */
  public enum ConvergenceStatus {
    /** Fixed point reached with exact value-equality across all staged candidates. */
    CONVERGED,
    /** Explicit state cycle / oscillation detected during BGP propagation. */
    NON_CONVERGED_OSCILLATION,
    /** Hit round budget before reaching a fixed point. */
    TRUNCATED_MAX_ROUNDS
  }

  /** Immutable wire BGP advertisement received from a direct peer before import policy runs. */
  public static final class PreImportBgpAd {
    @Nonnull public final String sender;
    @Nonnull public final ChannelKind channelKind;
    @Nullable public final String sessionId;
    @Nonnull public final BgpRouteAttrs wireAdv;
    @Nonnull public final BgpRouteAttrs preImportAttrs;
    public final boolean acceptedByImport;
    @Nonnull public final PolicyEvalTrace importTrace;

    public PreImportBgpAd(
        @Nonnull String sender,
        @Nonnull ChannelKind channelKind,
        @Nullable String sessionId,
        @Nonnull BgpRouteAttrs wireAdv,
        @Nonnull BgpRouteAttrs preImportAttrs,
        boolean acceptedByImport,
        @Nonnull PolicyEvalTrace importTrace) {
      this.sender = requireNonNull(sender, "sender");
      this.channelKind = requireNonNull(channelKind, "channelKind");
      this.sessionId = sessionId;
      this.wireAdv = requireNonNull(wireAdv, "wireAdv");
      this.preImportAttrs = requireNonNull(preImportAttrs, "preImportAttrs");
      this.acceptedByImport = acceptedByImport;
      this.importTrace = requireNonNull(importTrace, "importTrace");
    }
  }

  /** Immutable BGP advertisement emitted by this device toward a peer (with export trace). */
  public static final class EmittedBgpAd {
    @Nonnull public final String receiver;
    @Nonnull public final ChannelKind channelKind;
    @Nullable public final String sessionId;
    @Nonnull public final Prefix prefix;
    public final boolean permitted;
    @Nullable public final BgpRouteAttrs wireAdv;
    @Nonnull public final PolicyEvalTrace exportTrace;

    public EmittedBgpAd(
        @Nonnull String receiver,
        @Nonnull ChannelKind channelKind,
        @Nullable String sessionId,
        @Nonnull Prefix prefix,
        boolean permitted,
        @Nullable BgpRouteAttrs wireAdv,
        @Nonnull PolicyEvalTrace exportTrace) {
      this.receiver = requireNonNull(receiver, "receiver");
      this.channelKind = requireNonNull(channelKind, "channelKind");
      this.sessionId = sessionId;
      this.prefix = requireNonNull(prefix, "prefix");
      this.permitted = permitted;
      this.wireAdv = wireAdv;
      this.exportTrace = requireNonNull(exportTrace, "exportTrace");
    }
  }

  @Nonnull private final String _device;
  private final long _revision;
  @Nonnull private final ImmutableSortedMap<Prefix, ImmutableSortedMap<String, PreImportBgpAd>> _preImportBgpAds;
  @Nonnull private final ImmutableSortedMap<Prefix, ImmutableSortedMap<String, BgpCandidate>> _postImportBgpCandidates;
  @Nonnull private final ImmutableSortedMap<Prefix, BgpSelectionResult> _bgpSelections;
  @Nonnull private final ImmutableSortedMap<Prefix, ResolvedFibEntry> _resolvedFib;
  @Nonnull private final ImmutableSortedMap<Prefix, ImmutableList<EmittedBgpAd>> _emittedBgpAds;
  @Nonnull private final ImmutableSortedMap<String, ImmutableSortedMap<Prefix, Long>> _localLsdbNeighborDistances;

  public DeviceState(
      @Nonnull String device,
      long revision,
      @Nonnull Map<Prefix, ? extends Map<String, PreImportBgpAd>> preImportBgpAds,
      @Nonnull Map<Prefix, ? extends Map<String, BgpCandidate>> postImportBgpCandidates,
      @Nonnull Map<Prefix, BgpSelectionResult> bgpSelections,
      @Nonnull Map<Prefix, ResolvedFibEntry> resolvedFib,
      @Nonnull Map<Prefix, ? extends List<EmittedBgpAd>> emittedBgpAds,
      @Nonnull Map<String, ? extends Map<Prefix, Long>> localLsdbNeighborDistances) {
    _device = requireNonNull(device, "device");
    _revision = revision;

    ImmutableSortedMap.Builder<Prefix, ImmutableSortedMap<String, PreImportBgpAd>> preB =
        ImmutableSortedMap.naturalOrder();
    for (Map.Entry<Prefix, ? extends Map<String, PreImportBgpAd>> e : preImportBgpAds.entrySet()) {
      preB.put(e.getKey(), ImmutableSortedMap.copyOf(e.getValue()));
    }
    _preImportBgpAds = preB.build();

    ImmutableSortedMap.Builder<Prefix, ImmutableSortedMap<String, BgpCandidate>> postB =
        ImmutableSortedMap.naturalOrder();
    for (Map.Entry<Prefix, ? extends Map<String, BgpCandidate>> e : postImportBgpCandidates.entrySet()) {
      postB.put(e.getKey(), ImmutableSortedMap.copyOf(e.getValue()));
    }
    _postImportBgpCandidates = postB.build();

    _bgpSelections = ImmutableSortedMap.copyOf(bgpSelections);
    _resolvedFib = ImmutableSortedMap.copyOf(resolvedFib);

    ImmutableSortedMap.Builder<Prefix, ImmutableList<EmittedBgpAd>> emitB =
        ImmutableSortedMap.naturalOrder();
    for (Map.Entry<Prefix, ? extends List<EmittedBgpAd>> e : emittedBgpAds.entrySet()) {
      emitB.put(e.getKey(), ImmutableList.copyOf(e.getValue()));
    }
    _emittedBgpAds = emitB.build();

    ImmutableSortedMap.Builder<String, ImmutableSortedMap<Prefix, Long>> lsdbB =
        ImmutableSortedMap.naturalOrder();
    for (Map.Entry<String, ? extends Map<Prefix, Long>> e : localLsdbNeighborDistances.entrySet()) {
      lsdbB.put(e.getKey(), ImmutableSortedMap.copyOf(e.getValue()));
    }
    _localLsdbNeighborDistances = lsdbB.build();
  }

  @Nonnull
  public String getDevice() {
    return _device;
  }

  public long getRevision() {
    return _revision;
  }

  /** ALL received wire BGP ads for {@code prefix} (including import-denied ads!). */
  @Nonnull
  public SortedMap<String, PreImportBgpAd> getPreImportBgpAds(@Nonnull Prefix prefix) {
    return _preImportBgpAds.getOrDefault(prefix, ImmutableSortedMap.of());
  }

  @Nonnull
  public SortedMap<Prefix, ImmutableSortedMap<String, PreImportBgpAd>> getAllPreImportBgpAds() {
    return _preImportBgpAds;
  }

  @Nonnull
  public SortedMap<String, BgpCandidate> getPostImportBgpCandidates(@Nonnull Prefix prefix) {
    return _postImportBgpCandidates.getOrDefault(prefix, ImmutableSortedMap.of());
  }

  @Nonnull
  public SortedMap<Prefix, ImmutableSortedMap<String, BgpCandidate>> getAllPostImportBgpCandidates() {
    return _postImportBgpCandidates;
  }

  @Nullable
  public BgpSelectionResult getBgpSelection(@Nonnull Prefix prefix) {
    return _bgpSelections.get(prefix);
  }

  @Nonnull
  public SortedMap<Prefix, BgpSelectionResult> getAllBgpSelections() {
    return _bgpSelections;
  }

  /** Unified LPM FIB lookup for {@code targetPrefix}. */
  @Nullable
  public ResolvedFibEntry resolveFibLpm(@Nonnull Prefix targetPrefix) {
    Map.Entry<Prefix, ResolvedFibEntry> hit =
        DeviceSemantics.lpmLookupPrefix(_resolvedFib, targetPrefix);
    return hit == null ? null : hit.getValue();
  }

  @Nonnull
  public SortedMap<Prefix, ResolvedFibEntry> getAllResolvedFib() {
    return _resolvedFib;
  }

  @Nonnull
  public List<EmittedBgpAd> getEmittedBgpAds(@Nonnull Prefix prefix) {
    return _emittedBgpAds.getOrDefault(prefix, ImmutableList.of());
  }

  @Nonnull
  public SortedMap<Prefix, ImmutableList<EmittedBgpAd>> getAllEmittedBgpAds() {
    return _emittedBgpAds;
  }

  @Nonnull
  public Map<Prefix, Long> getLocalLsdbNeighborDistances(@Nonnull String neighbor) {
    return _localLsdbNeighborDistances.getOrDefault(neighbor, ImmutableSortedMap.of());
  }

  @Nonnull
  public SortedMap<String, ImmutableSortedMap<Prefix, Long>> getAllLocalLsdbNeighborDistances() {
    return _localLsdbNeighborDistances;
  }

  /** Immutable network-wide collection of per-device states + convergence status. */
  public static final class NetworkState {
    private final long _revision;
    @Nonnull private final ConvergenceStatus _convergenceStatus;
    private final int _bgpRoundsExecuted;
    @Nonnull private final ImmutableSortedMap<String, DeviceState> _devices;

    public NetworkState(
        long revision,
        @Nonnull ConvergenceStatus convergenceStatus,
        int bgpRoundsExecuted,
        @Nonnull Map<String, DeviceState> devices) {
      _revision = revision;
      _convergenceStatus = requireNonNull(convergenceStatus, "convergenceStatus");
      _bgpRoundsExecuted = bgpRoundsExecuted;
      _devices = ImmutableSortedMap.copyOf(devices);
    }

    public long getRevision() {
      return _revision;
    }

    @Nonnull
    public ConvergenceStatus getConvergenceStatus() {
      return _convergenceStatus;
    }

    public boolean isConverged() {
      return _convergenceStatus == ConvergenceStatus.CONVERGED;
    }

    public int getBgpRoundsExecuted() {
      return _bgpRoundsExecuted;
    }

    @Nullable
    public DeviceState getDeviceState(@Nonnull String device) {
      return _devices.get(device);
    }

    @Nonnull
    public ImmutableMap<String, DeviceState> getAllDeviceStates() {
      return _devices;
    }

    @Nonnull
    public static NetworkState empty(long revision) {
      return new NetworkState(revision, ConvergenceStatus.CONVERGED, 0, Collections.emptyMap());
    }
  }
}
