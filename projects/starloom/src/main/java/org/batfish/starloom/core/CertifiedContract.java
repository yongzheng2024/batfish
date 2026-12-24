package org.batfish.starloom.core;

import static java.util.Objects.requireNonNull;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableSortedMap;
import com.google.common.collect.ImmutableSortedSet;
import java.math.BigInteger;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Collection;
import java.util.Collections;
import java.util.Deque;
import java.util.HashSet;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Objects;
import java.util.Set;
import java.util.SortedMap;
import java.util.SortedSet;
import java.util.TreeMap;
import java.util.TreeSet;
import javax.annotation.Nonnull;
import javax.annotation.Nullable;
import org.batfish.datamodel.Prefix;
import org.batfish.datamodel.RoutingProtocol;
import org.batfish.datamodel.bgp.community.StandardCommunity;
import org.batfish.starloom.core.BgpAttributeRules.BgpRouteAttrs;
import org.batfish.starloom.core.CapabilityProfile.CertificationStatus;
import org.batfish.starloom.core.ContractVerifier.VerificationReport;
import org.batfish.starloom.core.DeviceSemantics.BgpCandidate;
import org.batfish.starloom.core.DeviceSemantics.BgpSelectionResult;
import org.batfish.starloom.core.DeviceSemantics.DefeatedCompetitor;
import org.batfish.starloom.core.DeviceSemantics.FibStatus;
import org.batfish.starloom.core.DeviceSemantics.ResolvedFibEntry;
import org.batfish.starloom.core.DeviceState.EmittedBgpAd;
import org.batfish.starloom.core.DeviceState.PreImportBgpAd;
import org.batfish.starloom.core.ObservationRef.ChannelKind;
import org.batfish.starloom.core.ObservationRef.Field;
import org.batfish.starloom.core.SymbolicExpr.AffineConstraint;
import org.batfish.starloom.core.SymbolicExpr.ConstantSource;
import org.batfish.starloom.core.SymbolicExpr.Op;
import org.batfish.starloom.core.SymbolicExpr.Value;
import org.batfish.starloom.core.SymbolicRouteSimulator.ConvergedRoute;
import org.batfish.starloom.core.SymbolicRouteSimulator.IgpCandidate;
import org.batfish.starloom.core.SymbolicRouteSimulator.SimulationResult;
import org.batfish.starloom.core.TransferRouteDiff.RepairObject;
import org.batfish.starloom.model.NetworkIntent;
import org.batfish.starloom.model.SpecPredicate;

/**
 * Two-layer certified per-slice symbolic Assume-Guarantee contract ({@link BehaviorContract} +
 * {@link RealizabilityCertificate}), synthesized via Bidirectional Phase A/B/C closure +
 * demand-driven pruning over {@link DeviceState} / {@link DeviceSemantics} and independently
 * audited by {@link ContractVerifier}.
 *
 * <ul>
 *   <li><b>Layer 1 — {@link BehaviorContract}</b> (normative SpecLoom specification): pure
 *       router-slice I/O symbolic boundary {@code A_R => G_R} over 2-stage {@code OVERALL_BEST}
 *       slices ({@code Slice(R) = {peer.export(->R)} U {R.import, R.best, R.fib}}), multipath
 *       {@link RouteCase} disjunctions, exhaustive 1-hop {@link PeerBoundaryAssumption}s, a
 *       {@code modified} slice indicator, and optional protocol-level {@code affectedEdges} hints
 *       — completely free of configuration-object lock-in so SpecLoom retains full object-level
 *       programmable repair freedom.
 *   <li><b>Layer 2 — {@link RealizabilityCertificate}</b> (internal constructive proof evidence):
 *       a verified normalized protocol-level {@link TransferRouteDiff} witness realization,
 *       upstream provider dependency edges, {@link CertificationStatus}, and proof justifications.
 * </ul>
 */
public final class CertifiedContract {

  /**
   * One branch of a device's {@code OVERALL_BEST} route for a prefix (single-path has 1 case;
   * {@code k}-way multipath has {@code k} cases combined by disjunction {@code Case_1 OR ... OR
   * Case_k}, matching SpecLens's {@code RouteAssumptionCase} semantics).
   */
  public static final class RouteCase implements Comparable<RouteCase> {
    @Nonnull private final String _device;
    @Nonnull private final Prefix _prefix;
    @Nullable private final String _viaPeer;
    @Nonnull private final ImmutableSortedSet<AffineConstraint> _routeConstraints;
    @Nonnull private final ImmutableSortedSet<String> _routeOrigins;

    public RouteCase(
        @Nonnull String device,
        @Nonnull Prefix prefix,
        @Nullable String viaPeer,
        @Nonnull Collection<AffineConstraint> routeConstraints,
        @Nonnull Collection<String> routeOrigins) {
      _device = requireNonNull(device, "device");
      _prefix = requireNonNull(prefix, "prefix");
      _viaPeer = viaPeer;
      _routeConstraints = ImmutableSortedSet.copyOf(routeConstraints);
      _routeOrigins = ImmutableSortedSet.copyOf(routeOrigins);
    }

    @Nonnull
    public String getDevice() {
      return _device;
    }

    @Nonnull
    public Prefix getPrefix() {
      return _prefix;
    }

    @Nullable
    public String getViaPeer() {
      return _viaPeer;
    }

    @Nonnull
    public SortedSet<AffineConstraint> getRouteConstraints() {
      return _routeConstraints;
    }

    /** Routers already on this route's AS-path/origin chain (for per-branch BGP loop prevention). */
    @Nonnull
    public SortedSet<String> getRouteOrigins() {
      return _routeOrigins;
    }

    @Nonnull
    public String canonicalKey() {
      return _device + "|" + _prefix + "|" + (_viaPeer == null ? "<LOCAL>" : _viaPeer) + "|" + _routeConstraints;
    }

    @Override
    public int compareTo(@Nonnull RouteCase other) {
      return canonicalKey().compareTo(other.canonicalKey());
    }

    @Override
    public boolean equals(Object o) {
      if (this == o) {
        return true;
      }
      if (!(o instanceof RouteCase)) {
        return false;
      }
      RouteCase that = (RouteCase) o;
      return _device.equals(that._device)
          && _prefix.equals(that._prefix)
          && Objects.equals(_viaPeer, that._viaPeer)
          && _routeConstraints.equals(that._routeConstraints)
          && _routeOrigins.equals(that._routeOrigins);
    }

    @Override
    public int hashCode() {
      return Objects.hash(_device, _prefix, _viaPeer, _routeConstraints, _routeOrigins);
    }

    @Override
    public String toString() {
      String src = _viaPeer == null ? "local" : "via " + _viaPeer;
      return "(" + src + ": " + _routeConstraints + ", origins=" + _routeOrigins + ")";
    }
  }

  /**
   * Exhaustive per-(direct peer, prefix) boundary assumption entering a 2-stage slice {@code
   * Slice(R)}, coupling the peer's {@code OVERALL_BEST} {@link RouteCase}(s) (disjunctive when
   * multipath) with its boundary {@code CONTROL-FORWARDING(peer -> R)} state.
   */
  public static final class PeerBoundaryAssumption implements Comparable<PeerBoundaryAssumption> {
    public enum Role {
      UPSTREAM_ADVERTISES,
      DOWNSTREAM_LOOP_BLOCKED,
      ABSENT
    }

    @Nonnull private final String _peer;
    @Nonnull private final Prefix _prefix;
    @Nonnull private final Role _role;
    private final boolean _peerForwardsToLocal;
    @Nonnull private final ImmutableList<RouteCase> _peerRouteCases;

    public PeerBoundaryAssumption(
        @Nonnull String peer,
        @Nonnull Prefix prefix,
        @Nonnull Role role,
        boolean peerForwardsToLocal,
        @Nonnull List<RouteCase> peerRouteCases) {
      _peer = requireNonNull(peer, "peer");
      _prefix = requireNonNull(prefix, "prefix");
      _role = requireNonNull(role, "role");
      _peerForwardsToLocal = peerForwardsToLocal;
      _peerRouteCases = ImmutableList.copyOf(peerRouteCases);
    }

    @Nonnull
    public String getPeer() {
      return _peer;
    }

    @Nonnull
    public Prefix getPrefix() {
      return _prefix;
    }

    @Nonnull
    public Role getRole() {
      return _role;
    }

    public boolean isPeerForwardsToLocal() {
      return _peerForwardsToLocal;
    }

    @Nonnull
    public List<RouteCase> getPeerRouteCases() {
      return _peerRouteCases;
    }

    @Override
    public int compareTo(@Nonnull PeerBoundaryAssumption other) {
      int c = _peer.compareTo(other._peer);
      if (c != 0) {
        return c;
      }
      return _prefix.compareTo(other._prefix);
    }

    @Override
    public boolean equals(Object o) {
      if (this == o) {
        return true;
      }
      if (!(o instanceof PeerBoundaryAssumption)) {
        return false;
      }
      PeerBoundaryAssumption that = (PeerBoundaryAssumption) o;
      return _peerForwardsToLocal == that._peerForwardsToLocal
          && _peer.equals(that._peer)
          && _prefix.equals(that._prefix)
          && _role == that._role
          && _peerRouteCases.equals(that._peerRouteCases);
    }

    @Override
    public int hashCode() {
      return Objects.hash(_peer, _prefix, _role, _peerForwardsToLocal, _peerRouteCases);
    }
  }

  /** Layer 1 (Normative): pure router-slice I/O symbolic behavior contract delivered to SpecLoom. */
  public static final class BehaviorContract {
    @Nonnull private final String _owner;
    @Nonnull private final String _vrf;
    @Nonnull private final String _semanticsProfile;
    private final boolean _modified;
    @Nonnull private final ImmutableSortedSet<String> _affectedEdges;
    @Nonnull private final ImmutableSortedSet<Prefix> _repairPrefixes;
    @Nonnull private final ImmutableSortedSet<Prefix> _protectedPrefixes;
    @Nonnull private final ImmutableSortedSet<AffineConstraint> _assumptions;
    @Nonnull private final ImmutableSortedSet<AffineConstraint> _guarantees;
    @Nonnull private final ImmutableSortedSet<String> _coveredIntentIds;
    @Nonnull private final ImmutableSortedMap<Prefix, ImmutableList<RouteCase>> _guaranteedRouteCases;
    @Nonnull private final ImmutableList<PeerBoundaryAssumption> _peerBoundaryAssumptions;

    public BehaviorContract(
        @Nonnull String owner,
        @Nonnull String vrf,
        @Nonnull String semanticsProfile,
        boolean modified,
        @Nonnull Collection<String> affectedEdges,
        @Nonnull Collection<Prefix> repairPrefixes,
        @Nonnull Collection<Prefix> protectedPrefixes,
        @Nonnull Collection<AffineConstraint> assumptions,
        @Nonnull Collection<AffineConstraint> guarantees,
        @Nonnull Collection<String> coveredIntentIds,
        @Nonnull Map<Prefix, ? extends List<RouteCase>> guaranteedRouteCases,
        @Nonnull Collection<PeerBoundaryAssumption> peerBoundaryAssumptions) {
      _owner = requireNonNull(owner, "owner");
      _vrf = requireNonNull(vrf, "vrf");
      _semanticsProfile = requireNonNull(semanticsProfile, "semanticsProfile");
      _modified = modified;
      _affectedEdges = ImmutableSortedSet.copyOf(affectedEdges);
      _repairPrefixes = ImmutableSortedSet.copyOf(repairPrefixes);
      _protectedPrefixes = ImmutableSortedSet.copyOf(protectedPrefixes);
      _assumptions = ImmutableSortedSet.copyOf(assumptions);
      _guarantees = ImmutableSortedSet.copyOf(guarantees);
      _coveredIntentIds = ImmutableSortedSet.copyOf(coveredIntentIds);
      ImmutableSortedMap.Builder<Prefix, ImmutableList<RouteCase>> rcB =
          ImmutableSortedMap.naturalOrder();
      for (Map.Entry<Prefix, ? extends List<RouteCase>> e : guaranteedRouteCases.entrySet()) {
        rcB.put(e.getKey(), ImmutableList.copyOf(e.getValue()));
      }
      _guaranteedRouteCases = rcB.build();
      List<PeerBoundaryAssumption> sortedPeers = new ArrayList<>(peerBoundaryAssumptions);
      Collections.sort(sortedPeers);
      _peerBoundaryAssumptions = ImmutableList.copyOf(sortedPeers);
    }

    @Nonnull
    public SortedMap<Prefix, ImmutableList<RouteCase>> getGuaranteedRouteCases() {
      return _guaranteedRouteCases;
    }

    @Nonnull
    public List<PeerBoundaryAssumption> getPeerBoundaryAssumptions() {
      return _peerBoundaryAssumptions;
    }

    @Nonnull
    public String getOwner() {
      return _owner;
    }

    @Nonnull
    public String getVrf() {
      return _vrf;
    }

    @Nonnull
    public String getSemanticsProfile() {
      return _semanticsProfile;
    }

    /** True iff this slice requires configuration changes relative to the baseline snapshot. */
    public boolean isModified() {
      return _modified;
    }

    /**
     * Optional, purely protocol-level affected control-plane edge/hook hints (e.g. {@code
     * "r2->r3 (EBGP)"}), never locking SpecLoom to specific configuration objects.
     */
    @Nonnull
    public SortedSet<String> getAffectedEdges() {
      return _affectedEdges;
    }

    @Nonnull
    public SortedSet<Prefix> getRepairPrefixes() {
      return _repairPrefixes;
    }

    /** Note: protected prefixes are scoped to THIS device's intact obligations (may overlap repairPrefixes!). */
    @Nonnull
    public SortedSet<Prefix> getProtectedPrefixes() {
      return _protectedPrefixes;
    }

    @Nonnull
    public SortedSet<AffineConstraint> getAssumptions() {
      return _assumptions;
    }

    @Nonnull
    public SortedSet<AffineConstraint> getGuarantees() {
      return _guarantees;
    }

    @Nonnull
    public SortedSet<String> getCoveredIntentIds() {
      return _coveredIntentIds;
    }
  }

  /** Layer 2 (Evidence): constructive realizability witness &amp; machine-checkable proof metadata. */
  public static final class RealizabilityCertificate {
    @Nonnull private final ImmutableList<TransferRouteDiff> _realizationDiffs;
    @Nonnull private final ImmutableSortedSet<String> _providerDependencies;
    @Nonnull private final CertificationStatus _status;
    @Nonnull private final ImmutableList<String> _proofNotes;

    public RealizabilityCertificate(
        @Nonnull Collection<TransferRouteDiff> realizationDiffs,
        @Nonnull Collection<String> providerDependencies,
        @Nonnull CertificationStatus status,
        @Nonnull Collection<String> proofNotes) {
      _realizationDiffs = ImmutableList.copyOf(realizationDiffs);
      _providerDependencies = ImmutableSortedSet.copyOf(providerDependencies);
      _status = requireNonNull(status, "status");
      _proofNotes = ImmutableList.copyOf(proofNotes);
    }

    /** Normalized witness diffs proving {@link BehaviorContract} is non-vacuously realizable. */
    @Nonnull
    public List<TransferRouteDiff> getRealizationDiffs() {
      return _realizationDiffs;
    }

    @Nonnull
    public SortedSet<String> getProviderDependencies() {
      return _providerDependencies;
    }

    @Nonnull
    public CertificationStatus getStatus() {
      return _status;
    }

    @Nonnull
    public List<String> getProofNotes() {
      return _proofNotes;
    }
  }

  /** Aggregated synthesis and independent verification bundle across all router slices. */
  public static final class SynthesisBundle {
    @Nonnull private final ImmutableSortedMap<String, CertifiedContract> _contractsByDevice;
    @Nonnull private final CertificationStatus _status;
    private final boolean _compositionalDischargeCertified;
    private final boolean _fibAcyclic;
    @Nonnull private final ImmutableList<String> _certificationErrors;

    public SynthesisBundle(
        Map<String, CertifiedContract> contractsByDevice,
        CertificationStatus status,
        boolean compositionalDischargeCertified,
        boolean fibAcyclic,
        List<String> certificationErrors) {
      _contractsByDevice = ImmutableSortedMap.copyOf(contractsByDevice);
      _status = requireNonNull(status, "status");
      _compositionalDischargeCertified = compositionalDischargeCertified;
      _fibAcyclic = fibAcyclic;
      _certificationErrors = ImmutableList.copyOf(certificationErrors);
    }

    @Nonnull
    public SortedMap<String, CertifiedContract> getContractsByDevice() {
      return _contractsByDevice;
    }

    /** Returns the subset of slices that require repair relative to the baseline configuration. */
    @Nonnull
    public SortedSet<String> getModifiedSlices() {
      Set<String> modified = new TreeSet<>();
      for (Map.Entry<String, CertifiedContract> e : _contractsByDevice.entrySet()) {
        if (e.getValue().isModified()) {
          modified.add(e.getKey());
        }
      }
      return ImmutableSortedSet.copyOf(modified);
    }

    @Nonnull
    public CertificationStatus getStatus() {
      return _status;
    }

    public boolean isCompositionalDischargeCertified() {
      return _compositionalDischargeCertified;
    }

    public boolean isFibAcyclic() {
      return _fibAcyclic;
    }

    public boolean isFullyCertified() {
      return _status == CertificationStatus.CERTIFIED
          && _compositionalDischargeCertified
          && _fibAcyclic
          && _certificationErrors.isEmpty();
    }

    @Nonnull
    public List<String> getCertificationErrors() {
      return _certificationErrors;
    }
  }

  @Nonnull private final BehaviorContract _behaviorContract;
  @Nonnull private final RealizabilityCertificate _certificate;
  @Nonnull private final ImmutableSortedSet<AffineConstraint> _unconditionalGuarantees;

  public CertifiedContract(
      @Nonnull BehaviorContract behaviorContract,
      @Nonnull RealizabilityCertificate certificate) {
    this(behaviorContract, certificate, Collections.emptySet());
  }

  public CertifiedContract(
      @Nonnull BehaviorContract behaviorContract,
      @Nonnull RealizabilityCertificate certificate,
      @Nonnull Collection<AffineConstraint> unconditionalGuarantees) {
    _behaviorContract = requireNonNull(behaviorContract, "behaviorContract");
    _certificate = requireNonNull(certificate, "certificate");
    _unconditionalGuarantees = ImmutableSortedSet.copyOf(unconditionalGuarantees);
  }

  /**
   * Subset of {@link #getGuarantees()} tagged as unconditional protocol invariants (must still be
   * independently verified by {@link ContractVerifier} before being granted DAG in-degree 0).
   */
  @Nonnull
  public SortedSet<AffineConstraint> getUnconditionalGuarantees() {
    return _unconditionalGuarantees;
  }

  @Nonnull
  public BehaviorContract getBehaviorContract() {
    return _behaviorContract;
  }

  @Nonnull
  public RealizabilityCertificate getCertificate() {
    return _certificate;
  }

  @Nonnull
  public CertificationStatus getStatus() {
    return _certificate.getStatus();
  }

  @Nonnull
  public String getOwner() {
    return _behaviorContract.getOwner();
  }

  public boolean isModified() {
    return _behaviorContract.isModified();
  }

  @Nonnull
  public SortedSet<String> getAffectedEdges() {
    return _behaviorContract.getAffectedEdges();
  }

  @Nonnull
  public SortedSet<Prefix> getRepairPrefixes() {
    return _behaviorContract.getRepairPrefixes();
  }

  @Nonnull
  public SortedSet<Prefix> getProtectedPrefixes() {
    return _behaviorContract.getProtectedPrefixes();
  }

  @Nonnull
  public SortedSet<AffineConstraint> getAssumptions() {
    return _behaviorContract.getAssumptions();
  }

  @Nonnull
  public SortedSet<AffineConstraint> getGuarantees() {
    return _behaviorContract.getGuarantees();
  }

  private static final class Builder {
    final String owner;
    boolean modified;
    final Set<String> affectedEdges = new TreeSet<>();
    final Set<Prefix> repairPrefixes = new TreeSet<>();
    final Set<Prefix> protectedPrefixes = new TreeSet<>();
    final Set<AffineConstraint> assumptions = new LinkedHashSet<>();
    final Set<AffineConstraint> guarantees = new LinkedHashSet<>();
    final Set<AffineConstraint> unconditionalGuarantees = new LinkedHashSet<>();
    final Set<String> coveredIntentIds = new TreeSet<>();
    final List<TransferRouteDiff> realizationDiffs = new ArrayList<>();
    final List<String> proofNotes = new ArrayList<>();
    final Map<Prefix, List<RouteCase>> guaranteedRouteCases = new TreeMap<>();
    final List<PeerBoundaryAssumption> peerBoundaryAssumptions = new ArrayList<>();

    Builder(String owner) {
      this.owner = owner;
    }

    CertifiedContract build(CertificationStatus status) {
      Set<String> providers = new TreeSet<>();
      for (AffineConstraint a : assumptions) {
        if (!owner.equals(a.getLhs().getOwner())) {
          providers.add(a.getLhs().getOwner());
        }
        if (a.getRhs().getKind() == Value.Kind.RELATIVE_REF && a.getRhs().getRefObs() != null) {
          String ro = a.getRhs().getRefObs().getOwner();
          if (!owner.equals(ro)) {
            providers.add(ro);
          }
        }
      }
      BehaviorContract bc =
          new BehaviorContract(
              owner,
              "default",
              CapabilityProfile.PROFILE_VERSION,
              modified,
              affectedEdges,
              repairPrefixes,
              protectedPrefixes,
              assumptions,
              guarantees,
              coveredIntentIds,
              guaranteedRouteCases,
              peerBoundaryAssumptions);
      RealizabilityCertificate cert =
          new RealizabilityCertificate(realizationDiffs, providers, status, proofNotes);
      return new CertifiedContract(bc, cert, unconditionalGuarantees);
    }
  }

  /**
   * Synthesizes two-layer per-device 2-stage {@code OVERALL_BEST} symbolic contracts
   * ({@code Slice(R) = {peer.export(->R)} U {R.import, R.best, R.fib}}) via Bidirectional Phase
   * A/B/C closure over {@link DeviceState} and audits them independently via {@link
   * ContractVerifier}.
   */
  @Nonnull
  public static SynthesisBundle synthesizeAndCertify(
      @Nonnull SimulationResult sim,
      @Nonnull Collection<TransferRouteDiff> appliedDiffs,
      @Nonnull Collection<NetworkIntent> allIntents,
      @Nonnull Collection<NetworkIntent> initiallyViolated) {
    requireNonNull(sim, "sim");
    requireNonNull(appliedDiffs, "appliedDiffs");
    requireNonNull(allIntents, "allIntents");
    requireNonNull(initiallyViolated, "initiallyViolated");

    Map<String, Builder> builders = new TreeMap<>();
    TransferRouteDiff.MergeResult mergedDiffs = TransferRouteDiff.mergeAndNormalize(appliedDiffs);
    // R3-08 Fail-Closed: NEVER fall back to raw conflicting diffs!
    if (!mergedDiffs.isCompatible()) {
      return new SynthesisBundle(
          Collections.emptyMap(),
          CertificationStatus.UNSUPPORTED,
          false,
          false,
          mergedDiffs.getConflicts());
    }
    Collection<TransferRouteDiff> normDiffs = mergedDiffs.getNormalizedDiffs();

    // 1. Mark which 2-stage behavioral slices need repair (plus optional pure-protocol edge hints),
    //    and attach internal realizability witness diffs to Layer 2 (RealizabilityCertificate).
    //    Outbound export diffs on `sender -> receiver` execute inside `Slice(receiver)` (Stage A).
    for (TransferRouteDiff d : normDiffs) {
      for (String sliceDev : resolveBehavioralSlicesForDiff(d, sim)) {
        Builder b = getOrCreate(builders, sliceDev);
        b.modified = true;
        b.realizationDiffs.add(d);
        b.affectedEdges.addAll(formatAffectedEdgeHints(d, sliceDev, sim));
        if (d.getGuardPrefix() != null) {
          b.repairPrefixes.add(d.getGuardPrefix());
        }
      }
    }

    // 2. Seed per-device repair & protected prefixes WITHOUT cross-device prefix erasure!
    Set<NetworkIntent> violatedSet = new HashSet<>(initiallyViolated);
    for (NetworkIntent intent : allIntents) {
      Builder b = getOrCreate(builders, intent.getDevice());
      b.coveredIntentIds.add(intent.getId());
      if (violatedSet.contains(intent)) {
        b.repairPrefixes.addAll(intent.getTarget().getMembers());
      } else {
        b.protectedPrefixes.addAll(intent.getTarget().getMembers());
      }
    }

    // Ensure every simulated device has a Builder so ALL devices receive certified contracts
    // (required for sound Per-Slice Conjunction in SpecLoom!).
    for (String dev : sim.getNetworkState().getAllDeviceStates().keySet()) {
      getOrCreate(builders, dev);
    }

    // Check if any route/policy in the network uses NO_EXPORT / NO_ADVERTISE (R3-04).
    boolean networkUsesNonExportComms = hasNonExportWellKnownCommunities(sim);

    // 3. Phase A: 2-stage OVERALL_BEST guarantees G_R (`R.best[P]` + `R.fib[P]`) and
    //    consumer assumptions A_R (`peer.best[P]` pulled back across Stage A ; Stage B!).
    for (Map.Entry<Prefix, Map<String, ConvergedRoute>> pe : sim.getMainRib().entrySet()) {
      Prefix p = pe.getKey();
      Map<String, ConvergedRoute> rib = pe.getValue();
      Map<String, List<IgpCandidate>> igpCandsForP =
          sim.getIgpCandidates().getOrDefault(p, Collections.emptyMap());
      Set<String> accepted = sim.getAcceptedByPrefix().getOrDefault(p, Collections.emptySet());

      // 3a. Stage A ; Stage B community pullback & import-denied presence alignment across ALL
      //     active BGP edges (both export-denied, import-denied, and permitted!).
      for (Map.Entry<String, DeviceState> dse : sim.getNetworkState().getAllDeviceStates().entrySet()) {
        String sender = dse.getKey();
        DeviceState senderState = dse.getValue();
        BgpRouteAttrs senderBest = sim.getBgpBest().getOrDefault(p, Collections.emptyMap()).get(sender);
        if (senderBest == null) {
          continue;
        }
        for (EmittedBgpAd em : senderState.getEmittedBgpAds(p)) {
          String receiver = em.receiver;
          Builder recvB = getOrCreate(builders, receiver);
          DeviceState recvState = sim.getNetworkState().getDeviceState(receiver);
          ObservationRef senderBestComms = ObservationRef.bestRoute(sender, p, Field.COMMUNITIES);
          ObservationRef senderBestPres = ObservationRef.bestRoute(sender, p, Field.PRESENT);

          // Stage A (peer.export -> receiver) community path conditions pull directly back to sender.best!
          for (StandardCommunity c : em.exportTrace.matchedCommunities) {
            recvB.assumptions.add(
                new AffineConstraint(senderBestComms, Op.CONTAINS, Value.ofCommunity(c)));
          }
          for (StandardCommunity c : em.exportTrace.excludedBypassedCommunities) {
            recvB.assumptions.add(
                new AffineConstraint(senderBestComms, Op.NOT_CONTAINS, Value.ofCommunity(c)));
          }

          if (!em.permitted) {
            // Stage A denied export (e.g. R1_OUT_TO_ISP1 blocking 203.0.113.0/24 on 500:200).
            // Never emit `sender.best.present == false` here (sender DOES have best!).
            // If Stage A relied on community guards, record `sender.best.present == true` too.
            if (!em.exportTrace.matchedCommunities.isEmpty()
                || !em.exportTrace.excludedBypassedCommunities.isEmpty()) {
              recvB.assumptions.add(
                  new AffineConstraint(senderBestPres, Op.EQ, Value.ofBool(true)));
            }
            continue;
          }

          // Stage A permitted -> pull Stage B (`receiver` import) community path conditions back
          // through Stage A using EXACT provenance (`addedCommunities / removedCommunities / replacedAll`).
          PreImportBgpAd ad = recvState == null ? null : recvState.getPreImportBgpAds(p).get(sender);
          if (ad == null) {
            continue;
          }
          for (StandardCommunity c : ad.importTrace.matchedCommunities) {
            if (!em.exportTrace.addedCommunities.contains(c)
                && !em.exportTrace.replacedAllCommunities) {
              recvB.assumptions.add(
                  new AffineConstraint(senderBestComms, Op.CONTAINS, Value.ofCommunity(c)));
            }
          }
          for (StandardCommunity c : ad.importTrace.excludedBypassedCommunities) {
            boolean strippedByExport =
                em.exportTrace.removedCommunities.contains(c)
                    || (em.exportTrace.replacedAllCommunities
                        && !em.exportTrace.addedCommunities.contains(c));
            if (!strippedByExport) {
              recvB.assumptions.add(
                  new AffineConstraint(senderBestComms, Op.NOT_CONTAINS, Value.ofCommunity(c)));
            }
          }
          // Import-denied incoming route (e.g. customer2 -> r3 on 192.168.129.0/24): keep
          // `sender.best.present == true` on A_receiver so G_sender <-> A_receiver align 1-to-1
          // while G_receiver stays purely on `r3.best/r3.fib` (allowing export OR import repair!).
          if (!ad.acceptedByImport && !isDownstreamConsumerOf(sender, receiver, p, sim)) {
            recvB.assumptions.add(new AffineConstraint(senderBestPres, Op.EQ, Value.ofBool(true)));
          }
        }
      }

      // 3b. Per-device OVERALL_BEST guarantees (`R.best[P]`), FIB guarantees (`R.fib[P]`),
      //     and complete BGP / IGP / Static consumer assumptions on `peer.best[P]`.
      for (Map.Entry<String, ConvergedRoute> de : rib.entrySet()) {
        String dev = de.getKey();
        ConvergedRoute cr = de.getValue();
        Builder devB = getOrCreate(builders, dev);
        DeviceState ds = sim.getNetworkState().getDeviceState(dev);

        ObservationRef bestPres = ObservationRef.bestRoute(dev, p, Field.PRESENT);
        if (!cr.discard) {
          AffineConstraint presTrue = new AffineConstraint(bestPres, Op.EQ, Value.ofBool(true));
          devB.guarantees.add(presTrue);
          if (cr.locallyAccepted) {
            devB.unconditionalGuarantees.add(presTrue);
          }
        } else {
          devB.guarantees.add(new AffineConstraint(bestPres, Op.EQ, Value.ofBool(false)));
        }

        // Emit `R.best[P]` protocol transfer guarantees (AS_PATH, iBGP LP/MED, IGP METRIC).
        if (cr.protocol == RoutingProtocol.BGP || cr.protocol == RoutingProtocol.IBGP) {
          BgpSelectionResult sel = ds == null ? null : ds.getBgpSelection(p);
          if (sel != null && !sel.originatedSelected && !sel.multipathWinners.isEmpty()) {
            BgpCandidate win = sel.multipathWinners.get(0);
            BgpRouteAttrs senderBest =
                sim.getBgpBest().getOrDefault(p, Collections.emptyMap()).get(win.sender);
            long senderAsWitness =
                senderBest != null
                    ? senderBest.getAsPathLen().getConcreteWitness()
                    : win.wireAdv.getAsPathLen().getConcreteWitness();
            long stageABDelta =
                win.importedAttrs.getAsPathLen().getConcreteWitness() - senderAsWitness;
            ObservationRef devBestAs = ObservationRef.bestRoute(dev, p, Field.AS_PATH_LEN);
            ObservationRef senderBestAs = ObservationRef.bestRoute(win.sender, p, Field.AS_PATH_LEN);
            devB.guarantees.add(
                new AffineConstraint(devBestAs, Op.EQ, Value.relativeRef(senderBestAs, stageABDelta)));

            // Unconditional non-originator pure-eBGP lower bound (`dev.best.as_path_len >= 1`) so
            // symmetric eBGP competitors (e.g. r1 <-> r2) discharge WITHOUT circular dependencies!
            if (win.channelKind == ChannelKind.EBGP
                && !hasActiveIbgpPeer(dev, sim)
                && win.importedAttrs.getAsPathLen().getConcreteWitness() >= 1L) {
              AffineConstraint hopLb =
                  new AffineConstraint(
                      devBestAs, Op.GE, Value.ofLong(1L, ConstantSource.PROTOCOL_SEMANTICS));
              devB.guarantees.add(hopLb);
              devB.unconditionalGuarantees.add(hopLb);
            }

            // Emit iBGP LP/MED transfer guarantees ONLY when `dev` has an active iBGP peer that
            // could observe `dev.best[p].local_pref` or `dev.best[p].med` (keeps eBGP contracts clean!).
            if (hasActiveIbgpPeer(dev, sim)) {
              emitIbgpBestAttrGuarantees(devB, dev, p, win, sim);
            }

            // Complete BGP consumer assumptions on `peer.best[p]` (winners + ECMP ties + competitors!).
            emitBgpConsumerAssumptions2Stage(devB, dev, p, sel, sim, networkUsesNonExportComms);
          } else if (sel != null && sel.originatedSelected) {
            AffineConstraint origPres = new AffineConstraint(bestPres, Op.EQ, Value.ofBool(true));
            devB.guarantees.add(origPres);
            devB.unconditionalGuarantees.add(origPres);
            if (hasActiveIbgpPeer(dev, sim) && sel.bestForExport != null) {
              emitOriginatedIbgpBestAttrs(devB, dev, p, sel.bestForExport);
            }
          }
          emitAbsentBgpPeerClosure2Stage(builders, dev, p, sim);
        } else if (cr.protocol == RoutingProtocol.OSPF
            || cr.protocol == RoutingProtocol.ISIS_L1
            || cr.protocol == RoutingProtocol.ISIS_L2) {
          ChannelKind igpProto =
              cr.protocol == RoutingProtocol.OSPF ? ChannelKind.OSPF : ChannelKind.ISIS;
          List<IgpCandidate> igpCands = igpCandsForP.getOrDefault(dev, Collections.emptyList());
          emitIgpBestTransferAndAssumptions2Stage(
              devB, dev, p, igpProto, cr, igpCands, rib);
        } else if (cr.locallyAccepted) {
          // Local Connected / originator sink: emit metric == 0 if referenced by IGP neighbors.
          if (!igpCandsForP.isEmpty()) {
            ObservationRef devMetric = ObservationRef.bestRoute(dev, p, Field.METRIC);
            AffineConstraint m0 =
                new AffineConstraint(
                    devMetric, Op.EQ, Value.ofLong(0L, ConstantSource.PROTOCOL_SEMANTICS));
            devB.guarantees.add(m0);
            devB.unconditionalGuarantees.add(m0);
          }
          BgpRouteAttrs origBgp = sim.getBgpBest().getOrDefault(p, Collections.emptyMap()).get(dev);
          if (origBgp != null && origBgp.isOriginatedLocally() && hasActiveIbgpPeer(dev, sim)) {
            emitOriginatedIbgpBestAttrs(devB, dev, p, origBgp);
          }
        }

        // Static end-to-end forwarding assumptions: R --static--> N requires N.fib[P].PRESENT == true!
        if (cr.protocol == RoutingProtocol.STATIC && !cr.discard && !cr.adjacencies.isEmpty()) {
          for (LocalDeviceView.ForwardingAdjacency adj : cr.adjacencies) {
            if (adj.getNextHopDevice() != null && !dev.equals(adj.getNextHopDevice())) {
              devB.assumptions.add(
                  new AffineConstraint(
                      ObservationRef.forwarding(adj.getNextHopDevice(), p, Field.PRESENT),
                      Op.EQ,
                      Value.ofBool(true)));
            }
          }
        }

        // Per-device FIB guarantees (cleanly separating local sink / exact next_hops / ECMP count
        // vs global reach!). `next_hops` pins every outgoing CONTROL-FORWARDING edge on `dev`.
        boolean reachesSink = reachesAcceptedSink(dev, p, sim, accepted);
        ObservationRef fibPres = ObservationRef.forwarding(dev, p, Field.PRESENT);
        ObservationRef fibNextHops = ObservationRef.forwarding(dev, p, Field.NEXT_HOPS);
        if (reachesSink) {
          devB.guarantees.add(new AffineConstraint(fibPres, Op.EQ, Value.ofBool(true)));
          if (cr.locallyAccepted) {
            devB.guarantees.add(
                new AffineConstraint(
                    ObservationRef.forwarding(dev, p, Field.LOCALLY_ACCEPTED),
                    Op.EQ,
                    Value.ofBool(true)));
            devB.guarantees.add(
                new AffineConstraint(fibNextHops, Op.EQ, Value.ofStringSet(Collections.emptySet())));
          } else {
            int ecmp = ProofBundle.deduplicatedFibNextHopCount(cr.adjacencies);
            ObservationRef fibCount = ObservationRef.forwarding(dev, p, Field.NEXT_HOP_COUNT);
            devB.guarantees.add(
                new AffineConstraint(
                    fibCount, Op.EQ, Value.ofLong(ecmp, ConstantSource.REPAIR_WITNESS)));
            Set<String> nhDevs = extractNextHopDevices(cr.adjacencies);
            devB.guarantees.add(
                new AffineConstraint(fibNextHops, Op.EQ, Value.ofStringSet(nhDevs)));
          }
        } else if (cr.discard) {
          devB.guarantees.add(new AffineConstraint(fibPres, Op.EQ, Value.ofBool(false)));
          devB.guarantees.add(
              new AffineConstraint(fibNextHops, Op.EQ, Value.ofStringSet(Collections.emptySet())));
        }
      }
    }

    // 4. Explicit guarantees for ALL isolation, waypointing, negative-LB, and generic intents,
    //    plus absent-peer negative presence closure on isolated BGP routers!
    for (NetworkIntent intent : allIntents) {
      SpecPredicate sp = intent.getSourcePredicate();
      Builder b = getOrCreate(builders, intent.getDevice());
      if (sp == null) {
        emitGenericIntentGuarantees(b, intent, sim);
        continue;
      }
      for (Prefix p : intent.getTarget().getMembers()) {
        Set<String> accepted = sim.getAcceptedByPrefix().getOrDefault(p, Collections.emptySet());
        if (sp.getType() == SpecPredicate.Type.ISOLATION && sp.expectedInRepaired()) {
          if (!reachesAcceptedSink(intent.getDevice(), p, sim, accepted)) {
            b.guarantees.add(
                new AffineConstraint(
                    ObservationRef.forwarding(intent.getDevice(), p, Field.PRESENT),
                    Op.EQ,
                    Value.ofBool(false)));
            ConvergedRoute cr =
                sim.getMainRib().getOrDefault(p, Collections.emptyMap()).get(intent.getDevice());
            if (cr == null || cr.discard) {
              b.guarantees.add(
                  new AffineConstraint(
                      ObservationRef.bestRoute(intent.getDevice(), p, Field.PRESENT),
                      Op.EQ,
                      Value.ofBool(false)));
              b.guarantees.add(
                  new AffineConstraint(
                      ObservationRef.forwarding(intent.getDevice(), p, Field.NEXT_HOPS),
                      Op.EQ,
                      Value.ofStringSet(Collections.emptySet())));
            }
            emitAbsentBgpPeerClosure2Stage(builders, intent.getDevice(), p, sim);
          }
        } else if (sp.getType() == SpecPredicate.Type.LOAD_BALANCING && !sp.expectedInRepaired()) {
          boolean reached = reachesAcceptedSink(intent.getDevice(), p, sim, accepted);
          if (!reached) {
            b.guarantees.add(
                new AffineConstraint(
                    ObservationRef.forwarding(intent.getDevice(), p, Field.PRESENT),
                    Op.EQ,
                    Value.ofBool(false)));
          } else {
            DeviceState ds = sim.getNetworkState().getDeviceState(intent.getDevice());
            ResolvedFibEntry fib = ds == null ? null : ds.resolveFibLpm(p);
            int actualCount =
                fib == null || fib.status != FibStatus.FORWARDING
                    ? 0
                    : ProofBundle.deduplicatedFibNextHopCount(fib.adjacencies);
            b.guarantees.add(
                new AffineConstraint(
                    ObservationRef.forwarding(intent.getDevice(), p, Field.NEXT_HOP_COUNT),
                    Op.EQ,
                    Value.ofLong(actualCount, ConstantSource.REPAIR_WITNESS)));
          }
        } else if (sp.getType() == SpecPredicate.Type.WAYPOINTING && sp.getWaypoint() != null) {
          boolean reached = reachesAcceptedSink(intent.getDevice(), p, sim, accepted);
          boolean wpOk =
              reached
                  && allPathsVisitWaypoint(intent.getDevice(), sp.getWaypoint(), p, sim, accepted);
          if (wpOk == sp.expectedInRepaired()) {
            b.guarantees.add(
                new AffineConstraint(
                    ObservationRef.waypoint(intent.getDevice(), p, sp.getWaypoint()),
                    Op.EQ,
                    Value.ofBool(sp.expectedInRepaired())));
          }
        }
      }
    }

    // Wave 2 — Unified Reverse Demand Wave:
    //   (a) 1-hop community closure across exact Stage A/B provenance;
    //   (b) widest-feasible separation on independent originator roots (preserving free single roots k!);
    //   (c) backward demand-driven pruning of all unconsumed BEST_ROUTE attribute guarantees.
    DemandProfile demand = runReverseDemandWave(builders, sim, allIntents);

    // Wave 3 — 1-Hop Boundary Projection & Independent Zero-SMT Verification:
    //   populate demand-pruned multipath RouteCases + strictly 1-hop PeerBoundaryAssumptions,
    //   then audit independently via ContractVerifier.
    populateMultipathCasesAndCompletePeerBoundaries(builders, sim, allIntents, demand);

    SortedMap<String, CertifiedContract> finalInterim =
        buildContracts(builders, CertificationStatus.UNKNOWN);
    VerificationReport finalReport = ContractVerifier.verify(finalInterim, sim, allIntents);
    SortedMap<String, CertifiedContract> finalContracts =
        buildContracts(builders, finalReport.getStatus());

    return new SynthesisBundle(
        finalContracts,
        finalReport.getStatus(),
        finalReport.isCompositionalDischargeValid() && finalReport.isDependencyAcyclic(),
        finalReport.isFibValid(),
        finalReport.getErrors());
  }

  /**
   * Unified Reverse Demand Wave (Wave 2): pulls community requirements backward across exact
   * Stage A/B provenance, tightens only independent multi-root conflicts via widest separation,
   * and prunes every unconsumed {@code BEST_ROUTE} attribute guarantee from {@code G_R}.
   */
  private static DemandProfile runReverseDemandWave(
      Map<String, Builder> builders,
      SimulationResult sim,
      Collection<NetworkIntent> allIntents) {
    // 2a. Backward community closure on BEST_ROUTE using exact Stage A/B provenance.
    runBidirectionalCommunityClosure2Stage(builders, sim);

    // 2b. Independent originator root separation (keeps single-source diamond roots k symbolic!).
    Map<String, ObservationRef> originatorRootRefs = new TreeMap<>();
    Map<String, Long> originatorRootWitness = new TreeMap<>();
    for (Map.Entry<Prefix, Map<String, BgpRouteAttrs>> pe : sim.getBgpBest().entrySet()) {
      for (Map.Entry<String, BgpRouteAttrs> de : pe.getValue().entrySet()) {
        if (de.getValue().isOriginatedLocally()) {
          ObservationRef rootAs =
              ObservationRef.bestRoute(de.getKey(), pe.getKey(), Field.AS_PATH_LEN);
          originatorRootRefs.put(rootAs.canonicalKey(), rootAs);
          originatorRootWitness.put(
              rootAs.canonicalKey(), de.getValue().getAsPathLen().getConcreteWitness());
        }
      }
    }
    for (Map.Entry<Prefix, Set<String>> ae : sim.getAcceptedByPrefix().entrySet()) {
      for (String dev : ae.getValue()) {
        ObservationRef rootM = ObservationRef.bestRoute(dev, ae.getKey(), Field.METRIC);
        originatorRootRefs.putIfAbsent(rootM.canonicalKey(), rootM);
        originatorRootWitness.putIfAbsent(rootM.canonicalKey(), 0L);
      }
    }

    SortedMap<String, CertifiedContract> interim =
        buildContracts(builders, CertificationStatus.UNKNOWN);
    VerificationReport firstCheck = ContractVerifier.verify(interim, sim, allIntents);
    if (!firstCheck.isCertified() && firstCheck.getStatus() != CertificationStatus.UNSUPPORTED) {
      boolean tightened =
          runPhaseCWidestSeparation(
              builders, firstCheck, originatorRootRefs, originatorRootWitness);
      if (tightened) {
        for (Builder b : builders.values()) {
          simplifyRedundantNumericBounds(b);
        }
      }
    }

    // 2c. Syntactic backward demand-driven pruning of unconsumed BEST_ROUTE attribute guarantees.
    pruneUndemandedBestRouteGuarantees(builders, allIntents);

    // 2d. Semantic minimal-discharge pruning: tentatively drop each remaining BEST_ROUTE
    //     non-PRESENT guarantee and keep the removal iff ContractVerifier still certifies the
    //     entire network (DAG-acyclic + full discharge + all intents covered!). Automatically
    //     prunes diamond-redundant transfers like G_r2[203].as_path_len == isp2.best + 1!
    pruneSemanticallyRedundantBestRouteGuarantees(builders, sim, allIntents);

    return buildDemandProfileFromSurvivingGuarantees(builders);
  }

  private static void pruneSemanticallyRedundantBestRouteGuarantees(
      Map<String, Builder> builders,
      SimulationResult sim,
      Collection<NetworkIntent> allIntents) {
    SortedMap<String, CertifiedContract> baseline =
        buildContracts(builders, CertificationStatus.UNKNOWN);
    if (!ContractVerifier.verify(baseline, sim, allIntents).isCertified()) {
      return;
    }

    // Collect remaining BEST_ROUTE non-PRESENT guarantees in deterministic order
    // (try weaker inequality bounds before exact transfer equations).
    List<Map.Entry<Builder, AffineConstraint>> candidates = new ArrayList<>();
    for (Builder b : builders.values()) {
      for (AffineConstraint g : new ArrayList<>(b.guarantees)) {
        ObservationRef lhs = g.getLhs();
        if (lhs.getStage() == ObservationRef.Stage.BEST_ROUTE && lhs.getField() != Field.PRESENT) {
          candidates.add(new java.util.AbstractMap.SimpleImmutableEntry<>(b, g));
        }
      }
    }
    candidates.sort(
        (a, b) -> {
          int eqA = a.getValue().getOp() == Op.EQ ? 1 : 0;
          int eqB = b.getValue().getOp() == Op.EQ ? 1 : 0;
          if (eqA != eqB) {
            return Integer.compare(eqA, eqB);
          }
          int c = a.getKey().owner.compareTo(b.getKey().owner);
          return c != 0 ? c : a.getValue().compareTo(b.getValue());
        });

    for (Map.Entry<Builder, AffineConstraint> entry : candidates) {
      Builder b = entry.getKey();
      AffineConstraint g = entry.getValue();
      if (!b.guarantees.contains(g)) {
        continue;
      }
      boolean wasUncond = b.unconditionalGuarantees.remove(g);
      b.guarantees.remove(g);
      SortedMap<String, CertifiedContract> trial =
          buildContracts(builders, CertificationStatus.UNKNOWN);
      if (!ContractVerifier.verify(trial, sim, allIntents).isCertified()) {
        b.guarantees.add(g);
        if (wasUncond) {
          b.unconditionalGuarantees.add(g);
        }
      }
    }
  }

  private static DemandProfile buildDemandProfileFromSurvivingGuarantees(
      Map<String, Builder> builders) {
    Set<String> attrs = new HashSet<>();
    Set<String> comms = new HashSet<>();
    for (Builder b : builders.values()) {
      for (AffineConstraint g : b.guarantees) {
        ObservationRef lhs = g.getLhs();
        if (lhs.getStage() != ObservationRef.Stage.BEST_ROUTE || lhs.getField() == Field.PRESENT) {
          continue;
        }
        if (lhs.getField() == Field.COMMUNITIES) {
          StandardCommunity comm = g.getRhs().getCommunityValue();
          if (comm != null) {
            comms.add(DemandProfile.commKey(lhs.getOwner(), lhs.getPrefix(), comm));
          }
        } else {
          attrs.add(DemandProfile.attrKey(lhs.getOwner(), lhs.getPrefix(), lhs.getField()));
        }
      }
    }
    return new DemandProfile(attrs, comms);
  }

  private static final class DemandProfile {
    final Set<String> demandedAttrs;
    final Set<String> demandedComms;

    DemandProfile(Set<String> demandedAttrs, Set<String> demandedComms) {
      this.demandedAttrs = demandedAttrs;
      this.demandedComms = demandedComms;
    }

    boolean isAttrDemanded(String owner, Prefix p, Field f) {
      return demandedAttrs.contains(attrKey(owner, p, f));
    }

    boolean isCommDemanded(String owner, Prefix p, StandardCommunity comm) {
      return demandedComms.contains(commKey(owner, p, comm));
    }

    static String attrKey(String owner, Prefix p, Field f) {
      return owner + "|" + p + "|" + f.name();
    }

    static String commKey(String owner, Prefix p, StandardCommunity comm) {
      return owner + "|" + p + "|" + comm.matchString();
    }
  }

  /**
   * Bidirectional Demand-Driven Pruning: computes the exact backward closure of {@code BEST_ROUTE}
   * attribute fields demanded by downstream {@code A_R} assumptions and explicit generic intents,
   * and prunes all unconsumed attribute guarantees from {@code G_R} (maximizing SpecLoom freedom!).
   */
  private static DemandProfile pruneUndemandedBestRouteGuarantees(
      Map<String, Builder> builders, Collection<NetworkIntent> allIntents) {
    Set<String> demandedAttrs = new HashSet<>();
    Set<String> demandedComms = new HashSet<>();
    Deque<String> attrWorklist = new ArrayDeque<>();

    // Seed 1: all non-PRESENT BEST_ROUTE observations referenced by any device's assumptions A_R.
    for (Builder b : builders.values()) {
      for (AffineConstraint a : b.assumptions) {
        recordDemandedObs(a.getLhs(), a.getRhs().getCommunityValue(), demandedAttrs, demandedComms, attrWorklist);
        if (a.getRhs().getKind() == Value.Kind.RELATIVE_REF && a.getRhs().getRefObs() != null) {
          recordDemandedObs(a.getRhs().getRefObs(), null, demandedAttrs, demandedComms, attrWorklist);
        }
      }
    }

    // Seed 2: explicit generic NetworkIntent constraints targeting BEST_ROUTE attributes.
    for (NetworkIntent intent : allIntents) {
      if (intent.getSourcePredicate() != null) {
        continue;
      }
      for (org.batfish.starloom.model.SymbolicConstraint gc : intent.getGoalConstraints()) {
        Field f = mapModelField(gc.getLhs().getField());
        if (f == null || f == Field.PRESENT) {
          continue;
        }
        for (Prefix p : gc.getLhs().getTarget().getMembers()) {
          ObservationRef ref = ObservationRef.bestRoute(intent.getDevice(), p, f);
          recordDemandedObs(
              ref, gc.getRhs().getCommunityValue(), demandedAttrs, demandedComms, attrWorklist);
        }
      }
    }

    // Backward fixpoint propagation along linear transfer guarantees `owner.best == parent.best + c`.
    while (!attrWorklist.isEmpty()) {
      String key = attrWorklist.poll();
      String[] parts = key.split("\\|", 3);
      String owner = parts[0];
      Prefix p = Prefix.parse(parts[1]);
      Field f = Field.valueOf(parts[2]);
      Builder ownerB = builders.get(owner);
      if (ownerB == null) {
        continue;
      }
      for (AffineConstraint g : ownerB.guarantees) {
        ObservationRef lhs = g.getLhs();
        if (lhs.getStage() == ObservationRef.Stage.BEST_ROUTE
            && owner.equals(lhs.getOwner())
            && p.equals(lhs.getPrefix())
            && lhs.getField() == f
            && g.getRhs().getKind() == Value.Kind.RELATIVE_REF
            && g.getRhs().getRefObs() != null) {
          recordDemandedObs(
              g.getRhs().getRefObs(), null, demandedAttrs, demandedComms, attrWorklist);
        }
      }
    }

    // Prune unconsumed BEST_ROUTE non-PRESENT guarantees while preserving all PRESENT, FORWARDING,
    // and WAYPOINT guarantees untouched.
    for (Builder b : builders.values()) {
      List<AffineConstraint> toRemove = new ArrayList<>();
      for (AffineConstraint g : b.guarantees) {
        ObservationRef lhs = g.getLhs();
        if (lhs.getStage() != ObservationRef.Stage.BEST_ROUTE || lhs.getField() == Field.PRESENT) {
          continue;
        }
        if (lhs.getField() == Field.COMMUNITIES) {
          StandardCommunity comm = g.getRhs().getCommunityValue();
          if (comm != null
              && !demandedComms.contains(DemandProfile.commKey(lhs.getOwner(), lhs.getPrefix(), comm))) {
            toRemove.add(g);
          }
        } else if (!demandedAttrs.contains(
            DemandProfile.attrKey(lhs.getOwner(), lhs.getPrefix(), lhs.getField()))) {
          toRemove.add(g);
        }
      }
      if (!toRemove.isEmpty()) {
        b.guarantees.removeAll(toRemove);
        b.unconditionalGuarantees.removeAll(toRemove);
      }
    }

    return new DemandProfile(demandedAttrs, demandedComms);
  }

  private static void recordDemandedObs(
      ObservationRef ref,
      @Nullable StandardCommunity comm,
      Set<String> demandedAttrs,
      Set<String> demandedComms,
      Deque<String> attrWorklist) {
    if (ref.getStage() != ObservationRef.Stage.BEST_ROUTE || ref.getField() == Field.PRESENT) {
      return;
    }
    if (ref.getField() == Field.COMMUNITIES) {
      if (comm != null) {
        demandedComms.add(DemandProfile.commKey(ref.getOwner(), ref.getPrefix(), comm));
      }
      return;
    }
    String k = DemandProfile.attrKey(ref.getOwner(), ref.getPrefix(), ref.getField());
    if (demandedAttrs.add(k)) {
      attrWorklist.add(k);
    }
  }

  @Nullable
  private static Field mapModelField(
      org.batfish.starloom.model.SymbolicConstraint.RouteField mf) {
    switch (mf) {
      case PRESENT:
        return Field.PRESENT;
      case AS_PATH_LEN:
        return Field.AS_PATH_LEN;
      case LOCAL_PREF:
        return Field.LOCAL_PREF;
      case MED:
        return Field.MED;
      case METRIC:
        return Field.METRIC;
      case COMMUNITIES:
        return Field.COMMUNITIES;
      default:
        return null;
    }
  }

  private static Set<String> extractNextHopDevices(
      Collection<LocalDeviceView.ForwardingAdjacency> adjs) {
    Set<String> out = new TreeSet<>();
    for (LocalDeviceView.ForwardingAdjacency adj : adjs) {
      if (adj.getNextHopDevice() != null) {
        out.add(adj.getNextHopDevice());
      }
    }
    return out;
  }

  /**
   * Populates (1) demand-pruned multipath {@link RouteCase} disjunctions for every device &amp;
   * relevant prefix (strictly faithful to post-Phase-C pruned {@code G_dev}, never re-concretizing
   * free symbolic roots or copying unconsumed communities!), and (2) strictly 1-hop encapsulated
   * per-(direct peer, prefix) {@link PeerBoundaryAssumption}s (zero 2-hop peer variable leakage!).
   */
  private static void populateMultipathCasesAndCompletePeerBoundaries(
      Map<String, Builder> builders,
      SimulationResult sim,
      Collection<NetworkIntent> allIntents,
      DemandProfile demand) {
    Set<Prefix> scopePrefixes = new TreeSet<>();
    for (NetworkIntent intent : allIntents) {
      scopePrefixes.addAll(intent.getTarget().getMembers());
    }
    if (scopePrefixes.isEmpty()) {
      scopePrefixes.addAll(sim.getMainRib().keySet());
    }

    // Step 1: Build demand-pruned per-device multipath `guaranteedRouteCases` for every prefix.
    for (Prefix p : scopePrefixes) {
      Map<String, ConvergedRoute> ribForP = sim.getMainRib().getOrDefault(p, Collections.emptyMap());
      Map<String, List<IgpCandidate>> igpForP =
          sim.getIgpCandidates().getOrDefault(p, Collections.emptyMap());

      for (Map.Entry<String, Builder> be : builders.entrySet()) {
        String dev = be.getKey();
        Builder devB = be.getValue();
        ConvergedRoute cr = ribForP.get(dev);
        if (cr == null || cr.discard) {
          devB.guaranteedRouteCases.put(p, Collections.emptyList());
          continue;
        }
        List<RouteCase> cases = new ArrayList<>();
        DeviceState ds = sim.getNetworkState().getDeviceState(dev);

        if (cr.protocol == RoutingProtocol.BGP || cr.protocol == RoutingProtocol.IBGP) {
          BgpSelectionResult sel = ds == null ? null : ds.getBgpSelection(p);
          if (sel != null && !sel.originatedSelected && !sel.multipathWinners.isEmpty()) {
            List<BgpCandidate> sortedWins = new ArrayList<>(sel.multipathWinners);
            sortedWins.sort((a, b) -> a.sender.compareTo(b.sender));
            for (BgpCandidate w : sortedWins) {
              Set<AffineConstraint> rc = new TreeSet<>();
              rc.add(
                  new AffineConstraint(
                      ObservationRef.bestRoute(dev, p, Field.PRESENT), Op.EQ, Value.ofBool(true)));
              if (demand.isAttrDemanded(dev, p, Field.AS_PATH_LEN)) {
                long delta = stageABAsPathDelta(w, p, sim);
                rc.add(
                    new AffineConstraint(
                        ObservationRef.bestRoute(dev, p, Field.AS_PATH_LEN),
                        Op.EQ,
                        Value.relativeRef(
                            ObservationRef.bestRoute(w.sender, p, Field.AS_PATH_LEN), delta)));
              }
              addDemandedCommunityConstraintsForBranch(rc, devB, dev, p, w.importedAttrs.getCommunities(), demand);
              if (demand.isAttrDemanded(dev, p, Field.LOCAL_PREF)) {
                addGuaranteedAttrConstraints(rc, devB, dev, p, Field.LOCAL_PREF);
              }
              if (demand.isAttrDemanded(dev, p, Field.MED)) {
                addGuaranteedAttrConstraints(rc, devB, dev, p, Field.MED);
              }
              Set<String> origins = collectRouteOrigins(dev, w, p, sim);
              cases.add(new RouteCase(dev, p, w.sender, rc, origins));
            }
          } else {
            Set<AffineConstraint> rc = new TreeSet<>();
            rc.add(
                new AffineConstraint(
                    ObservationRef.bestRoute(dev, p, Field.PRESENT), Op.EQ, Value.ofBool(true)));
            addSurvivedOriginatorGuarantees(rc, devB, dev, p, demand);
            cases.add(new RouteCase(dev, p, null, rc, Collections.emptySet()));
          }
        } else if (cr.protocol == RoutingProtocol.OSPF
            || cr.protocol == RoutingProtocol.ISIS_L1
            || cr.protocol == RoutingProtocol.ISIS_L2) {
          ChannelKind igpProto =
              cr.protocol == RoutingProtocol.OSPF ? ChannelKind.OSPF : ChannelKind.ISIS;
          for (IgpCandidate cand : igpForP.getOrDefault(dev, Collections.emptyList())) {
            if (cand.channelKind == igpProto && cr.selectedControlPeers.contains(cand.neighborDevice)) {
              Set<AffineConstraint> rc = new TreeSet<>();
              rc.add(
                  new AffineConstraint(
                      ObservationRef.bestRoute(dev, p, Field.PRESENT), Op.EQ, Value.ofBool(true)));
              if (demand.isAttrDemanded(dev, p, Field.METRIC)) {
                rc.add(
                    new AffineConstraint(
                        ObservationRef.bestRoute(dev, p, Field.METRIC),
                        Op.EQ,
                        Value.relativeRef(
                            ObservationRef.bestRoute(cand.neighborDevice, p, Field.METRIC),
                            cand.linkCost)));
              }
              cases.add(
                  new RouteCase(
                      dev, p, cand.neighborDevice, rc, Collections.singleton(cand.neighborDevice)));
            }
          }
          if (cases.isEmpty()) {
            Set<AffineConstraint> rc = new TreeSet<>();
            rc.add(
                new AffineConstraint(
                    ObservationRef.bestRoute(dev, p, Field.PRESENT), Op.EQ, Value.ofBool(true)));
            addSurvivedOriginatorGuarantees(rc, devB, dev, p, demand);
            cases.add(new RouteCase(dev, p, null, rc, Collections.emptySet()));
          }
        } else {
          // Local Connected / Originated / Static route: copy ONLY guarantees that survived Phase C
          // & demand-driven pruning (NEVER re-concretize free symbolic root k!).
          Set<AffineConstraint> rc = new TreeSet<>();
          rc.add(
              new AffineConstraint(
                  ObservationRef.bestRoute(dev, p, Field.PRESENT), Op.EQ, Value.ofBool(true)));
          addSurvivedOriginatorGuarantees(rc, devB, dev, p, demand);
          cases.add(new RouteCase(dev, p, null, rc, extractNextHopDevices(cr.adjacencies)));
        }
        devB.guaranteedRouteCases.put(p, cases);
      }
    }

    // Step 2: Build strictly 1-hop encapsulated per-(direct peer, prefix) `peerBoundaryAssumptions`!
    for (Map.Entry<String, Builder> be : builders.entrySet()) {
      String dev = be.getKey();
      Builder devB = be.getValue();
      Set<String> directPeers = new TreeSet<>(sim.getActiveBgpPeers(dev).keySet());
      for (Prefix p : scopePrefixes) {
        for (IgpCandidate c :
            sim.getIgpCandidates().getOrDefault(p, Collections.emptyMap()).getOrDefault(dev, Collections.emptyList())) {
          directPeers.add(c.neighborDevice);
        }
      }
      for (String peer : directPeers) {
        Builder peerB = builders.get(peer);
        for (Prefix p : scopePrefixes) {
          List<RouteCase> rawPeerCases =
              peerB == null
                  ? Collections.emptyList()
                  : peerB.guaranteedRouteCases.getOrDefault(p, Collections.emptyList());
          List<RouteCase> projectedPeerCases =
              projectPeerCasesTo1HopBoundary(peer, p, rawPeerCases, peerB);
          ConvergedRoute peerRib =
              sim.getMainRib().getOrDefault(p, Collections.emptyMap()).get(peer);
          Set<String> peerNhDevs =
              peerRib == null ? Collections.emptySet() : extractNextHopDevices(peerRib.adjacencies);
          boolean peerForwardsToDev = peerNhDevs.contains(dev);
          PeerBoundaryAssumption.Role role;
          if (projectedPeerCases.isEmpty()) {
            role = PeerBoundaryAssumption.Role.ABSENT;
          } else if (peerForwardsToDev) {
            role = PeerBoundaryAssumption.Role.DOWNSTREAM_LOOP_BLOCKED;
          } else {
            role = PeerBoundaryAssumption.Role.UPSTREAM_ADVERTISES;
          }
          devB.peerBoundaryAssumptions.add(
              new PeerBoundaryAssumption(peer, p, role, peerForwardsToDev, projectedPeerCases));
        }
      }
    }
  }

  private static void addDemandedCommunityConstraintsForBranch(
      Set<AffineConstraint> rc,
      Builder devB,
      String dev,
      Prefix p,
      Set<StandardCommunity> branchComms,
      DemandProfile demand) {
    for (AffineConstraint g : devB.guarantees) {
      ObservationRef lhs = g.getLhs();
      if (lhs.getStage() == ObservationRef.Stage.BEST_ROUTE
          && dev.equals(lhs.getOwner())
          && p.equals(lhs.getPrefix())
          && lhs.getField() == Field.COMMUNITIES
          && g.getRhs().getCommunityValue() != null) {
        StandardCommunity comm = g.getRhs().getCommunityValue();
        if (!demand.isCommDemanded(dev, p, comm)) {
          continue;
        }
        boolean wantHas = g.getOp() == Op.CONTAINS;
        if (branchComms.contains(comm) == wantHas) {
          rc.add(g);
        }
      }
    }
  }

  private static void addGuaranteedAttrConstraints(
      Set<AffineConstraint> rc, Builder devB, String dev, Prefix p, Field field) {
    for (AffineConstraint g : devB.guarantees) {
      ObservationRef lhs = g.getLhs();
      if (lhs.getStage() == ObservationRef.Stage.BEST_ROUTE
          && dev.equals(lhs.getOwner())
          && p.equals(lhs.getPrefix())
          && lhs.getField() == field) {
        rc.add(g);
      }
    }
  }

  private static void addSurvivedOriginatorGuarantees(
      Set<AffineConstraint> rc, Builder devB, String dev, Prefix p, DemandProfile demand) {
    for (AffineConstraint g : devB.guarantees) {
      ObservationRef lhs = g.getLhs();
      if (lhs.getStage() != ObservationRef.Stage.BEST_ROUTE
          || !dev.equals(lhs.getOwner())
          || !p.equals(lhs.getPrefix())
          || lhs.getField() == Field.PRESENT) {
        continue;
      }
      if (lhs.getField() == Field.COMMUNITIES) {
        StandardCommunity comm = g.getRhs().getCommunityValue();
        if (comm != null && demand.isCommDemanded(dev, p, comm)) {
          rc.add(g);
        }
      } else if (demand.isAttrDemanded(dev, p, lhs.getField())) {
        rc.add(g);
      }
    }
  }

  /**
   * Projects a direct peer's {@link RouteCase}(s) onto the consumer's strictly 1-hop boundary:
   * retains ONLY unary constraints over {@code peer.best[p]} (stripping any {@code RELATIVE_REF}
   * equations that mention 2-hop non-neighbors like {@code isp1}/{@code isp2}!), while preserving
   * any unary bounds from {@code G_peer} (e.g. {@code peer.best.as_path_len ge 1} or {@code eq 0})
   * and {@code routeOrigins} for loop prevention.
   */
  private static List<RouteCase> projectPeerCasesTo1HopBoundary(
      String peer, Prefix p, List<RouteCase> rawPeerCases, @Nullable Builder peerB) {
    if (rawPeerCases.isEmpty()) {
      return Collections.emptyList();
    }
    Set<AffineConstraint> unaryPeerBounds = new TreeSet<>();
    if (peerB != null) {
      for (AffineConstraint g : peerB.guarantees) {
        ObservationRef lhs = g.getLhs();
        if (lhs.getStage() == ObservationRef.Stage.BEST_ROUTE
            && peer.equals(lhs.getOwner())
            && p.equals(lhs.getPrefix())
            && g.getRhs().getKind() != Value.Kind.RELATIVE_REF
            && lhs.getField() != Field.COMMUNITIES) {
          unaryPeerBounds.add(g);
        }
      }
    }
    List<RouteCase> projected = new ArrayList<>(rawPeerCases.size());
    for (RouteCase rc : rawPeerCases) {
      Set<AffineConstraint> unary = new TreeSet<>(unaryPeerBounds);
      for (AffineConstraint c : rc.getRouteConstraints()) {
        if (peer.equals(c.getLhs().getOwner()) && c.getRhs().getKind() != Value.Kind.RELATIVE_REF) {
          unary.add(c);
        }
      }
      projected.add(new RouteCase(peer, p, rc.getViaPeer(), unary, rc.getRouteOrigins()));
    }
    return projected;
  }

  /** Traces direct/upstream routers on this winning BGP candidate's path for SpecLens loop prevention. */
  private static Set<String> collectRouteOrigins(
      String dev, BgpCandidate winner, Prefix p, SimulationResult sim) {
    Set<String> origins = new TreeSet<>();
    Deque<String> q = new ArrayDeque<>();
    origins.add(winner.sender);
    q.add(winner.sender);
    Set<String> visited = new HashSet<>();
    visited.add(dev);
    visited.add(winner.sender);
    while (!q.isEmpty()) {
      String cur = q.poll();
      ConvergedRoute cr = sim.getMainRib().getOrDefault(p, Collections.emptyMap()).get(cur);
      if (cr == null) {
        continue;
      }
      for (String up : cr.selectedControlPeers) {
        if (visited.add(up)) {
          origins.add(up);
          q.add(up);
        }
      }
    }
    return origins;
  }

  /**
   * Resolves the 2-stage behavioral slice(s) in which {@code diff} executes: outbound BGP export
   * diffs on {@code sender -> receiver} execute inside {@code Slice(receiver)} (Stage A).
   */
  private static List<String> resolveBehavioralSlicesForDiff(
      TransferRouteDiff diff, SimulationResult sim) {
    RepairObject target = diff.getTarget();
    if ("out".equalsIgnoreCase(target.getDirection())) {
      if (target.getKind() == TransferRouteDiff.ObjectKind.PEER_POLICY_BINDING) {
        int colon = target.getObjectName().indexOf(':');
        if (colon > 0) {
          String peer = target.getObjectName().substring(0, colon);
          if (sim.getNetworkState().getDeviceState(peer) != null) {
            return Collections.singletonList(peer);
          }
        }
      } else if (target.getKind() == TransferRouteDiff.ObjectKind.ROUTE_MAP) {
        Set<String> receivers =
            sim.getBgpPeersForPolicy(target.getOwner(), "OUT", target.getObjectName());
        if (!receivers.isEmpty()) {
          return new ArrayList<>(receivers);
        }
      }
    }
    return Collections.singletonList(target.getOwner());
  }

  /** Formats pure protocol-level control-plane edge/hook hints (zero config object names). */
  private static List<String> formatAffectedEdgeHints(
      TransferRouteDiff diff, String sliceDev, SimulationResult sim) {
    RepairObject target = diff.getTarget();
    String ch = target.getChannelKind() == null ? target.getKind().name() : target.getChannelKind().name();
    if ("out".equalsIgnoreCase(target.getDirection())) {
      return Collections.singletonList(target.getOwner() + "->" + sliceDev + " (" + ch + ")");
    }
    if ("in".equalsIgnoreCase(target.getDirection())) {
      if (target.getKind() == TransferRouteDiff.ObjectKind.PEER_POLICY_BINDING) {
        int colon = target.getObjectName().indexOf(':');
        String peer = colon > 0 ? target.getObjectName().substring(0, colon) : target.getObjectName();
        return Collections.singletonList(peer + "->" + sliceDev + " (" + ch + ")");
      }
      if (target.getKind() == TransferRouteDiff.ObjectKind.ROUTE_MAP) {
        Set<String> senders = sim.getBgpPeersForPolicy(sliceDev, "IN", target.getObjectName());
        if (!senders.isEmpty()) {
          // If a specific prefix is guarded, narrow hint to peers that actually advertised it!
          List<String> matchingSenders = new ArrayList<>();
          DeviceState ds = sim.getNetworkState().getDeviceState(sliceDev);
          if (ds != null && diff.getGuardPrefix() != null) {
            for (String s : senders) {
              if (ds.getPreImportBgpAds(diff.getGuardPrefix()).containsKey(s)) {
                matchingSenders.add(s + "->" + sliceDev + " (" + ch + ")");
              }
            }
          }
          if (!matchingSenders.isEmpty()) {
            return matchingSenders;
          }
          List<String> all = new ArrayList<>(senders.size());
          for (String s : senders) {
            all.add(s + "->" + sliceDev + " (" + ch + ")");
          }
          return all;
        }
      }
    }
    return Collections.singletonList(sliceDev + " (" + ch + ")");
  }

  private static boolean hasActiveIbgpPeer(String dev, SimulationResult sim) {
    for (ChannelKind ck : sim.getActiveBgpPeers(dev).values()) {
      if (ck == ChannelKind.IBGP) {
        return true;
      }
    }
    return false;
  }

  private static boolean hasNonExportWellKnownCommunities(SimulationResult sim) {
    for (Map<String, BgpRouteAttrs> perDev : sim.getBgpBest().values()) {
      for (BgpRouteAttrs attrs : perDev.values()) {
        if (attrs.getCommunities().contains(StandardCommunity.NO_EXPORT)
            || attrs.getCommunities().contains(StandardCommunity.NO_ADVERTISE)) {
          return true;
        }
      }
    }
    return false;
  }

  private static boolean isDownstreamConsumerOf(
      String candidateDownstream, String upstream, Prefix p, SimulationResult sim) {
    ConvergedRoute cr =
        sim.getMainRib().getOrDefault(p, Collections.emptyMap()).get(candidateDownstream);
    return cr != null && cr.selectedControlPeers.contains(upstream);
  }

  @Nullable
  private static EmittedBgpAd findEmittedAd(
      @Nullable DeviceState senderState, String receiver, Prefix p) {
    if (senderState == null) {
      return null;
    }
    for (EmittedBgpAd em : senderState.getEmittedBgpAds(p)) {
      if (receiver.equals(em.receiver)) {
        return em;
      }
    }
    return null;
  }

  /**
   * Emits exact iBGP {@code LOCAL_PREF} and {@code MED} transfer guarantees on {@code dev.best[p]}
   * using call-site {@code win.importTrace.appliedOverrides} (fixes R3-03!).
   */
  private static void emitIbgpBestAttrGuarantees(
      Builder devB, String dev, Prefix p, BgpCandidate win, SimulationResult sim) {
    DeviceState senderState = sim.getNetworkState().getDeviceState(win.sender);
    EmittedBgpAd em = findEmittedAd(senderState, dev, p);
    ObservationRef devBestLp = ObservationRef.bestRoute(dev, p, Field.LOCAL_PREF);
    ObservationRef devBestMed = ObservationRef.bestRoute(dev, p, Field.MED);

    // Check call-site appliedOverrides (Stage B import, or Stage A export on iBGP) for widened LP!
    TransferRouteDiff widenedLpDiff =
        findWidenedOverrideOnTrace(win.importTrace.appliedOverrides, TransferRouteDiff.OperationKind.SET_LOCAL_PREF);
    if (widenedLpDiff == null && em != null && win.channelKind == ChannelKind.IBGP) {
      widenedLpDiff =
          findWidenedOverrideOnTrace(em.exportTrace.appliedOverrides, TransferRouteDiff.OperationKind.SET_LOCAL_PREF);
    }

    if (widenedLpDiff != null
        && widenedLpDiff.getParamMin() != null
        && widenedLpDiff.getParamMax() != null
        && widenedLpDiff.getParamMin() < widenedLpDiff.getParamMax()) {
      devB.guarantees.add(
          new AffineConstraint(
              devBestLp,
              Op.GE,
              Value.ofLong(widenedLpDiff.getParamMin(), ConstantSource.REPAIR_WITNESS)));
      if (widenedLpDiff.getParamMax() < Integer.MAX_VALUE) {
        devB.guarantees.add(
            new AffineConstraint(
                devBestLp,
                Op.LE,
                Value.ofLong(widenedLpDiff.getParamMax(), ConstantSource.REPAIR_WITNESS)));
      }
    } else if (win.channelKind == ChannelKind.IBGP
        && !win.importTrace.overwroteLocalPref
        && (em == null || !em.exportTrace.overwroteLocalPref)) {
      long totalShift =
          win.importTrace.effectiveLpShift + (em != null ? em.exportTrace.effectiveLpShift : 0L);
      devB.guarantees.add(
          new AffineConstraint(
              devBestLp,
              Op.EQ,
              Value.relativeRef(ObservationRef.bestRoute(win.sender, p, Field.LOCAL_PREF), totalShift)));
    } else if (win.importedAttrs.getLocalPref() != null) {
      devB.guarantees.add(
          new AffineConstraint(
              devBestLp,
              Op.EQ,
              Value.ofLong(
                  win.importedAttrs.getLocalPref().getConcreteWitness(),
                  ConstantSource.PROTOCOL_SEMANTICS)));
    }

    if (win.channelKind == ChannelKind.IBGP
        && !win.importTrace.overwroteMed
        && (em == null || !em.exportTrace.overwroteMed)) {
      long totalMedShift =
          win.importTrace.effectiveMedShift + (em != null ? em.exportTrace.effectiveMedShift : 0L);
      devB.guarantees.add(
          new AffineConstraint(
              devBestMed,
              Op.EQ,
              Value.relativeRef(ObservationRef.bestRoute(win.sender, p, Field.MED), totalMedShift)));
    } else {
      devB.guarantees.add(
          new AffineConstraint(
              devBestMed,
              Op.EQ,
              Value.ofLong(
                  win.importedAttrs.getMed().getConcreteWitness(),
                  ConstantSource.PROTOCOL_SEMANTICS)));
    }
  }

  private static void emitOriginatedIbgpBestAttrs(
      Builder devB, String dev, Prefix p, BgpRouteAttrs orig) {
    if (orig.getLocalPref() != null) {
      AffineConstraint lp =
          new AffineConstraint(
              ObservationRef.bestRoute(dev, p, Field.LOCAL_PREF),
              Op.EQ,
              Value.ofLong(
                  orig.getLocalPref().getConcreteWitness(), ConstantSource.PROTOCOL_SEMANTICS));
      devB.guarantees.add(lp);
      devB.unconditionalGuarantees.add(lp);
    }
    AffineConstraint med =
        new AffineConstraint(
            ObservationRef.bestRoute(dev, p, Field.MED),
            Op.EQ,
            Value.ofLong(orig.getMed().getConcreteWitness(), ConstantSource.PROTOCOL_SEMANTICS));
    devB.guarantees.add(med);
    devB.unconditionalGuarantees.add(med);
  }

  @Nullable
  private static TransferRouteDiff findWidenedOverrideOnTrace(
      List<TransferRouteDiff> appliedOverrides, TransferRouteDiff.OperationKind op) {
    for (TransferRouteDiff d : appliedOverrides) {
      if (d.getOperation() == op) {
        return d;
      }
    }
    return null;
  }

  /**
   * Phase B Bidirectional Community Closure on {@code BEST_ROUTE} using EXACT Stage A/B provenance
   * ({@code addedCommunities / removedCommunities / replacedAllCommunities}) — zero witness-equality
   * guessing!
   */
  private static void runBidirectionalCommunityClosure2Stage(
      Map<String, Builder> builders, SimulationResult sim) {
    Deque<AffineConstraint> worklist = new ArrayDeque<>();
    Set<String> seen = new HashSet<>();
    for (Builder b : builders.values()) {
      for (AffineConstraint a : b.assumptions) {
        if (a.getLhs().getField() == Field.COMMUNITIES
            && a.getLhs().getStage() == ObservationRef.Stage.BEST_ROUTE
            && seen.add(a.canonicalKey())) {
          worklist.add(a);
        }
      }
    }

    while (!worklist.isEmpty()) {
      AffineConstraint req = worklist.poll();
      ObservationRef obs = req.getLhs();
      String sender = obs.getOwner();
      Prefix p = obs.getPrefix();
      StandardCommunity comm = req.getRhs().getCommunityValue();
      if (comm == null) {
        continue;
      }
      BgpRouteAttrs senderBest =
          sim.getBgpBest().getOrDefault(p, Collections.emptyMap()).get(sender);
      if (senderBest == null) {
        continue;
      }
      boolean bestHas = senderBest.getCommunities().contains(comm);
      boolean wantHas = req.getOp() == Op.CONTAINS;
      if (bestHas != wantHas) {
        continue; // Sender best does not satisfy this community obligation -> leave undischarged!
      }
      Builder senderB = getOrCreate(builders, sender);
      senderB.guarantees.add(req);

      DeviceState senderState = sim.getNetworkState().getDeviceState(sender);
      BgpSelectionResult sel = senderState == null ? null : senderState.getBgpSelection(p);
      if (sel != null && !sel.originatedSelected && !sel.multipathWinners.isEmpty()) {
        BgpCandidate inCand = sel.multipathWinners.get(0);
        DeviceState upState = sim.getNetworkState().getDeviceState(inCand.sender);
        EmittedBgpAd inEm = findEmittedAd(upState, sender, p);

        // Determine using EXACT provenance whether `Slice(sender)` itself produced/stripped `comm`!
        boolean locallyProduced;
        if (wantHas) {
          boolean addedByImp = inCand.importTrace.addedCommunities.contains(comm);
          boolean addedByExp =
              inEm != null
                  && inEm.exportTrace.addedCommunities.contains(comm)
                  && !inCand.importTrace.removedCommunities.contains(comm);
          locallyProduced = addedByImp || addedByExp;
        } else {
          boolean removedByImp =
              inCand.importTrace.removedCommunities.contains(comm)
                  || (inCand.importTrace.replacedAllCommunities
                      && !inCand.importTrace.addedCommunities.contains(comm));
          boolean removedByExp =
              inEm != null
                  && (inEm.exportTrace.removedCommunities.contains(comm)
                      || (inEm.exportTrace.replacedAllCommunities
                          && !inEm.exportTrace.addedCommunities.contains(comm)))
                  && !inCand.importTrace.addedCommunities.contains(comm);
          locallyProduced = removedByImp || removedByExp;
        }
        if (!locallyProduced) {
          ObservationRef upstreamRef = ObservationRef.bestRoute(inCand.sender, p, Field.COMMUNITIES);
          AffineConstraint upstreamReq =
              new AffineConstraint(upstreamRef, req.getOp(), req.getRhs());
          senderB.assumptions.add(upstreamReq);
          if (seen.add(upstreamReq.canonicalKey())) {
            worklist.add(upstreamReq);
          }
        }
      } else {
        // Originator satisfies community obligation unconditionally.
        senderB.unconditionalGuarantees.add(req);
      }
    }
  }

  /**
   * Emits complete 2-stage BGP consumer assumptions on {@code peer.best[p]} directly from {@link
   * BgpSelectionResult}:
   *
   * <ul>
   *   <li>Presence of all selected multipath winners ({@code peer.best[p].present == true});
   *   <li>Pairwise ECMP ties respecting exact total Stage A + Stage B shifts &amp; eBGP resets;
   *   <li>Multi-stage suppression for EVERY {@link DefeatedCompetitor}, using exact same-AS MED
   *       eliminator {@code dc.defeatedBySender} (fixes R3-05!).
   * </ul>
   */
  private static void emitBgpConsumerAssumptions2Stage(
      Builder devB,
      String dev,
      Prefix p,
      BgpSelectionResult sel,
      SimulationResult sim,
      boolean checkNonExportComms) {
    List<BgpCandidate> winners = new ArrayList<>(sel.multipathWinners);
    winners.sort((a, b) -> a.sender.compareTo(b.sender));

    for (BgpCandidate w : winners) {
      devB.assumptions.add(
          new AffineConstraint(
              ObservationRef.bestRoute(w.sender, p, Field.PRESENT), Op.EQ, Value.ofBool(true)));
      if (checkNonExportComms) {
        ObservationRef wComms = ObservationRef.bestRoute(w.sender, p, Field.COMMUNITIES);
        devB.assumptions.add(
            new AffineConstraint(
                wComms, Op.NOT_CONTAINS, Value.ofCommunity(StandardCommunity.NO_ADVERTISE)));
        if (w.channelKind == ChannelKind.EBGP) {
          devB.assumptions.add(
              new AffineConstraint(
                  wComms, Op.NOT_CONTAINS, Value.ofCommunity(StandardCommunity.NO_EXPORT)));
        }
      }
    }

    // 1. Pairwise ECMP ties among selected winners (on `peer.best[p]`!).
    for (int i = 0; i < winners.size(); i++) {
      for (int j = i + 1; j < winners.size(); j++) {
        BgpCandidate a = winners.get(i);
        BgpCandidate b = winners.get(j);
        long deltaA = stageABAsPathDelta(a, p, sim);
        long deltaB = stageABAsPathDelta(b, p, sim);
        ObservationRef aAs = ObservationRef.bestRoute(a.sender, p, Field.AS_PATH_LEN);
        ObservationRef bAs = ObservationRef.bestRoute(b.sender, p, Field.AS_PATH_LEN);
        devB.assumptions.add(
            new AffineConstraint(bAs, Op.EQ, Value.relativeRef(aAs, deltaA - deltaB)));

        // Across eBGP, Stage A resets LP=100 & MED=0 before export policy; ONLY iBGP propagates
        // peer.best.local_pref / peer.best.med across the 2-stage boundary!
        if (a.channelKind == ChannelKind.IBGP && b.channelKind == ChannelKind.IBGP) {
          EmittedBgpAd emA = findEmittedAd(sim.getNetworkState().getDeviceState(a.sender), dev, p);
          EmittedBgpAd emB = findEmittedAd(sim.getNetworkState().getDeviceState(b.sender), dev, p);
          boolean aOvLp = a.importTrace.overwroteLocalPref || (emA != null && emA.exportTrace.overwroteLocalPref);
          boolean bOvLp = b.importTrace.overwroteLocalPref || (emB != null && emB.exportTrace.overwroteLocalPref);
          long aLpShift = a.importTrace.effectiveLpShift + (emA != null ? emA.exportTrace.effectiveLpShift : 0L);
          long bLpShift = b.importTrace.effectiveLpShift + (emB != null ? emB.exportTrace.effectiveLpShift : 0L);
          ObservationRef aLp = ObservationRef.bestRoute(a.sender, p, Field.LOCAL_PREF);
          ObservationRef bLp = ObservationRef.bestRoute(b.sender, p, Field.LOCAL_PREF);
          if (!aOvLp && !bOvLp) {
            devB.assumptions.add(
                new AffineConstraint(bLp, Op.EQ, Value.relativeRef(aLp, aLpShift - bLpShift)));
          } else if (aOvLp && !bOvLp) {
            long fixedLp = a.importedAttrs.getLocalPref().getConcreteWitness() - bLpShift;
            devB.assumptions.add(
                new AffineConstraint(
                    bLp, Op.EQ, Value.ofLong(fixedLp, ConstantSource.REPAIR_WITNESS)));
          } else if (!aOvLp && bOvLp) {
            long fixedLp = b.importedAttrs.getLocalPref().getConcreteWitness() - aLpShift;
            devB.assumptions.add(
                new AffineConstraint(
                    aLp, Op.EQ, Value.ofLong(fixedLp, ConstantSource.REPAIR_WITNESS)));
          }

          if (Objects.equals(a.importedAttrs.getNeighboringAs(), b.importedAttrs.getNeighboringAs())) {
            boolean aOvMed = a.importTrace.overwroteMed || (emA != null && emA.exportTrace.overwroteMed);
            boolean bOvMed = b.importTrace.overwroteMed || (emB != null && emB.exportTrace.overwroteMed);
            long aMedShift = a.importTrace.effectiveMedShift + (emA != null ? emA.exportTrace.effectiveMedShift : 0L);
            long bMedShift = b.importTrace.effectiveMedShift + (emB != null ? emB.exportTrace.effectiveMedShift : 0L);
            ObservationRef aMed = ObservationRef.bestRoute(a.sender, p, Field.MED);
            ObservationRef bMed = ObservationRef.bestRoute(b.sender, p, Field.MED);
            if (!aOvMed && !bOvMed) {
              devB.assumptions.add(
                  new AffineConstraint(bMed, Op.EQ, Value.relativeRef(aMed, aMedShift - bMedShift)));
            } else if (aOvMed && !bOvMed) {
              long fixedMed = a.importedAttrs.getMed().getConcreteWitness() - bMedShift;
              devB.assumptions.add(
                  new AffineConstraint(
                      bMed, Op.EQ, Value.ofLong(fixedMed, ConstantSource.REPAIR_WITNESS)));
            } else if (!aOvMed && bOvMed) {
              long fixedMed = b.importedAttrs.getMed().getConcreteWitness() - aMedShift;
              devB.assumptions.add(
                  new AffineConstraint(
                      aMed, Op.EQ, Value.ofLong(fixedMed, ConstantSource.REPAIR_WITNESS)));
            }
          }
        }
      }
    }

    // 2. Full multi-stage suppression for EVERY non-selected BGP competitor (R3-05 exact MED eliminator!).
    BgpCandidate best = winners.get(0);
    Map<String, BgpCandidate> candBySender = new TreeMap<>();
    for (BgpCandidate w : winners) {
      candBySender.put(w.sender, w);
    }
    for (DefeatedCompetitor dc : sel.defeated) {
      candBySender.put(dc.candidate.sender, dc.candidate);
    }

    for (DefeatedCompetitor dc : sel.defeated) {
      BgpCandidate comp = dc.candidate;
      if (isDownstreamConsumerOf(comp.sender, dev, p, sim)) {
        continue;
      }
      switch (dc.reason) {
        case LOWER_LP:
          emitLpDomination2Stage(devB, dev, p, best, comp, true, sim);
          break;
        case LONGER_AS_PATH:
          emitLpDomination2Stage(devB, dev, p, best, comp, false, sim);
          emitAsPathDomination2Stage(devB, p, best, comp, true, sim);
          break;
        case WORSE_ORIGIN:
          emitLpDomination2Stage(devB, dev, p, best, comp, false, sim);
          emitAsPathDomination2Stage(devB, p, best, comp, false, sim);
          break;
        case HIGHER_MED: {
          emitLpDomination2Stage(devB, dev, p, best, comp, false, sim);
          emitAsPathDomination2Stage(devB, p, best, comp, false, sim);
          BgpCandidate eliminator =
              dc.defeatedBySender != null
                  ? candBySender.getOrDefault(dc.defeatedBySender, best)
                  : best;
          emitMedDomination2Stage(devB, dev, p, eliminator, comp, true, sim);
          break;
        }
        case IBGP_VS_EBGP:
        case HIGHER_IGP_COST:
        case AS_PATH_MISMATCH_FOR_MULTIPATH:
        case MULTIPATH_DISABLED_OR_CAPPED:
        case TIE_BREAK_ROUTER_ID_OR_PEER_IP:
          emitLpDomination2Stage(devB, dev, p, best, comp, false, sim);
          emitAsPathDomination2Stage(devB, p, best, comp, false, sim);
          if (Objects.equals(
              best.importedAttrs.getNeighboringAs(), comp.importedAttrs.getNeighboringAs())) {
            emitMedDomination2Stage(devB, dev, p, best, comp, false, sim);
          }
          break;
        default:
          break;
      }
    }
  }

  private static long stageABAsPathDelta(BgpCandidate cand, Prefix p, SimulationResult sim) {
    BgpRouteAttrs senderBest =
        sim.getBgpBest().getOrDefault(p, Collections.emptyMap()).get(cand.sender);
    long senderAs =
        senderBest != null
            ? senderBest.getAsPathLen().getConcreteWitness()
            : cand.wireAdv.getAsPathLen().getConcreteWitness();
    return cand.importedAttrs.getAsPathLen().getConcreteWitness() - senderAs;
  }

  /** Emits {@code comp.postLP <= best.postLP - gap} on {@code peer.best[p]} (iBGP only!). */
  private static void emitLpDomination2Stage(
      Builder devB,
      String dev,
      Prefix p,
      BgpCandidate best,
      BgpCandidate comp,
      boolean strict,
      SimulationResult sim) {
    long gap = strict ? 1L : 0L;
    EmittedBgpAd emComp = findEmittedAd(sim.getNetworkState().getDeviceState(comp.sender), dev, p);
    EmittedBgpAd emBest = findEmittedAd(sim.getNetworkState().getDeviceState(best.sender), dev, p);
    boolean compVar =
        comp.channelKind == ChannelKind.IBGP
            && !comp.importTrace.overwroteLocalPref
            && (emComp == null || !emComp.exportTrace.overwroteLocalPref);
    boolean bestVar =
        best.channelKind == ChannelKind.IBGP
            && !best.importTrace.overwroteLocalPref
            && (emBest == null || !emBest.exportTrace.overwroteLocalPref);
    long compShift =
        comp.importTrace.effectiveLpShift + (emComp != null ? emComp.exportTrace.effectiveLpShift : 0L);
    long bestShift =
        best.importTrace.effectiveLpShift + (emBest != null ? emBest.exportTrace.effectiveLpShift : 0L);
    if (compVar && bestVar) {
      ObservationRef compLp = ObservationRef.bestRoute(comp.sender, p, Field.LOCAL_PREF);
      ObservationRef bestLp = ObservationRef.bestRoute(best.sender, p, Field.LOCAL_PREF);
      devB.assumptions.add(
          new AffineConstraint(compLp, Op.LE, Value.relativeRef(bestLp, bestShift - compShift - gap)));
    } else if (compVar) {
      ObservationRef compLp = ObservationRef.bestRoute(comp.sender, p, Field.LOCAL_PREF);
      long bestPostLp =
          best.importedAttrs.getLocalPref() != null
              ? best.importedAttrs.getLocalPref().getConcreteWitness()
              : BgpAttributeRules.DEFAULT_LOCAL_PREF;
      devB.assumptions.add(
          new AffineConstraint(
              compLp,
              Op.LE,
              Value.ofLong(bestPostLp - compShift - gap, ConstantSource.REPAIR_WITNESS)));
    } else if (bestVar) {
      ObservationRef bestLp = ObservationRef.bestRoute(best.sender, p, Field.LOCAL_PREF);
      long compPostLp =
          comp.importedAttrs.getLocalPref() != null
              ? comp.importedAttrs.getLocalPref().getConcreteWitness()
              : BgpAttributeRules.DEFAULT_LOCAL_PREF;
      devB.assumptions.add(
          new AffineConstraint(
              bestLp,
              Op.GE,
              Value.ofLong(compPostLp - bestShift + gap, ConstantSource.REPAIR_WITNESS)));
    }
  }

  /** Emits {@code comp.postAS >= best.postAS + gap} on {@code peer.best[p]}. */
  private static void emitAsPathDomination2Stage(
      Builder devB,
      Prefix p,
      BgpCandidate best,
      BgpCandidate comp,
      boolean strict,
      SimulationResult sim) {
    long gap = strict ? 1L : 0L;
    ObservationRef bestAs = ObservationRef.bestRoute(best.sender, p, Field.AS_PATH_LEN);
    ObservationRef compAs = ObservationRef.bestRoute(comp.sender, p, Field.AS_PATH_LEN);
    long bestDelta = stageABAsPathDelta(best, p, sim);
    long compDelta = stageABAsPathDelta(comp, p, sim);
    devB.assumptions.add(
        new AffineConstraint(compAs, Op.GE, Value.relativeRef(bestAs, bestDelta - compDelta + gap)));
  }

  /** Emits {@code comp.postMED >= eliminator.postMED + gap} on {@code peer.best[p]} (iBGP only!). */
  private static void emitMedDomination2Stage(
      Builder devB,
      String dev,
      Prefix p,
      BgpCandidate eliminator,
      BgpCandidate comp,
      boolean strict,
      SimulationResult sim) {
    long gap = strict ? 1L : 0L;
    EmittedBgpAd emComp = findEmittedAd(sim.getNetworkState().getDeviceState(comp.sender), dev, p);
    EmittedBgpAd emElim = findEmittedAd(sim.getNetworkState().getDeviceState(eliminator.sender), dev, p);
    // On eBGP, Stage A resets MED to 0 before export policy -> peer.best.med does NOT cross eBGP!
    boolean compVar =
        comp.channelKind == ChannelKind.IBGP
            && !comp.importTrace.overwroteMed
            && (emComp == null || !emComp.exportTrace.overwroteMed);
    boolean elimVar =
        eliminator.channelKind == ChannelKind.IBGP
            && !eliminator.importTrace.overwroteMed
            && (emElim == null || !emElim.exportTrace.overwroteMed);
    long compShift =
        comp.importTrace.effectiveMedShift + (emComp != null ? emComp.exportTrace.effectiveMedShift : 0L);
    long elimShift =
        eliminator.importTrace.effectiveMedShift
            + (emElim != null ? emElim.exportTrace.effectiveMedShift : 0L);
    if (compVar && elimVar) {
      ObservationRef elimMed = ObservationRef.bestRoute(eliminator.sender, p, Field.MED);
      ObservationRef compMed = ObservationRef.bestRoute(comp.sender, p, Field.MED);
      devB.assumptions.add(
          new AffineConstraint(
              compMed, Op.GE, Value.relativeRef(elimMed, elimShift - compShift + gap)));
    } else if (compVar) {
      ObservationRef compMed = ObservationRef.bestRoute(comp.sender, p, Field.MED);
      long elimPostMed = eliminator.importedAttrs.getMed().getConcreteWitness();
      devB.assumptions.add(
          new AffineConstraint(
              compMed,
              Op.GE,
              Value.ofLong(elimPostMed - compShift + gap, ConstantSource.REPAIR_WITNESS)));
    } else if (elimVar) {
      ObservationRef elimMed = ObservationRef.bestRoute(eliminator.sender, p, Field.MED);
      long compPostMed = comp.importedAttrs.getMed().getConcreteWitness();
      devB.assumptions.add(
          new AffineConstraint(
              elimMed,
              Op.LE,
              Value.ofLong(compPostMed - elimShift - gap, ConstantSource.REPAIR_WITNESS)));
    }
  }

  /**
   * Emits negative presence assumptions {@code peer.best[p].PRESENT == false} ONLY for active BGP
   * peers that truly have NO {@code OVERALL_BEST} / BGP route for {@code p} (never falsely assuming
   * {@code peer.best.present == false} when peer has a route that was export-denied or loop-dropped!).
   */
  private static void emitAbsentBgpPeerClosure2Stage(
      Map<String, Builder> builders, String dev, Prefix p, SimulationResult sim) {
    Builder devB = getOrCreate(builders, dev);
    Map<String, ConvergedRoute> ribForP = sim.getMainRib().getOrDefault(p, Collections.emptyMap());
    Map<String, BgpRouteAttrs> bgpForP = sim.getBgpBest().getOrDefault(p, Collections.emptyMap());
    for (String peer : sim.getActiveBgpPeers(dev).keySet()) {
      ConvergedRoute peerRib = ribForP.get(peer);
      BgpRouteAttrs peerBgp = bgpForP.get(peer);
      if ((peerRib != null && !peerRib.discard) || peerBgp != null) {
        continue;
      }
      ObservationRef absBest = ObservationRef.bestRoute(peer, p, Field.PRESENT);
      AffineConstraint absConstraint = new AffineConstraint(absBest, Op.EQ, Value.ofBool(false));
      devB.assumptions.add(absConstraint);
      Builder peerB = getOrCreate(builders, peer);
      peerB.guarantees.add(absConstraint);
      peerB.unconditionalGuarantees.add(absConstraint);
    }
  }

  /**
   * Unified 2-stage IGP transfer guarantee and consumer assumptions on {@code peer.best[p].metric}.
   */
  private static void emitIgpBestTransferAndAssumptions2Stage(
      Builder devB,
      String dev,
      Prefix p,
      ChannelKind winningProto,
      ConvergedRoute cr,
      List<IgpCandidate> candidates,
      Map<String, ConvergedRoute> ribForPrefix) {
    List<IgpCandidate> sameProto = new ArrayList<>();
    for (IgpCandidate c : candidates) {
      if (c.channelKind == winningProto) {
        sameProto.add(c);
      }
    }
    Map<String, IgpCandidate> byPeerIface = new TreeMap<>();
    for (IgpCandidate c : sameProto) {
      byPeerIface.put(c.neighborDevice + "@" + c.egressInterface, c);
    }
    List<IgpCandidate> chosen = new ArrayList<>();
    for (IgpCandidate c : byPeerIface.values()) {
      if (cr.selectedControlPeers.contains(c.neighborDevice)) {
        chosen.add(c);
      }
    }
    if (!chosen.isEmpty()) {
      IgpCandidate win = chosen.get(0);
      ObservationRef devMetric = ObservationRef.bestRoute(dev, p, Field.METRIC);
      ObservationRef winMetric = ObservationRef.bestRoute(win.neighborDevice, p, Field.METRIC);
      devB.guarantees.add(
          new AffineConstraint(devMetric, Op.EQ, Value.relativeRef(winMetric, win.linkCost)));
      for (IgpCandidate c : chosen) {
        devB.assumptions.add(
            new AffineConstraint(
                ObservationRef.bestRoute(c.neighborDevice, p, Field.PRESENT),
                Op.EQ,
                Value.ofBool(true)));
      }
      for (int i = 0; i < chosen.size(); i++) {
        for (int j = i + 1; j < chosen.size(); j++) {
          IgpCandidate a = chosen.get(i);
          IgpCandidate b = chosen.get(j);
          if (a.neighborDevice.equals(b.neighborDevice)) {
            continue;
          }
          ObservationRef aMetric = ObservationRef.bestRoute(a.neighborDevice, p, Field.METRIC);
          ObservationRef bMetric = ObservationRef.bestRoute(b.neighborDevice, p, Field.METRIC);
          devB.assumptions.add(
              new AffineConstraint(
                  bMetric, Op.EQ, Value.relativeRef(aMetric, a.linkCost - b.linkCost)));
        }
      }
      for (IgpCandidate comp : byPeerIface.values()) {
        if (cr.selectedControlPeers.contains(comp.neighborDevice)) {
          continue;
        }
        ConvergedRoute compRib = ribForPrefix.get(comp.neighborDevice);
        if (compRib != null && compRib.selectedControlPeers.contains(dev)) {
          continue;
        }
        ObservationRef compMetric = ObservationRef.bestRoute(comp.neighborDevice, p, Field.METRIC);
        devB.assumptions.add(
            new AffineConstraint(
                compMetric,
                Op.GE,
                Value.relativeRef(winMetric, win.linkCost - comp.linkCost + 1L)));
      }
    } else if (cr.igpDistance != null) {
      ObservationRef devMetric = ObservationRef.bestRoute(dev, p, Field.METRIC);
      devB.guarantees.add(
          cr.igpDistance.toTransferGuarantee(devMetric, ConstantSource.PROTOCOL_SEMANTICS));
    }
  }

  private static void emitGenericIntentGuarantees(
      Builder b, NetworkIntent intent, SimulationResult sim) {
    String dev = intent.getDevice();
    DeviceState ds = sim.getNetworkState().getDeviceState(dev);
    for (org.batfish.starloom.model.SymbolicConstraint gc : intent.getGoalConstraints()) {
      for (Prefix p : gc.getLhs().getTarget().getMembers()) {
        Set<String> accepted = sim.getAcceptedByPrefix().getOrDefault(p, Collections.emptySet());
        ConvergedRoute cr = sim.getMainRib().getOrDefault(p, Collections.emptyMap()).get(dev);
        // R3-09: NEVER read losing BGP attributes onto a non-BGP BEST_ROUTE!
        BgpRouteAttrs bgp =
            (cr != null
                    && (cr.protocol == RoutingProtocol.BGP || cr.protocol == RoutingProtocol.IBGP))
                ? cr.bgpAttrs
                : null;
        switch (gc.getLhs().getField()) {
          case PRESENT:
            boolean isFwd =
                gc.getLhs().getStage()
                    == org.batfish.starloom.model.SymbolicConstraint.ObservationStage.FORWARDING;
            boolean pres =
                isFwd ? reachesAcceptedSink(dev, p, sim, accepted) : (cr != null && !cr.discard);
            b.guarantees.add(
                new AffineConstraint(
                    isFwd
                        ? ObservationRef.forwarding(dev, p, Field.PRESENT)
                        : ObservationRef.bestRoute(dev, p, Field.PRESENT),
                    Op.EQ,
                    Value.ofBool(pres)));
            break;
          case LOCAL_PREF:
            if (bgp != null && bgp.getLocalPref() != null) {
              b.guarantees.add(
                  new AffineConstraint(
                      ObservationRef.bestRoute(dev, p, Field.LOCAL_PREF),
                      Op.EQ,
                      Value.ofLong(
                          bgp.getLocalPref().getConcreteWitness(),
                          ConstantSource.PROTOCOL_SEMANTICS)));
            }
            break;
          case AS_PATH_LEN:
            if (bgp != null) {
              b.guarantees.add(
                  new AffineConstraint(
                      ObservationRef.bestRoute(dev, p, Field.AS_PATH_LEN),
                      Op.EQ,
                      Value.ofLong(
                          bgp.getAsPathLen().getConcreteWitness(),
                          ConstantSource.PROTOCOL_SEMANTICS)));
            }
            break;
          case MED:
            if (bgp != null) {
              b.guarantees.add(
                  new AffineConstraint(
                      ObservationRef.bestRoute(dev, p, Field.MED),
                      Op.EQ,
                      Value.ofLong(
                          bgp.getMed().getConcreteWitness(), ConstantSource.PROTOCOL_SEMANTICS)));
            }
            break;
          case METRIC:
            if (cr != null && cr.igpDistance != null) {
              b.guarantees.add(
                  new AffineConstraint(
                      ObservationRef.bestRoute(dev, p, Field.METRIC),
                      Op.EQ,
                      Value.ofLong(
                          cr.igpDistance.getConcreteWitness(), ConstantSource.PROTOCOL_SEMANTICS)));
            }
            break;
          case COMMUNITIES:
            if (bgp != null && gc.getRhs().getCommunityValue() != null) {
              StandardCommunity sc = gc.getRhs().getCommunityValue();
              b.guarantees.add(
                  new AffineConstraint(
                      ObservationRef.bestRoute(dev, p, Field.COMMUNITIES),
                      bgp.getCommunities().contains(sc) ? Op.CONTAINS : Op.NOT_CONTAINS,
                      Value.ofCommunity(sc)));
            }
            break;
          case NEXT_HOP_COUNT:
            ResolvedFibEntry fib = ds == null ? null : ds.resolveFibLpm(p);
            int cnt =
                fib == null || fib.status != FibStatus.FORWARDING
                    ? 0
                    : ProofBundle.deduplicatedFibNextHopCount(fib.adjacencies);
            b.guarantees.add(
                new AffineConstraint(
                    ObservationRef.forwarding(dev, p, Field.NEXT_HOP_COUNT),
                    Op.EQ,
                    Value.ofLong(cnt, ConstantSource.REPAIR_WITNESS)));
            break;
          case WAYPOINT_ALL_PATHS:
            if (gc.getLhs().getQualifier() != null) {
              boolean wpOk =
                  reachesAcceptedSink(dev, p, sim, accepted)
                      && allPathsVisitWaypoint(dev, gc.getLhs().getQualifier(), p, sim, accepted);
              b.guarantees.add(
                  new AffineConstraint(
                      ObservationRef.waypoint(dev, p, gc.getLhs().getQualifier()),
                      Op.EQ,
                      Value.ofBool(wpOk)));
            }
            break;
          default:
            break;
        }
      }
    }
  }

  /**
   * Bidirectional Phase C feedback oracle: computes widest area-maximizing feasible separation
   * bounds {@code (r1 <= b1, r2 >= b2)} or {@code (r1 >= b1, r2 <= b2)} for independent originator
   * roots on inequality assumptions (preserving witness inclusion!), and exact {@code == w} only
   * when an equality ties two independent roots.
   */
  private static boolean runPhaseCWidestSeparation(
      Map<String, Builder> builders,
      VerificationReport firstCheck,
      Map<String, ObservationRef> originatorRootRefs,
      Map<String, Long> originatorRootWitness) {
    // Index exact 1-hop linear transfer equations `obs == upstream + shift` across all builders.
    Map<String, AffineConstraint> linearDefByObs = new TreeMap<>();
    for (Builder b : builders.values()) {
      for (AffineConstraint g : b.guarantees) {
        if (g.getOp() == Op.EQ
            && g.getRhs().getKind() == Value.Kind.RELATIVE_REF
            && g.getRhs().getRefObs() != null) {
          linearDefByObs.putIfAbsent(g.getLhs().canonicalKey(), g);
        }
      }
    }

    boolean tightened = false;
    for (String err : firstCheck.getErrors()) {
      if (!err.startsWith("Undischarged scoped numeric assumption on ")) {
        continue;
      }
      for (Builder b : builders.values()) {
        for (AffineConstraint a : b.assumptions) {
          if (a.getLhs().getField().getValueType() != ObservationRef.ValueType.LONG) {
            continue;
          }
          if (!err.contains(a.toString())) {
            continue;
          }
          // Trace LHS and RHS (if relative) back to their independent originator roots.
          RootTrace lhsTrace = traceToOriginatorRoot(a.getLhs(), linearDefByObs, originatorRootRefs);
          RootTrace rhsTrace =
              a.getRhs().getKind() == Value.Kind.RELATIVE_REF && a.getRhs().getRefObs() != null
                  ? traceToOriginatorRoot(a.getRhs().getRefObs(), linearDefByObs, originatorRootRefs)
                  : null;
          if (lhsTrace != null && rhsTrace != null && !lhsTrace.root.equals(rhsTrace.root)) {
            long w1 = originatorRootWitness.getOrDefault(lhsTrace.root.canonicalKey(), 0L);
            long w2 = originatorRootWitness.getOrDefault(rhsTrace.root.canonicalKey(), 0L);
            long off = a.getRhs().getOffset();
            if (applyWidestSeparationPair(
                builders, lhsTrace.root, lhsTrace.shift, w1, a.getOp(), rhsTrace.root, rhsTrace.shift, w2, off)) {
              tightened = true;
              continue;
            }
          }
          // Fallback: tighten all originator roots matching (prefix, field) to concrete witness.
          Prefix p = a.getLhs().getPrefix();
          for (Map.Entry<String, ObservationRef> re : originatorRootRefs.entrySet()) {
            ObservationRef rootRef = re.getValue();
            if (p.equals(rootRef.getPrefix()) && rootRef.getField() == a.getLhs().getField()) {
              long w = originatorRootWitness.getOrDefault(re.getKey(), 0L);
              Builder origB = getOrCreate(builders, rootRef.getOwner());
              AffineConstraint rootEq =
                  new AffineConstraint(
                      rootRef, Op.EQ, Value.ofLong(w, ConstantSource.PROTOCOL_SEMANTICS));
              origB.guarantees.add(rootEq);
              origB.unconditionalGuarantees.add(rootEq);
              origB.proofNotes.add(
                  "Phase C: tightened independent originator root " + rootRef + " == " + w);
              tightened = true;
            }
          }
        }
      }
    }
    return tightened;
  }

  private static final class RootTrace {
    final ObservationRef root;
    final long shift;

    RootTrace(ObservationRef root, long shift) {
      this.root = root;
      this.shift = shift;
    }
  }

  @Nullable
  private static RootTrace traceToOriginatorRoot(
      ObservationRef start,
      Map<String, AffineConstraint> linearDefByObs,
      Map<String, ObservationRef> originatorRootRefs) {
    ObservationRef cur = start;
    long totalShift = 0L;
    Set<String> visited = new HashSet<>();
    for (int hop = 0; hop < 32; hop++) {
      String k = cur.canonicalKey();
      if (originatorRootRefs.containsKey(k)) {
        return new RootTrace(cur, totalShift);
      }
      if (!visited.add(k)) {
        return null;
      }
      AffineConstraint def = linearDefByObs.get(k);
      if (def == null || def.getRhs().getRefObs() == null) {
        return null;
      }
      totalShift += def.getRhs().getOffset();
      cur = def.getRhs().getRefObs();
    }
    return null;
  }

  /**
   * Computes widest witness-preserving separation bounds on independent originator roots {@code r1}
   * and {@code r2} for {@code (r1 + s1) op (r2 + s2 + off)} using exact {@link BigInteger} math.
   */
  private static boolean applyWidestSeparationPair(
      Map<String, Builder> builders,
      ObservationRef r1,
      long s1,
      long w1,
      Op op,
      ObservationRef r2,
      long s2,
      long w2,
      long off) {
    BigInteger lo1 = BigInteger.ZERO;
    BigInteger hi1 = BigInteger.valueOf(r1.getField() == Field.AS_PATH_LEN ? 64L : 65_535L);
    BigInteger lo2 = BigInteger.ZERO;
    BigInteger hi2 = BigInteger.valueOf(r2.getField() == Field.AS_PATH_LEN ? 64L : 65_535L);
    BigInteger bw1 = BigInteger.valueOf(w1);
    BigInteger bw2 = BigInteger.valueOf(w2);
    BigInteger bs1 = BigInteger.valueOf(s1);
    BigInteger bs2 = BigInteger.valueOf(s2);
    BigInteger boff = BigInteger.valueOf(off);

    Op op1;
    Op op2;
    BigInteger b1;
    BigInteger b2;
    switch (op) {
      case EQ:
        // Witness must satisfy w1 + s1 == w2 + s2 + off; reject disjoint EQ roots!
        if (!bw1.add(bs1).equals(bw2.add(bs2).add(boff))) {
          return false;
        }
        op1 = Op.EQ;
        op2 = Op.EQ;
        b1 = bw1;
        b2 = bw2;
        break;
      case LT:
      case LE: {
        BigInteger strictGap = op == Op.LT ? BigInteger.ONE : BigInteger.ZERO;
        // Need b1 - b2 <= c where c = s2 + off - s1 - strictGap, AND w1 <= b1, w2 >= b2!
        BigInteger c = bs2.add(boff).subtract(bs1).subtract(strictGap);
        if (bw1.subtract(bw2).compareTo(c) > 0) {
          return false;
        }
        BigInteger effLo1 = lo1.max(bw1);
        BigInteger effHi2 = hi2.min(bw2);
        BigInteger minB2 = lo2.max(effLo1.subtract(c));
        BigInteger maxB2 = effHi2.min(hi1.subtract(c));
        if (minB2.compareTo(maxB2) > 0) {
          return false;
        }
        BigInteger targetB2 = effHi2.add(effLo1).subtract(c).divide(BigInteger.valueOf(2));
        b2 = targetB2.max(minB2).min(maxB2);
        b1 = hi1.min(b2.add(c));
        op1 = Op.LE;
        op2 = Op.GE;
        break;
      }
      case GT:
      case GE: {
        BigInteger strictGap = op == Op.GT ? BigInteger.ONE : BigInteger.ZERO;
        // Need b1 - b2 >= d where d = s2 + off + strictGap - s1, AND w1 >= b1, w2 <= b2!
        BigInteger d = bs2.add(boff).add(strictGap).subtract(bs1);
        if (bw1.subtract(bw2).compareTo(d) < 0) {
          return false;
        }
        BigInteger effHi1 = hi1.min(bw1);
        BigInteger effLo2 = lo2.max(bw2);
        BigInteger minB2 = effLo2.max(lo1.subtract(d));
        BigInteger maxB2 = hi2.min(effHi1.subtract(d));
        if (minB2.compareTo(maxB2) > 0) {
          return false;
        }
        BigInteger targetB2 = effLo2.add(effHi1).subtract(d).divide(BigInteger.valueOf(2));
        b2 = targetB2.max(minB2).min(maxB2);
        b1 = lo1.max(b2.add(d));
        op1 = Op.GE;
        op2 = Op.LE;
        break;
      }
      default:
        return false;
    }

    Builder m1 = getOrCreate(builders, r1.getOwner());
    AffineConstraint g1 =
        new AffineConstraint(
            r1, op1, Value.ofLong(b1.longValueExact(), ConstantSource.PROTOCOL_SEMANTICS));
    m1.guarantees.add(g1);
    m1.unconditionalGuarantees.add(g1);
    m1.proofNotes.add("Phase C separation: " + g1);

    Builder m2 = getOrCreate(builders, r2.getOwner());
    AffineConstraint g2 =
        new AffineConstraint(
            r2, op2, Value.ofLong(b2.longValueExact(), ConstantSource.PROTOCOL_SEMANTICS));
    m2.guarantees.add(g2);
    m2.unconditionalGuarantees.add(g2);
    m2.proofNotes.add("Phase C separation: " + g2);
    return true;
  }

  /**
   * Generically simplifies redundant constant numeric bounds ({@code EQ / GE / GT / LE / LT}) on
   * the same {@code BEST_ROUTE} root observation in {@code b.guarantees} (e.g. collapsing {@code
   * {eq 0, ge 0, le 0, le 1}} into a single canonical {@code eq 0} while keeping {@code
   * unconditionalGuarantees} in sync).
   */
  private static void simplifyRedundantNumericBounds(Builder b) {
    Map<ObservationRef, List<AffineConstraint>> rootBoundsByObs = new TreeMap<>();
    for (AffineConstraint g : b.guarantees) {
      if (g.getLhs().getStage() == ObservationRef.Stage.BEST_ROUTE
          && g.getLhs().getField().getValueType() == ObservationRef.ValueType.LONG
          && g.getRhs().getKind() == Value.Kind.LONG
          && g.getRhs().getLongValue() != null
          && (g.getOp() == Op.EQ
              || g.getOp() == Op.GE
              || g.getOp() == Op.GT
              || g.getOp() == Op.LE
              || g.getOp() == Op.LT)) {
        rootBoundsByObs.computeIfAbsent(g.getLhs(), k -> new ArrayList<>()).add(g);
      }
    }
    for (Map.Entry<ObservationRef, List<AffineConstraint>> e : rootBoundsByObs.entrySet()) {
      List<AffineConstraint> group = e.getValue();
      if (group.size() <= 1) {
        continue;
      }
      ObservationRef obs = e.getKey();
      Long maxLo = null;
      Long minHi = null;
      boolean allUncond = true;
      for (AffineConstraint g : group) {
        if (!b.unconditionalGuarantees.contains(g)) {
          allUncond = false;
        }
        long v = g.getRhs().getLongValue();
        switch (g.getOp()) {
          case EQ:
            maxLo = maxLo == null ? v : Math.max(maxLo, v);
            minHi = minHi == null ? v : Math.min(minHi, v);
            break;
          case GE:
            maxLo = maxLo == null ? v : Math.max(maxLo, v);
            break;
          case GT:
            maxLo = maxLo == null ? (v + 1L) : Math.max(maxLo, v + 1L);
            break;
          case LE:
            minHi = minHi == null ? v : Math.min(minHi, v);
            break;
          case LT:
            minHi = minHi == null ? (v - 1L) : Math.min(minHi, v - 1L);
            break;
          default:
            break;
        }
      }
      if (maxLo != null && minHi != null && maxLo > minHi) {
        // Contradictory bounds: preserve original constraints so ContractVerifier catches it!
        continue;
      }
      b.guarantees.removeAll(group);
      b.unconditionalGuarantees.removeAll(group);
      if (maxLo != null && minHi != null && maxLo.equals(minHi)) {
        AffineConstraint eq =
            new AffineConstraint(
                obs, Op.EQ, Value.ofLong(maxLo, ConstantSource.PROTOCOL_SEMANTICS));
        b.guarantees.add(eq);
        if (allUncond) {
          b.unconditionalGuarantees.add(eq);
        }
      } else {
        if (maxLo != null) {
          AffineConstraint ge =
              new AffineConstraint(
                  obs, Op.GE, Value.ofLong(maxLo, ConstantSource.PROTOCOL_SEMANTICS));
          b.guarantees.add(ge);
          if (allUncond) {
            b.unconditionalGuarantees.add(ge);
          }
        }
        if (minHi != null) {
          AffineConstraint le =
              new AffineConstraint(
                  obs, Op.LE, Value.ofLong(minHi, ConstantSource.PROTOCOL_SEMANTICS));
          b.guarantees.add(le);
          if (allUncond) {
            b.unconditionalGuarantees.add(le);
          }
        }
      }
    }
  }

  private static boolean reachesAcceptedSink(
      String start, Prefix p, SimulationResult sim, Set<String> accepted) {
    Set<String> visited = new HashSet<>();
    Deque<String> q = new ArrayDeque<>();
    q.add(start);
    visited.add(start);
    while (!q.isEmpty()) {
      String cur = q.poll();
      DeviceState ds = sim.getNetworkState().getDeviceState(cur);
      ResolvedFibEntry fib = ds == null ? null : ds.resolveFibLpm(p);
      if (fib != null && fib.status == FibStatus.DISCARD) {
        continue;
      }
      if (accepted.contains(cur) || (fib != null && fib.status == FibStatus.LOCAL_ACCEPT)) {
        return true;
      }
      if (fib == null || fib.status != FibStatus.FORWARDING) {
        continue;
      }
      for (LocalDeviceView.ForwardingAdjacency adj : fib.adjacencies) {
        if (adj.getNextHopDevice() != null && visited.add(adj.getNextHopDevice())) {
          q.add(adj.getNextHopDevice());
        }
      }
    }
    return false;
  }

  private static boolean allPathsVisitWaypoint(
      String start, @Nullable String waypoint, Prefix p, SimulationResult sim, Set<String> accepted) {
    if (waypoint == null) {
      return false;
    }
    if (start.equals(waypoint)) {
      return reachesAcceptedSink(start, p, sim, accepted);
    }
    Set<String> visited = new HashSet<>();
    Deque<String> q = new ArrayDeque<>();
    q.add(start);
    visited.add(start);
    while (!q.isEmpty()) {
      String cur = q.poll();
      if (cur.equals(waypoint)) {
        continue;
      }
      DeviceState ds = sim.getNetworkState().getDeviceState(cur);
      ResolvedFibEntry fib = ds == null ? null : ds.resolveFibLpm(p);
      if (fib != null && fib.status == FibStatus.DISCARD) {
        continue;
      }
      if (accepted.contains(cur) || (fib != null && fib.status == FibStatus.LOCAL_ACCEPT)) {
        return false;
      }
      if (fib == null || fib.status != FibStatus.FORWARDING) {
        continue;
      }
      for (LocalDeviceView.ForwardingAdjacency adj : fib.adjacencies) {
        String nxt = adj.getNextHopDevice();
        if (nxt != null && !nxt.equals(waypoint) && visited.add(nxt)) {
          q.add(nxt);
        }
      }
    }
    return true;
  }

  private static boolean emitsPermittedTo(DeviceState ds, String peer, Prefix p) {
    for (EmittedBgpAd em : ds.getEmittedBgpAds(p)) {
      if (peer.equals(em.receiver) && em.permitted) {
        return true;
      }
    }
    return false;
  }

  private static SortedMap<String, CertifiedContract> buildContracts(
      Map<String, Builder> builders, CertificationStatus status) {
    SortedMap<String, CertifiedContract> out = new TreeMap<>();
    for (Map.Entry<String, Builder> e : builders.entrySet()) {
      out.put(e.getKey(), e.getValue().build(status));
    }
    return out;
  }

  private static Builder getOrCreate(Map<String, Builder> builders, String dev) {
    return builders.computeIfAbsent(dev, Builder::new);
  }
}
