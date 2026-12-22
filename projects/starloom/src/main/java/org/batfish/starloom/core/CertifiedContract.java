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
import org.batfish.starloom.core.SymbolicRouteSimulator.BgpImportedCandidate;
import org.batfish.starloom.core.SymbolicRouteSimulator.ConvergedRoute;
import org.batfish.starloom.core.SymbolicRouteSimulator.IgpCandidate;
import org.batfish.starloom.core.SymbolicRouteSimulator.SimulationResult;
import org.batfish.starloom.core.TransferRouteDiff.LogicalPolicy;
import org.batfish.starloom.core.TransferRouteDiff.RepairObject;
import org.batfish.starloom.model.NetworkIntent;
import org.batfish.starloom.model.SpecPredicate;

/**
 * Two-layer certified per-device symbolic Assume-Guarantee contract ({@link BehaviorContract} +
 * {@link RealizabilityCertificate}), synthesized via Bidirectional Phase A/B/C closure over {@link
 * DeviceState} / {@link DeviceSemantics} and independently audited by {@link ContractVerifier}.
 *
 * <ul>
 *   <li><b>Layer 1 — {@link BehaviorContract}</b> (normative SpecLoom specification): pure I/O
 *       symbolic boundary {@code A_R => G_R}, {@link RepairEnvelope} (allowed objects, logical
 *       policy descriptors, baseline frame conditions), per-device repair &amp; protected
 *       obligations, and covered intent IDs — preserving full downstream synthesis freedom.
 *   <li><b>Layer 2 — {@link RealizabilityCertificate}</b> (constructive proof evidence): a
 *       verified normalized {@link TransferRouteDiff} witness realization, upstream provider
 *       dependency edges, {@link CertificationStatus}, and proof justifications.
 * </ul>
 */
public final class CertifiedContract {

  /**
   * Structured baseline-preservation frame condition aggregated per modified object: preserves
   * baseline transfer behavior for every prefix OUTSIDE {@link #getModifiedPrefixes()}.
   */
  public static final class FrameCondition implements Comparable<FrameCondition> {
    @Nonnull private final String _objectId;
    @Nonnull private final ImmutableSortedSet<Prefix> _modifiedPrefixes;
    private final boolean _interfaceWide;

    public FrameCondition(
        @Nonnull String objectId,
        @Nonnull Collection<Prefix> modifiedPrefixes,
        boolean interfaceWide) {
      _objectId = requireNonNull(objectId, "objectId");
      _modifiedPrefixes = ImmutableSortedSet.copyOf(modifiedPrefixes);
      _interfaceWide = interfaceWide;
    }

    @Nonnull
    public String getObjectId() {
      return _objectId;
    }

    @Nonnull
    public SortedSet<Prefix> getModifiedPrefixes() {
      return _modifiedPrefixes;
    }

    public boolean isInterfaceWide() {
      return _interfaceWide;
    }

    public boolean allowsModificationOf(@Nonnull Prefix prefix) {
      return _interfaceWide || _modifiedPrefixes.contains(prefix);
    }

    @Override
    public int compareTo(@Nonnull FrameCondition other) {
      return _objectId.compareTo(other._objectId);
    }

    @Override
    public boolean equals(Object o) {
      if (this == o) {
        return true;
      }
      if (!(o instanceof FrameCondition)) {
        return false;
      }
      FrameCondition that = (FrameCondition) o;
      return _interfaceWide == that._interfaceWide
          && _objectId.equals(that._objectId)
          && _modifiedPrefixes.equals(that._modifiedPrefixes);
    }

    @Override
    public int hashCode() {
      return Objects.hash(_objectId, _modifiedPrefixes, _interfaceWide);
    }

    @Override
    public String toString() {
      if (_interfaceWide) {
        return "PRESERVE_NON_MODIFIED_OBJECTS(" + _objectId + ", scope=INTERFACE_WIDE)";
      }
      return "PRESERVE_BASELINE(" + _objectId + ", prefix not in " + _modifiedPrefixes + ")";
    }
  }

  /** Normative modification envelope telling SpecLoom what may change and what must preserve baseline. */
  public static final class RepairEnvelope {
    @Nonnull private final ImmutableSortedSet<RepairObject> _repairObjects;
    @Nonnull private final ImmutableList<LogicalPolicy> _logicalPolicies;
    @Nonnull private final ImmutableSortedSet<FrameCondition> _structuredFrames;
    @Nonnull private final ImmutableSortedSet<String> _frameConditions;

    public RepairEnvelope(
        @Nonnull Collection<RepairObject> repairObjects,
        @Nonnull Collection<LogicalPolicy> logicalPolicies,
        @Nonnull Collection<String> frameConditions) {
      this(repairObjects, logicalPolicies, Collections.emptyList(), frameConditions);
    }

    public RepairEnvelope(
        @Nonnull Collection<RepairObject> repairObjects,
        @Nonnull Collection<LogicalPolicy> logicalPolicies,
        @Nonnull Collection<FrameCondition> structuredFrames,
        @Nonnull Collection<String> legacyFrameStrings) {
      _repairObjects = ImmutableSortedSet.copyOf(repairObjects);
      _logicalPolicies = ImmutableList.copyOf(logicalPolicies);
      _structuredFrames = ImmutableSortedSet.copyOf(structuredFrames);
      Set<String> rendered = new TreeSet<>(legacyFrameStrings);
      for (FrameCondition fc : _structuredFrames) {
        rendered.add(fc.toString());
      }
      _frameConditions = ImmutableSortedSet.copyOf(rendered);
    }

    @Nonnull
    public SortedSet<RepairObject> getRepairObjects() {
      return _repairObjects;
    }

    @Nonnull
    public List<LogicalPolicy> getLogicalPolicies() {
      return _logicalPolicies;
    }

    @Nonnull
    public SortedSet<FrameCondition> getStructuredFrames() {
      return _structuredFrames;
    }

    /** Human-readable rendering of all baseline-preservation frame obligations. */
    @Nonnull
    public SortedSet<String> getFrameConditions() {
      return _frameConditions;
    }
  }

  /** Layer 1 (Normative): pure I/O symbolic behavior contract delivered to SpecLoom. */
  public static final class BehaviorContract {
    @Nonnull private final String _owner;
    @Nonnull private final String _vrf;
    @Nonnull private final String _semanticsProfile;
    @Nonnull private final RepairEnvelope _repairEnvelope;
    @Nonnull private final ImmutableSortedSet<Prefix> _repairPrefixes;
    @Nonnull private final ImmutableSortedSet<Prefix> _protectedPrefixes;
    @Nonnull private final ImmutableSortedSet<AffineConstraint> _assumptions;
    @Nonnull private final ImmutableSortedSet<AffineConstraint> _guarantees;
    @Nonnull private final ImmutableSortedSet<String> _coveredIntentIds;

    public BehaviorContract(
        @Nonnull String owner,
        @Nonnull String vrf,
        @Nonnull String semanticsProfile,
        @Nonnull RepairEnvelope repairEnvelope,
        @Nonnull Collection<Prefix> repairPrefixes,
        @Nonnull Collection<Prefix> protectedPrefixes,
        @Nonnull Collection<AffineConstraint> assumptions,
        @Nonnull Collection<AffineConstraint> guarantees,
        @Nonnull Collection<String> coveredIntentIds) {
      _owner = requireNonNull(owner, "owner");
      _vrf = requireNonNull(vrf, "vrf");
      _semanticsProfile = requireNonNull(semanticsProfile, "semanticsProfile");
      _repairEnvelope = requireNonNull(repairEnvelope, "repairEnvelope");
      _repairPrefixes = ImmutableSortedSet.copyOf(repairPrefixes);
      _protectedPrefixes = ImmutableSortedSet.copyOf(protectedPrefixes);
      _assumptions = ImmutableSortedSet.copyOf(assumptions);
      _guarantees = ImmutableSortedSet.copyOf(guarantees);
      _coveredIntentIds = ImmutableSortedSet.copyOf(coveredIntentIds);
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

    @Nonnull
    public RepairEnvelope getRepairEnvelope() {
      return _repairEnvelope;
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

  /** Aggregated synthesis and independent verification bundle across all participating routers. */
  public static final class SynthesisBundle {
    @Nonnull private final ImmutableSortedMap<String, CertifiedContract> _contractsByDevice;
    @Nonnull private final CertificationStatus _status;
    private final boolean _compositionalDischargeCertified;
    private final boolean _fibAcyclic;
    @Nonnull private final ImmutableList<String> _certificationErrors;

    SynthesisBundle(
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

  @Nonnull
  public SortedSet<RepairObject> getRepairObjects() {
    return _behaviorContract.getRepairEnvelope().getRepairObjects();
  }

  public boolean isModified() {
    return !getRepairObjects().isEmpty();
  }

  @Nonnull
  public List<LogicalPolicy> getLogicalPolicies() {
    return _behaviorContract.getRepairEnvelope().getLogicalPolicies();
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
    final Set<RepairObject> repairObjects = new TreeSet<>();
    final List<LogicalPolicy> logicalPolicies = new ArrayList<>();
    final Map<String, Set<Prefix>> modifiedPrefixesByObject = new TreeMap<>();
    final Set<String> interfaceWideObjects = new TreeSet<>();
    final Set<Prefix> repairPrefixes = new TreeSet<>();
    final Set<Prefix> protectedPrefixes = new TreeSet<>();
    final Set<AffineConstraint> assumptions = new LinkedHashSet<>();
    final Set<AffineConstraint> guarantees = new LinkedHashSet<>();
    final Set<AffineConstraint> unconditionalGuarantees = new LinkedHashSet<>();
    final Set<String> coveredIntentIds = new TreeSet<>();
    final List<TransferRouteDiff> realizationDiffs = new ArrayList<>();
    final List<String> proofNotes = new ArrayList<>();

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
      List<FrameCondition> frames = new ArrayList<>();
      for (Map.Entry<String, Set<Prefix>> fe : modifiedPrefixesByObject.entrySet()) {
        frames.add(
            new FrameCondition(
                fe.getKey(), fe.getValue(), interfaceWideObjects.contains(fe.getKey())));
      }
      for (String iw : interfaceWideObjects) {
        if (!modifiedPrefixesByObject.containsKey(iw)) {
          frames.add(new FrameCondition(iw, Collections.emptySet(), true));
        }
      }
      RepairEnvelope env =
          new RepairEnvelope(repairObjects, logicalPolicies, frames, Collections.emptyList());
      BehaviorContract bc =
          new BehaviorContract(
              owner,
              "default",
              CapabilityProfile.PROFILE_VERSION,
              env,
              repairPrefixes,
              protectedPrefixes,
              assumptions,
              guarantees,
              coveredIntentIds);
      RealizabilityCertificate cert =
          new RealizabilityCertificate(realizationDiffs, providers, status, proofNotes);
      return new CertifiedContract(bc, cert, unconditionalGuarantees);
    }
  }

  /**
   * Synthesizes two-layer per-device symbolic contracts via Bidirectional Phase A/B/C closure over
   * {@link DeviceState} and audits them independently via {@link ContractVerifier}.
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
    Collection<TransferRouteDiff> normDiffs =
        mergedDiffs.isCompatible() ? mergedDiffs.getNormalizedDiffs() : appliedDiffs;

    // 1. Seed localized repair objects, LogicalPolicy descriptors, realization diffs, and
    //    object-aggregated structured FrameConditions (`prefix not in {P, Q}` — never contradicting!).
    for (TransferRouteDiff d : normDiffs) {
      Builder b = getOrCreate(builders, d.getTarget().getOwner());
      b.repairObjects.add(d.getTarget());
      b.realizationDiffs.add(d);
      if (d.getLogicalPolicy() != null && !b.logicalPolicies.contains(d.getLogicalPolicy())) {
        b.logicalPolicies.add(d.getLogicalPolicy());
      }
      if (d.getGuardPrefix() != null) {
        b.repairPrefixes.add(d.getGuardPrefix());
        b.modifiedPrefixesByObject
            .computeIfAbsent(d.getTarget().objectId(), k -> new TreeSet<>())
            .add(d.getGuardPrefix());
      } else {
        b.interfaceWideObjects.add(d.getTarget().objectId());
      }
    }

    // 2. Seed per-device repair & protected prefixes WITHOUT cross-device prefix erasure!
    //    (If device A has intact reach(P) while device R has violated LB(P), A keeps P protected!)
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

    // 3. Phase A (Forward 1-hop transfer guarantees G_S + Complete local consumer assumptions A_R).
    for (Map.Entry<Prefix, Map<String, ConvergedRoute>> pe : sim.getMainRib().entrySet()) {
      Prefix p = pe.getKey();
      Map<String, ConvergedRoute> rib = pe.getValue();
      Map<String, Map<String, BgpImportedCandidate>> bgpImpForP =
          sim.getBgpImported().getOrDefault(p, Collections.emptyMap());
      Map<String, List<IgpCandidate>> igpCandsForP =
          sim.getIgpCandidates().getOrDefault(p, Collections.emptyMap());
      Set<String> accepted = sim.getAcceptedByPrefix().getOrDefault(p, Collections.emptySet());

      // 3a. Forward 1-hop BGP ADVERTISEMENT transfer guarantees (both permitted AND denied import
      //     edges, plus export community path conditions!).
      for (Map.Entry<String, DeviceState> dse : sim.getNetworkState().getAllDeviceStates().entrySet()) {
        String receiver = dse.getKey();
        DeviceState recvState = dse.getValue();
        for (PreImportBgpAd ad : recvState.getPreImportBgpAds(p).values()) {
          String sender = ad.sender;
          Builder senderB = getOrCreate(builders, sender);
          Builder recvB = getOrCreate(builders, receiver);
          ObservationRef advPres =
              ObservationRef.advertisement(sender, ad.channelKind, receiver, p, Field.PRESENT);
          ObservationRef advAs =
              ObservationRef.advertisement(sender, ad.channelKind, receiver, p, Field.AS_PATH_LEN);
          ObservationRef advMed =
              ObservationRef.advertisement(sender, ad.channelKind, receiver, p, Field.MED);
          senderB.guarantees.add(new AffineConstraint(advPres, Op.EQ, Value.ofBool(true)));

          // Strictly 1-hop local transfer law on sender (referencing sender's direct upstream input).
          Map<String, BgpImportedCandidate> senderInputs =
              bgpImpForP.getOrDefault(sender, Collections.emptyMap());
          BgpImportedCandidate senderChosenIn = null;
          ConvergedRoute senderRib = rib.get(sender);
          if (senderRib != null) {
            for (String sp : senderRib.selectedControlPeers) {
              if (senderInputs.containsKey(sp)) {
                senderChosenIn = senderInputs.get(sp);
                break;
              }
            }
          }
          if (senderChosenIn != null) {
            ObservationRef inAs =
                ObservationRef.advertisement(
                    senderChosenIn.sender, senderChosenIn.channelKind, sender, p, Field.AS_PATH_LEN);
            long hopAndPrepend =
                ad.wireAdv.getAsPathLen().getConcreteWitness()
                    - senderChosenIn.wireAdv.getAsPathLen().getConcreteWitness();
            senderB.guarantees.add(
                new AffineConstraint(advAs, Op.EQ, Value.relativeRef(inAs, hopAndPrepend)));
            // Also emit unconditional non-originator eBGP hop-inflation lower bound (`>= 2`) so
            // mutual eBGP competitors (e.g. r1 <-> r2) discharge WITHOUT circular dependencies!
            if (ad.channelKind == ChannelKind.EBGP
                && ad.wireAdv.getAsPathLen().getConcreteWitness() >= 2L) {
              AffineConstraint hopLb =
                  new AffineConstraint(
                      advAs, Op.GE, Value.ofLong(2L, ConstantSource.PROTOCOL_SEMANTICS));
              senderB.guarantees.add(hopLb);
              senderB.unconditionalGuarantees.add(hopLb);
            }
            // Also record sender's assumption on its chosen upstream input so dependency DAG is linked!
            senderB.assumptions.add(
                new AffineConstraint(
                    ObservationRef.advertisement(
                        senderChosenIn.sender, senderChosenIn.channelKind, sender, p, Field.PRESENT),
                    Op.EQ,
                    Value.ofBool(true)));
          } else {
            AffineConstraint origTransfer =
                ad.wireAdv
                    .getAsPathLen()
                    .toTransferGuarantee(advAs, ConstantSource.PROTOCOL_SEMANTICS);
            senderB.guarantees.add(origTransfer);
          }

          // MED transfer guarantee (distinguishing local overwrite vs passthrough).
          senderB.guarantees.add(
              ad.wireAdv.getMed().toTransferGuarantee(advMed, ConstantSource.PROTOCOL_SEMANTICS));

          // RFC 4271: LP transfer guarantee ONLY on iBGP wire (illegal on eBGP!).
          // If a non-point TransferRouteDiff range [lo, hi] exists for LP on this (sender, p),
          // emit the widened symbolic interval instead of pinning to a single concrete witness!
          if (ad.channelKind == ChannelKind.IBGP && ad.wireAdv.getLocalPref() != null) {
            ObservationRef advLp =
                ObservationRef.advertisement(
                    sender, ad.channelKind, receiver, p, Field.LOCAL_PREF);
            TransferRouteDiff widenedLpDiff =
                findWidenedParamDiff(normDiffs, sender, p, TransferRouteDiff.OperationKind.SET_LOCAL_PREF);
            if (widenedLpDiff != null
                && widenedLpDiff.getParamMin() != null
                && widenedLpDiff.getParamMax() != null
                && widenedLpDiff.getParamMin() < widenedLpDiff.getParamMax()) {
              senderB.guarantees.add(
                  new AffineConstraint(
                      advLp,
                      Op.GE,
                      Value.ofLong(widenedLpDiff.getParamMin(), ConstantSource.REPAIR_WITNESS)));
              if (widenedLpDiff.getParamMax() < Integer.MAX_VALUE) {
                senderB.guarantees.add(
                    new AffineConstraint(
                        advLp,
                        Op.LE,
                        Value.ofLong(widenedLpDiff.getParamMax(), ConstantSource.REPAIR_WITNESS)));
              }
            } else {
              senderB.guarantees.add(
                  ad.wireAdv
                      .getLocalPref()
                      .toTransferGuarantee(advLp, ConstantSource.PROTOCOL_SEMANTICS));
            }
          }

          // Import community path conditions (for BOTH accepted AND denied import routes!).
          ObservationRef advComms =
              ObservationRef.advertisement(sender, ad.channelKind, receiver, p, Field.COMMUNITIES);
          for (StandardCommunity c : ad.importTrace.matchedCommunities) {
            recvB.assumptions.add(new AffineConstraint(advComms, Op.CONTAINS, Value.ofCommunity(c)));
          }
          for (StandardCommunity c : ad.importTrace.excludedBypassedCommunities) {
            recvB.assumptions.add(
                new AffineConstraint(advComms, Op.NOT_CONTAINS, Value.ofCommunity(c)));
          }
          // For import-denied incoming advertisements (e.g. customer2 sending isolated 192.168.129.0/24
          // blocked by r3), explicitly record `sender.adv[ck->receiver, p].present == true` on A_receiver
          // whenever receiver is not upstream of sender on `p`, keeping G_sender and A_receiver 1-to-1!
          if (!ad.acceptedByImport && !emitsPermittedTo(recvState, sender, p)) {
            recvB.assumptions.add(new AffineConstraint(advPres, Op.EQ, Value.ofBool(true)));
          }
        }

        // Export policy community path conditions on sender's own emitted ads!
        for (EmittedBgpAd em : recvState.getEmittedBgpAds(p)) {
          if (em.exportTrace.matchedCommunities.isEmpty()
              && em.exportTrace.excludedBypassedCommunities.isEmpty()) {
            continue;
          }
          BgpSelectionResult sel = recvState.getBgpSelection(p);
          if (sel != null && !sel.multipathWinners.isEmpty()) {
            BgpCandidate chosenIn = sel.multipathWinners.get(0);
            ObservationRef inComms =
                ObservationRef.advertisement(
                    chosenIn.sender, chosenIn.channelKind, recvState.getDevice(), p, Field.COMMUNITIES);
            Builder senderB = getOrCreate(builders, recvState.getDevice());
            for (StandardCommunity c : em.exportTrace.matchedCommunities) {
              // Only assume `c` on the upstream wire if `c` actually arrived from upstream
              // (NOT if this router itself added `c` on its own import policy!).
              if (chosenIn.wireAdv.getCommunities().contains(c)) {
                senderB.assumptions.add(
                    new AffineConstraint(inComms, Op.CONTAINS, Value.ofCommunity(c)));
              }
            }
            for (StandardCommunity c : em.exportTrace.excludedBypassedCommunities) {
              if (!chosenIn.wireAdv.getCommunities().contains(c)) {
                senderB.assumptions.add(
                    new AffineConstraint(inComms, Op.NOT_CONTAINS, Value.ofCommunity(c)));
              }
            }
          }
        }
      }

      // 3b. Forward IGP distance guarantees from every IGP neighbor.
      for (Map.Entry<String, List<IgpCandidate>> ie : igpCandsForP.entrySet()) {
        String receiver = ie.getKey();
        for (IgpCandidate cand : ie.getValue()) {
          Builder nbrB = getOrCreate(builders, cand.neighborDevice);
          ObservationRef advPres =
              ObservationRef.advertisement(
                  cand.neighborDevice, cand.channelKind, receiver, p, Field.PRESENT);
          ObservationRef advMetric =
              ObservationRef.advertisement(
                  cand.neighborDevice, cand.channelKind, receiver, p, Field.METRIC);
          nbrB.guarantees.add(new AffineConstraint(advPres, Op.EQ, Value.ofBool(true)));
          nbrB.guarantees.add(
              cand.neighborDistance.toTransferGuarantee(
                  advMetric, ConstantSource.PROTOCOL_SEMANTICS));
        }
      }

      // 3c. Per-device forwarding guarantees (ONLY when truly reaching an accepted sink!) &
      //     complete BGP / IGP consumer assumptions (incl. competitor suppression!).
      for (Map.Entry<String, ConvergedRoute> de : rib.entrySet()) {
        String dev = de.getKey();
        ConvergedRoute cr = de.getValue();
        Builder devB = getOrCreate(builders, dev);

        boolean reachesSink = reachesAcceptedSink(dev, p, sim, accepted);
        ObservationRef fibPres = ObservationRef.forwarding(dev, p, Field.PRESENT);
        if (reachesSink) {
          devB.guarantees.add(new AffineConstraint(fibPres, Op.EQ, Value.ofBool(true)));
          if (!cr.locallyAccepted) {
            int ecmp = ProofBundle.deduplicatedFibNextHopCount(cr.adjacencies);
            ObservationRef fibCount = ObservationRef.forwarding(dev, p, Field.NEXT_HOP_COUNT);
            devB.guarantees.add(
                new AffineConstraint(
                    fibCount, Op.EQ, Value.ofLong(ecmp, ConstantSource.REPAIR_WITNESS)));
          }
        } else if (cr.discard) {
          devB.guarantees.add(new AffineConstraint(fibPres, Op.EQ, Value.ofBool(false)));
        }

        // Note (v1 scope): BGP/IGP forwarding guarantees (`fib[P].present == true`) assume
        // absence of unmodeled data-plane blackholes on transit next-hops (Null0 discard is only
        // modeled locally in LPM); static routes explicitly emit `nh.fib[P].present == true`.
        // TODO(v2): add ORIGIN_TYPE equality & AS-path loop-exclusion (`AS_PATH_ASNS`) guards once
        // as-path list constraints are integrated into the A-G interface.
        if (cr.protocol == RoutingProtocol.BGP || cr.protocol == RoutingProtocol.IBGP) {
          DeviceState ds = sim.getNetworkState().getDeviceState(dev);
          BgpSelectionResult sel = ds == null ? null : ds.getBgpSelection(p);
          if (sel != null && !sel.multipathWinners.isEmpty()) {
            emitBgpConsumerAssumptionsFromSelection(devB, dev, p, sel);
          } else {
            Map<String, BgpImportedCandidate> cands =
                bgpImpForP.getOrDefault(dev, Collections.emptyMap());
            emitFallbackBgpAssumptions(devB, dev, p, cr.selectedControlPeers, cands);
          }
        }

        // Static end-to-end forwarding assumptions: R --static--> N requires N.forwarding[P].PRESENT == true!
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

        // Absent-peer negative presence closure for BGP consumer devices (e.g. customer1/customer2
        // must NOT advertise public prefixes into r3 when r3's import policy would permit them!).
        if (cr.protocol == RoutingProtocol.BGP || cr.protocol == RoutingProtocol.IBGP) {
          emitAbsentBgpPeerClosure(builders, dev, p, sim);
        }

        // IGP consumer assumptions (protocol-separated, interface-aware, skipping downstream loops!).
        if (cr.protocol == RoutingProtocol.OSPF
            || cr.protocol == RoutingProtocol.ISIS_L1
            || cr.protocol == RoutingProtocol.ISIS_L2) {
          ChannelKind igpProto =
              cr.protocol == RoutingProtocol.OSPF ? ChannelKind.OSPF : ChannelKind.ISIS;
          List<IgpCandidate> igpCands = igpCandsForP.getOrDefault(dev, Collections.emptyList());
          emitIgpConsumerAssumptions(devB, dev, p, igpProto, cr.selectedControlPeers, igpCands, rib);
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
            // Emit absent-peer assumptions for non-advertising BGP peers AND outbound absence
            // guarantees on blocked/isolated prefixes!
            emitAbsentBgpPeerClosure(builders, intent.getDevice(), p, sim);
            emitOutboundAbsenceGuarantees(b, intent.getDevice(), p, sim);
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
          boolean wpOk = reached && allPathsVisitWaypoint(intent.getDevice(), sp.getWaypoint(), p, sim, accepted);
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

    // 5. Phase B: True Bidirectional backward community closure along actual propagation paths!
    runBidirectionalCommunityClosure(builders, sim);

    // 6. Phase C: Bidirectional widest-feasible-separation feedback oracle on independent
    //    originator roots (ports area-maximizing interval separation for LT/LE/GT/GE instead of
    //    collapsing every independent root to a single concrete point `== w`!).
    Map<String, ObservationRef> originatorRootRefs = new TreeMap<>();
    Map<String, Long> originatorRootWitness = new TreeMap<>();
    for (Map.Entry<Prefix, Map<String, BgpRouteAttrs>> pe : sim.getBgpBest().entrySet()) {
      for (Map.Entry<String, BgpRouteAttrs> de : pe.getValue().entrySet()) {
        if (de.getValue().isOriginatedLocally()) {
          ObservationRef rootAs = ObservationRef.bestRoute(de.getKey(), pe.getKey(), Field.AS_PATH_LEN);
          originatorRootRefs.put(rootAs.canonicalKey(), rootAs);
          originatorRootWitness.put(rootAs.canonicalKey(), de.getValue().getAsPathLen().getConcreteWitness());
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

    SortedMap<String, CertifiedContract> interim = buildContracts(builders, CertificationStatus.UNKNOWN);
    VerificationReport firstCheck = ContractVerifier.verify(interim, sim, allIntents);
    if (!firstCheck.isCertified() && firstCheck.getStatus() != CertificationStatus.UNSUPPORTED) {
      boolean tightened =
          runPhaseCWidestSeparation(
              builders, firstCheck, originatorRootRefs, originatorRootWitness);
      if (tightened) {
        for (Builder b : builders.values()) {
          simplifyRedundantNumericBounds(b);
        }
        interim = buildContracts(builders, CertificationStatus.UNKNOWN);
      }
    }

    // 7. Final independent verification via ContractVerifier!
    VerificationReport finalReport = ContractVerifier.verify(interim, sim, allIntents);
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
   * Phase B Bidirectional Community Closure: propagates every consumer {@code CONTAINS(c)} /
   * {@code NOT_CONTAINS(c)} assumption backward along actual BGP propagation edges; if an upstream
   * sender simply passed {@code c} through without setting/stripping it locally, recursively adds
   * the corresponding assumption on the sender's own chosen upstream input until reaching the
   * true originator or policy mutator!
   */
  private static void runBidirectionalCommunityClosure(
      Map<String, Builder> builders, SimulationResult sim) {
    Deque<AffineConstraint> worklist = new ArrayDeque<>();
    Set<String> seen = new HashSet<>();
    for (Builder b : builders.values()) {
      for (AffineConstraint a : b.assumptions) {
        if (a.getLhs().getField() == Field.COMMUNITIES && seen.add(a.canonicalKey())) {
          worklist.add(a);
        }
      }
    }

    while (!worklist.isEmpty()) {
      AffineConstraint req = worklist.poll();
      ObservationRef obs = req.getLhs();
      if (obs.getStage() != ObservationRef.Stage.ADVERTISEMENT || obs.getChannel() == null) {
        continue;
      }
      String sender = obs.getOwner();
      String receiver = obs.getChannel().getRemotePeer();
      Prefix p = obs.getPrefix();
      StandardCommunity comm = req.getRhs().getCommunityValue();
      if (comm == null) {
        continue;
      }
      DeviceState recvState = sim.getNetworkState().getDeviceState(receiver);
      PreImportBgpAd ad = recvState == null ? null : recvState.getPreImportBgpAds(p).get(sender);
      if (ad == null) {
        continue;
      }
      boolean wireHas = ad.wireAdv.getCommunities().contains(comm);
      boolean wantHas = req.getOp() == Op.CONTAINS;
      if (wireHas != wantHas) {
        continue; // Sender wire does not satisfy this community obligation -> leave undischarged!
      }
      Builder senderB = getOrCreate(builders, sender);
      senderB.guarantees.add(req);

      // Check whether sender itself originated/mutated `comm`, or passed it through from its upstream!
      DeviceState senderState = sim.getNetworkState().getDeviceState(sender);
      BgpSelectionResult sel = senderState == null ? null : senderState.getBgpSelection(p);
      if (sel != null && !sel.originatedSelected && !sel.multipathWinners.isEmpty()) {
        BgpCandidate inCand = sel.multipathWinners.get(0);
        boolean inWireHas = inCand.wireAdv.getCommunities().contains(comm);
        boolean inPostHas = inCand.importedAttrs.getCommunities().contains(comm);
        // If `comm` was NOT locally added/removed on sender's import (i.e. passed through from upstream),
        // push the requirement backward to sender's upstream input!
        if (inWireHas == inPostHas && inPostHas == wantHas) {
          ObservationRef upstreamRef =
              ObservationRef.advertisement(
                  inCand.sender, inCand.channelKind, sender, p, Field.COMMUNITIES);
          AffineConstraint upstreamReq =
              new AffineConstraint(upstreamRef, req.getOp(), req.getRhs());
          senderB.assumptions.add(upstreamReq);
          if (seen.add(upstreamReq.canonicalKey())) {
            worklist.add(upstreamReq);
          }
        }
      }
    }
  }

  /**
   * Emits complete BGP consumer assumptions directly from {@link BgpSelectionResult}:
   *
   * <ul>
   *   <li>Presence of all selected multipath winners;
   *   <li>Pairwise ECMP ties respecting exact local overwrite vs passthrough for LP &amp; MED;
   *   <li>Strict suppression assumptions for EVERY {@link DefeatedCompetitor}!
   * </ul>
   */
  private static void emitBgpConsumerAssumptionsFromSelection(
      Builder devB, String dev, Prefix p, BgpSelectionResult sel) {
    List<BgpCandidate> winners = new ArrayList<>(sel.multipathWinners);
    winners.sort((a, b) -> a.sender.compareTo(b.sender));

    for (BgpCandidate w : winners) {
      devB.assumptions.add(
          new AffineConstraint(
              ObservationRef.advertisement(w.sender, w.channelKind, dev, p, Field.PRESENT),
              Op.EQ,
              Value.ofBool(true)));
    }

    // 1. Pairwise ECMP tie assumptions among selected winners (overwrite vs passthrough aware!).
    for (int i = 0; i < winners.size(); i++) {
      for (int j = i + 1; j < winners.size(); j++) {
        BgpCandidate a = winners.get(i);
        BgpCandidate b = winners.get(j);
        ObservationRef aAs =
            ObservationRef.advertisement(a.sender, a.channelKind, dev, p, Field.AS_PATH_LEN);
        ObservationRef bAs =
            ObservationRef.advertisement(b.sender, b.channelKind, dev, p, Field.AS_PATH_LEN);
        long localPrependA =
            a.importedAttrs.getAsPathLen().getConcreteWitness()
                - a.wireAdv.getAsPathLen().getConcreteWitness();
        long localPrependB =
            b.importedAttrs.getAsPathLen().getConcreteWitness()
                - b.wireAdv.getAsPathLen().getConcreteWitness();
        devB.assumptions.add(
            new AffineConstraint(
                bAs, Op.EQ, Value.relativeRef(aAs, localPrependA - localPrependB)));

        // MED tie: distinguish constant overwrite vs affine shift (`set metric +10`) vs passthrough!
        if (Objects.equals(a.importedAttrs.getNeighboringAs(), b.importedAttrs.getNeighboringAs())) {
          boolean aOvMed = a.importTrace.overwroteMed;
          boolean bOvMed = b.importTrace.overwroteMed;
          long aMedShift = a.importTrace.effectiveMedShift;
          long bMedShift = b.importTrace.effectiveMedShift;
          ObservationRef aMed =
              ObservationRef.advertisement(a.sender, a.channelKind, dev, p, Field.MED);
          ObservationRef bMed =
              ObservationRef.advertisement(b.sender, b.channelKind, dev, p, Field.MED);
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

        // iBGP LP tie (NEVER on eBGP wire!): handle both-passthrough, affine shift, & one-overwrite!
        boolean aOvLp = a.importTrace.overwroteLocalPref;
        boolean bOvLp = b.importTrace.overwroteLocalPref;
        if (a.channelKind == ChannelKind.IBGP && b.channelKind == ChannelKind.IBGP) {
          ObservationRef aLp =
              ObservationRef.advertisement(a.sender, a.channelKind, dev, p, Field.LOCAL_PREF);
          ObservationRef bLp =
              ObservationRef.advertisement(b.sender, b.channelKind, dev, p, Field.LOCAL_PREF);
          long aLpShift = a.importTrace.effectiveLpShift;
          long bLpShift = b.importTrace.effectiveLpShift;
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
        }
      }
    }

    // 2. Full multi-stage suppression assumptions for EVERY non-selected BGP competitor!
    //    Locks BOTH the decisive stage AND every earlier BGP selection stage (LP, AS_PATH, MED)
    //    so a competitor defeated at e.g. HIGHER_MED can NEVER win by raising LP or shortening AS_PATH!
    BgpCandidate best = winners.get(0);
    for (DefeatedCompetitor dc : sel.defeated) {
      BgpCandidate comp = dc.candidate;
      switch (dc.reason) {
        case LOWER_LP:
          emitLpDomination(devB, dev, p, best, comp, true);
          break;
        case LONGER_AS_PATH:
          emitLpDomination(devB, dev, p, best, comp, false);
          emitAsPathDomination(devB, dev, p, best, comp, true);
          break;
        case WORSE_ORIGIN:
          emitLpDomination(devB, dev, p, best, comp, false);
          emitAsPathDomination(devB, dev, p, best, comp, false);
          break;
        case HIGHER_MED:
          emitLpDomination(devB, dev, p, best, comp, false);
          emitAsPathDomination(devB, dev, p, best, comp, false);
          emitMedDomination(devB, dev, p, best, comp, true);
          break;
        case IBGP_VS_EBGP:
        case HIGHER_IGP_COST:
        case AS_PATH_MISMATCH_FOR_MULTIPATH:
        case MULTIPATH_DISABLED_OR_CAPPED:
        case TIE_BREAK_ROUTER_ID_OR_PEER_IP:
          emitLpDomination(devB, dev, p, best, comp, false);
          emitAsPathDomination(devB, dev, p, best, comp, false);
          if (Objects.equals(
              best.importedAttrs.getNeighboringAs(), comp.importedAttrs.getNeighboringAs())) {
            emitMedDomination(devB, dev, p, best, comp, false);
          }
          break;
        default:
          break;
      }
    }
  }

  /** Emits {@code comp.postLP <= best.postLP - (strict ? 1 : 0)} respecting iBGP wire & overwrites. */
  private static void emitLpDomination(
      Builder devB, String dev, Prefix p, BgpCandidate best, BgpCandidate comp, boolean strict) {
    long gap = strict ? 1L : 0L;
    boolean compVar = comp.channelKind == ChannelKind.IBGP && !comp.importTrace.overwroteLocalPref;
    boolean bestVar = best.channelKind == ChannelKind.IBGP && !best.importTrace.overwroteLocalPref;
    if (compVar && bestVar) {
      ObservationRef compLp =
          ObservationRef.advertisement(comp.sender, comp.channelKind, dev, p, Field.LOCAL_PREF);
      ObservationRef bestLp =
          ObservationRef.advertisement(best.sender, best.channelKind, dev, p, Field.LOCAL_PREF);
      long shift = best.importTrace.effectiveLpShift - comp.importTrace.effectiveLpShift - gap;
      devB.assumptions.add(new AffineConstraint(compLp, Op.LE, Value.relativeRef(bestLp, shift)));
    } else if (compVar) {
      ObservationRef compLp =
          ObservationRef.advertisement(comp.sender, comp.channelKind, dev, p, Field.LOCAL_PREF);
      long bestPostLp =
          best.importedAttrs.getLocalPref() != null
              ? best.importedAttrs.getLocalPref().getConcreteWitness()
              : BgpAttributeRules.DEFAULT_LOCAL_PREF;
      devB.assumptions.add(
          new AffineConstraint(
              compLp,
              Op.LE,
              Value.ofLong(
                  bestPostLp - comp.importTrace.effectiveLpShift - gap,
                  ConstantSource.REPAIR_WITNESS)));
    } else if (bestVar) {
      ObservationRef bestLp =
          ObservationRef.advertisement(best.sender, best.channelKind, dev, p, Field.LOCAL_PREF);
      long compPostLp =
          comp.importedAttrs.getLocalPref() != null
              ? comp.importedAttrs.getLocalPref().getConcreteWitness()
              : BgpAttributeRules.DEFAULT_LOCAL_PREF;
      devB.assumptions.add(
          new AffineConstraint(
              bestLp,
              Op.GE,
              Value.ofLong(
                  compPostLp - best.importTrace.effectiveLpShift + gap,
                  ConstantSource.REPAIR_WITNESS)));
    }
  }

  /** Emits {@code comp.postAS >= best.postAS + (strict ? 1 : 0)}. */
  private static void emitAsPathDomination(
      Builder devB, String dev, Prefix p, BgpCandidate best, BgpCandidate comp, boolean strict) {
    long gap = strict ? 1L : 0L;
    ObservationRef bestAs =
        ObservationRef.advertisement(best.sender, best.channelKind, dev, p, Field.AS_PATH_LEN);
    ObservationRef compAs =
        ObservationRef.advertisement(comp.sender, comp.channelKind, dev, p, Field.AS_PATH_LEN);
    long bestLocalPrepend =
        best.importedAttrs.getAsPathLen().getConcreteWitness()
            - best.wireAdv.getAsPathLen().getConcreteWitness();
    long compLocalPrepend =
        comp.importedAttrs.getAsPathLen().getConcreteWitness()
            - comp.wireAdv.getAsPathLen().getConcreteWitness();
    devB.assumptions.add(
        new AffineConstraint(
            compAs, Op.GE, Value.relativeRef(bestAs, bestLocalPrepend - compLocalPrepend + gap)));
  }

  /** Emits {@code comp.postMED >= best.postMED + (strict ? 1 : 0)} respecting overwrites & shifts. */
  private static void emitMedDomination(
      Builder devB, String dev, Prefix p, BgpCandidate best, BgpCandidate comp, boolean strict) {
    long gap = strict ? 1L : 0L;
    boolean compVar = !comp.importTrace.overwroteMed;
    boolean bestVar = !best.importTrace.overwroteMed;
    if (compVar && bestVar) {
      ObservationRef bestMed =
          ObservationRef.advertisement(best.sender, best.channelKind, dev, p, Field.MED);
      ObservationRef compMed =
          ObservationRef.advertisement(comp.sender, comp.channelKind, dev, p, Field.MED);
      long shift = best.importTrace.effectiveMedShift - comp.importTrace.effectiveMedShift + gap;
      devB.assumptions.add(new AffineConstraint(compMed, Op.GE, Value.relativeRef(bestMed, shift)));
    } else if (compVar) {
      ObservationRef compMed =
          ObservationRef.advertisement(comp.sender, comp.channelKind, dev, p, Field.MED);
      long bestPostMed = best.importedAttrs.getMed().getConcreteWitness();
      devB.assumptions.add(
          new AffineConstraint(
              compMed,
              Op.GE,
              Value.ofLong(
                  bestPostMed - comp.importTrace.effectiveMedShift + gap,
                  ConstantSource.REPAIR_WITNESS)));
    } else if (bestVar) {
      ObservationRef bestMed =
          ObservationRef.advertisement(best.sender, best.channelKind, dev, p, Field.MED);
      long compPostMed = comp.importedAttrs.getMed().getConcreteWitness();
      devB.assumptions.add(
          new AffineConstraint(
              bestMed,
              Op.LE,
              Value.ofLong(
                  compPostMed - best.importTrace.effectiveMedShift - gap,
                  ConstantSource.REPAIR_WITNESS)));
    }
  }

  /**
   * Emits negative presence assumptions {@code peer.adv[ck->dev, p].PRESENT == false} for every
   * active BGP peer of {@code dev} that did NOT advertise {@code p} — skipping multi-homed
   * downstream consumers whose non-advertisement back to {@code dev} is purely AS-loop/tie-break
   * suppression (preventing false consumer-to-provider dependency cycles!).
   */
  private static void emitAbsentBgpPeerClosure(
      Map<String, Builder> builders, String dev, Prefix p, SimulationResult sim) {
    DeviceState recvState = sim.getNetworkState().getDeviceState(dev);
    Map<String, PreImportBgpAd> receivedAds =
        recvState == null ? Collections.emptyMap() : recvState.getPreImportBgpAds(p);
    Builder devB = getOrCreate(builders, dev);
    for (Map.Entry<String, ChannelKind> pe : sim.getActiveBgpPeers(dev).entrySet()) {
      String peer = pe.getKey();
      ChannelKind ck = pe.getValue();
      if (receivedAds.containsKey(peer)) {
        continue;
      }
      // Skip if `peer` is a downstream router that receives an accepted BGP route for `p` from
      // another peer besides `dev` AND did not explicitly deny export to `dev` (its silence toward
      // `dev` is due to AS-path loop / split-horizon on a downstream consumer, not absence!).
      DeviceState peerState = sim.getNetworkState().getDeviceState(peer);
      if (peerState != null) {
        boolean peerHasOtherAcceptedInput = false;
        for (PreImportBgpAd pad : peerState.getPreImportBgpAds(p).values()) {
          if (!dev.equals(pad.sender) && pad.acceptedByImport) {
            peerHasOtherAcceptedInput = true;
            break;
          }
        }
        boolean peerExplicitlyDeniedExport = false;
        for (EmittedBgpAd em : peerState.getEmittedBgpAds(p)) {
          if (dev.equals(em.receiver) && !em.permitted) {
            peerExplicitlyDeniedExport = true;
            break;
          }
        }
        BgpRouteAttrs peerBest = sim.getBgpBest().getOrDefault(p, Collections.emptyMap()).get(peer);
        boolean peerOriginates = peerBest != null && peerBest.isOriginatedLocally();
        if ((peerHasOtherAcceptedInput || peerOriginates) && !peerExplicitlyDeniedExport) {
          continue;
        }
      }
      ObservationRef absAdv = ObservationRef.advertisement(peer, ck, dev, p, Field.PRESENT);
      AffineConstraint absConstraint = new AffineConstraint(absAdv, Op.EQ, Value.ofBool(false));
      devB.assumptions.add(absConstraint);
      Builder peerB = getOrCreate(builders, peer);
      peerB.guarantees.add(absConstraint);
      peerB.unconditionalGuarantees.add(absConstraint);
    }
  }

  /** Emits outbound {@code dev.adv[ck->peer, p].PRESENT == false} guarantees for an isolated router. */
  private static void emitOutboundAbsenceGuarantees(
      Builder devB, String dev, Prefix p, SimulationResult sim) {
    DeviceState ds = sim.getNetworkState().getDeviceState(dev);
    for (Map.Entry<String, ChannelKind> pe : sim.getActiveBgpPeers(dev).entrySet()) {
      String peer = pe.getKey();
      ChannelKind ck = pe.getValue();
      boolean emittedPermitted = false;
      if (ds != null) {
        for (EmittedBgpAd em : ds.getEmittedBgpAds(p)) {
          if (peer.equals(em.receiver) && em.permitted) {
            emittedPermitted = true;
            break;
          }
        }
      }
      if (!emittedPermitted) {
        ObservationRef outAbs = ObservationRef.advertisement(dev, ck, peer, p, Field.PRESENT);
        AffineConstraint c = new AffineConstraint(outAbs, Op.EQ, Value.ofBool(false));
        devB.guarantees.add(c);
        devB.unconditionalGuarantees.add(c);
      }
    }
  }

  @Nullable
  private static TransferRouteDiff findWidenedParamDiff(
      Collection<TransferRouteDiff> diffs,
      String owner,
      Prefix p,
      TransferRouteDiff.OperationKind op) {
    for (TransferRouteDiff d : diffs) {
      if (owner.equals(d.getTarget().getOwner())
          && d.getOperation() == op
          && p.equals(d.getGuardPrefix())) {
        return d;
      }
    }
    return null;
  }

  private static void emitGenericIntentGuarantees(
      Builder b, NetworkIntent intent, SimulationResult sim) {
    String dev = intent.getDevice();
    DeviceState ds = sim.getNetworkState().getDeviceState(dev);
    for (org.batfish.starloom.model.SymbolicConstraint gc : intent.getGoalConstraints()) {
      for (Prefix p : gc.getLhs().getTarget().getMembers()) {
        Set<String> accepted = sim.getAcceptedByPrefix().getOrDefault(p, Collections.emptySet());
        BgpRouteAttrs bgp = sim.getBgpBest().getOrDefault(p, Collections.emptyMap()).get(dev);
        ConvergedRoute cr = sim.getMainRib().getOrDefault(p, Collections.emptyMap()).get(dev);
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

  private static void emitFallbackBgpAssumptions(
      Builder devB,
      String dev,
      Prefix p,
      Set<String> selectedPeers,
      Map<String, BgpImportedCandidate> cands) {
    List<String> chosen = new ArrayList<>();
    for (String peer : selectedPeers) {
      if (cands.containsKey(peer)) {
        chosen.add(peer);
      }
    }
    Collections.sort(chosen);
    for (String peer : chosen) {
      BgpImportedCandidate c = cands.get(peer);
      devB.assumptions.add(
          new AffineConstraint(
              ObservationRef.advertisement(peer, c.channelKind, dev, p, Field.PRESENT),
              Op.EQ,
              Value.ofBool(true)));
    }
  }

  /**
   * Protocol-separated, interface-aware IGP consumer assumptions (never mixes OSPF vs IS-IS!).
   * Downstream neighbors forwarding through {@code dev} are excluded from competitor assumptions
   * because strictly positive link costs guarantee {@code D_downstream + c > D_dev} unconditionally.
   */
  private static void emitIgpConsumerAssumptions(
      Builder devB,
      String dev,
      Prefix p,
      ChannelKind winningProto,
      Set<String> selectedPeers,
      List<IgpCandidate> candidates,
      Map<String, ConvergedRoute> ribForPrefix) {
    // Filter strictly to candidates of the WINNING IGP protocol (OSPF vs IS-IS is decided by AD!).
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
      if (selectedPeers.contains(c.neighborDevice)) {
        chosen.add(c);
      }
    }
    for (IgpCandidate c : chosen) {
      devB.assumptions.add(
          new AffineConstraint(
              ObservationRef.advertisement(c.neighborDevice, c.channelKind, dev, p, Field.PRESENT),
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
        ObservationRef aMetric =
            ObservationRef.advertisement(a.neighborDevice, a.channelKind, dev, p, Field.METRIC);
        ObservationRef bMetric =
            ObservationRef.advertisement(b.neighborDevice, b.channelKind, dev, p, Field.METRIC);
        devB.assumptions.add(
            new AffineConstraint(bMetric, Op.EQ, Value.relativeRef(aMetric, a.linkCost - b.linkCost)));
      }
    }
    if (!chosen.isEmpty()) {
      IgpCandidate win = chosen.get(0);
      ObservationRef winMetric =
          ObservationRef.advertisement(win.neighborDevice, win.channelKind, dev, p, Field.METRIC);
      for (IgpCandidate comp : byPeerIface.values()) {
        if (selectedPeers.contains(comp.neighborDevice)) {
          continue;
        }
        // Skip neighbors that themselves forward through `dev` (positive link costs rule out cycles!).
        ConvergedRoute compRib = ribForPrefix.get(comp.neighborDevice);
        if (compRib != null && compRib.selectedControlPeers.contains(dev)) {
          continue;
        }
        ObservationRef compMetric =
            ObservationRef.advertisement(
                comp.neighborDevice, comp.channelKind, dev, p, Field.METRIC);
        devB.assumptions.add(
            new AffineConstraint(
                compMetric,
                Op.GE,
                Value.relativeRef(winMetric, win.linkCost - comp.linkCost + 1L)));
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
