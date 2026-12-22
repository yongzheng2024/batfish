package org.batfish.starloom.core;

import static java.util.Objects.requireNonNull;

import com.google.common.collect.ImmutableList;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Collection;
import java.util.Collections;
import java.util.Deque;
import java.util.HashSet;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.SortedMap;
import java.util.TreeMap;
import java.util.TreeSet;
import javax.annotation.Nonnull;
import javax.annotation.Nullable;
import org.batfish.datamodel.Prefix;
import org.batfish.datamodel.bgp.community.StandardCommunity;
import org.batfish.starloom.core.CapabilityProfile.CertificationStatus;
import org.batfish.starloom.core.CertifiedContract.FrameCondition;
import org.batfish.starloom.core.DeviceSemantics.FibStatus;
import org.batfish.starloom.core.DeviceSemantics.ResolvedFibEntry;
import org.batfish.starloom.core.ObservationRef.Field;
import org.batfish.starloom.core.SymbolicExpr.AffineConstraint;
import org.batfish.starloom.core.SymbolicExpr.Op;
import org.batfish.starloom.core.SymbolicExpr.Value;
import org.batfish.starloom.core.SymbolicRouteSimulator.SimulationResult;
import org.batfish.starloom.model.NetworkIntent;
import org.batfish.starloom.model.SpecPredicate;
import org.batfish.starloom.model.SymbolicConstraint;

/**
 * Small, independent, zero-SMT proof checker that audits synthesized {@link CertifiedContract}s
 * before certifying {@link CertificationStatus#CERTIFIED}.
 *
 * <p>Uses ONE unified observation-level dependency DAG covering ALL assumption types ({@code EQ},
 * {@code GE}, {@code LE}, {@code GT}, {@code LT}, {@code NE}, {@code PRESENT}, {@code COMMUNITIES})
 * and ALL transfer guarantees — completely eliminating inequality mutual-discharge cycles while
 * supporting machine-verified unconditional protocol invariants (e.g. non-originator eBGP hop
 * lower bounds and leaf AS-loop absence).
 */
public final class ContractVerifier {

  private ContractVerifier() {}

  /** Immutable verification report produced by {@link #verify}. */
  public static final class VerificationReport {
    @Nonnull private final CertificationStatus _status;
    private final boolean _dependencyAcyclic;
    private final boolean _compositionalDischargeValid;
    private final boolean _fibValid;
    private final boolean _intentsCovered;
    @Nonnull private final ImmutableList<String> _errors;

    public VerificationReport(
        @Nonnull CertificationStatus status,
        boolean dependencyAcyclic,
        boolean compositionalDischargeValid,
        boolean fibValid,
        boolean intentsCovered,
        @Nonnull List<String> errors) {
      _status = requireNonNull(status, "status");
      _dependencyAcyclic = dependencyAcyclic;
      _compositionalDischargeValid = compositionalDischargeValid;
      _fibValid = fibValid;
      _intentsCovered = intentsCovered;
      _errors = ImmutableList.copyOf(errors);
    }

    @Nonnull
    public CertificationStatus getStatus() {
      return _status;
    }

    public boolean isCertified() {
      return _status == CertificationStatus.CERTIFIED && _errors.isEmpty();
    }

    public boolean isDependencyAcyclic() {
      return _dependencyAcyclic;
    }

    public boolean isCompositionalDischargeValid() {
      return _compositionalDischargeValid;
    }

    public boolean isFibValid() {
      return _fibValid;
    }

    public boolean isIntentsCovered() {
      return _intentsCovered;
    }

    @Nonnull
    public List<String> getErrors() {
      return _errors;
    }
  }

  /** Independently verifies a synthesized contract map against {@code sim} and {@code allIntents}. */
  @Nonnull
  public static VerificationReport verify(
      @Nonnull SortedMap<String, CertifiedContract> contracts,
      @Nonnull SimulationResult sim,
      @Nonnull Collection<NetworkIntent> allIntents) {
    requireNonNull(contracts, "contracts");
    requireNonNull(sim, "sim");
    requireNonNull(allIntents, "allIntents");

    List<String> errors = new ArrayList<>();

    // 1. Capability, convergence, and simulation-feasibility gate (Fail-Closed!).
    if (!sim.isSupportedByCapabilityProfile()) {
      errors.addAll(sim.getCapabilityReport().getUnsupportedReasons());
      if (sim.hasUnenumerableCommunityGuard()) {
        errors.add("Unenumerable bypassed community regex guard prevents sound certification");
      }
      return new VerificationReport(
          CertificationStatus.UNSUPPORTED, false, false, false, false, errors);
    }
    if (!sim.isConverged()) {
      errors.add("Simulation did not converge: " + sim.getConvergenceStatus());
      return new VerificationReport(
          CertificationStatus.UNKNOWN, false, false, false, false, errors);
    }
    if (!sim.isAllIntentsSatisfied()) {
      errors.add(
          "Simulation reports unsatisfied intents (" + sim.getViolatedIntents().size() + ")");
    }

    // 2. Verify FrameConditions & witness consistency on every contract (reject contradictory frames!).
    for (CertifiedContract cc : contracts.values()) {
      verifyFramesAndWitness(cc, errors);
    }

    // 3. Build ONE UNIFIED dependency DAG covering ALL assumption types & operators
    //    (EQ, GE, LE, GT, LT, NE, PRESENT, COMMUNITIES) AND ALL transfer guarantees!
    //    First identify machine-verified UNCONDITIONAL base facts (in-degree 0: verified protocol
    //    invariants + guarantees from assumption-free originators). Any assumption discharged
    //    purely by unconditional base facts (for its referenced owners, excluding self!) needs NO
    //    conditional dependency edge from the provider's DECISION node; ALL other assumptions add
    //    a strict edge DECISION|provider -> DECISION|consumer in the unified DAG!
    Map<String, List<AffineConstraint>> uncondByOwnerAndPfx = new TreeMap<>();
    Map<String, List<AffineConstraint>> allGuaranteesByOwnerAndPfx = new TreeMap<>();
    for (CertifiedContract cc : contracts.values()) {
      String dev = cc.getOwner();
      Set<AffineConstraint> uncondTag = cc.getUnconditionalGuarantees();
      Set<Prefix> prefixesWithAssumptions = new HashSet<>();
      for (AffineConstraint a : cc.getAssumptions()) {
        prefixesWithAssumptions.add(a.getLhs().getPrefix());
      }
      for (AffineConstraint g : cc.getGuarantees()) {
        if (!dev.equals(g.getLhs().getOwner())) {
          errors.add(
              "Contract "
                  + dev
                  + " cannot guarantee observation owned by "
                  + g.getLhs().getOwner()
                  + ": "
                  + g);
          continue;
        }
        Prefix gp = g.getLhs().getPrefix();
        String key = dev + "|" + gp;
        allGuaranteesByOwnerAndPfx.computeIfAbsent(key, k -> new ArrayList<>()).add(g);
        boolean assumptionFreeForPrefix = !prefixesWithAssumptions.contains(gp);
        if (assumptionFreeForPrefix
            || (uncondTag.contains(g) && verifyUnconditionalProtocolInvariant(dev, g, sim))) {
          uncondByOwnerAndPfx.computeIfAbsent(key, k -> new ArrayList<>()).add(g);
        }
      }
    }

    Set<String> dagNodes = new TreeSet<>();
    Map<String, Set<String>> dagProviders = new TreeMap<>();

    for (CertifiedContract cc : contracts.values()) {
      String dev = cc.getOwner();
      for (AffineConstraint a : cc.getAssumptions()) {
        Prefix p = a.getLhs().getPrefix();
        String decNode = decisionNode(dev, p);
        dagNodes.add(decNode);
        List<ObservationRef> refs = referencedObs(a);
        boolean selfRef = false;
        Set<String> refOwners = new TreeSet<>();
        for (ObservationRef ref : refs) {
          if (dev.equals(ref.getOwner())) {
            errors.add("Self-assumption disallowed on contract " + dev + ": " + a);
            selfRef = true;
          } else {
            refOwners.add(ref.getOwner());
          }
        }
        if (selfRef) {
          continue;
        }
        // Check if `a` is already discharged solely by verified unconditional facts of `refOwners`!
        if (dischargedByPool(a, collectOwnerPool(refOwners, p, uncondByOwnerAndPfx))) {
          continue;
        }
        // Otherwise `dev` conditionally depends on every referenced provider's DECISION node!
        for (String prov : refOwners) {
          String provNode = decisionNode(prov, p);
          dagNodes.add(provNode);
          dagProviders.computeIfAbsent(decNode, k -> new TreeSet<>()).add(provNode);
        }
      }
      // Also link transfer guarantees `dev.adv == upstream.adv + d` into the SAME unified DAG!
      for (AffineConstraint g : cc.getGuarantees()) {
        if (g.getRhs().getKind() == Value.Kind.RELATIVE_REF && g.getRhs().getRefObs() != null) {
          String refOwner = g.getRhs().getRefObs().getOwner();
          if (!dev.equals(refOwner)) {
            Prefix p = g.getLhs().getPrefix();
            String decNode = decisionNode(dev, p);
            String provNode = decisionNode(refOwner, p);
            dagNodes.add(decNode);
            dagNodes.add(provNode);
            dagProviders.computeIfAbsent(decNode, k -> new TreeSet<>()).add(provNode);
          }
        }
      }
    }
    boolean depAcyclic = checkDependencyDagAcyclic(dagNodes, dagProviders, errors);

    // 4. Strictly scoped compositional discharge + unified non-vacuity check (Numeric + Bool + Comm).
    boolean dischargeValid = true;
    for (CertifiedContract cc : contracts.values()) {
      String consumer = cc.getOwner();
      Map<Prefix, List<AffineConstraint>> assumesByPfx = new TreeMap<>();
      for (AffineConstraint a : cc.getAssumptions()) {
        assumesByPfx.computeIfAbsent(a.getLhs().getPrefix(), k -> new ArrayList<>()).add(a);
      }
      for (Map.Entry<Prefix, List<AffineConstraint>> pe : assumesByPfx.entrySet()) {
        Prefix p = pe.getKey();
        String decNode = decisionNode(consumer, p);
        // Scoped guarantees = ALL guarantees of strict DAG ancestors (excluding consumer!)
        // PLUS verified unconditional facts of directly referenced providers (excluding consumer!).
        Set<String> ancestorDevs = collectStrictAncestorDevices(decNode, dagProviders);
        ancestorDevs.remove(consumer);
        Set<String> directRefOwners = new TreeSet<>();
        for (AffineConstraint a : pe.getValue()) {
          for (ObservationRef r : referencedObs(a)) {
            if (!consumer.equals(r.getOwner())) {
              directRefOwners.add(r.getOwner());
            }
          }
        }
        List<AffineConstraint> scopedPool = new ArrayList<>();
        for (String anc : ancestorDevs) {
          scopedPool.addAll(
              allGuaranteesByOwnerAndPfx.getOrDefault(anc + "|" + p, Collections.emptyList()));
        }
        for (String refO : directRefOwners) {
          if (!ancestorDevs.contains(refO)) {
            scopedPool.addAll(
                uncondByOwnerAndPfx.getOrDefault(refO + "|" + p, Collections.emptyList()));
          }
        }

        DifferenceSolver scopedSolver = new DifferenceSolver();
        Map<String, Boolean> scopedBoolValues = new TreeMap<>();
        Set<String> scopedCommContains = new TreeSet<>();
        Set<String> scopedCommNotContains = new TreeSet<>();
        Set<String> scopedExactKeys = new TreeSet<>();
        boolean boolOrCommConflict = false;

        for (AffineConstraint g : scopedPool) {
          scopedExactKeys.add(g.canonicalKey());
          ObservationRef.ValueType vt = g.getLhs().getField().getValueType();
          if (vt == ObservationRef.ValueType.LONG) {
            scopedSolver.addConstraint(g);
          } else if (vt == ObservationRef.ValueType.BOOLEAN
              && g.getRhs().getKind() == Value.Kind.BOOLEAN
              && g.getRhs().getBoolValue() != null
              && (g.getOp() == Op.EQ || g.getOp() == Op.NE)) {
            boolean effVal = (g.getOp() == Op.EQ) == g.getRhs().getBoolValue();
            String k = g.getLhs().canonicalKey();
            Boolean prev = scopedBoolValues.putIfAbsent(k, effVal);
            if (prev != null && prev != effVal) {
              errors.add("Contradictory Boolean guarantees in scoped pool for " + consumer + ": " + k);
              boolOrCommConflict = true;
            }
          } else if (vt == ObservationRef.ValueType.COMMUNITY_SET
              && g.getRhs().getCommunityValue() != null) {
            StandardCommunity c = g.getRhs().getCommunityValue();
            String ck = g.getLhs().canonicalKey() + "|" + c;
            if (g.getOp() == Op.CONTAINS) {
              scopedCommContains.add(ck);
              if (scopedCommNotContains.contains(ck)) {
                errors.add("Contradictory community guarantees in scoped pool for " + consumer + ": " + ck);
                boolOrCommConflict = true;
              }
            } else if (g.getOp() == Op.NOT_CONTAINS) {
              scopedCommNotContains.add(ck);
              if (scopedCommContains.contains(ck)) {
                errors.add("Contradictory community guarantees in scoped pool for " + consumer + ": " + ck);
                boolOrCommConflict = true;
              }
            }
          }
        }

        if (boolOrCommConflict) {
          dischargeValid = false;
          continue;
        }
        if (!scopedPool.isEmpty() && !scopedSolver.solveWitness().isSatWitnessed()) {
          errors.add("Inconsistent upstream numeric guarantee pool for " + consumer + " on prefix " + p);
          dischargeValid = false;
          continue;
        }

        for (AffineConstraint a : pe.getValue()) {
          ObservationRef.ValueType vt = a.getLhs().getField().getValueType();
          if (vt == ObservationRef.ValueType.BOOLEAN) {
            if (a.getRhs().getKind() != Value.Kind.BOOLEAN
                || a.getRhs().getBoolValue() == null
                || (a.getOp() != Op.EQ && a.getOp() != Op.NE)) {
              errors.add("Unsupported Boolean assumption operator on " + consumer + ": " + a);
              dischargeValid = false;
              continue;
            }
            boolean want = (a.getOp() == Op.EQ) == a.getRhs().getBoolValue();
            Boolean guaranteed = scopedBoolValues.get(a.getLhs().canonicalKey());
            if (guaranteed == null || guaranteed != want) {
              errors.add("Undischarged Boolean assumption on " + consumer + ": " + a);
              dischargeValid = false;
            }
          } else if (vt == ObservationRef.ValueType.LONG) {
            if (!scopedSolver.positivelyEntails(a)) {
              errors.add("Undischarged scoped numeric assumption on " + consumer + ": " + a);
              dischargeValid = false;
            }
          } else if (vt == ObservationRef.ValueType.COMMUNITY_SET) {
            if (a.getRhs().getCommunityValue() == null
                || (a.getOp() != Op.CONTAINS && a.getOp() != Op.NOT_CONTAINS)) {
              errors.add("Unsupported community assumption on " + consumer + ": " + a);
              dischargeValid = false;
              continue;
            }
            String ck = a.getLhs().canonicalKey() + "|" + a.getRhs().getCommunityValue();
            boolean ok =
                a.getOp() == Op.CONTAINS
                    ? scopedCommContains.contains(ck)
                    : scopedCommNotContains.contains(ck);
            if (!ok) {
              errors.add("Undischarged community assumption on " + consumer + ": " + a);
              dischargeValid = false;
            }
          } else {
            // Fail-Closed for any other value type unless exact match exists in scoped pool!
            if (!scopedExactKeys.contains(a.canonicalKey())) {
              errors.add("Undischarged assumption of type " + vt + " on " + consumer + ": " + a);
              dischargeValid = false;
            }
          }
        }
      }
    }

    // 5. Independent FIB acyclicity AND accepted-sink reachability verification!
    boolean fibValid = sim.isFibAcyclic();
    if (!fibValid) {
      errors.addAll(sim.getFibCycleErrors());
    }
    for (CertifiedContract cc : contracts.values()) {
      for (AffineConstraint g : cc.getGuarantees()) {
        if (g.getLhs().getStage() == ObservationRef.Stage.FORWARDING
            && g.getLhs().getField() == Field.PRESENT
            && g.getRhs().getKind() == Value.Kind.BOOLEAN
            && g.getRhs().getBoolValue() != null
            && (g.getOp() == Op.EQ || g.getOp() == Op.NE)) {
          boolean claimedReach = (g.getOp() == Op.EQ) == g.getRhs().getBoolValue();
          Prefix p = g.getLhs().getPrefix();
          Set<String> accepted = sim.getAcceptedByPrefix().getOrDefault(p, Collections.emptySet());
          boolean actuallyReaches = independentlyReachesAcceptedSink(cc.getOwner(), p, sim, accepted);
          if (claimedReach != actuallyReaches) {
            errors.add(
                "FIB reachability mismatch on "
                    + cc.getOwner()
                    + " for "
                    + p
                    + ": guaranteed PRESENT=="
                    + claimedReach
                    + " but resolved FIB reachability is "
                    + actuallyReaches);
            fibValid = false;
          }
        }
      }
    }

    // 6. Complete original intent coverage check (SpecPredicate + negative LB + generic intents!).
    boolean intentsCovered = true;
    for (NetworkIntent intent : allIntents) {
      CertifiedContract devC = contracts.get(intent.getDevice());
      if (devC == null) {
        errors.add("Missing contract for intent device " + intent.getDevice());
        intentsCovered = false;
        continue;
      }
      SpecPredicate sp = intent.getSourcePredicate();
      if (sp != null) {
        for (Prefix p : intent.getTarget().getMembers()) {
          if (!contractCoversPredicate(devC, sp, p)) {
            errors.add(
                "Contract on "
                    + intent.getDevice()
                    + " does not cover intent "
                    + sp.getType()
                    + " (expected="
                    + sp.expectedInRepaired()
                    + ") on "
                    + p);
            intentsCovered = false;
          }
        }
      } else {
        // Generic NetworkIntent MUST also be covered by guarantees (never silently skipped!).
        if (intent.getGoalConstraints().isEmpty()) {
          errors.add("Empty generic NetworkIntent cannot be certified: " + intent.getId());
          intentsCovered = false;
        }
        for (SymbolicConstraint gc : intent.getGoalConstraints()) {
          if (!contractCoversGenericConstraint(devC, gc)) {
            errors.add(
                "Contract on "
                    + intent.getDevice()
                    + " does not cover generic intent constraint: "
                    + gc);
            intentsCovered = false;
          }
        }
      }
    }

    CertificationStatus status =
        (depAcyclic && dischargeValid && fibValid && intentsCovered && errors.isEmpty())
            ? CertificationStatus.CERTIFIED
            : CertificationStatus.UNKNOWN;
    return new VerificationReport(
        status, depAcyclic, dischargeValid, fibValid, intentsCovered, errors);
  }

  /**
   * Machine-checks whether a guarantee claimed to be an unconditional protocol invariant actually
   * holds unconditionally from protocol rules + static baseline topology (without depending on any
   * consumer assumption!).
   */
  private static boolean verifyUnconditionalProtocolInvariant(
      String owner, AffineConstraint g, SimulationResult sim) {
    ObservationRef obs = g.getLhs();
    Prefix p = obs.getPrefix();
    // 1. Originator root guarantee (`EQ`, `LE`, `GE`, `LT`, `GT` verified against sim witness!).
    if (obs.getStage() == ObservationRef.Stage.BEST_ROUTE
        && g.getRhs().getKind() == Value.Kind.LONG
        && g.getRhs().getLongValue() != null) {
      long bound = g.getRhs().getLongValue();
      if (obs.getField() == Field.AS_PATH_LEN) {
        BgpAttributeRules.BgpRouteAttrs best =
            sim.getBgpBest().getOrDefault(p, Collections.emptyMap()).get(owner);
        if (best == null || !best.isOriginatedLocally()) {
          return false;
        }
        return numericWitnessSatisfies(best.getAsPathLen().getConcreteWitness(), g.getOp(), bound);
      }
      if (obs.getField() == Field.METRIC) {
        if (!sim.getAcceptedByPrefix().getOrDefault(p, Collections.emptySet()).contains(owner)) {
          return false;
        }
        return numericWitnessSatisfies(0L, g.getOp(), bound);
      }
      return false;
    }
    if (obs.getStage() != ObservationRef.Stage.ADVERTISEMENT || obs.getChannel() == null) {
      return false;
    }
    // 2. Non-originator eBGP hop-inflation lower bound: any non-originator with NO active iBGP
    //    peers advertising over eBGP must have received an eBGP route of len >= 1 and prepended
    //    its own ASN (+1) => len >= 2 unconditionally!
    if (obs.getChannel().getKind() == ObservationRef.ChannelKind.EBGP
        && obs.getField() == Field.AS_PATH_LEN
        && g.getOp() == Op.GE
        && g.getRhs().getKind() == Value.Kind.LONG
        && g.getRhs().getLongValue() != null
        && g.getRhs().getLongValue() <= 2L) {
      boolean hasIbgpPeer =
          sim.getActiveBgpPeers(owner).values().stream()
              .anyMatch(ck -> ck == ObservationRef.ChannelKind.IBGP);
      BgpAttributeRules.BgpRouteAttrs best =
          sim.getBgpBest().getOrDefault(p, Collections.emptyMap()).get(owner);
      return !hasIbgpPeer
          && best != null
          && !best.isOriginatedLocally()
          && best.getAsPathLen().getConcreteWitness() >= 1L;
    }
    // 3. Leaf / AS-loop / blocked negative presence invariant: owner does NOT originate P, does not
    //    emit a permitted ad for P to remotePeer, and has no other active BGP peer with P (except
    //    possibly remotePeer itself on eBGP via AS-loop prevention or peers whose import is denied).
    if (obs.getField() == Field.PRESENT
        && g.getOp() == Op.EQ
        && g.getRhs().getKind() == Value.Kind.BOOLEAN
        && Boolean.FALSE.equals(g.getRhs().getBoolValue())) {
      DeviceState ds = sim.getNetworkState().getDeviceState(owner);
      if (ds == null) {
        return false;
      }
      BgpAttributeRules.BgpRouteAttrs best =
          sim.getBgpBest().getOrDefault(p, Collections.emptyMap()).get(owner);
      if (best != null && best.isOriginatedLocally()) {
        return false;
      }
      String remote = obs.getChannel().getRemotePeer();
      for (DeviceState.EmittedBgpAd em : ds.getEmittedBgpAds(p)) {
        if (remote.equals(em.receiver) && em.permitted) {
          return false;
        }
      }
      // Check if owner actually received a permitted non-remotePeer BGP route for P: if so,
      // non-emission is only unconditional if export to `remote` explicitly denied it!
      boolean hasOtherPermittedInput = false;
      for (DeviceState.PreImportBgpAd ad : ds.getPreImportBgpAds(p).values()) {
        if (!remote.equals(ad.sender) && ad.acceptedByImport) {
          hasOtherPermittedInput = true;
          break;
        }
      }
      if (hasOtherPermittedInput) {
        boolean explicitlyDeniedOnExport = false;
        for (DeviceState.EmittedBgpAd em : ds.getEmittedBgpAds(p)) {
          if (remote.equals(em.receiver) && !em.permitted) {
            explicitlyDeniedOnExport = true;
            break;
          }
        }
        if (!explicitlyDeniedOnExport) {
          return false;
        }
      }
      return true;
    }
    return false;
  }

  private static boolean numericWitnessSatisfies(long witness, Op op, long bound) {
    switch (op) {
      case EQ:
        return witness == bound;
      case NE:
        return witness != bound;
      case LE:
        return witness <= bound;
      case LT:
        return witness < bound;
      case GE:
        return witness >= bound;
      case GT:
        return witness > bound;
      default:
        return false;
    }
  }

  private static void verifyFramesAndWitness(CertifiedContract cc, List<String> errors) {
    Map<String, FrameCondition> frameByObj = new TreeMap<>();
    for (FrameCondition fc : cc.getBehaviorContract().getRepairEnvelope().getStructuredFrames()) {
      if (frameByObj.putIfAbsent(fc.getObjectId(), fc) != null) {
        errors.add(
            "Duplicate/conflicting FrameCondition on " + cc.getOwner() + " for " + fc.getObjectId());
      }
    }
    for (TransferRouteDiff d : cc.getCertificate().getRealizationDiffs()) {
      if (!cc.getOwner().equals(d.getTarget().getOwner())) {
        errors.add("Witness diff on " + cc.getOwner() + " owned by wrong device: " + d);
      }
      if (!cc.getRepairObjects().contains(d.getTarget())) {
        errors.add("Witness diff target missing from repairObjects on " + cc.getOwner() + ": " + d);
      }
      FrameCondition fc = frameByObj.get(d.getTarget().objectId());
      if (fc != null && d.getGuardPrefix() != null && !fc.allowsModificationOf(d.getGuardPrefix())) {
        errors.add(
            "Witness diff contradicts FrameCondition on "
                + cc.getOwner()
                + ": "
                + d
                + " vs "
                + fc);
      }
    }
  }

  private static boolean independentlyReachesAcceptedSink(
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

  private static String decisionNode(String dev, Prefix p) {
    return "DECISION|" + dev + "|" + p;
  }

  private static List<AffineConstraint> collectOwnerPool(
      Set<String> refOwners,
      Prefix p,
      Map<String, List<AffineConstraint>> uncondByOwnerAndPfx) {
    List<AffineConstraint> pool = new ArrayList<>();
    for (String o : refOwners) {
      pool.addAll(uncondByOwnerAndPfx.getOrDefault(o + "|" + p, Collections.emptyList()));
    }
    return pool;
  }

  private static boolean dischargedByPool(AffineConstraint a, List<AffineConstraint> pool) {
    if (pool.isEmpty()) {
      return false;
    }
    ObservationRef.ValueType vt = a.getLhs().getField().getValueType();
    if (vt == ObservationRef.ValueType.BOOLEAN) {
      if (a.getRhs().getKind() != Value.Kind.BOOLEAN
          || a.getRhs().getBoolValue() == null
          || (a.getOp() != Op.EQ && a.getOp() != Op.NE)) {
        return false;
      }
      boolean want = (a.getOp() == Op.EQ) == a.getRhs().getBoolValue();
      Boolean found = null;
      for (AffineConstraint g : pool) {
        if (g.getLhs().equals(a.getLhs())
            && g.getRhs().getKind() == Value.Kind.BOOLEAN
            && g.getRhs().getBoolValue() != null
            && (g.getOp() == Op.EQ || g.getOp() == Op.NE)) {
          boolean eff = (g.getOp() == Op.EQ) == g.getRhs().getBoolValue();
          if (found != null && found != eff) {
            return false;
          }
          found = eff;
        }
      }
      return found != null && found == want;
    }
    if (vt == ObservationRef.ValueType.LONG) {
      DifferenceSolver ds = new DifferenceSolver();
      boolean hasNumeric = false;
      for (AffineConstraint g : pool) {
        if (g.getLhs().getField().getValueType() == ObservationRef.ValueType.LONG) {
          ds.addConstraint(g);
          hasNumeric = true;
        }
      }
      return hasNumeric && ds.solveWitness().isSatWitnessed() && ds.positivelyEntails(a);
    }
    if (vt == ObservationRef.ValueType.COMMUNITY_SET) {
      if (a.getRhs().getCommunityValue() == null
          || (a.getOp() != Op.CONTAINS && a.getOp() != Op.NOT_CONTAINS)) {
        return false;
      }
      boolean hasPos = false;
      boolean hasNeg = false;
      for (AffineConstraint g : pool) {
        if (g.getLhs().equals(a.getLhs())
            && a.getRhs().getCommunityValue().equals(g.getRhs().getCommunityValue())) {
          if (g.getOp() == Op.CONTAINS) {
            hasPos = true;
          } else if (g.getOp() == Op.NOT_CONTAINS) {
            hasNeg = true;
          }
        }
      }
      if (hasPos && hasNeg) {
        return false;
      }
      return a.getOp() == Op.CONTAINS ? hasPos : hasNeg;
    }
    for (AffineConstraint g : pool) {
      if (g.canonicalKey().equals(a.canonicalKey())) {
        return true;
      }
    }
    return false;
  }

  private static Set<String> collectStrictAncestorDevices(
      String startDecisionNode, Map<String, Set<String>> providersByNode) {
    Set<String> visited = new LinkedHashSet<>();
    Set<String> devs = new TreeSet<>();
    Deque<String> q =
        new ArrayDeque<>(providersByNode.getOrDefault(startDecisionNode, Collections.emptySet()));
    while (!q.isEmpty()) {
      String cur = q.poll();
      if (!visited.add(cur)) {
        continue;
      }
      if (cur.startsWith("DECISION|")) {
        int secondPipe = cur.indexOf('|', "DECISION|".length());
        if (secondPipe > "DECISION|".length()) {
          devs.add(cur.substring("DECISION|".length(), secondPipe));
        }
      }
      q.addAll(providersByNode.getOrDefault(cur, Collections.emptySet()));
    }
    return devs;
  }

  private static List<ObservationRef> referencedObs(AffineConstraint a) {
    List<ObservationRef> refs = new ArrayList<>(2);
    refs.add(a.getLhs());
    if (a.getRhs().getKind() == Value.Kind.RELATIVE_REF && a.getRhs().getRefObs() != null) {
      refs.add(a.getRhs().getRefObs());
    }
    return refs;
  }

  private static boolean checkDependencyDagAcyclic(
      Set<String> nodes, Map<String, Set<String>> providersByNode, List<String> errors) {
    Map<String, Integer> inDeg = new TreeMap<>();
    Map<String, Set<String>> dependents = new TreeMap<>();
    for (String n : nodes) {
      inDeg.put(n, 0);
      dependents.put(n, new TreeSet<>());
    }
    for (Map.Entry<String, Set<String>> e : providersByNode.entrySet()) {
      String consumer = e.getKey();
      for (String prov : e.getValue()) {
        dependents.computeIfAbsent(prov, k -> new TreeSet<>()).add(consumer);
        inDeg.merge(consumer, 1, Integer::sum);
      }
    }
    Deque<String> q = new ArrayDeque<>();
    for (Map.Entry<String, Integer> e : inDeg.entrySet()) {
      if (e.getValue() == 0) {
        q.add(e.getKey());
      }
    }
    int visited = 0;
    while (!q.isEmpty()) {
      String u = q.poll();
      visited++;
      for (String v : dependents.getOrDefault(u, Collections.emptySet())) {
        int rem = inDeg.get(v) - 1;
        inDeg.put(v, rem);
        if (rem == 0) {
          q.add(v);
        }
      }
    }
    if (visited < nodes.size()) {
      List<String> cyclic = new ArrayList<>();
      for (Map.Entry<String, Integer> e : inDeg.entrySet()) {
        if (e.getValue() > 0) {
          cyclic.add(e.getKey());
        }
      }
      errors.add("Cyclic Assume-Guarantee dependency graph involving: " + cyclic);
      return false;
    }
    return true;
  }

  private static boolean contractCoversPredicate(
      CertifiedContract cc, SpecPredicate sp, Prefix p) {
    boolean wantTrue = sp.expectedInRepaired();
    ObservationRef fibPres = ObservationRef.forwarding(cc.getOwner(), p, Field.PRESENT);
    switch (sp.getType()) {
      case REACHABILITY:
        return cc.getGuarantees()
            .contains(new AffineConstraint(fibPres, Op.EQ, Value.ofBool(wantTrue)));
      case ISOLATION:
        return cc.getGuarantees()
            .contains(new AffineConstraint(fibPres, Op.EQ, Value.ofBool(!wantTrue)));
      case LOAD_BALANCING:
        int k = sp.getNumRoutes() != null ? sp.getNumRoutes() : 2;
        ObservationRef cnt = ObservationRef.forwarding(cc.getOwner(), p, Field.NEXT_HOP_COUNT);
        if (wantTrue) {
          boolean hasCount =
              cc.getGuarantees().stream()
                  .anyMatch(
                      g ->
                          g.getLhs().equals(cnt)
                              && g.getOp() == Op.EQ
                              && Long.valueOf(k).equals(g.getRhs().getLongValue()));
          boolean hasReach =
              cc.getGuarantees()
                  .contains(new AffineConstraint(fibPres, Op.EQ, Value.ofBool(true)));
          return hasCount && hasReach;
        } else {
          // Negative LB MUST be explicitly covered: either PRESENT==false OR NEXT_HOP_COUNT != k!
          boolean absent =
              cc.getGuarantees()
                  .contains(new AffineConstraint(fibPres, Op.EQ, Value.ofBool(false)));
          boolean countDiffers =
              cc.getGuarantees().stream()
                  .anyMatch(
                      g ->
                          g.getLhs().equals(cnt)
                              && ((g.getOp() == Op.EQ
                                      && g.getRhs().getLongValue() != null
                                      && !Long.valueOf(k).equals(g.getRhs().getLongValue()))
                                  || (g.getOp() == Op.NE
                                      && Long.valueOf(k).equals(g.getRhs().getLongValue()))));
          return absent || countDiffers;
        }
      case WAYPOINTING:
        if (sp.getWaypoint() == null) {
          return false;
        }
        ObservationRef wp = ObservationRef.waypoint(cc.getOwner(), p, sp.getWaypoint());
        return cc.getGuarantees()
            .contains(new AffineConstraint(wp, Op.EQ, Value.ofBool(wantTrue)));
      default:
        return false;
    }
  }

  private static boolean contractCoversGenericConstraint(
      CertifiedContract cc, SymbolicConstraint gc) {
    DifferenceSolver ds = new DifferenceSolver();
    for (AffineConstraint g : cc.getGuarantees()) {
      if (g.getLhs().getField().getValueType() == ObservationRef.ValueType.LONG) {
        ds.addConstraint(g);
      }
    }
    for (Prefix p : gc.getLhs().getTarget().getMembers()) {
      ObservationRef ref = translateRef(cc.getOwner(), p, gc.getLhs());
      Op op = translateOp(gc.getOp());
      Value val = translateVal(gc.getRhs());
      if (ref == null || op == null || val == null) {
        return false;
      }
      AffineConstraint target = new AffineConstraint(ref, op, val);
      if (ref.getField().getValueType() == ObservationRef.ValueType.LONG) {
        if (!ds.positivelyEntails(target)) {
          return false;
        }
      } else if (!cc.getGuarantees().contains(target)) {
        return false;
      }
    }
    return true;
  }

  @Nullable
  private static ObservationRef translateRef(
      String dev, Prefix p, SymbolicConstraint.ObservationPoint lhs) {
    switch (lhs.getField()) {
      case PRESENT:
        return lhs.getStage() == SymbolicConstraint.ObservationStage.FORWARDING
            ? ObservationRef.forwarding(dev, p, Field.PRESENT)
            : ObservationRef.bestRoute(dev, p, Field.PRESENT);
      case LOCAL_PREF:
        return ObservationRef.bestRoute(dev, p, Field.LOCAL_PREF);
      case AS_PATH_LEN:
        return ObservationRef.bestRoute(dev, p, Field.AS_PATH_LEN);
      case MED:
        return ObservationRef.bestRoute(dev, p, Field.MED);
      case METRIC:
        return ObservationRef.bestRoute(dev, p, Field.METRIC);
      case COMMUNITIES:
        return ObservationRef.bestRoute(dev, p, Field.COMMUNITIES);
      case NEXT_HOP_COUNT:
        return ObservationRef.forwarding(dev, p, Field.NEXT_HOP_COUNT);
      case WAYPOINT_ALL_PATHS:
        return lhs.getQualifier() != null ? ObservationRef.waypoint(dev, p, lhs.getQualifier()) : null;
      default:
        return null;
    }
  }

  @Nullable
  private static Op translateOp(SymbolicConstraint.ConstraintOp op) {
    switch (op) {
      case EQ:
        return Op.EQ;
      case NE:
        return Op.NE;
      case LT:
        return Op.LT;
      case LE:
        return Op.LE;
      case GT:
        return Op.GT;
      case GE:
        return Op.GE;
      case CONTAINS:
        return Op.CONTAINS;
      case NOT_CONTAINS:
        return Op.NOT_CONTAINS;
      default:
        return null;
    }
  }

  @Nullable
  private static Value translateVal(SymbolicConstraint.ConstraintValue rhs) {
    if (rhs.getBoolValue() != null) {
      return Value.ofBool(rhs.getBoolValue());
    }
    if (rhs.getLongValue() != null) {
      return Value.ofLong(rhs.getLongValue(), SymbolicExpr.ConstantSource.USER_SPEC);
    }
    if (rhs.getCommunityValue() != null) {
      return Value.ofCommunity(rhs.getCommunityValue());
    }
    return null;
  }
}
