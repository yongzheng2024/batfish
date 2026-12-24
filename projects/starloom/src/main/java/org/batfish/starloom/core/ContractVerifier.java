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

    // 2. Verify witness slice ownership and modified-flag consistency on every contract.
    for (CertifiedContract cc : contracts.values()) {
      verifyWitnessSliceConsistency(cc, sim, errors);
    }

    // 3. Build ONE UNIFIED cross-prefix dependency DAG covering ALL assumption types & operators
    //    (EQ, GE, LE, GT, LT, NE, PRESENT, COMMUNITIES) AND ALL transfer guarantees!
    //    R3-06 fix: a guarantee `g` is unconditional ONLY if `dev` has NO assumptions on `gp` AND
    //    no cross-prefix assumptions, OR `g` is explicitly verified by `verifyUnconditionalProtocolInvariant`!
    Map<String, List<AffineConstraint>> uncondByOwnerAndPfx = new TreeMap<>();
    Map<String, List<AffineConstraint>> allGuaranteesByOwnerAndPfx = new TreeMap<>();
    for (CertifiedContract cc : contracts.values()) {
      String dev = cc.getOwner();
      Set<AffineConstraint> uncondTag = cc.getUnconditionalGuarantees();
      Set<Prefix> prefixesWithAssumptions = new HashSet<>();
      Set<Prefix> guaranteedPrefixes = new HashSet<>();
      for (AffineConstraint a : cc.getAssumptions()) {
        prefixesWithAssumptions.add(a.getLhs().getPrefix());
      }
      for (AffineConstraint g : cc.getGuarantees()) {
        guaranteedPrefixes.add(g.getLhs().getPrefix());
      }
      boolean hasCrossPrefixAssumption = !guaranteedPrefixes.containsAll(prefixesWithAssumptions);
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
        boolean assumptionFreeForPrefix =
            !prefixesWithAssumptions.contains(gp) && !hasCrossPrefixAssumption;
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
      Set<Prefix> guaranteedPrefixes = new TreeSet<>();
      for (AffineConstraint g : cc.getGuarantees()) {
        guaranteedPrefixes.add(g.getLhs().getPrefix());
      }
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
          // R3-06: if `a` is a cross-prefix assumption (e.g. underlay prefix Q needed to guarantee
          // prefix P), link `DECISION|prov|Q -> DECISION|dev|P` so cross-prefix cycles are caught!
          if (!guaranteedPrefixes.contains(p)) {
            for (Prefix gp : guaranteedPrefixes) {
              String gpNode = decisionNode(dev, gp);
              dagNodes.add(gpNode);
              dagProviders.computeIfAbsent(gpNode, k -> new TreeSet<>()).add(provNode);
            }
          }
        }
      }
      // Also link transfer guarantees `dev.best == upstream.best + d` into the SAME unified DAG!
      for (AffineConstraint g : cc.getGuarantees()) {
        if (g.getRhs().getKind() == Value.Kind.RELATIVE_REF && g.getRhs().getRefObs() != null) {
          String refOwner = g.getRhs().getRefObs().getOwner();
          if (!dev.equals(refOwner)) {
            Prefix p = g.getLhs().getPrefix();
            Prefix refP = g.getRhs().getRefObs().getPrefix();
            String decNode = decisionNode(dev, p);
            String provNode = decisionNode(refOwner, refP);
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

    // 5. Independent FIB acyclicity, accepted-sink reachability, ECMP count & local-accept check (R3-07)!
    boolean fibValid = sim.isFibAcyclic();
    if (!fibValid) {
      errors.addAll(sim.getFibCycleErrors());
    }
    for (CertifiedContract cc : contracts.values()) {
      DeviceState ds = sim.getNetworkState().getDeviceState(cc.getOwner());
      for (AffineConstraint g : cc.getGuarantees()) {
        if (g.getLhs().getStage() != ObservationRef.Stage.FORWARDING) {
          continue;
        }
        Prefix p = g.getLhs().getPrefix();
        Set<String> accepted = sim.getAcceptedByPrefix().getOrDefault(p, Collections.emptySet());
        if (g.getLhs().getField() == Field.PRESENT
            && g.getRhs().getKind() == Value.Kind.BOOLEAN
            && g.getRhs().getBoolValue() != null
            && (g.getOp() == Op.EQ || g.getOp() == Op.NE)) {
          boolean claimedReach = (g.getOp() == Op.EQ) == g.getRhs().getBoolValue();
          boolean actuallyReaches =
              independentlyReachesAcceptedSink(cc.getOwner(), p, sim, accepted);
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
        } else if (g.getLhs().getField() == Field.NEXT_HOP_COUNT
            && g.getRhs().getKind() == Value.Kind.LONG
            && g.getRhs().getLongValue() != null) {
          ResolvedFibEntry fib = ds == null ? null : ds.resolveFibLpm(p);
          long actualCnt =
              fib == null || fib.status != FibStatus.FORWARDING
                  ? 0L
                  : ProofBundle.deduplicatedFibNextHopCount(fib.adjacencies);
          if (!numericWitnessSatisfies(actualCnt, g.getOp(), g.getRhs().getLongValue())) {
            errors.add(
                "FIB next_hop_count mismatch on "
                    + cc.getOwner()
                    + " for "
                    + p
                    + ": guaranteed "
                    + g
                    + " but resolved FIB has count="
                    + actualCnt);
            fibValid = false;
          }
        } else if (g.getLhs().getField() == Field.LOCALLY_ACCEPTED
            && g.getRhs().getKind() == Value.Kind.BOOLEAN
            && g.getRhs().getBoolValue() != null
            && (g.getOp() == Op.EQ || g.getOp() == Op.NE)) {
          boolean claimedLocal = (g.getOp() == Op.EQ) == g.getRhs().getBoolValue();
          ResolvedFibEntry fib = ds == null ? null : ds.resolveFibLpm(p);
          boolean actualLocal =
              accepted.contains(cc.getOwner())
                  || (fib != null && fib.status == FibStatus.LOCAL_ACCEPT);
          if (claimedLocal != actualLocal) {
            errors.add(
                "FIB locally_accepted mismatch on "
                    + cc.getOwner()
                    + " for "
                    + p
                    + ": guaranteed "
                    + claimedLocal
                    + " but actual is "
                    + actualLocal);
            fibValid = false;
          }
        } else if (g.getLhs().getField() == Field.NEXT_HOPS
            && g.getOp() == Op.EQ
            && g.getRhs().getKind() == Value.Kind.STRING_SET) {
          ResolvedFibEntry fib = ds == null ? null : ds.resolveFibLpm(p);
          Set<String> actualNh = new TreeSet<>();
          if (fib != null && fib.status == FibStatus.FORWARDING) {
            for (LocalDeviceView.ForwardingAdjacency adj : fib.adjacencies) {
              if (adj.getNextHopDevice() != null) {
                actualNh.add(adj.getNextHopDevice());
              }
            }
          }
          if (!actualNh.equals(g.getRhs().getStringSet())) {
            errors.add(
                "FIB next_hops mismatch on "
                    + cc.getOwner()
                    + " for "
                    + p
                    + ": guaranteed "
                    + g.getRhs().getStringSet()
                    + " but actual is "
                    + actualNh);
            fibValid = false;
          }
        }
      }
      // Verify complete PeerBoundaryAssumption consistency AND strict 1-hop encapsulation!
      for (CertifiedContract.PeerBoundaryAssumption pba :
          cc.getBehaviorContract().getPeerBoundaryAssumptions()) {
        for (CertifiedContract.RouteCase rc : pba.getPeerRouteCases()) {
          for (AffineConstraint c : rc.getRouteConstraints()) {
            if (!pba.getPeer().equals(c.getLhs().getOwner())
                || c.getRhs().getKind() == Value.Kind.RELATIVE_REF) {
              errors.add(
                  "PeerBoundaryAssumption on "
                      + cc.getOwner()
                      + " leaks non-1-hop constraint for peer "
                      + pba.getPeer()
                      + ": "
                      + c);
              dischargeValid = false;
            }
          }
        }
        CertifiedContract peerC = contracts.get(pba.getPeer());
        if (peerC == null) {
          continue;
        }
        Prefix p = pba.getPrefix();
        boolean peerHasRoute =
            !peerC.getBehaviorContract().getGuaranteedRouteCases().getOrDefault(p, com.google.common.collect.ImmutableList.of()).isEmpty();
        if (pba.getRole() == CertifiedContract.PeerBoundaryAssumption.Role.ABSENT && peerHasRoute) {
          errors.add(
              "PeerBoundaryAssumption on "
                  + cc.getOwner()
                  + " claims "
                  + pba.getPeer()
                  + " is ABSENT on "
                  + p
                  + " but G_"
                  + pba.getPeer()
                  + " guarantees route cases");
          dischargeValid = false;
        } else if (pba.getRole() != CertifiedContract.PeerBoundaryAssumption.Role.ABSENT
            && !peerHasRoute) {
          errors.add(
              "PeerBoundaryAssumption on "
                  + cc.getOwner()
                  + " claims "
                  + pba.getPeer()
                  + " has route on "
                  + p
                  + " ("
                  + pba.getRole()
                  + ") but G_"
                  + pba.getPeer()
                  + " has no route cases");
          dischargeValid = false;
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
   * consumer assumption!) on the 2-stage {@code OVERALL_BEST} boundary.
   */
  private static boolean verifyUnconditionalProtocolInvariant(
      String owner, AffineConstraint g, SimulationResult sim) {
    ObservationRef obs = g.getLhs();
    Prefix p = obs.getPrefix();

    // 1. BEST_ROUTE invariants (originator roots, pure-eBGP non-originator `>= 1`, absent `false`,
    //    originator presence / communities / iBGP default attrs).
    if (obs.getStage() == ObservationRef.Stage.BEST_ROUTE) {
      BgpAttributeRules.BgpRouteAttrs bestBgp =
          sim.getBgpBest().getOrDefault(p, Collections.emptyMap()).get(owner);
      SymbolicRouteSimulator.ConvergedRoute rib =
          sim.getMainRib().getOrDefault(p, Collections.emptyMap()).get(owner);
      boolean isLocallyAccepted =
          sim.getAcceptedByPrefix().getOrDefault(p, Collections.emptySet()).contains(owner)
              || (rib != null && rib.locallyAccepted);
      boolean isBgpOriginator = bestBgp != null && bestBgp.isOriginatedLocally();

      if (obs.getField() == Field.PRESENT
          && g.getRhs().getKind() == Value.Kind.BOOLEAN
          && g.getRhs().getBoolValue() != null
          && (g.getOp() == Op.EQ || g.getOp() == Op.NE)) {
        boolean want = (g.getOp() == Op.EQ) == g.getRhs().getBoolValue();
        if (want) {
          return isLocallyAccepted || isBgpOriginator;
        }
        // Unconditional absence: owner does NOT originate P, has NO Main RIB / BGP route for P,
        // and received NO permitted BGP input for P!
        if (isLocallyAccepted || isBgpOriginator || (rib != null && !rib.discard) || bestBgp != null) {
          return false;
        }
        DeviceState ds = sim.getNetworkState().getDeviceState(owner);
        if (ds != null) {
          for (DeviceState.PreImportBgpAd ad : ds.getPreImportBgpAds(p).values()) {
            if (ad.acceptedByImport) {
              return false;
            }
          }
        }
        return true;
      }

      if (obs.getField() == Field.COMMUNITIES
          && g.getRhs().getCommunityValue() != null
          && (g.getOp() == Op.CONTAINS || g.getOp() == Op.NOT_CONTAINS)) {
        if (!isBgpOriginator) {
          return false;
        }
        boolean has = bestBgp.getCommunities().contains(g.getRhs().getCommunityValue());
        return g.getOp() == Op.CONTAINS ? has : !has;
      }

      if (g.getRhs().getKind() == Value.Kind.LONG && g.getRhs().getLongValue() != null) {
        long bound = g.getRhs().getLongValue();
        if (obs.getField() == Field.AS_PATH_LEN) {
          if (isBgpOriginator) {
            return numericWitnessSatisfies(
                bestBgp.getAsPathLen().getConcreteWitness(), g.getOp(), bound);
          }
          // Non-originator pure-eBGP lower bound: any non-originator with NO active iBGP peers
          // receiving via eBGP has `owner.best[p].as_path_len >= 1` unconditionally!
          boolean hasIbgpPeer =
              sim.getActiveBgpPeers(owner).values().stream()
                  .anyMatch(ck -> ck == ObservationRef.ChannelKind.IBGP);
          return !hasIbgpPeer
              && bestBgp != null
              && !bestBgp.isOriginatedLocally()
              && g.getOp() == Op.GE
              && bound <= 1L
              && bestBgp.getAsPathLen().getConcreteWitness() >= 1L;
        }
        if (obs.getField() == Field.METRIC) {
          if (!isLocallyAccepted) {
            return false;
          }
          return numericWitnessSatisfies(0L, g.getOp(), bound);
        }
        if (obs.getField() == Field.LOCAL_PREF && isBgpOriginator && bestBgp.getLocalPref() != null) {
          return numericWitnessSatisfies(
              bestBgp.getLocalPref().getConcreteWitness(), g.getOp(), bound);
        }
        if (obs.getField() == Field.MED && isBgpOriginator) {
          return numericWitnessSatisfies(bestBgp.getMed().getConcreteWitness(), g.getOp(), bound);
        }
      }
      return false;
    }

    // Legacy / internal ADVERTISEMENT invariants (preserved for unit-level ContractVerifier tests).
    if (obs.getStage() != ObservationRef.Stage.ADVERTISEMENT || obs.getChannel() == null) {
      return false;
    }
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

  private static void verifyWitnessSliceConsistency(
      CertifiedContract cc, SimulationResult sim, List<String> errors) {
    Set<String> directPeers = sim.getActiveBgpPeers(cc.getOwner()).keySet();
    List<TransferRouteDiff> diffs = cc.getCertificate().getRealizationDiffs();
    if (cc.isModified() != !diffs.isEmpty()) {
      errors.add(
          "Modified flag mismatch on "
              + cc.getOwner()
              + ": modified="
              + cc.isModified()
              + " but realizationDiffs.size="
              + diffs.size());
    }
    for (TransferRouteDiff d : diffs) {
      String cfgOwner = d.getTarget().getOwner();
      boolean valid2StageStageA =
          "out".equalsIgnoreCase(d.getTarget().getDirection()) && directPeers.contains(cfgOwner);
      if (!cc.getOwner().equals(cfgOwner) && !valid2StageStageA) {
        errors.add("Witness diff on " + cc.getOwner() + " owned by wrong device: " + d);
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
