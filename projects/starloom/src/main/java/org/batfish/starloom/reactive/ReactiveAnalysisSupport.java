package org.batfish.starloom.reactive;

import static java.util.Objects.requireNonNull;

import com.google.common.collect.ImmutableMap;
import com.google.common.collect.ImmutableSet;
import java.math.BigInteger;
import java.util.ArrayList;
import java.util.Collection;
import java.util.Collections;
import java.util.Comparator;
import java.util.HashMap;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.TreeSet;
import javax.annotation.Nonnull;
import javax.annotation.Nullable;
import org.batfish.datamodel.Prefix;
import org.batfish.starloom.model.SymbolicConstraint;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintValue;
import org.batfish.starloom.model.SymbolicConstraint.ObservationPoint;

/**
 * Pure-Java lightweight analytical helpers for single-device reactive slice analysis (no external
 * SMT/Z3 runtime dependency).
 *
 * <p>Provides:
 *
 * <ol>
 *   <li>Exact shared-object conflict detection ({@code SHARED_OBJECT_CONFLICT}) across multiple
 *       policy bindings referencing a common prefix-list, community-list, or ACL;
 *   <li>Minimum-change numeric preference family enumeration for BGP ({@code asPathPrepend}, {@code
 *       localPref}, {@code med}) and IGP ({@code OSPF cost}, {@code IS-IS metric});
 *   <li>Difference-constraint (Bellman-Ford) satisfiability checking for transitive linear {@link
 *       SymbolicConstraint}s including {@code RELATIVE_REF} cross-path inequalities.
 * </ol>
 */
public final class ReactiveAnalysisSupport {

  public static final int DEFAULT_MAX_PREPEND = 6;
  private static final long MAX_IGP_COST = 65535L;

  private ReactiveAnalysisSupport() {}

  /** One policy binding's desired match outcome for a prefix on a shared named object. */
  public static final class BindingRequirement {
    @Nonnull private final String _bindingId;
    @Nonnull private final Prefix _prefix;
    private final boolean _desiredMatch;

    public BindingRequirement(
        @Nonnull String bindingId, @Nonnull Prefix prefix, boolean desiredMatch) {
      _bindingId = requireNonNull(bindingId, "bindingId");
      _prefix = requireNonNull(prefix, "prefix");
      _desiredMatch = desiredMatch;
    }

    @Nonnull
    public String getBindingId() {
      return _bindingId;
    }

    @Nonnull
    public Prefix getPrefix() {
      return _prefix;
    }

    public boolean isDesiredMatch() {
      return _desiredMatch;
    }
  }

  /** Verdict on whether a shared object can be safely mutated in place. */
  public static final class SharedObjectVerdict {
    private final boolean _editableInPlace;
    @Nonnull private final ImmutableSet<Prefix> _conflictingPrefixes;

    SharedObjectVerdict(boolean editableInPlace, Set<Prefix> conflictingPrefixes) {
      _editableInPlace = editableInPlace;
      _conflictingPrefixes = ImmutableSet.copyOf(conflictingPrefixes);
    }

    public boolean isEditableInPlace() {
      return _editableInPlace;
    }

    public boolean hasSharedObjectConflict() {
      return !_editableInPlace;
    }

    @Nonnull
    public Set<Prefix> getConflictingPrefixes() {
      return _conflictingPrefixes;
    }
  }

  /** Candidate incoming or egress path entering a device slice's route-selection comparison. */
  public static final class PathCandidate {
    @Nonnull private final String _id;
    private final long _baseAsPathLen;
    private final int _currentPrepend;
    private final long _baseLocalPref;
    private final long _baseMed;
    private final long _baseIgpLocalCost;
    private final long _peerIgpMetric;
    private final boolean _tunablePrepend;
    private final boolean _tunableLocalPref;
    private final boolean _tunableIgpCost;

    public PathCandidate(
        @Nonnull String id,
        long baseAsPathLen,
        int currentPrepend,
        long baseLocalPref,
        long baseMed,
        long baseIgpLocalCost,
        long peerIgpMetric,
        boolean tunablePrepend,
        boolean tunableLocalPref,
        boolean tunableIgpCost) {
      _id = requireNonNull(id, "id");
      _baseAsPathLen = baseAsPathLen;
      _currentPrepend = Math.max(0, currentPrepend);
      _baseLocalPref = baseLocalPref;
      _baseMed = baseMed;
      _baseIgpLocalCost = Math.max(1L, baseIgpLocalCost);
      _peerIgpMetric = Math.max(0L, peerIgpMetric);
      _tunablePrepend = tunablePrepend;
      _tunableLocalPref = tunableLocalPref;
      _tunableIgpCost = tunableIgpCost;
    }

    @Nonnull
    public String getId() {
      return _id;
    }

    public long getUnprependedAsPathLen() {
      return Math.max(0L, _baseAsPathLen - _currentPrepend);
    }

    public long getBaseAsPathLen() {
      return _baseAsPathLen;
    }

    public int getCurrentPrepend() {
      return _currentPrepend;
    }

    public long getBaseLocalPref() {
      return _baseLocalPref;
    }

    public long getBaseMed() {
      return _baseMed;
    }

    public long getBaseIgpLocalCost() {
      return _baseIgpLocalCost;
    }

    public long getPeerIgpMetric() {
      return _peerIgpMetric;
    }

    public long getTotalIgpCost() {
      return _baseIgpLocalCost + _peerIgpMetric;
    }

    public boolean isTunablePrepend() {
      return _tunablePrepend;
    }

    public boolean isTunableLocalPref() {
      return _tunableLocalPref;
    }

    public boolean isTunableIgpCost() {
      return _tunableIgpCost;
    }
  }

  /** Numeric route-selection objective for single-device preference solving. */
  public enum NumericGoalKind {
    EQUALIZE_BGP_AS_PATH,
    PREFER_BGP_AS_PATH,
    PREFER_BGP_LOCAL_PREF,
    EXACT_BGP_AS_PATH,
    EQUALIZE_IGP_COST,
    PREFER_IGP_COST
  }

  /** One concrete minimum-change numeric knob assignment family. */
  public static final class NumericSolution {
    @Nonnull private final ImmutableMap<String, Integer> _prependCounts;
    @Nonnull private final ImmutableMap<String, Long> _localPrefs;
    @Nonnull private final ImmutableMap<String, Long> _igpLocalCosts;
    private final int _changedKnobs;
    private final long _totalDelta;

    NumericSolution(
        Map<String, Integer> prependCounts,
        Map<String, Long> localPrefs,
        Map<String, Long> igpLocalCosts,
        int changedKnobs,
        long totalDelta) {
      _prependCounts = ImmutableMap.copyOf(prependCounts);
      _localPrefs = ImmutableMap.copyOf(localPrefs);
      _igpLocalCosts = ImmutableMap.copyOf(igpLocalCosts);
      _changedKnobs = changedKnobs;
      _totalDelta = totalDelta;
    }

    @Nonnull
    public Map<String, Integer> getPrependCounts() {
      return _prependCounts;
    }

    @Nonnull
    public Map<String, Long> getLocalPrefs() {
      return _localPrefs;
    }

    @Nonnull
    public Map<String, Long> getIgpLocalCosts() {
      return _igpLocalCosts;
    }

    public int getChangedKnobs() {
      return _changedKnobs;
    }

    public long getTotalDelta() {
      return _totalDelta;
    }
  }

  /**
   * Checks whether all policy bindings sharing an object impose compatible prefix match polarities.
   */
  @Nonnull
  public static SharedObjectVerdict checkSharedObjectEditability(
      @Nonnull Collection<BindingRequirement> requirements) {
    requireNonNull(requirements, "requirements");
    Map<Prefix, Set<Boolean>> polarities = new LinkedHashMap<>();
    for (BindingRequirement req : requirements) {
      polarities
          .computeIfAbsent(req.getPrefix(), k -> new LinkedHashSet<>())
          .add(req.isDesiredMatch());
    }
    Set<Prefix> conflicts = new LinkedHashSet<>();
    for (Map.Entry<Prefix, Set<Boolean>> e : polarities.entrySet()) {
      if (e.getValue().size() > 1) {
        conflicts.add(e.getKey());
      }
    }
    return new SharedObjectVerdict(conflicts.isEmpty(), conflicts);
  }

  /**
   * Enumerates minimum-change numeric assignment families for BGP or IGP route preference goals.
   */
  @Nonnull
  public static List<NumericSolution> solveNumericPreferences(
      @Nonnull List<PathCandidate> candidates,
      @Nonnull NumericGoalKind goalKind,
      @Nonnull Set<String> targetIds,
      @Nullable Long exactTargetValue) {
    requireNonNull(candidates, "candidates");
    requireNonNull(goalKind, "goalKind");
    requireNonNull(targetIds, "targetIds");
    if (candidates.isEmpty() || targetIds.isEmpty()) {
      return Collections.emptyList();
    }

    List<PathCandidate> targets = new ArrayList<>();
    List<PathCandidate> others = new ArrayList<>();
    for (PathCandidate c : candidates) {
      if (targetIds.contains(c.getId())) {
        targets.add(c);
      } else {
        others.add(c);
      }
    }
    if (targets.isEmpty()) {
      return Collections.emptyList();
    }

    List<NumericSolution> raw;
    switch (goalKind) {
      case EQUALIZE_BGP_AS_PATH:
        raw = solveEqualizeBgpAsPath(targets, others);
        break;
      case PREFER_BGP_AS_PATH:
        raw = solvePreferBgpAsPath(targets, others);
        break;
      case PREFER_BGP_LOCAL_PREF:
        raw = solvePreferBgpLocalPref(targets, others);
        break;
      case EXACT_BGP_AS_PATH:
        raw = solveExactBgpAsPath(targets, requireNonNull(exactTargetValue, "exactTargetValue"));
        break;
      case EQUALIZE_IGP_COST:
        raw = solveEqualizeIgpCost(targets, others);
        break;
      case PREFER_IGP_COST:
        raw = solvePreferIgpCost(targets, others);
        break;
      default:
        throw new IllegalArgumentException("Unsupported NumericGoalKind: " + goalKind);
    }

    return filterMinimumChangeFamilies(raw);
  }

  private static List<NumericSolution> solveEqualizeBgpAsPath(
      List<PathCandidate> targets, List<PathCandidate> others) {
    // AS-path equalization is only effective when all targets share the same winning localPref.
    long targetLp = targets.get(0).getBaseLocalPref();
    for (PathCandidate t : targets) {
      if (t.getBaseLocalPref() != targetLp) {
        return Collections.emptyList();
      }
    }
    for (PathCandidate o : others) {
      if (o.getBaseLocalPref() > targetLp) {
        return Collections.emptyList();
      }
    }

    long minPossible = 0L;
    long maxPossible = Long.MAX_VALUE;
    for (PathCandidate t : targets) {
      long lo = t.isTunablePrepend() ? t.getUnprependedAsPathLen() : t.getBaseAsPathLen();
      long hi =
          t.isTunablePrepend()
              ? t.getUnprependedAsPathLen() + DEFAULT_MAX_PREPEND
              : t.getBaseAsPathLen();
      minPossible = Math.max(minPossible, lo);
      maxPossible = Math.min(maxPossible, hi);
    }
    if (minPossible > maxPossible) {
      return Collections.emptyList();
    }

    List<NumericSolution> out = new ArrayList<>();
    for (long targetLen = minPossible; targetLen <= maxPossible; targetLen++) {
      Map<String, Integer> preps = new LinkedHashMap<>();
      long delta = 0L;
      boolean feasible = true;
      for (PathCandidate t : targets) {
        long neededLong = targetLen - t.getUnprependedAsPathLen();
        if (neededLong != t.getCurrentPrepend()) {
          if (!t.isTunablePrepend() || neededLong < 0L || neededLong > DEFAULT_MAX_PREPEND) {
            feasible = false;
            break;
          }
          int needed = (int) neededLong;
          preps.put(t.getId(), needed);
          delta += Math.abs(needed - t.getCurrentPrepend());
        }
      }
      if (!feasible) {
        continue;
      }
      for (PathCandidate o : others) {
        if (o.getBaseLocalPref() == targetLp && o.getBaseAsPathLen() <= targetLen) {
          long neededLong = targetLen + 1L - o.getUnprependedAsPathLen();
          if (!o.isTunablePrepend() || neededLong < 0L || neededLong > DEFAULT_MAX_PREPEND) {
            feasible = false;
            break;
          }
          int needed = (int) neededLong;
          if (needed != o.getCurrentPrepend()) {
            preps.put(o.getId(), needed);
            delta += Math.abs(needed - o.getCurrentPrepend());
          }
        }
      }
      if (feasible) {
        out.add(
            new NumericSolution(
                preps, Collections.emptyMap(), Collections.emptyMap(), preps.size(), delta));
      }
    }
    return out;
  }

  private static List<NumericSolution> solvePreferBgpAsPath(
      List<PathCandidate> targets, List<PathCandidate> others) {
    if (others.isEmpty()) {
      return Collections.emptyList();
    }
    long minTargetLp = Long.MAX_VALUE;
    for (PathCandidate t : targets) {
      minTargetLp = Math.min(minTargetLp, t.getBaseLocalPref());
    }
    for (PathCandidate o : others) {
      if (o.getBaseLocalPref() > minTargetLp) {
        return Collections.emptyList();
      }
    }

    long minTargetLen = 0L;
    long maxTargetLen = 0L;
    for (PathCandidate t : targets) {
      long lo = t.isTunablePrepend() ? t.getUnprependedAsPathLen() : t.getBaseAsPathLen();
      long hi =
          t.isTunablePrepend()
              ? t.getUnprependedAsPathLen() + DEFAULT_MAX_PREPEND
              : t.getBaseAsPathLen();
      minTargetLen = Math.max(minTargetLen, lo);
      maxTargetLen = Math.max(maxTargetLen, hi);
    }

    List<NumericSolution> out = new ArrayList<>();
    for (long cap = minTargetLen; cap <= maxTargetLen; cap++) {
      Map<String, Integer> preps = new LinkedHashMap<>();
      long delta = 0L;
      boolean feasible = true;
      for (PathCandidate t : targets) {
        if (t.getBaseAsPathLen() > cap) {
          long neededLong = cap - t.getUnprependedAsPathLen();
          if (!t.isTunablePrepend() || neededLong < 0L || neededLong > DEFAULT_MAX_PREPEND) {
            feasible = false;
            break;
          }
          int needed = (int) neededLong;
          preps.put(t.getId(), needed);
          delta += Math.abs(needed - t.getCurrentPrepend());
        }
      }
      if (!feasible) {
        continue;
      }
      for (PathCandidate o : others) {
        if (o.getBaseLocalPref() == minTargetLp && o.getBaseAsPathLen() <= cap) {
          long neededLong = cap + 1L - o.getUnprependedAsPathLen();
          if (!o.isTunablePrepend() || neededLong < 0L || neededLong > DEFAULT_MAX_PREPEND) {
            feasible = false;
            break;
          }
          int needed = (int) neededLong;
          preps.put(o.getId(), needed);
          delta += Math.abs(needed - o.getCurrentPrepend());
        }
      }
      if (feasible) {
        out.add(
            new NumericSolution(
                preps, Collections.emptyMap(), Collections.emptyMap(), preps.size(), delta));
      }
    }
    return out;
  }

  private static List<NumericSolution> solvePreferBgpLocalPref(
      List<PathCandidate> targets, List<PathCandidate> others) {
    if (others.isEmpty()) {
      return Collections.emptyList();
    }
    long maxOtherLp = Long.MIN_VALUE;
    long minTargetLp = Long.MAX_VALUE;
    for (PathCandidate o : others) {
      maxOtherLp = Math.max(maxOtherLp, o.getBaseLocalPref());
    }
    for (PathCandidate t : targets) {
      minTargetLp = Math.min(minTargetLp, t.getBaseLocalPref());
    }
    if (minTargetLp > maxOtherLp) {
      return Collections.singletonList(
          new NumericSolution(
              Collections.emptyMap(), Collections.emptyMap(), Collections.emptyMap(), 0, 0L));
    }

    List<NumericSolution> out = new ArrayList<>();
    // Family 1: raise target localPref above maxOtherLp (e.g., maxOtherLp + 50, capped nicely).
    long raisedLp = Math.max(maxOtherLp + 10L, 150L);
    Map<String, Long> raiseMap = new LinkedHashMap<>();
    long raiseDelta = 0L;
    boolean raiseOk = true;
    for (PathCandidate t : targets) {
      if (t.getBaseLocalPref() <= maxOtherLp) {
        if (!t.isTunableLocalPref()) {
          raiseOk = false;
          break;
        }
        raiseMap.put(t.getId(), raisedLp);
        raiseDelta += Math.abs(raisedLp - t.getBaseLocalPref());
      }
    }
    if (raiseOk && !raiseMap.isEmpty()) {
      out.add(
          new NumericSolution(
              Collections.emptyMap(),
              raiseMap,
              Collections.emptyMap(),
              raiseMap.size(),
              raiseDelta));
    }

    // Family 2: lower non-target localPref below minTargetLp (if minTargetLp > 10).
    if (minTargetLp > 10L) {
      long loweredLp = Math.max(10L, minTargetLp - 10L);
      Map<String, Long> lowerMap = new LinkedHashMap<>();
      long lowerDelta = 0L;
      boolean lowerOk = true;
      for (PathCandidate o : others) {
        if (o.getBaseLocalPref() >= minTargetLp) {
          if (!o.isTunableLocalPref()) {
            lowerOk = false;
            break;
          }
          lowerMap.put(o.getId(), loweredLp);
          lowerDelta += Math.abs(o.getBaseLocalPref() - loweredLp);
        }
      }
      if (lowerOk && !lowerMap.isEmpty()) {
        out.add(
            new NumericSolution(
                Collections.emptyMap(),
                lowerMap,
                Collections.emptyMap(),
                lowerMap.size(),
                lowerDelta));
      }
    }
    return out;
  }

  private static List<NumericSolution> solveExactBgpAsPath(
      List<PathCandidate> targets, long exactLen) {
    Map<String, Integer> preps = new LinkedHashMap<>();
    long delta = 0L;
    for (PathCandidate t : targets) {
      BigInteger neededBig =
          BigInteger.valueOf(exactLen).subtract(BigInteger.valueOf(t.getUnprependedAsPathLen()));
      if (neededBig.signum() < 0
          || neededBig.compareTo(BigInteger.valueOf(DEFAULT_MAX_PREPEND)) > 0) {
        return Collections.emptyList();
      }
      int needed = neededBig.intValue();
      if (needed != t.getCurrentPrepend()) {
        if (!t.isTunablePrepend()) {
          return Collections.emptyList();
        }
        preps.put(t.getId(), needed);
        delta += Math.abs(needed - t.getCurrentPrepend());
      }
    }
    return Collections.singletonList(
        new NumericSolution(
            preps, Collections.emptyMap(), Collections.emptyMap(), preps.size(), delta));
  }

  private static List<NumericSolution> solveEqualizeIgpCost(
      List<PathCandidate> targets, List<PathCandidate> others) {
    Set<Long> candidateTotals = new TreeSet<>();
    long minPossible = 1L;
    long maxPossible = Long.MAX_VALUE;
    for (PathCandidate t : targets) {
      long lo = t.isTunableIgpCost() ? t.getPeerIgpMetric() + 1L : t.getTotalIgpCost();
      long hi = t.isTunableIgpCost() ? t.getPeerIgpMetric() + MAX_IGP_COST : t.getTotalIgpCost();
      minPossible = Math.max(minPossible, lo);
      maxPossible = Math.min(maxPossible, hi);
      candidateTotals.add(t.getTotalIgpCost());
    }
    for (PathCandidate o : others) {
      if (o.getTotalIgpCost() > 1L) {
        candidateTotals.add(o.getTotalIgpCost() - 1L);
      }
    }
    candidateTotals.add(minPossible);
    if (minPossible > maxPossible) {
      return Collections.emptyList();
    }

    List<NumericSolution> out = new ArrayList<>();
    for (long total : candidateTotals) {
      if (total < minPossible || total > maxPossible) {
        continue;
      }
      Map<String, Long> costs = new LinkedHashMap<>();
      long delta = 0L;
      boolean feasible = true;
      for (PathCandidate t : targets) {
        long neededLocal = total - t.getPeerIgpMetric();
        if (neededLocal != t.getBaseIgpLocalCost()) {
          if (!t.isTunableIgpCost() || neededLocal < 1L || neededLocal > MAX_IGP_COST) {
            feasible = false;
            break;
          }
          costs.put(t.getId(), neededLocal);
          delta += Math.abs(neededLocal - t.getBaseIgpLocalCost());
        }
      }
      if (!feasible) {
        continue;
      }
      for (PathCandidate o : others) {
        if (o.getTotalIgpCost() <= total) {
          long neededLocal = total + 1L - o.getPeerIgpMetric();
          if (!o.isTunableIgpCost() || neededLocal < 1L || neededLocal > MAX_IGP_COST) {
            feasible = false;
            break;
          }
          costs.put(o.getId(), neededLocal);
          delta += Math.abs(neededLocal - o.getBaseIgpLocalCost());
        }
      }
      if (feasible) {
        out.add(
            new NumericSolution(
                Collections.emptyMap(), Collections.emptyMap(), costs, costs.size(), delta));
      }
    }
    return out;
  }

  private static List<NumericSolution> solvePreferIgpCost(
      List<PathCandidate> targets, List<PathCandidate> others) {
    if (others.isEmpty()) {
      return Collections.emptyList();
    }
    Set<Long> candidateCaps = new TreeSet<>();
    for (PathCandidate t : targets) {
      candidateCaps.add(t.getTotalIgpCost());
      if (t.isTunableIgpCost()) {
        candidateCaps.add(t.getPeerIgpMetric() + 1L);
      }
    }
    for (PathCandidate o : others) {
      if (o.getTotalIgpCost() > 1L) {
        candidateCaps.add(o.getTotalIgpCost() - 1L);
      }
    }

    List<NumericSolution> out = new ArrayList<>();
    for (long cap : candidateCaps) {
      Map<String, Long> costs = new LinkedHashMap<>();
      long delta = 0L;
      boolean feasible = true;
      for (PathCandidate t : targets) {
        if (t.getTotalIgpCost() > cap) {
          long neededLocal = cap - t.getPeerIgpMetric();
          if (!t.isTunableIgpCost() || neededLocal < 1L || neededLocal > MAX_IGP_COST) {
            feasible = false;
            break;
          }
          costs.put(t.getId(), neededLocal);
          delta += Math.abs(neededLocal - t.getBaseIgpLocalCost());
        }
      }
      if (!feasible) {
        continue;
      }
      for (PathCandidate o : others) {
        if (o.getTotalIgpCost() <= cap) {
          long neededLocal = cap + 1L - o.getPeerIgpMetric();
          if (!o.isTunableIgpCost() || neededLocal < 1L || neededLocal > MAX_IGP_COST) {
            feasible = false;
            break;
          }
          costs.put(o.getId(), neededLocal);
          delta += Math.abs(neededLocal - o.getBaseIgpLocalCost());
        }
      }
      if (feasible) {
        out.add(
            new NumericSolution(
                Collections.emptyMap(), Collections.emptyMap(), costs, costs.size(), delta));
      }
    }
    return out;
  }

  /** Retains distinct minimum-knob-count families, breaking ties within each knob set by delta. */
  private static List<NumericSolution> filterMinimumChangeFamilies(List<NumericSolution> raw) {
    if (raw.isEmpty()) {
      return Collections.emptyList();
    }
    int minKnobs = Integer.MAX_VALUE;
    for (NumericSolution s : raw) {
      minKnobs = Math.min(minKnobs, s.getChangedKnobs());
    }
    Map<String, NumericSolution> bestPerFamily = new LinkedHashMap<>();
    for (NumericSolution s : raw) {
      if (s.getChangedKnobs() != minKnobs) {
        continue;
      }
      Set<String> familyKeys = new TreeSet<>();
      familyKeys.addAll(s.getPrependCounts().keySet());
      familyKeys.addAll(s.getLocalPrefs().keySet());
      familyKeys.addAll(s.getIgpLocalCosts().keySet());
      String key = familyKeys.toString();
      NumericSolution prev = bestPerFamily.get(key);
      if (prev == null || s.getTotalDelta() < prev.getTotalDelta()) {
        bestPerFamily.put(key, s);
      }
    }
    List<NumericSolution> result = new ArrayList<>(bestPerFamily.values());
    result.sort(
        Comparator.comparingInt(NumericSolution::getChangedKnobs)
            .thenComparingLong(NumericSolution::getTotalDelta));
    return result;
  }

  private static final class DiffEdge {
    final int from;
    final int to;
    @Nonnull final BigInteger weight;

    DiffEdge(int from, int to, BigInteger weight) {
      this.from = from;
      this.to = to;
      this.weight = weight;
    }
  }

  private static final class Disequality {
    final int lhsId;
    final int rhsId;
    @Nonnull final BigInteger offset;

    Disequality(int lhsId, int rhsId, BigInteger offset) {
      this.lhsId = lhsId;
      this.rhsId = rhsId;
      this.offset = offset;
    }
  }

  /**
   * Checks via exact {@link BigInteger} Bellman-Ford over difference constraints whether a
   * conjunction of linear numeric {@link SymbolicConstraint}s (including {@code RELATIVE_REF}
   * cross-path inequalities and transitively pinned {@code NE} disequalities) is jointly
   * satisfiable over integers.
   */
  public static boolean areNumericConstraintsSatisfiable(
      @Nonnull Collection<SymbolicConstraint> constraints) {
    requireNonNull(constraints, "constraints");
    Map<String, Integer> varIds = new HashMap<>();
    List<DiffEdge> edges = new ArrayList<>();
    List<Disequality> disequalities = new ArrayList<>();

    for (SymbolicConstraint c : constraints) {
      ConstraintValue.Kind rhsKind = c.getRhs().getKind();
      if (rhsKind != ConstraintValue.Kind.LONG && rhsKind != ConstraintValue.Kind.RELATIVE_REF) {
        continue;
      }
      ObservationPoint lhs = c.getLhs();
      for (Prefix member : lhs.getTarget().getMembers()) {
        int lhsId = getVarId(varIds, lhs, member);
        int rhsId;
        BigInteger offset;
        if (rhsKind == ConstraintValue.Kind.LONG) {
          rhsId = 0;
          offset = BigInteger.valueOf(c.getRhs().getLongValue());
        } else {
          ObservationPoint ref = c.getRhs().getRefPoint();
          Prefix refPfx =
              ref.getTarget().contains(member) ? member : ref.getTarget().getRepresentative();
          rhsId = getVarId(varIds, ref, refPfx);
          offset = BigInteger.valueOf(c.getRhs().getOffset());
        }
        switch (c.getOp()) {
          case EQ:
            edges.add(new DiffEdge(rhsId, lhsId, offset));
            edges.add(new DiffEdge(lhsId, rhsId, offset.negate()));
            break;
          case LE:
            edges.add(new DiffEdge(rhsId, lhsId, offset));
            break;
          case LT:
            edges.add(new DiffEdge(rhsId, lhsId, offset.subtract(BigInteger.ONE)));
            break;
          case GE:
            edges.add(new DiffEdge(lhsId, rhsId, offset.negate()));
            break;
          case GT:
            edges.add(new DiffEdge(lhsId, rhsId, offset.add(BigInteger.ONE).negate()));
            break;
          case NE:
            if (lhsId == rhsId && offset.signum() == 0) {
              return false;
            }
            disequalities.add(new Disequality(lhsId, rhsId, offset));
            break;
          default:
            break;
        }
      }
    }

    if (edges.isEmpty()) {
      return true;
    }

    int n = varIds.size() + 1;
    // 1. Check for negative cycles from virtual super-source (all distances initialized to 0).
    BigInteger[] globalDist = new BigInteger[n];
    for (int i = 0; i < n; i++) {
      globalDist[i] = BigInteger.ZERO;
    }
    if (!runBellmanFord(n, edges, globalDist)) {
      return false;
    }

    // 2. Group NE constraints by canonical difference pair (a, b) representing (x_b - x_a != val),
    // and reject whenever the closed integer interval [lo, hi] for (x_b - x_a) is entirely covered
    // by excluded offsets (including forced equality lo == hi == val).
    Map<String, Set<BigInteger>> excludedByPair = new LinkedHashMap<>();
    for (Disequality ne : disequalities) {
      int a = ne.rhsId;
      int b = ne.lhsId;
      BigInteger val = ne.offset;
      if (b < a) {
        int tmp = a;
        a = b;
        b = tmp;
        val = val.negate();
      }
      excludedByPair.computeIfAbsent(a + "|" + b, k -> new LinkedHashSet<>()).add(val);
    }
    for (Map.Entry<String, Set<BigInteger>> entry : excludedByPair.entrySet()) {
      String[] parts = entry.getKey().split("\\|", 2);
      int a = Integer.parseInt(parts[0]);
      int b = Integer.parseInt(parts[1]);
      BigInteger upper = shortestPath(n, edges, a, b);
      if (upper == null) {
        continue;
      }
      BigInteger revUpper = shortestPath(n, edges, b, a);
      if (revUpper == null) {
        continue;
      }
      BigInteger lo = revUpper.negate();
      BigInteger hi = upper;
      Set<BigInteger> excl = entry.getValue();
      BigInteger span = hi.subtract(lo);
      if (span.signum() >= 0 && span.compareTo(BigInteger.valueOf(excl.size())) < 0) {
        boolean allExcluded = true;
        for (BigInteger cur = lo; cur.compareTo(hi) <= 0; cur = cur.add(BigInteger.ONE)) {
          if (!excl.contains(cur)) {
            allExcluded = false;
            break;
          }
        }
        if (allExcluded) {
          return false;
        }
      }
    }
    return true;
  }

  private static boolean runBellmanFord(int n, List<DiffEdge> edges, BigInteger[] dist) {
    for (int i = 0; i < n; i++) {
      boolean updated = false;
      for (DiffEdge edge : edges) {
        if (dist[edge.from] == null) {
          continue;
        }
        BigInteger cand = dist[edge.from].add(edge.weight);
        if (dist[edge.to] == null || cand.compareTo(dist[edge.to]) < 0) {
          if (i == n - 1) {
            return false;
          }
          dist[edge.to] = cand;
          updated = true;
        }
      }
      if (!updated) {
        break;
      }
    }
    return true;
  }

  @Nullable
  private static BigInteger shortestPath(int n, List<DiffEdge> edges, int src, int dst) {
    BigInteger[] dist = new BigInteger[n];
    dist[src] = BigInteger.ZERO;
    if (!runBellmanFord(n, edges, dist)) {
      return null;
    }
    return dist[dst];
  }

  private static int getVarId(Map<String, Integer> varIds, ObservationPoint pt, Prefix prefix) {
    String key =
        pt.getVrf()
            + "|"
            + pt.getDevice()
            + "|"
            + pt.getStage()
            + "|"
            + prefix
            + "|"
            + pt.getField();
    return varIds.computeIfAbsent(key, k -> varIds.size() + 1);
  }
}
