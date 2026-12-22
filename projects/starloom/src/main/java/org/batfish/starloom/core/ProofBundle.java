package org.batfish.starloom.core;

import static java.util.Objects.requireNonNull;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableSortedMap;
import com.google.common.collect.ImmutableSortedSet;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Collection;
import java.util.Collections;
import java.util.Deque;
import java.util.HashMap;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.SortedMap;
import java.util.SortedSet;
import java.util.TreeMap;
import java.util.TreeSet;
import javax.annotation.Nonnull;
import org.batfish.datamodel.Prefix;
import org.batfish.starloom.core.LocalDeviceView.ForwardingAdjacency;
import org.batfish.starloom.core.ObservationRef.Field;
import org.batfish.starloom.core.SymbolicExpr.AffineConstraint;
import org.batfish.starloom.core.SymbolicExpr.Op;
import org.batfish.starloom.core.SymbolicExpr.Value;
import org.batfish.starloom.core.TransferRouteDiff.CostTuple;

/**
 * Coordinator-owned candidate plan DAG combining encapsulated {@link LocalOption}s via {@code
 * dependencyRefs} without leaking remote internal diffs back into device handlers.
 *
 * <p>Provides four explicit, independent zero-SMT verification checks:
 *
 * <ol>
 *   <li><b>Dependency Acyclicity &amp; Resolution</b> (explicitly rejects cyclic {@code
 *       dependencyRefs} and missing references);
 *   <li><b>Support &amp; Shared-Parameter Compatibility</b> ({@link
 *       TransferRouteDiff#mergeAndNormalize});
 *   <li><b>Scoped Input Dependency Integrity</b> (rejects self-proofs, sibling leaks, unprovided
 *       provider claims, and invalidated zero-edit assumptions);
 *   <li><b>Independent FIB Loop-Freedom Certification</b> (computes a strictly descending ranking
 *       function {@code rank(R, P) > rank(N, P)} over resolved {@link ForwardingAdjacency} edges).
 * </ol>
 */
public final class ProofBundle {

  /** Outcome of running {@link ProofBundle} certification checks. */
  public static final class CertificationResult {
    private final boolean _certified;
    @Nonnull private final ImmutableList<String> _errors;
    @Nonnull private final ImmutableSortedMap<String, Integer> _fibRanks;

    CertificationResult(
        boolean certified, List<String> errors, Map<String, Integer> fibRanks) {
      _certified = certified;
      _errors = ImmutableList.copyOf(errors);
      _fibRanks = ImmutableSortedMap.copyOf(fibRanks);
    }

    public boolean isCertified() {
      return _certified;
    }

    @Nonnull
    public List<String> getErrors() {
      return _errors;
    }

    /** Descending topological FIB rank per {@code device} when FIB loop-freedom is certified. */
    @Nonnull
    public SortedMap<String, Integer> getFibRanks() {
      return _fibRanks;
    }
  }

  @Nonnull private final ImmutableSortedMap<String, LocalOption> _optionsById;
  @Nonnull private final ImmutableSortedSet<String> _rootOptionIds;

  public ProofBundle(
      @Nonnull Map<String, LocalOption> optionsById, @Nonnull Collection<String> rootOptionIds) {
    _optionsById = ImmutableSortedMap.copyOf(requireNonNull(optionsById, "optionsById"));
    _rootOptionIds = ImmutableSortedSet.copyOf(requireNonNull(rootOptionIds, "rootOptionIds"));
  }

  @Nonnull
  public SortedMap<String, LocalOption> getOptionsById() {
    return _optionsById;
  }

  @Nonnull
  public SortedSet<String> getRootOptionIds() {
    return _rootOptionIds;
  }

  /** Collects all reachable {@link LocalOption}s from {@link #getRootOptionIds()}. */
  @Nonnull
  public List<LocalOption> collectReachableOptions() {
    List<LocalOption> out = new ArrayList<>();
    Set<String> visited = new LinkedHashSet<>();
    Deque<String> queue = new ArrayDeque<>(_rootOptionIds);
    while (!queue.isEmpty()) {
      String id = queue.poll();
      if (!visited.add(id)) {
        continue;
      }
      LocalOption opt = _optionsById.get(id);
      if (opt == null) {
        continue;
      }
      out.add(opt);
      queue.addAll(opt.getDependencyRefs());
    }
    return out;
  }

  /** Derives all normalized {@link TransferRouteDiff}s across reachable options. */
  @Nonnull
  public SortedSet<TransferRouteDiff> collectAllDiffs() {
    Set<TransferRouteDiff> all = new TreeSet<>();
    for (LocalOption opt : collectReachableOptions()) {
      all.addAll(opt.getLocalDiffs());
    }
    TransferRouteDiff.MergeResult merged = TransferRouteDiff.mergeAndNormalize(all);
    return ImmutableSortedSet.copyOf(merged.isCompatible() ? merged.getNormalizedDiffs() : all);
  }

  /** Computes the monotonic lower-bound cost directly from the bundle's reachable diffs. */
  @Nonnull
  public CostTuple computeCost() {
    return TransferRouteDiff.computeCost(collectAllDiffs());
  }

  /**
   * Validates dependency acyclicity, missing refs, support/parameter compatibility, cross-option
   * PRESENT invalidations, and strictly scoped provider discharge (preventing self-proofs and
   * unrelated sibling leaks).
   */
  @Nonnull
  public List<String> validateBundleIntegrity() {
    List<String> errors = new ArrayList<>();
    List<LocalOption> reachable = collectReachableOptions();

    // 1. Verify all dependency references resolve AND dependency graph is strictly acyclic!
    for (String rootId : _rootOptionIds) {
      if (!_optionsById.containsKey(rootId)) {
        errors.add("Missing root optionId: " + rootId);
      }
    }
    for (LocalOption opt : reachable) {
      for (String dep : opt.getDependencyRefs()) {
        if (!_optionsById.containsKey(dep)) {
          errors.add("Option " + opt.getOptionId() + " references missing dependency " + dep);
        }
      }
    }
    Map<String, Integer> color = new HashMap<>(); // 0=unvisited, 1=visiting, 2=done
    for (String rootId : _rootOptionIds) {
      detectDependencyCycle(rootId, color, errors);
    }

    // 2. Verify TransferRouteDiff support & shared-parameter compatibility.
    List<TransferRouteDiff> rawDiffs = new ArrayList<>();
    for (LocalOption opt : reachable) {
      rawDiffs.addAll(opt.getLocalDiffs());
    }
    errors.addAll(TransferRouteDiff.checkCompatibility(rawDiffs));

    // 3. Check global PRESENT claim consistency across the bundle (catching invalidated zero-edits).
    Map<String, Boolean> globalClaimedPresence = new LinkedHashMap<>();
    for (LocalOption opt : reachable) {
      for (AffineConstraint c : opt.getOutputClaims()) {
        if (c.getLhs().getField() == Field.PRESENT
            && c.getRhs().getKind() == Value.Kind.BOOLEAN
            && c.getRhs().getBoolValue() != null) {
          boolean val = (c.getOp() == Op.EQ) == c.getRhs().getBoolValue();
          String coord = c.getLhs().routeCoordinateKey();
          Boolean prev = globalClaimedPresence.putIfAbsent(coord, val);
          if (prev != null && prev != val) {
            errors.add("Conflicting PRESENT claims on " + coord + ": " + prev + " vs " + val);
          }
        }
      }
    }

    // 4. Scoped discharge per option: check against global invalidations AND strictly scoped
    //    upstream providers (excluding `opt` itself and excluding unrelated sibling options!).
    for (LocalOption opt : reachable) {
      List<LocalOption> strictProviders = collectStrictProviders(opt);
      DifferenceSolver providerSolver = new DifferenceSolver();
      List<AffineConstraint> providerClaims = new ArrayList<>();
      Map<String, Boolean> providerPresence = new LinkedHashMap<>();
      for (LocalOption prov : strictProviders) {
        for (AffineConstraint c : prov.getOutputClaims()) {
          providerClaims.add(c);
          providerSolver.addConstraint(c);
          if (c.getLhs().getField() == Field.PRESENT
              && c.getRhs().getKind() == Value.Kind.BOOLEAN
              && c.getRhs().getBoolValue() != null) {
            boolean val = (c.getOp() == Op.EQ) == c.getRhs().getBoolValue();
            providerPresence.put(c.getLhs().routeCoordinateKey(), val);
          }
        }
      }

      for (AffineConstraint assume : opt.getInputAssumptions()) {
        if (assume.getLhs().getField() == Field.PRESENT
            && assume.getRhs().getKind() == Value.Kind.BOOLEAN
            && assume.getRhs().getBoolValue() != null
            && (assume.getOp() == Op.EQ || assume.getOp() == Op.NE)) {
          boolean want = (assume.getOp() == Op.EQ) == assume.getRhs().getBoolValue();
          String coord = assume.getLhs().routeCoordinateKey();
          Boolean globalClaim = globalClaimedPresence.get(coord);
          if (globalClaim != null && globalClaim != want) {
            errors.add(
                "Input assumption invalidated on option "
                    + opt.getOptionId()
                    + " (zeroEdit="
                    + opt.isZeroEdit()
                    + "): assumed "
                    + assume
                    + " but upstream claim sets PRESENT=="
                    + globalClaim);
          }
          if (opt.getOwner().equals(assume.getLhs().getOwner())) {
            errors.add(
                "Self-assumption disallowed on option " + opt.getOptionId() + ": " + assume);
          }
        } else if (assume.getLhs().getField().getValueType() == ObservationRef.ValueType.LONG) {
          if (opt.getOwner().equals(assume.getLhs().getOwner())
              && (assume.getRhs().getKind() != Value.Kind.RELATIVE_REF
                  || opt.getOwner().equals(assume.getRhs().getRefObs().getOwner()))) {
            errors.add(
                "Self-assumption disallowed on option " + opt.getOptionId() + ": " + assume);
          } else if (!providerClaims.isEmpty() && referencesAnyClaimedVar(assume, providerClaims)) {
            if (!providerSolver.positivelyEntails(assume)) {
              errors.add(
                  "Scoped provider claims do not positively entail numeric assumption "
                      + assume
                      + " on option "
                      + opt.getOptionId());
            }
          }
        }
      }
    }

    return errors;
  }

  /**
   * Strictly closed proof validation: in addition to {@link #validateBundleIntegrity()}, requires
   * EVERY Boolean, numeric, and community assumption on every option to be positively discharged
   * by its strict upstream providers (rejects any unprovided assumption!).
   */
  @Nonnull
  public List<String> validateClosedProof() {
    List<String> errors = new ArrayList<>(validateBundleIntegrity());
    for (LocalOption opt : collectReachableOptions()) {
      List<LocalOption> strictProviders = collectStrictProviders(opt);
      DifferenceSolver providerSolver = new DifferenceSolver();
      Map<String, Boolean> providerBool = new LinkedHashMap<>();
      Set<String> providerExact = new TreeSet<>();
      for (LocalOption prov : strictProviders) {
        for (AffineConstraint c : prov.getOutputClaims()) {
          providerExact.add(c.canonicalKey());
          if (c.getLhs().getField().getValueType() == ObservationRef.ValueType.LONG) {
            providerSolver.addConstraint(c);
          } else if (c.getLhs().getField().getValueType() == ObservationRef.ValueType.BOOLEAN
              && c.getRhs().getKind() == Value.Kind.BOOLEAN
              && c.getRhs().getBoolValue() != null
              && (c.getOp() == Op.EQ || c.getOp() == Op.NE)) {
            providerBool.put(
                c.getLhs().canonicalKey(), (c.getOp() == Op.EQ) == c.getRhs().getBoolValue());
          }
        }
      }
      for (AffineConstraint assume : opt.getInputAssumptions()) {
        ObservationRef.ValueType vt = assume.getLhs().getField().getValueType();
        if (vt == ObservationRef.ValueType.BOOLEAN) {
          if (assume.getRhs().getKind() != Value.Kind.BOOLEAN
              || assume.getRhs().getBoolValue() == null
              || (assume.getOp() != Op.EQ && assume.getOp() != Op.NE)) {
            errors.add("Unsupported Boolean assumption on " + opt.getOptionId() + ": " + assume);
            continue;
          }
          boolean want = (assume.getOp() == Op.EQ) == assume.getRhs().getBoolValue();
          Boolean got = providerBool.get(assume.getLhs().canonicalKey());
          if (got == null || got != want) {
            errors.add("Unprovided Boolean assumption on " + opt.getOptionId() + ": " + assume);
          }
        } else if (vt == ObservationRef.ValueType.LONG) {
          if (!providerSolver.positivelyEntails(assume)) {
            errors.add("Unprovided numeric assumption on " + opt.getOptionId() + ": " + assume);
          }
        } else if (!providerExact.contains(assume.canonicalKey())) {
          errors.add("Unprovided assumption on " + opt.getOptionId() + ": " + assume);
        }
      }
    }
    return errors;
  }

  private void detectDependencyCycle(String id, Map<String, Integer> color, List<String> errors) {
    Integer state = color.getOrDefault(id, 0);
    if (state == 2) {
      return;
    }
    if (state == 1) {
      errors.add("Cyclic dependencyRefs detected involving option " + id);
      return;
    }
    color.put(id, 1);
    LocalOption opt = _optionsById.get(id);
    if (opt != null) {
      for (String dep : opt.getDependencyRefs()) {
        detectDependencyCycle(dep, color, errors);
      }
    }
    color.put(id, 2);
  }

  private List<LocalOption> collectStrictProviders(LocalOption consumer) {
    List<LocalOption> out = new ArrayList<>();
    Set<String> visited = new LinkedHashSet<>();
    visited.add(consumer.getOptionId()); // Exclude self to prevent self-proof!
    Deque<String> q = new ArrayDeque<>(consumer.getDependencyRefs());
    while (!q.isEmpty()) {
      String id = q.poll();
      if (!visited.add(id)) {
        continue;
      }
      LocalOption opt = _optionsById.get(id);
      if (opt == null) {
        continue;
      }
      out.add(opt);
      q.addAll(opt.getDependencyRefs());
    }
    return out;
  }

  /**
   * Independently certifies that the resolved FIB forwarding graph for {@code prefix} is strictly
   * acyclic by computing a descending ranking function {@code rank(R) > rank(N)} for every
   * forwarded edge {@code R -> N}.
   */
  @Nonnull
  public static CertificationResult certifyFibAcyclic(
      @Nonnull Prefix prefix,
      @Nonnull Map<String, Set<ForwardingAdjacency>> fibByDevice,
      @Nonnull Set<String> acceptedDevices) {
    requireNonNull(prefix, "prefix");
    requireNonNull(fibByDevice, "fibByDevice");
    requireNonNull(acceptedDevices, "acceptedDevices");

    Set<String> allNodes = new TreeSet<>(fibByDevice.keySet());
    allNodes.addAll(acceptedDevices);
    Map<String, Set<String>> outEdges = new TreeMap<>();
    Map<String, Integer> outDegree = new TreeMap<>();
    Map<String, Set<String>> revEdges = new TreeMap<>();

    for (String dev : allNodes) {
      outEdges.put(dev, new TreeSet<>());
      revEdges.put(dev, new TreeSet<>());
    }
    for (Map.Entry<String, Set<ForwardingAdjacency>> e : fibByDevice.entrySet()) {
      String src = e.getKey();
      for (ForwardingAdjacency adj : e.getValue()) {
        String dst = adj.getNextHopDevice();
        if (dst == null) {
          continue;
        }
        allNodes.add(dst);
        outEdges.computeIfAbsent(src, k -> new TreeSet<>()).add(dst);
        outEdges.computeIfAbsent(dst, k -> new TreeSet<>());
        revEdges.computeIfAbsent(dst, k -> new TreeSet<>()).add(src);
        revEdges.computeIfAbsent(src, k -> new TreeSet<>());
      }
    }
    for (String dev : allNodes) {
      outDegree.put(dev, outEdges.getOrDefault(dev, Collections.emptySet()).size());
    }

    Deque<String> sinks = new ArrayDeque<>();
    Map<String, Integer> rank = new TreeMap<>();
    for (String dev : allNodes) {
      if (outDegree.get(dev) == 0) {
        sinks.add(dev);
        rank.put(dev, 0);
      }
    }
    int visited = 0;
    while (!sinks.isEmpty()) {
      String dst = sinks.poll();
      visited++;
      int dstRank = rank.get(dst);
      for (String src : revEdges.getOrDefault(dst, Collections.emptySet())) {
        rank.merge(src, dstRank + 1, Math::max);
        int rem = outDegree.get(src) - 1;
        outDegree.put(src, rem);
        if (rem == 0) {
          sinks.add(src);
        }
      }
    }

    if (visited < allNodes.size()) {
      List<String> cycleNodes = new ArrayList<>();
      for (String dev : allNodes) {
        if (outDegree.get(dev) > 0) {
          cycleNodes.add(dev);
        }
      }
      return new CertificationResult(
          false,
          ImmutableList.of(
              "FIB forwarding cycle detected for " + prefix + " among devices: " + cycleNodes),
          Collections.emptyMap());
    }
    return new CertificationResult(true, ImmutableList.of(), rank);
  }

  /** Computes the true deduplicated ECMP next-hop count from resolved {@link ForwardingAdjacency}s. */
  public static int deduplicatedFibNextHopCount(
      @Nonnull Collection<ForwardingAdjacency> adjacencies) {
    return ImmutableSortedSet.copyOf(requireNonNull(adjacencies, "adjacencies")).size();
  }

  /**
   * Evaluates sequential route-map path conditions ({@code guard_i ∧ ∧_{j<i} ¬guard_j}) for
   * community membership, catching when an upstream community addition hits an earlier deny clause.
   */
  public static boolean matchesSequentialClause(
      int targetClauseIndex,
      @Nonnull List<Set<org.batfish.datamodel.bgp.community.StandardCommunity>> clauseRequiredComms,
      @Nonnull Set<org.batfish.datamodel.bgp.community.StandardCommunity> routeComms) {
    for (int i = 0; i < clauseRequiredComms.size(); i++) {
      boolean matched = routeComms.containsAll(clauseRequiredComms.get(i));
      if (i < targetClauseIndex && matched) {
        return false;
      }
      if (i == targetClauseIndex) {
        return matched;
      }
    }
    return false;
  }

  private static boolean referencesAnyClaimedVar(
      AffineConstraint assume, List<AffineConstraint> claims) {
    Set<String> claimedVars = new LinkedHashSet<>();
    for (AffineConstraint c : claims) {
      claimedVars.add(c.getLhs().canonicalKey());
      if (c.getRhs().getKind() == Value.Kind.RELATIVE_REF && c.getRhs().getRefObs() != null) {
        claimedVars.add(c.getRhs().getRefObs().canonicalKey());
      }
    }
    if (claimedVars.contains(assume.getLhs().canonicalKey())) {
      return true;
    }
    return assume.getRhs().getKind() == Value.Kind.RELATIVE_REF
        && assume.getRhs().getRefObs() != null
        && claimedVars.contains(assume.getRhs().getRefObs().canonicalKey());
  }
}
