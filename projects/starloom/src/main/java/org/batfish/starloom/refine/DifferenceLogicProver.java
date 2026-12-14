package org.batfish.starloom.refine;

import java.math.BigInteger;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Collections;
import java.util.Deque;
import java.util.HashSet;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.TreeMap;
import java.util.TreeSet;
import javax.annotation.Nonnull;
import javax.annotation.Nullable;
import org.batfish.datamodel.Prefix;
import org.batfish.datamodel.bgp.community.StandardCommunity;
import org.batfish.starloom.model.DeviceContract;
import org.batfish.starloom.model.SymbolicConstraint;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintOp;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintValue;
import org.batfish.starloom.model.SymbolicConstraint.ObservationPoint;
import org.batfish.starloom.model.SymbolicConstraint.ObservationStage;
import org.batfish.starloom.model.SymbolicConstraint.RouteField;
import org.batfish.starloom.reactive.ConstraintEvaluator;

/**
 * Pure-Java Pillar 3 formal verification and compositional discharge engine for Assume-Guarantee
 * {@link DeviceContract}s.
 *
 * <p>Implements a complete integer Difference Logic (QF_IDL) shortest-path decision procedure
 * ({@code v - u <= w} with constant zero anchor {@code __ZERO__}) alongside Kahn DAG acyclicity
 * verification, uniformly certifying:
 *
 * <ul>
 *   <li>Shared-ancestor symbolic affine equalities ({@code G_r1: r1 = r2 + 1 => A_r3: r2 = r1 - 1})
 *       for all symbolic {@code k} without constant over-pinning;
 *   <li>Arbitrary inequality transfer chains ({@code r1 <= r2 + 2 /\ r2 <= r0 + 1 => r1 <= r0 +
 *       3});
 *   <li>Multi-point bidirectional bound tightening on shared symbolic parameters;
 *   <li>Independent-root interval separation through the zero anchor;
 *   <li>Contradictory numeric guarantee detection via negative cycles; and
 *   <li>Strict per-consumer upstream slicing ({@code Pred*(R)}) preventing circular
 *       self-justification.
 * </ul>
 */
public final class DifferenceLogicProver {

  private DifferenceLogicProver() {}

  /**
   * Verifies every assumption and guarantee against {@code eval}, AND proves full compositional
   * logical entailment ({@code AND_{u in Pred*(R)} G_u => A_R}) via {@link
   * #verifyCompositionalDischarge(Map)}.
   */
  @Nonnull
  public static List<String> verifyContracts(
      @Nonnull Map<String, DeviceContract> contracts, @Nonnull ConstraintEvaluator eval) {
    List<String> errors = new ArrayList<>();
    for (DeviceContract c : contracts.values()) {
      for (SymbolicConstraint a : c.getAssumptions()) {
        if (!eval.evaluate(a)) {
          errors.add("Unwitnessed assumption on " + c.getContractKey() + ": " + a.canonicalKey());
        }
      }
      for (SymbolicConstraint g : c.getGuarantees()) {
        if (!eval.evaluate(g)) {
          errors.add("Unwitnessed guarantee on " + c.getContractKey() + ": " + g.canonicalKey());
        }
      }
    }
    errors.addAll(verifyCompositionalDischarge(contracts));
    return errors;
  }

  /**
   * Snapshot-independent compositional discharge prover verifying that strictly upstream guarantees
   * logically entail every downstream assumption ({@code AND_{u in Pred*(R)} G_u => A_R}) across
   * unary, community, and parameterized {@code RELATIVE_REF} constraints.
   */
  @Nonnull
  public static List<String> verifyCompositionalDischarge(
      @Nonnull Map<String, DeviceContract> contracts) {
    List<String> errors = new ArrayList<>();
    DifferenceGraph globalDiff = buildDifferenceGraph(contracts, Collections.emptySet());
    if (globalDiff.hasNegativeCycle) {
      errors.add("Inconsistent numeric guarantees detected (negative difference cycle)");
      return errors;
    }

    Map<String, Set<String>> reverseDeps = buildReverseContractDeps(contracts);
    for (DeviceContract c : contracts.values()) {
      if (c.getAssumptions().isEmpty()) {
        continue;
      }
      // Derive difference bounds strictly from non-descendant contracts (excluding c and any
      // contract transitively depending on c) so circular self-justification is impossible.
      Set<String> excluded = collectSelfAndDescendants(c.getContractKey(), reverseDeps);
      DifferenceGraph diff = buildDifferenceGraph(contracts, excluded);
      if (diff.hasNegativeCycle) {
        errors.add(
            "Inconsistent upstream numeric guarantees (negative difference cycle) for "
                + c.getContractKey());
        continue;
      }
      for (SymbolicConstraint a : c.getAssumptions()) {
        ObservationPoint lhs = a.getLhs();
        String lhsDev = lhs.getDevice();
        if (a.getRhs().getKind() != ConstraintValue.Kind.RELATIVE_REF) {
          if (!lhsDev.equals(c.getDevice()) || !lhs.getVrf().equals(c.getVrf())) {
            String nbrKey = DeviceContract.contractKey(lhsDev, lhs.getVrf());
            DeviceContract nbr = contracts.get(nbrKey);
            if (nbr == null || nbr.getGuarantees().isEmpty()) {
              errors.add(
                  "Missing compositional provider contract " + nbrKey + " for " + a.canonicalKey());
            } else if (!guaranteesEntailUnary(nbr, a, diff)) {
              errors.add(
                  "Provider "
                      + nbrKey
                      + " guarantees do not logically entail "
                      + a.canonicalKey());
            }
          }
          continue;
        }

        // RELATIVE_REF assumption: lhs op ref + offset.
        ObservationPoint ref = a.getRhs().getRefPoint();
        DeviceContract lhsNbr = null;
        if (!lhsDev.equals(c.getDevice()) || !lhs.getVrf().equals(c.getVrf())) {
          String nbrKey = DeviceContract.contractKey(lhsDev, lhs.getVrf());
          lhsNbr = contracts.get(nbrKey);
          if (lhsNbr == null || lhsNbr.getGuarantees().isEmpty()) {
            errors.add(
                "Missing compositional provider contract " + nbrKey + " for " + a.canonicalKey());
            continue;
          }
        }
        DeviceContract refNbr = null;
        if (ref != null
            && (!ref.getDevice().equals(c.getDevice()) || !ref.getVrf().equals(c.getVrf()))) {
          String refKey = DeviceContract.contractKey(ref.getDevice(), ref.getVrf());
          refNbr = contracts.get(refKey);
          if (refNbr == null || refNbr.getGuarantees().isEmpty()) {
            errors.add(
                "Missing compositional ref-provider contract "
                    + refKey
                    + " for "
                    + a.canonicalKey());
            continue;
          }
        }
        if (ref == null) {
          continue;
        }

        if (diffGraphEntailsRelativeRef(lhs, a.getOp(), ref, a.getRhs(), diff)) {
          continue;
        }

        if (lhsNbr != null && !providerCoversNumericPoint(lhsNbr, lhs)) {
          errors.add(
              "Provider "
                  + lhsNbr.getContractKey()
                  + " does not guarantee numeric field "
                  + lhs.getField()
                  + " for "
                  + a.canonicalKey());
          continue;
        }
        if (refNbr != null && !providerCoversNumericPoint(refNbr, ref)) {
          errors.add(
              "Ref-provider "
                  + refNbr.getContractKey()
                  + " does not guarantee numeric field "
                  + ref.getField()
                  + " for "
                  + a.canonicalKey());
          continue;
        }
        errors.add(
            "Upstream guarantees do not logically entail relative assumption on "
                + c.getContractKey()
                + ": "
                + a.canonicalKey());
      }
    }
    return errors;
  }

  /**
   * Verifies via Kahn topological sort that the synthesized {@code (device, vrf, prefix)}
   * Assume-Guarantee dependency graph is strictly acyclic across assumptions and cross-prefix
   * {@code RELATIVE_REF} transfer guarantees (catching self-loops, same-device cross-VRF cycles,
   * and unanchored cross-prefix cycles).
   */
  @Nonnull
  public static List<String> verifyDependencyGraphAcyclic(
      @Nonnull Map<String, DeviceContract> contracts) {
    Map<String, Set<String>> adj = new TreeMap<>();
    Map<String, Integer> inDegree = new TreeMap<>();

    for (DeviceContract c : contracts.values()) {
      for (SymbolicConstraint a : c.getAssumptions()) {
        String lhsDev = a.getLhs().getDevice();
        String lhsVrf = a.getLhs().getVrf();
        for (Prefix p : a.getLhs().getTarget().getMembers()) {
          String consumerNode = depNode(c.getDevice(), c.getVrf(), p);
          inDegree.putIfAbsent(consumerNode, 0);
          String providerNode = depNode(lhsDev, lhsVrf, p);
          addDepEdge(providerNode, consumerNode, adj, inDegree);
          if (a.getRhs().getKind() == ConstraintValue.Kind.RELATIVE_REF) {
            ObservationPoint ref = a.getRhs().getRefPoint();
            if (ref != null) {
              for (Prefix rp : ref.getTarget().getMembers()) {
                String refProviderNode = depNode(ref.getDevice(), ref.getVrf(), rp);
                addDepEdge(refProviderNode, consumerNode, adj, inDegree);
              }
            }
          }
        }
      }
      // Also capture cross-prefix / cross-device transfer dependencies declared in guarantees.
      for (SymbolicConstraint g : c.getGuarantees()) {
        if (g.getRhs().getKind() == ConstraintValue.Kind.RELATIVE_REF) {
          ObservationPoint ref = g.getRhs().getRefPoint();
          if (ref != null) {
            for (Prefix p : g.getLhs().getTarget().getMembers()) {
              String targetNode = depNode(g.getLhs().getDevice(), g.getLhs().getVrf(), p);
              for (Prefix rp : ref.getTarget().getMembers()) {
                String refNode = depNode(ref.getDevice(), ref.getVrf(), rp);
                addDepEdge(refNode, targetNode, adj, inDegree);
              }
            }
          }
        }
      }
    }

    Deque<String> ready = new ArrayDeque<>();
    for (Map.Entry<String, Integer> e : inDegree.entrySet()) {
      if (e.getValue() == 0) {
        ready.add(e.getKey());
      }
    }
    int visited = 0;
    while (!ready.isEmpty()) {
      String u = ready.poll();
      visited++;
      for (String v : adj.getOrDefault(u, Collections.emptySet())) {
        int nextDeg = inDegree.get(v) - 1;
        inDegree.put(v, nextDeg);
        if (nextDeg == 0) {
          ready.add(v);
        }
      }
    }

    if (visited == inDegree.size()) {
      return new ArrayList<>();
    }
    List<String> cycleNodes = new ArrayList<>();
    for (Map.Entry<String, Integer> e : inDegree.entrySet()) {
      if (e.getValue() > 0) {
        cycleNodes.add(e.getKey());
      }
    }
    return new ArrayList<>(
        Collections.singletonList(
            "Circular Assume-Guarantee dependency cycle detected among: " + cycleNodes));
  }

  /** Returns {@code true} iff {@code field} is a numeric best-route attribute tracked by QF_IDL. */
  public static boolean isNumericRouteField(@Nonnull RouteField field) {
    switch (field) {
      case LOCAL_PREF:
      case AS_PATH_LEN:
      case MED:
      case METRIC:
      case ADMIN_DISTANCE:
      case TAG:
      case NEXT_HOP_COUNT:
        return true;
      default:
        return false;
    }
  }

  /** Canonical key for a numeric observation point {@code (dev, vrf, prefix, field)}. */
  @Nonnull
  public static String numericPointKey(
      @Nonnull String dev, @Nonnull String vrf, @Nonnull Prefix p, @Nonnull RouteField field) {
    return dev + "|" + vrf + "|" + p + "|" + field.name();
  }

  /**
   * Complete integer Difference Logic (QF_IDL) shortest-path graph.
   *
   * <p>Every directed edge {@code u -> v} with weight {@code w} encodes {@code v - u <= w}. Node
   * index {@code 0} is the constant zero anchor {@code __ZERO__}, so unary bounds {@code x <= c}
   * and {@code x >= c} are encoded as {@code 0 -> x (c)} and {@code x -> 0 (-c)}.
   */
  private static final class DifferenceGraph {
    static final String ZERO_NODE = "__ZERO__";

    final Map<String, Integer> nodeIndex = new LinkedHashMap<>();
    final Set<String> explicitlyConstrained = new HashSet<>();
    final List<Object[]> rawEdges = new ArrayList<>();
    @Nullable BigInteger[][] dist;
    boolean hasNegativeCycle;

    DifferenceGraph() {
      nodeIndex.put(ZERO_NODE, 0);
    }

    int indexOf(String key) {
      return nodeIndex.computeIfAbsent(key, k -> nodeIndex.size());
    }

    void addUpperDiff(String from, String to, BigInteger weight) {
      int u = indexOf(from);
      int v = indexOf(to);
      rawEdges.add(new Object[] {u, v, weight});
    }

    void addUnary(String key, ConstraintOp op, BigInteger val) {
      explicitlyConstrained.add(key);
      switch (op) {
        case EQ:
          addUpperDiff(ZERO_NODE, key, val);
          addUpperDiff(key, ZERO_NODE, val.negate());
          break;
        case LE:
          addUpperDiff(ZERO_NODE, key, val);
          break;
        case LT:
          addUpperDiff(ZERO_NODE, key, val.subtract(BigInteger.ONE));
          break;
        case GE:
          addUpperDiff(key, ZERO_NODE, val.negate());
          break;
        case GT:
          addUpperDiff(key, ZERO_NODE, val.add(BigInteger.ONE).negate());
          break;
        default:
          break;
      }
    }

    void addRelative(String lhsKey, ConstraintOp op, String refKey, BigInteger delta) {
      explicitlyConstrained.add(lhsKey);
      switch (op) {
        case EQ:
          addUpperDiff(refKey, lhsKey, delta);
          addUpperDiff(lhsKey, refKey, delta.negate());
          break;
        case LE:
          addUpperDiff(refKey, lhsKey, delta);
          break;
        case LT:
          addUpperDiff(refKey, lhsKey, delta.subtract(BigInteger.ONE));
          break;
        case GE:
          addUpperDiff(lhsKey, refKey, delta.negate());
          break;
        case GT:
          addUpperDiff(lhsKey, refKey, delta.add(BigInteger.ONE).negate());
          break;
        default:
          break;
      }
    }

    void close() {
      int n = nodeIndex.size();
      BigInteger[][] d = new BigInteger[n][n];
      for (int i = 0; i < n; i++) {
        d[i][i] = BigInteger.ZERO;
      }
      for (Object[] e : rawEdges) {
        int u = (Integer) e[0];
        int v = (Integer) e[1];
        BigInteger w = (BigInteger) e[2];
        if (d[u][v] == null || w.compareTo(d[u][v]) < 0) {
          d[u][v] = w;
        }
      }
      for (int k = 0; k < n; k++) {
        for (int i = 0; i < n; i++) {
          BigInteger dik = d[i][k];
          if (dik == null) {
            continue;
          }
          for (int j = 0; j < n; j++) {
            BigInteger dkj = d[k][j];
            if (dkj == null) {
              continue;
            }
            BigInteger cand = dik.add(dkj);
            if (d[i][j] == null || cand.compareTo(d[i][j]) < 0) {
              d[i][j] = cand;
            }
          }
        }
      }
      boolean neg = false;
      for (int i = 0; i < n; i++) {
        if (d[i][i] != null && d[i][i].signum() < 0) {
          neg = true;
        }
      }
      this.dist = d;
      this.hasNegativeCycle = neg;
    }

    boolean entailsUnary(String key, ConstraintOp op, BigInteger target) {
      if (hasNegativeCycle || dist == null || !explicitlyConstrained.contains(key)) {
        return false;
      }
      Integer idx = nodeIndex.get(key);
      if (idx == null) {
        return false;
      }
      BigInteger hi = dist[0][idx];
      BigInteger negLo = dist[idx][0];
      switch (op) {
        case LE:
          return hi != null && hi.compareTo(target) <= 0;
        case LT:
          return hi != null && hi.compareTo(target) < 0;
        case GE:
          return negLo != null && negLo.compareTo(target.negate()) <= 0;
        case GT:
          return negLo != null && negLo.compareTo(target.negate()) < 0;
        case EQ:
          return hi != null
              && negLo != null
              && hi.compareTo(target) <= 0
              && negLo.compareTo(target.negate()) <= 0;
        case NE:
          return (hi != null && hi.compareTo(target) < 0)
              || (negLo != null && negLo.compareTo(target.negate()) < 0);
        default:
          return false;
      }
    }

    boolean entailsRelative(String lhsKey, ConstraintOp op, String refKey, BigInteger delta) {
      if (hasNegativeCycle || dist == null) {
        return false;
      }
      Integer i1 = nodeIndex.get(lhsKey);
      Integer i2 = nodeIndex.get(refKey);
      if (i1 == null || i2 == null) {
        return false;
      }
      if (i1.equals(i2)) {
        return explicitlyConstrained.contains(lhsKey)
            && compareSign(BigInteger.ZERO.subtract(delta).signum(), op);
      }
      // maxLhsMinusRef = tightest upper bound on (lhs - ref);
      // maxRefMinusLhs = tightest upper bound on (ref - lhs).
      BigInteger maxLhsMinusRef = dist[i2][i1];
      BigInteger maxRefMinusLhs = dist[i1][i2];
      switch (op) {
        case LE:
          return maxLhsMinusRef != null && maxLhsMinusRef.compareTo(delta) <= 0;
        case LT:
          return maxLhsMinusRef != null && maxLhsMinusRef.compareTo(delta) < 0;
        case GE:
          return maxRefMinusLhs != null && maxRefMinusLhs.compareTo(delta.negate()) <= 0;
        case GT:
          return maxRefMinusLhs != null && maxRefMinusLhs.compareTo(delta.negate()) < 0;
        case EQ:
          return maxLhsMinusRef != null
              && maxRefMinusLhs != null
              && maxLhsMinusRef.compareTo(delta) <= 0
              && maxRefMinusLhs.compareTo(delta.negate()) <= 0;
        case NE:
          return (maxLhsMinusRef != null && maxLhsMinusRef.compareTo(delta) < 0)
              || (maxRefMinusLhs != null && maxRefMinusLhs.compareTo(delta.negate()) < 0);
        default:
          return false;
      }
    }
  }

  private static Map<String, Set<String>> buildReverseContractDeps(
      Map<String, DeviceContract> contracts) {
    Map<String, Set<String>> rev = new LinkedHashMap<>();
    for (DeviceContract c : contracts.values()) {
      String cKey = c.getContractKey();
      for (SymbolicConstraint a : c.getAssumptions()) {
        ObservationPoint lhs = a.getLhs();
        if (!lhs.getDevice().equals(c.getDevice()) || !lhs.getVrf().equals(c.getVrf())) {
          String uKey = DeviceContract.contractKey(lhs.getDevice(), lhs.getVrf());
          rev.computeIfAbsent(uKey, k -> new HashSet<>()).add(cKey);
        }
        if (a.getRhs().getKind() == ConstraintValue.Kind.RELATIVE_REF
            && a.getRhs().getRefPoint() != null) {
          ObservationPoint ref = a.getRhs().getRefPoint();
          if (!ref.getDevice().equals(c.getDevice()) || !ref.getVrf().equals(c.getVrf())) {
            String uKey = DeviceContract.contractKey(ref.getDevice(), ref.getVrf());
            rev.computeIfAbsent(uKey, k -> new HashSet<>()).add(cKey);
          }
        }
      }
    }
    return rev;
  }

  private static Set<String> collectSelfAndDescendants(
      String startKey, Map<String, Set<String>> reverseDeps) {
    Set<String> excluded = new HashSet<>();
    Deque<String> queue = new ArrayDeque<>();
    excluded.add(startKey);
    queue.add(startKey);
    while (!queue.isEmpty()) {
      String cur = queue.poll();
      for (String dep : reverseDeps.getOrDefault(cur, Collections.emptySet())) {
        if (excluded.add(dep)) {
          queue.add(dep);
        }
      }
    }
    return excluded;
  }

  private static DifferenceGraph buildDifferenceGraph(
      Map<String, DeviceContract> contracts, Set<String> excludedContractKeys) {
    DifferenceGraph graph = new DifferenceGraph();
    for (DeviceContract c : contracts.values()) {
      if (excludedContractKeys.contains(c.getContractKey())) {
        continue;
      }
      for (SymbolicConstraint g : c.getGuarantees()) {
        ObservationPoint lhs = g.getLhs();
        if (lhs.getStage() != ObservationStage.BEST_ROUTE
            || !isNumericRouteField(lhs.getField())) {
          continue;
        }
        ConstraintValue rhs = g.getRhs();
        if (rhs.getKind() == ConstraintValue.Kind.LONG && rhs.getLongValue() != null) {
          BigInteger val = BigInteger.valueOf(rhs.getLongValue());
          for (Prefix m : lhs.getTarget().getMembers()) {
            String key = numericPointKey(lhs.getDevice(), lhs.getVrf(), m, lhs.getField());
            graph.addUnary(key, g.getOp(), val);
          }
        } else if (rhs.getKind() == ConstraintValue.Kind.RELATIVE_REF
            && rhs.getRefPoint() != null) {
          ObservationPoint ref = rhs.getRefPoint();
          BigInteger delta = BigInteger.valueOf(rhs.getOffset());
          for (Prefix m : lhs.getTarget().getMembers()) {
            Prefix refPrefix =
                ref.getTarget().contains(m) ? m : ref.getTarget().getRepresentative();
            String lhsKey = numericPointKey(lhs.getDevice(), lhs.getVrf(), m, lhs.getField());
            String refKey =
                numericPointKey(ref.getDevice(), ref.getVrf(), refPrefix, ref.getField());
            graph.addRelative(lhsKey, g.getOp(), refKey, delta);
          }
        }
      }
    }
    graph.close();
    return graph;
  }

  private static boolean guaranteesEntailUnary(
      DeviceContract nbr, SymbolicConstraint a, DifferenceGraph diff) {
    if (nbr.getGuarantees().contains(a)) {
      return true;
    }
    ObservationPoint lhs = a.getLhs();
    if (lhs.getStage() == ObservationStage.BEST_ROUTE
        && isNumericRouteField(lhs.getField())
        && a.getRhs().getKind() == ConstraintValue.Kind.LONG
        && a.getRhs().getLongValue() != null) {
      BigInteger target = BigInteger.valueOf(a.getRhs().getLongValue());
      for (Prefix m : lhs.getTarget().getMembers()) {
        String key = numericPointKey(lhs.getDevice(), lhs.getVrf(), m, lhs.getField());
        if (!diff.entailsUnary(key, a.getOp(), target)) {
          return false;
        }
      }
      return true;
    }
    if (lhs.getStage() == ObservationStage.BEST_ROUTE
        && lhs.getField() == RouteField.COMMUNITIES) {
      return guaranteesEntailCommunityConstraint(nbr, a);
    }
    return false;
  }

  private static boolean diffGraphEntailsRelativeRef(
      ObservationPoint lhs,
      ConstraintOp op,
      ObservationPoint ref,
      ConstraintValue rhsVal,
      DifferenceGraph diff) {
    BigInteger delta = BigInteger.valueOf(rhsVal.getOffset());
    for (Prefix m : lhs.getTarget().getMembers()) {
      Prefix refPrefix = ref.getTarget().contains(m) ? m : ref.getTarget().getRepresentative();
      String k1 = numericPointKey(lhs.getDevice(), lhs.getVrf(), m, lhs.getField());
      String k2 = numericPointKey(ref.getDevice(), ref.getVrf(), refPrefix, ref.getField());
      if (!diff.entailsRelative(k1, op, k2, delta)) {
        return false;
      }
    }
    return true;
  }

  private static boolean compareSign(int signum, ConstraintOp op) {
    switch (op) {
      case EQ:
        return signum == 0;
      case LT:
        return signum < 0;
      case LE:
        return signum <= 0;
      case GT:
        return signum > 0;
      case GE:
        return signum >= 0;
      case NE:
        return signum != 0;
      default:
        return false;
    }
  }

  private static boolean guaranteesEntailCommunityConstraint(
      DeviceContract nbr, SymbolicConstraint a) {
    ObservationPoint lhs = a.getLhs();
    for (Prefix m : lhs.getTarget().getMembers()) {
      boolean entailed = false;
      for (SymbolicConstraint g : nbr.getGuarantees()) {
        if (g.getLhs().getStage() != ObservationStage.BEST_ROUTE
            || g.getLhs().getField() != RouteField.COMMUNITIES
            || !g.getLhs().getDevice().equals(lhs.getDevice())
            || !g.getLhs().getVrf().equals(lhs.getVrf())
            || !g.getLhs().getTarget().contains(m)) {
          continue;
        }
        if (a.getOp() == ConstraintOp.CONTAINS && a.getRhs().getCommunityValue() != null) {
          StandardCommunity want = a.getRhs().getCommunityValue();
          if ((g.getOp() == ConstraintOp.CONTAINS && want.equals(g.getRhs().getCommunityValue()))
              || ((g.getOp() == ConstraintOp.CONTAINS_ALL || g.getOp() == ConstraintOp.EQ)
                  && g.getRhs().getCommunitySet().contains(want))) {
            entailed = true;
            break;
          }
        } else if (a.getOp() == ConstraintOp.NOT_CONTAINS
            && a.getRhs().getCommunityValue() != null) {
          StandardCommunity forbid = a.getRhs().getCommunityValue();
          if ((g.getOp() == ConstraintOp.NOT_CONTAINS
                  && forbid.equals(g.getRhs().getCommunityValue()))
              || (g.getOp() == ConstraintOp.DISJOINT_FROM
                  && g.getRhs().getCommunitySet().contains(forbid))
              || (g.getOp() == ConstraintOp.EQ && !g.getRhs().getCommunitySet().contains(forbid))) {
            entailed = true;
            break;
          }
        }
      }
      if (!entailed) {
        return false;
      }
    }
    return true;
  }

  private static boolean providerCoversNumericPoint(DeviceContract nbr, ObservationPoint pt) {
    for (Prefix member : pt.getTarget().getMembers()) {
      boolean covered = false;
      for (SymbolicConstraint g : nbr.getGuarantees()) {
        if (g.getLhs().getStage() == ObservationStage.BEST_ROUTE
            && g.getLhs().getDevice().equals(pt.getDevice())
            && g.getLhs().getVrf().equals(pt.getVrf())
            && g.getLhs().getField() == pt.getField()
            && g.getLhs().getTarget().contains(member)) {
          covered = true;
          break;
        }
      }
      if (!covered) {
        return false;
      }
    }
    return true;
  }

  private static String depNode(String device, String vrf, Prefix prefix) {
    return device + "|" + vrf + "|" + prefix;
  }

  private static void addDepEdge(
      String from, String to, Map<String, Set<String>> adj, Map<String, Integer> inDegree) {
    inDegree.putIfAbsent(from, 0);
    inDegree.putIfAbsent(to, 0);
    if (adj.computeIfAbsent(from, k -> new TreeSet<>()).add(to)) {
      inDegree.put(to, inDegree.get(to) + 1);
    }
  }
}
