package org.batfish.starloom.slice;

import static java.util.Objects.requireNonNull;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableSortedMap;
import com.google.common.collect.ImmutableSortedSet;
import java.util.ArrayList;
import java.util.Collection;
import java.util.Comparator;
import java.util.HashMap;
import java.util.HashSet;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Objects;
import java.util.Set;
import java.util.TreeMap;
import java.util.TreeSet;
import javax.annotation.Nonnull;
import javax.annotation.Nullable;
import org.batfish.datamodel.Configuration;
import org.batfish.datamodel.Prefix;
import org.batfish.datamodel.routing_policy.RoutingPolicy;
import org.batfish.datamodel.routing_policy.expr.BooleanExpr;
import org.batfish.datamodel.routing_policy.expr.CallExpr;
import org.batfish.datamodel.routing_policy.expr.Conjunction;
import org.batfish.datamodel.routing_policy.expr.ConjunctionChain;
import org.batfish.datamodel.routing_policy.expr.Disjunction;
import org.batfish.datamodel.routing_policy.expr.FirstMatchChain;
import org.batfish.datamodel.routing_policy.expr.MatchCommunitySet;
import org.batfish.datamodel.routing_policy.expr.MatchPrefixSet;
import org.batfish.datamodel.routing_policy.expr.NamedCommunitySet;
import org.batfish.datamodel.routing_policy.expr.NamedPrefixSet;
import org.batfish.datamodel.routing_policy.expr.Not;
import org.batfish.datamodel.routing_policy.expr.WithEnvironmentExpr;
import org.batfish.datamodel.routing_policy.statement.CallStatement;
import org.batfish.datamodel.routing_policy.statement.If;
import org.batfish.datamodel.routing_policy.statement.Statement;
import org.batfish.starloom.core.CertifiedContract;
import org.batfish.starloom.core.CertifiedContract.BehaviorContract;
import org.batfish.starloom.core.CertifiedContract.PeerBoundaryAssumption;
import org.batfish.starloom.core.CertifiedContract.SynthesisBundle;
import org.batfish.starloom.slice.PolicyPathAnalyzer.EbgpEdgeSpec;
import org.batfish.starloom.slice.PolicyPathAnalyzer.EdgeTransferResult;
import org.batfish.starloom.slice.SliceModel.BestRoute;
import org.batfish.starloom.slice.SliceModel.SliceAction;
import org.batfish.starloom.slice.SliceNegotiator.NegotiationResult;
import org.batfish.starloom.slice.SliceNetwork.ConvergedState;
import org.batfish.starloom.slice.SlicePE.PlanState;
import org.batfish.starloom.slice.SlicePE.SliceEvalResult;

/**
 * StarLoom Component 3: Independent Repair Partitioning.
 *
 * <p>Within each router slice {@code Slice(R)}, builds the lightweight structural dependency
 * bipartite graph connecting prefixes, active incoming edges ({@code peer -> R}), and reachable
 * configuration objects ({@code route_map}, {@code prefix_list}, {@code community_list}) inside
 * {@code Slice(R)}, then computes disjoint connected components via Union-Find.
 *
 * <p>Disjoint {@link RepairPartition}s {@code (O_1, P_1), ..., (O_m, P_m)} are provably
 * non-interfering: modifying any subset of objects in {@code O_i} cannot alter routing behavior on
 * any prefix in {@code P_j} ({@code j != i}). Intact-only partitions ({@code
 * repairPrefixes.isEmpty()}) can be skipped entirely by SpecLoom, and any joint multi-object repair
 * stays strictly localized to its own partition.
 */
public final class SlicePartitioner {

  private SlicePartitioner() {}

  /** Canonical policy object identifier matching SpecLoom's {@code device:kind:name} tuple. */
  public static final class PartitionObject implements Comparable<PartitionObject> {
    @Nonnull public final String device;
    @Nonnull public final String kind;
    @Nonnull public final String name;

    public PartitionObject(@Nonnull String device, @Nonnull String kind, @Nonnull String name) {
      this.device = requireNonNull(device, "device");
      this.kind = requireNonNull(kind, "kind");
      this.name = requireNonNull(name, "name");
    }

    @Nonnull
    public String key() {
      return device + ":" + kind + ":" + name;
    }

    @Override
    public int compareTo(@Nonnull PartitionObject other) {
      return key().compareTo(other.key());
    }

    @Override
    public boolean equals(Object o) {
      if (this == o) {
        return true;
      }
      if (!(o instanceof PartitionObject)) {
        return false;
      }
      PartitionObject that = (PartitionObject) o;
      return device.equals(that.device) && kind.equals(that.kind) && name.equals(that.name);
    }

    @Override
    public int hashCode() {
      return Objects.hash(device, kind, name);
    }

    @Override
    public String toString() {
      return key();
    }
  }

  /** One connected component (Independent Repair Partition) inside {@code Slice(device)}. */
  public static final class RepairPartition {
    @Nonnull public final String partitionId;
    @Nonnull public final String device;
    public final boolean hasRepair;
    @Nonnull public final ImmutableSortedSet<Prefix> repairPrefixes;
    @Nonnull public final ImmutableSortedSet<Prefix> protectedPrefixes;
    @Nonnull public final ImmutableSortedSet<Prefix> allPrefixes;
    @Nonnull public final ImmutableSortedSet<String> activeEdges;
    @Nonnull public final ImmutableSortedSet<String> affectedEdges;
    @Nonnull public final ImmutableSortedSet<PartitionObject> objects;
    @Nonnull public final ImmutableSortedSet<PartitionObject> affectedEdgeObjects;
    @Nonnull public final ImmutableSortedSet<PartitionObject> sharedObjects;

    public RepairPartition(
        @Nonnull String partitionId,
        @Nonnull String device,
        @Nonnull Collection<Prefix> repairPrefixes,
        @Nonnull Collection<Prefix> protectedPrefixes,
        @Nonnull Collection<String> activeEdges,
        @Nonnull Collection<String> affectedEdges,
        @Nonnull Collection<PartitionObject> objects,
        @Nonnull Collection<PartitionObject> affectedEdgeObjects,
        @Nonnull Collection<PartitionObject> sharedObjects) {
      this.partitionId = requireNonNull(partitionId, "partitionId");
      this.device = requireNonNull(device, "device");
      this.repairPrefixes = ImmutableSortedSet.copyOf(repairPrefixes);
      this.protectedPrefixes = ImmutableSortedSet.copyOf(protectedPrefixes);
      this.hasRepair = !this.repairPrefixes.isEmpty();
      Set<Prefix> all = new TreeSet<>();
      all.addAll(this.repairPrefixes);
      all.addAll(this.protectedPrefixes);
      this.allPrefixes = ImmutableSortedSet.copyOf(all);
      this.activeEdges = ImmutableSortedSet.copyOf(activeEdges);
      this.affectedEdges = ImmutableSortedSet.copyOf(affectedEdges);
      this.objects = ImmutableSortedSet.copyOf(objects);
      this.affectedEdgeObjects = ImmutableSortedSet.copyOf(affectedEdgeObjects);
      this.sharedObjects = ImmutableSortedSet.copyOf(sharedObjects);
    }

    @Nonnull
    public String formatSummary() {
      StringBuilder sb = new StringBuilder();
      sb.append(partitionId)
          .append(" [")
          .append(hasRepair ? "REPAIR" : "INTACT_ONLY")
          .append("]: repair=")
          .append(repairPrefixes)
          .append(", protected=")
          .append(protectedPrefixes)
          .append(", edges=")
          .append(activeEdges);
      if (!affectedEdges.isEmpty()) {
        sb.append(", affectedEdges=").append(affectedEdges);
      }
      sb.append(", objects=").append(objects);
      if (!sharedObjects.isEmpty()) {
        sb.append(", shared=").append(sharedObjects);
      }
      return sb.toString();
    }
  }

  /** Partitions every router slice in {@code bundle} into disjoint {@link RepairPartition}s. */
  @Nonnull
  public static ImmutableSortedMap<String, ImmutableList<RepairPartition>> partitionAll(
      @Nonnull SliceNetwork network,
      @Nonnull NegotiationResult result,
      @Nonnull SynthesisBundle bundle) {
    ImmutableSortedMap.Builder<String, ImmutableList<RepairPartition>> out =
        ImmutableSortedMap.naturalOrder();
    for (Map.Entry<String, CertifiedContract> e : bundle.getContractsByDevice().entrySet()) {
      String dev = e.getKey();
      SlicePE pe = network.slices.get(dev);
      if (pe == null) {
        continue;
      }
      out.put(dev, partitionSlice(network, pe, result, e.getValue()));
    }
    return out.build();
  }

  /** Partitions a single router slice {@code Slice(pe.router)} into independent repair partitions. */
  @Nonnull
  public static ImmutableList<RepairPartition> partitionSlice(
      @Nonnull SliceNetwork network,
      @Nonnull SlicePE pe,
      @Nonnull NegotiationResult result,
      @Nonnull CertifiedContract cc) {
    String dev = pe.router;
    BehaviorContract bc = cc.getBehaviorContract();
    ConvergedState baseline = result.baseline;
    ConvergedState solution = result.solution != null ? result.solution : baseline;
    PlanState plan = solution.plan;

    Set<Prefix> repairPrefixes = new TreeSet<>(bc.getRepairPrefixes());
    Set<Prefix> protectedPrefixes = new TreeSet<>(bc.getProtectedPrefixes());
    protectedPrefixes.removeAll(repairPrefixes);
    Set<Prefix> allPrefixes = new TreeSet<>();
    allPrefixes.addAll(repairPrefixes);
    allPrefixes.addAll(protectedPrefixes);
    if (allPrefixes.isEmpty()) {
      return ImmutableList.of();
    }

    // 1. Collect all relevant incoming edges inside Slice(dev): baseline active + opened candidate.
    Map<String, EbgpEdgeSpec> edgesByPeer = new TreeMap<>(pe.activeEdges);
    for (Map.Entry<String, EbgpEdgeSpec> cand : pe.candidateEdges.entrySet()) {
      if (plan.isNeighborOpened(dev, cand.getKey())) {
        edgesByPeer.put(cand.getKey(), cand.getValue());
      }
    }

    // 2. Extract policy objects reachable from each edge inside Slice(dev).
    Map<String, Set<PartitionObject>> edgeObjects = new TreeMap<>();
    Map<PartitionObject, Set<String>> edgesReferencingObject = new TreeMap<>();
    for (Map.Entry<String, EbgpEdgeSpec> entry : edgesByPeer.entrySet()) {
      String peer = entry.getKey();
      EbgpEdgeSpec spec = entry.getValue();
      String edgeKey = edgeLabel(peer, dev);
      Set<PartitionObject> objs = new TreeSet<>();
      if (spec.exportPolicyName != null) {
        Configuration peerCfg = network.configs.get(peer);
        if (peerCfg != null) {
          collectPolicyObjects(peerCfg, spec.exportPolicyName, objs, new HashSet<>());
        }
      }
      if (spec.importPolicyName != null) {
        Configuration ownerCfg = network.configs.get(dev);
        if (ownerCfg != null) {
          collectPolicyObjects(ownerCfg, spec.importPolicyName, objs, new HashSet<>());
        }
      }
      edgeObjects.put(edgeKey, objs);
      for (PartitionObject obj : objs) {
        edgesReferencingObject.computeIfAbsent(obj, k -> new TreeSet<>()).add(edgeKey);
      }
    }

    // 3. Determine active edges per prefix (sound union of baseline arrival, repaired arrival,
    //    PeerBoundaryAssumption active upstream roles, and explicit SliceActions).
    Map<Prefix, Set<String>> activeEdgesByPrefix = new TreeMap<>();
    for (Prefix p : allPrefixes) {
      activeEdgesByPrefix.put(p, new TreeSet<>());
    }
    for (PeerBoundaryAssumption pba : bc.getPeerBoundaryAssumptions()) {
      Prefix p = pba.getPrefix();
      if (!allPrefixes.contains(p)) {
        continue;
      }
      if (pba.getRole() != PeerBoundaryAssumption.Role.ABSENT
          && pba.getRole() != PeerBoundaryAssumption.Role.DOWNSTREAM_LOOP_BLOCKED
          && edgesByPeer.containsKey(pba.getPeer())) {
        activeEdgesByPrefix.get(p).add(edgeLabel(pba.getPeer(), dev));
      }
    }
    for (Prefix p : allPrefixes) {
      for (String peer : edgesByPeer.keySet()) {
        if (arrivesAtEdge(baseline, dev, peer, p) || arrivesAtEdge(solution, dev, peer, p)) {
          activeEdgesByPrefix.get(p).add(edgeLabel(peer, dev));
        }
      }
    }
    Set<String> planAffectedEdges = new TreeSet<>();
    for (SliceAction act : plan.actions) {
      if (!dev.equals(act.sliceOwner) || act.peer == null) {
        continue;
      }
      String ek = edgeLabel(act.peer, dev);
      planAffectedEdges.add(ek);
      if (act.prefix != null) {
        if (allPrefixes.contains(act.prefix)) {
          activeEdgesByPrefix.get(act.prefix).add(ek);
        }
      } else {
        for (Prefix p : allPrefixes) {
          if (arrivesAtEdge(baseline, dev, act.peer, p)
              || arrivesAtEdge(solution, dev, act.peer, p)) {
            activeEdgesByPrefix.get(p).add(ek);
          }
        }
      }
    }

    // 4. Build Union-Find connected components across prefixes, active edges, and policy objects.
    UnionFind uf = new UnionFind();
    for (Prefix p : allPrefixes) {
      String pNode = "P:" + p;
      uf.add(pNode);
      for (String ek : activeEdgesByPrefix.get(p)) {
        String eNode = "E:" + ek;
        uf.add(eNode);
        uf.union(pNode, eNode);
        for (PartitionObject obj : edgeObjects.getOrDefault(ek, java.util.Collections.emptySet())) {
          String oNode = "O:" + obj.key();
          uf.add(oNode);
          uf.union(eNode, oNode);
        }
      }
    }

    // Defensive LPM soundness: overlapping prefixes (e.g., /23 and /24) share forwarding match space.
    List<Prefix> prefixList = new ArrayList<>(allPrefixes);
    for (int i = 0; i < prefixList.size(); i++) {
      for (int j = i + 1; j < prefixList.size(); j++) {
        Prefix a = prefixList.get(i);
        Prefix b = prefixList.get(j);
        if (prefixesOverlap(a, b)) {
          uf.union("P:" + a, "P:" + b);
        }
      }
    }

    // 5. Group prefixes, edges, and objects by connected component root.
    Map<String, Set<Prefix>> compRepairs = new LinkedHashMap<>();
    Map<String, Set<Prefix>> compProtected = new LinkedHashMap<>();
    Map<String, Set<String>> compEdges = new LinkedHashMap<>();
    Map<String, Set<PartitionObject>> compObjects = new LinkedHashMap<>();

    for (Prefix p : allPrefixes) {
      String root = uf.find("P:" + p);
      compRepairs.computeIfAbsent(root, k -> new TreeSet<>());
      compProtected.computeIfAbsent(root, k -> new TreeSet<>());
      compEdges.computeIfAbsent(root, k -> new TreeSet<>());
      compObjects.computeIfAbsent(root, k -> new TreeSet<>());
      if (repairPrefixes.contains(p)) {
        compRepairs.get(root).add(p);
      } else {
        compProtected.get(root).add(p);
      }
      for (String ek : activeEdgesByPrefix.get(p)) {
        compEdges.get(root).add(ek);
        compObjects.get(root).addAll(edgeObjects.getOrDefault(ek, java.util.Collections.emptySet()));
      }
    }

    // Deterministic ordering: repair partitions first, then sorted by first prefix.
    List<String> roots = new ArrayList<>(compRepairs.keySet());
    roots.sort(
        Comparator.comparing((String r) -> compRepairs.get(r).isEmpty())
            .thenComparing(
                r -> {
                  Set<Prefix> union = new TreeSet<>(compRepairs.get(r));
                  union.addAll(compProtected.get(r));
                  return union.iterator().next();
                }));

    ImmutableList.Builder<RepairPartition> partitions = ImmutableList.builder();
    int idx = 0;
    for (String root : roots) {
      idx++;
      Set<PartitionObject> objs = compObjects.get(root);
      Set<String> edges = compEdges.get(root);
      Set<String> partAffectedEdges = new TreeSet<>(edges);
      partAffectedEdges.retainAll(planAffectedEdges);
      Set<PartitionObject> partAffectedObjs = new TreeSet<>();
      for (String ek : partAffectedEdges) {
        partAffectedObjs.addAll(edgeObjects.getOrDefault(ek, java.util.Collections.emptySet()));
      }
      Set<PartitionObject> shared = new TreeSet<>();
      for (PartitionObject obj : objs) {
        Set<String> touching =
            new TreeSet<>(edgesReferencingObject.getOrDefault(obj, java.util.Collections.emptySet()));
        touching.retainAll(edges);
        if (touching.size() >= 2) {
          shared.add(obj);
        }
      }
      partitions.add(
          new RepairPartition(
              dev + "#partition_" + idx,
              dev,
              compRepairs.get(root),
              compProtected.get(root),
              edges,
              partAffectedEdges,
              objs,
              partAffectedObjs,
              shared));
    }
    return partitions.build();
  }

  private static boolean arrivesAtEdge(
      ConvergedState state, String receiver, String peer, Prefix prefix) {
    BestRoute peerBest = state.bestOf(peer, prefix);
    if (!peerBest.isPresent()) {
      return false;
    }
    Map<String, SliceEvalResult> byDev = state.evalsByPrefix.get(prefix);
    if (byDev != null && byDev.containsKey(receiver)) {
      EdgeTransferResult etr = byDev.get(receiver).edgeResults.get(peer);
      if (etr != null) {
        return !etr.loopBlocked;
      }
    }
    return true;
  }

  private static boolean prefixesOverlap(Prefix a, Prefix b) {
    return a.containsPrefix(b) || b.containsPrefix(a);
  }

  private static String edgeLabel(String peer, String receiver) {
    return peer + "->" + receiver;
  }

  /** Recursively collects real policy objects referenced by {@code policyName} on {@code cfg}. */
  private static void collectPolicyObjects(
      @Nonnull Configuration cfg,
      @Nonnull String policyName,
      @Nonnull Set<PartitionObject> out,
      @Nonnull Set<String> visitedPolicies) {
    if (!visitedPolicies.add(policyName)) {
      return;
    }
    if (!isSyntheticPolicyName(policyName)) {
      out.add(new PartitionObject(cfg.getHostname(), "route_map", policyName));
    }
    RoutingPolicy policy = cfg.getRoutingPolicies().get(policyName);
    if (policy == null) {
      return;
    }
    for (Statement stmt : policy.getStatements()) {
      collectFromStatement(cfg, stmt, out, visitedPolicies);
    }
  }

  private static void collectFromStatement(
      @Nonnull Configuration cfg,
      @Nullable Statement stmt,
      @Nonnull Set<PartitionObject> out,
      @Nonnull Set<String> visitedPolicies) {
    if (stmt == null) {
      return;
    }
    if (stmt instanceof If) {
      If ifStmt = (If) stmt;
      collectFromBooleanExpr(cfg, ifStmt.getGuard(), out, visitedPolicies);
      for (Statement s : ifStmt.getTrueStatements()) {
        collectFromStatement(cfg, s, out, visitedPolicies);
      }
      for (Statement s : ifStmt.getFalseStatements()) {
        collectFromStatement(cfg, s, out, visitedPolicies);
      }
    } else if (stmt instanceof CallStatement) {
      String called = ((CallStatement) stmt).getCalledPolicyName();
      if (called != null) {
        collectPolicyObjects(cfg, called, out, visitedPolicies);
      }
    }
  }

  private static void collectFromBooleanExpr(
      @Nonnull Configuration cfg,
      @Nullable BooleanExpr expr,
      @Nonnull Set<PartitionObject> out,
      @Nonnull Set<String> visitedPolicies) {
    if (expr == null) {
      return;
    }
    if (expr instanceof CallExpr) {
      String called = ((CallExpr) expr).getCalledPolicyName();
      if (called != null) {
        collectPolicyObjects(cfg, called, out, visitedPolicies);
      }
    } else if (expr instanceof Conjunction) {
      for (BooleanExpr sub : ((Conjunction) expr).getConjuncts()) {
        collectFromBooleanExpr(cfg, sub, out, visitedPolicies);
      }
    } else if (expr instanceof ConjunctionChain) {
      for (BooleanExpr sub : ((ConjunctionChain) expr).getSubroutines()) {
        collectFromBooleanExpr(cfg, sub, out, visitedPolicies);
      }
    } else if (expr instanceof Disjunction) {
      for (BooleanExpr sub : ((Disjunction) expr).getDisjuncts()) {
        collectFromBooleanExpr(cfg, sub, out, visitedPolicies);
      }
    } else if (expr instanceof FirstMatchChain) {
      for (BooleanExpr sub : ((FirstMatchChain) expr).getSubroutines()) {
        collectFromBooleanExpr(cfg, sub, out, visitedPolicies);
      }
    } else if (expr instanceof Not) {
      collectFromBooleanExpr(cfg, ((Not) expr).getExpr(), out, visitedPolicies);
    } else if (expr instanceof WithEnvironmentExpr) {
      WithEnvironmentExpr we = (WithEnvironmentExpr) expr;
      collectFromBooleanExpr(cfg, we.getExpr(), out, visitedPolicies);
      for (Statement s : we.getPreStatements()) {
        collectFromStatement(cfg, s, out, visitedPolicies);
      }
      for (Statement s : we.getPostStatements()) {
        collectFromStatement(cfg, s, out, visitedPolicies);
      }
    } else if (expr instanceof MatchPrefixSet) {
      MatchPrefixSet mps = (MatchPrefixSet) expr;
      if (mps.getPrefixSet() instanceof NamedPrefixSet) {
        String name = ((NamedPrefixSet) mps.getPrefixSet()).getName();
        if (name != null && !isSyntheticPolicyName(name)) {
          out.add(new PartitionObject(cfg.getHostname(), "prefix_list", name));
        }
      }
    } else if (expr instanceof MatchCommunitySet) {
      MatchCommunitySet mcs = (MatchCommunitySet) expr;
      if (mcs.getExpr() instanceof NamedCommunitySet) {
        String name = ((NamedCommunitySet) mcs.getExpr()).getName();
        if (name != null && !isSyntheticPolicyName(name)) {
          out.add(new PartitionObject(cfg.getHostname(), "community_list", name));
        }
      }
    }
  }

  private static boolean isSyntheticPolicyName(String name) {
    return name.startsWith("~") && name.endsWith("~");
  }

  /** Minimal path-compressed Union-Find over string node keys. */
  private static final class UnionFind {
    private final Map<String, String> parent = new HashMap<>();

    void add(String x) {
      parent.putIfAbsent(x, x);
    }

    String find(String x) {
      String p = parent.get(x);
      if (p == null) {
        parent.put(x, x);
        return x;
      }
      if (!p.equals(x)) {
        p = find(p);
        parent.put(x, p);
      }
      return p;
    }

    void union(String a, String b) {
      String ra = find(a);
      String rb = find(b);
      if (!ra.equals(rb)) {
        if (ra.compareTo(rb) < 0) {
          parent.put(rb, ra);
        } else {
          parent.put(ra, rb);
        }
      }
    }
  }
}
