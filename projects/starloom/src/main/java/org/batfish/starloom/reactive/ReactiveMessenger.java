package org.batfish.starloom.reactive;

import static com.google.common.base.Preconditions.checkArgument;
import static java.util.Objects.requireNonNull;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableSortedSet;
import java.util.ArrayList;
import java.util.Collection;
import java.util.Collections;
import java.util.HashSet;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.SortedSet;
import java.util.TreeMap;
import javax.annotation.Nonnull;
import org.batfish.datamodel.Configuration;
import org.batfish.datamodel.Prefix;
import org.batfish.starloom.model.NetworkIntent;
import org.batfish.starloom.model.ReactiveMessage.FailureReason;
import org.batfish.starloom.model.ReactiveMessage.Option;
import org.batfish.starloom.model.ReactiveMessage.ReactiveQuery;
import org.batfish.starloom.model.ReactiveMessage.ReactiveReply;
import org.batfish.starloom.model.StarLoomEdit;
import org.batfish.starloom.model.SymbolicConstraint;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintOp;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintValue;
import org.batfish.starloom.model.SymbolicConstraint.ObservationPoint;
import org.batfish.starloom.model.SymbolicConstraint.RouteField;

/**
 * Distributed reactive message dispatcher enforcing branch fencing, idempotent deduplication
 * caching (without poisoning cache with transient, path-dependent, or cutoff-tainted subtree
 * replies), device-VRF-prefix cycle detection, hop/message budgets, and optimistic concurrency +
 * assumption consistency checks when merging options across device slices.
 */
public final class ReactiveMessenger {

  /** Handler invoked by {@link ReactiveMessenger} on cache misses for a valid, acyclic query. */
  @FunctionalInterface
  public interface QueryHandler {
    @Nonnull
    ReactiveReply handle(@Nonnull ReactiveQuery query, @Nonnull ReactiveMessenger messenger);
  }

  /** Result of merging multiple candidate {@link Option}s from distributed slices. */
  public static final class MergeResult {
    private final boolean _compatible;
    @Nonnull private final ImmutableList<StarLoomEdit> _mergedEdits;
    @Nonnull private final ImmutableSortedSet<SymbolicConstraint> _mergedAssumes;
    @Nonnull private final ImmutableSortedSet<SymbolicConstraint> _mergedObserved;
    @Nonnull private final ImmutableSortedSet<String> _mergedReadObjects;
    @Nonnull private final ImmutableSortedSet<String> _mergedWrittenObjects;
    @Nonnull private final ImmutableSortedSet<NetworkIntent> _mergedResidualViolations;
    @Nonnull private final ImmutableList<String> _writeWriteConflicts;
    @Nonnull private final ImmutableList<String> _assumptionConflicts;
    @Nonnull private final ImmutableSortedSet<String> _readWriteHazards;

    MergeResult(
        boolean compatible,
        List<StarLoomEdit> mergedEdits,
        Set<SymbolicConstraint> mergedAssumes,
        Set<SymbolicConstraint> mergedObserved,
        Set<String> mergedReadObjects,
        Set<String> mergedWrittenObjects,
        Set<NetworkIntent> mergedResidualViolations,
        List<String> writeWriteConflicts,
        List<String> assumptionConflicts,
        Set<String> readWriteHazards) {
      _compatible = compatible;
      _mergedEdits = ImmutableList.copyOf(mergedEdits);
      _mergedAssumes = ImmutableSortedSet.copyOf(mergedAssumes);
      _mergedObserved = ImmutableSortedSet.copyOf(mergedObserved);
      _mergedReadObjects = ImmutableSortedSet.copyOf(mergedReadObjects);
      _mergedWrittenObjects = ImmutableSortedSet.copyOf(mergedWrittenObjects);
      _mergedResidualViolations = ImmutableSortedSet.copyOf(mergedResidualViolations);
      _writeWriteConflicts = ImmutableList.copyOf(writeWriteConflicts);
      _assumptionConflicts = ImmutableList.copyOf(assumptionConflicts);
      _readWriteHazards = ImmutableSortedSet.copyOf(readWriteHazards);
    }

    /**
     * Returns {@code true} iff no write-write edit conflicts and no direct symbolic assumption
     * contradictions exist between the merged options.
     */
    public boolean isCompatible() {
      return _compatible;
    }

    @Nonnull
    public List<StarLoomEdit> getMergedEdits() {
      return _mergedEdits;
    }

    @Nonnull
    public SortedSet<SymbolicConstraint> getMergedAssumes() {
      return _mergedAssumes;
    }

    @Nonnull
    public SortedSet<SymbolicConstraint> getMergedObserved() {
      return _mergedObserved;
    }

    @Nonnull
    public SortedSet<String> getMergedReadObjects() {
      return _mergedReadObjects;
    }

    @Nonnull
    public SortedSet<String> getMergedWrittenObjects() {
      return _mergedWrittenObjects;
    }

    @Nonnull
    public SortedSet<NetworkIntent> getMergedResidualViolations() {
      return _mergedResidualViolations;
    }

    @Nonnull
    public List<String> getWriteWriteConflicts() {
      return _writeWriteConflicts;
    }

    @Nonnull
    public List<String> getAssumptionConflicts() {
      return _assumptionConflicts;
    }

    /**
     * Objects written by one option while read by another option; non-empty implies local slice
     * observations may be stale and require Stage 3 IBDP re-verification.
     */
    @Nonnull
    public SortedSet<String> getReadWriteHazards() {
      return _readWriteHazards;
    }

    public boolean hasReadWriteHazards() {
      return !_readWriteHazards.isEmpty();
    }
  }

  @Nonnull private final String _branchId;
  private final int _maxHopDepth;
  private final int _maxMessages;
  @Nonnull private final QueryHandler _handler;
  @Nonnull private final Map<String, ReactiveReply> _cache;
  @Nonnull private final Set<String> _activeCallStack;
  @Nonnull private final Set<String> _activeDevicePrefixStack;

  private int _totalDispatched;
  private int _cacheHits;
  private int _cycleCount;
  private int _depthCutoffs;
  private int _budgetCutoffs;
  private int _querySeq;

  public ReactiveMessenger(
      @Nonnull String branchId, int maxHopDepth, int maxMessages, @Nonnull QueryHandler handler) {
    _branchId = requireNonNull(branchId, "branchId");
    checkArgument(!_branchId.trim().isEmpty(), "branchId must not be blank");
    checkArgument(maxHopDepth >= 0, "maxHopDepth must be >= 0");
    checkArgument(maxMessages > 0, "maxMessages must be > 0");
    _maxHopDepth = maxHopDepth;
    _maxMessages = maxMessages;
    _handler = requireNonNull(handler, "handler");
    _cache = new LinkedHashMap<>();
    _activeCallStack = new LinkedHashSet<>();
    _activeDevicePrefixStack = new LinkedHashSet<>();
  }

  /** Allocates a deterministic unique query identifier scoped to this branch messenger. */
  @Nonnull
  public String nextQueryId() {
    _querySeq++;
    return _branchId + ":q" + _querySeq;
  }

  @Nonnull
  public String getBranchId() {
    return _branchId;
  }

  public int getMaxHopDepth() {
    return _maxHopDepth;
  }

  public int getMaxMessages() {
    return _maxMessages;
  }

  public int getTotalDispatched() {
    return _totalDispatched;
  }

  public int getCacheHits() {
    return _cacheHits;
  }

  public int getCycleCount() {
    return _cycleCount;
  }

  public int getDepthCutoffs() {
    return _depthCutoffs;
  }

  public int getBudgetCutoffs() {
    return _budgetCutoffs;
  }

  /** Returns {@code true} if any branch encountered a cycle, depth limit, or budget cutoff. */
  public boolean hasUnresolvedCutoffs() {
    return _cycleCount > 0 || _depthCutoffs > 0 || _budgetCutoffs > 0;
  }

  /** Dispatches a {@link ReactiveQuery} with fencing, caching, cycle, and budget enforcement. */
  @Nonnull
  public ReactiveReply dispatch(@Nonnull ReactiveQuery query) {
    requireNonNull(query, "query");

    // 1. Distributed epoch/branch fencing check.
    if (!_branchId.equals(query.getBranchId())) {
      return ReactiveReply.invalid(query, FailureReason.STALE_BRANCH);
    }

    String cacheKey = query.canonicalKey();
    String vrf = query.getScope().getVrf();
    SortedSet<Prefix> scopePrefixes = query.getScope().getAllMemberPrefixes();

    // 2. Cycle detection on both exact query and active (device, vrf, prefix) call chain.
    if (_activeCallStack.contains(cacheKey)
        || hasActiveDevicePrefixCycle(query.getTo(), vrf, scopePrefixes)) {
      _cycleCount++;
      return ReactiveReply.unknown(query, FailureReason.CYCLE);
    }

    // 3. Idempotent deduplication cache hit (only non-transient, cutoff-free replies are stored).
    ReactiveReply cached = _cache.get(cacheKey);
    if (cached != null) {
      _cacheHits++;
      return cached.reboundTo(query);
    }

    // 4. Hop depth and message budget bounds (transient cutoffs, never cached).
    if (query.getHopDepth() > _maxHopDepth) {
      _depthCutoffs++;
      return ReactiveReply.unknown(query, FailureReason.DEPTH_LIMIT);
    }
    if (_totalDispatched >= _maxMessages) {
      _budgetCutoffs++;
      return ReactiveReply.unknown(query, FailureReason.BUDGET_EXCEEDED);
    }

    _totalDispatched++;
    _activeCallStack.add(cacheKey);
    List<String> pushedDevicePrefixes = pushActiveDevicePrefixes(query, vrf, scopePrefixes);
    int cutoffsBefore = _cycleCount + _depthCutoffs + _budgetCutoffs;
    ReactiveReply reply;
    try {
      reply = requireNonNull(_handler.handle(query, this), "QueryHandler returned null reply");
    } finally {
      _activeCallStack.remove(cacheKey);
      _activeDevicePrefixStack.removeAll(pushedDevicePrefixes);
    }

    // Validate reply fencing against the originating query.
    if (!query.getBranchId().equals(reply.getBranchId())
        || !query.getQueryId().equals(reply.getQueryId())) {
      return ReactiveReply.invalid(query, FailureReason.STALE_BRANCH);
    }

    // Never cache replies whose subtree encountered transient cutoffs (cycle/depth/budget).
    boolean subtreeHadCutoffs = (_cycleCount + _depthCutoffs + _budgetCutoffs) > cutoffsBefore;
    if (reply.isCacheable() && !subtreeHadCutoffs) {
      _cache.put(cacheKey, reply);
    }
    return reply;
  }

  private boolean hasActiveDevicePrefixCycle(String targetDevice, String vrf, Set<Prefix> pfxs) {
    for (Prefix p : pfxs) {
      if (_activeDevicePrefixStack.contains(devicePrefixKey(targetDevice, vrf, p))) {
        return true;
      }
    }
    return false;
  }

  private List<String> pushActiveDevicePrefixes(ReactiveQuery query, String vrf, Set<Prefix> pfxs) {
    List<String> pushed = new ArrayList<>(pfxs.size() * 2);
    for (Prefix p : pfxs) {
      String fromKey = devicePrefixKey(query.getFrom(), vrf, p);
      if (_activeDevicePrefixStack.add(fromKey)) {
        pushed.add(fromKey);
      }
      String toKey = devicePrefixKey(query.getTo(), vrf, p);
      if (_activeDevicePrefixStack.add(toKey)) {
        pushed.add(toKey);
      }
    }
    return pushed;
  }

  private static String devicePrefixKey(String device, String vrf, Prefix prefix) {
    return device + "|" + vrf + "|" + prefix;
  }

  /**
   * Merges candidate {@link Option}s from one or more device slices, checking Write-Write conflicts
   * (including cross-slot delete-vs-mutate conflicts), Read-Write hazards on shared configuration
   * objects, and direct symbolic assumption contradictions.
   */
  @Nonnull
  public static MergeResult mergeOptions(@Nonnull Collection<Option> options) {
    List<StarLoomEdit> allEdits = new ArrayList<>();
    Set<SymbolicConstraint> mergedAssumes = new LinkedHashSet<>();
    Set<SymbolicConstraint> mergedObserved = new LinkedHashSet<>();
    Set<String> mergedReadObjects = new LinkedHashSet<>();
    Set<String> mergedWrittenObjects = new LinkedHashSet<>();
    Set<NetworkIntent> mergedResiduals = new LinkedHashSet<>();

    for (Option opt : options) {
      allEdits.addAll(opt.getEdits());
      mergedAssumes.addAll(opt.getAssume());
      mergedObserved.addAll(opt.getObserved());
      mergedReadObjects.addAll(opt.getReadObjects());
      mergedWrittenObjects.addAll(opt.getWrittenObjects());
      mergedResiduals.addAll(opt.getResidualViolations());
    }
    List<StarLoomEdit> normalized = StarLoomEdit.normalize(allEdits);

    // 1. Detect Write-Write conflicts on identical mutable slots and delete-vs-mutate collisions.
    Map<String, StarLoomEdit> byWriteSlot = new TreeMap<>();
    Set<String> deletedRmClauses = new HashSet<>();
    Set<String> deletedAclLines = new HashSet<>();
    List<String> conflicts = new ArrayList<>();

    for (StarLoomEdit edit : normalized) {
      String slot = writeSlotKey(edit);
      if (slot != null) {
        StarLoomEdit prev = byWriteSlot.get(slot);
        if (prev != null && !prev.canonicalKey().equals(edit.canonicalKey())) {
          conflicts.add(
              slot + ": [" + prev.getDescription() + "] vs [" + edit.getDescription() + "]");
        } else {
          byWriteSlot.put(slot, edit);
        }
      }
      if (edit.getKind() == StarLoomEdit.Kind.DELETE_RM_CLAUSE) {
        deletedRmClauses.add(rmClauseIdentity(edit));
      } else if (edit.getKind() == StarLoomEdit.Kind.DELETE_ACL_LINE) {
        deletedAclLines.add(aclLineIdentity(edit));
      }
    }

    for (StarLoomEdit edit : normalized) {
      switch (edit.getKind()) {
        case SET_RM_ATTRIBUTE:
        case REBIND_RM_OBJECT:
        case FLIP_RM_CLAUSE:
        case ADD_RM_CLAUSE:
          String rmClause = rmClauseIdentity(edit);
          if (deletedRmClauses.contains(rmClause)) {
            conflicts.add(rmClause + ": DELETE_RM_CLAUSE conflicts with " + edit.getDescription());
          }
          break;
        case FLIP_ACL_LINE:
        case ADD_ACL_LINE:
          String aclLine = aclLineIdentity(edit);
          if (deletedAclLines.contains(aclLine)) {
            conflicts.add(aclLine + ": DELETE_ACL_LINE conflicts with " + edit.getDescription());
          }
          break;
        default:
          break;
      }
    }

    // 2. Detect direct symbolic assumption contradictions across options.
    List<String> assumptionConflicts = detectAssumptionContradictions(mergedAssumes);

    // 3. Detect Read-Write hazards across distinct options (one writes what another reads).
    Set<String> hazards = new LinkedHashSet<>();
    List<Option> optList = new ArrayList<>(options);
    for (int i = 0; i < optList.size(); i++) {
      Option writer = optList.get(i);
      if (writer.getWrittenObjects().isEmpty()) {
        continue;
      }
      for (int j = 0; j < optList.size(); j++) {
        if (i == j) {
          continue;
        }
        Option reader = optList.get(j);
        for (String written : writer.getWrittenObjects()) {
          if (reader.getReadObjects().contains(written)) {
            hazards.add(written);
          }
        }
      }
    }

    boolean compatible = conflicts.isEmpty() && assumptionConflicts.isEmpty();
    return new MergeResult(
        compatible,
        normalized,
        mergedAssumes,
        mergedObserved,
        mergedReadObjects,
        mergedWrittenObjects,
        mergedResiduals,
        conflicts,
        assumptionConflicts,
        hazards);
  }

  private static List<String> detectAssumptionContradictions(
      Collection<SymbolicConstraint> assumes) {
    Map<String, List<SymbolicConstraint>> byCoordinate = new TreeMap<>();
    Set<String> absentRouteCoords = new HashSet<>();

    for (SymbolicConstraint c : assumes) {
      ObservationPoint lhs = c.getLhs();
      for (Prefix p : lhs.getTarget().getMembers()) {
        String routeCoord = lhs.getVrf() + "|" + lhs.getDevice() + "|" + lhs.getStage() + "|" + p;
        if (lhs.getField() == RouteField.PRESENT
            && ((c.getOp() == ConstraintOp.EQ && Boolean.FALSE.equals(c.getRhs().getBoolValue()))
                || (c.getOp() == ConstraintOp.NE
                    && Boolean.TRUE.equals(c.getRhs().getBoolValue())))) {
          absentRouteCoords.add(routeCoord);
        }
        String fieldCoord =
            routeCoord
                + "|"
                + lhs.getField()
                + "|"
                + (lhs.getQualifier() == null ? "" : lhs.getQualifier());
        byCoordinate.computeIfAbsent(fieldCoord, k -> new ArrayList<>()).add(c);
      }
    }

    List<String> conflicts = new ArrayList<>();
    // Check strict-absent vs attribute-present contradiction on identical route coordinates.
    for (SymbolicConstraint c : assumes) {
      ObservationPoint lhs = c.getLhs();
      RouteField field = lhs.getField();
      if (field == RouteField.PRESENT) {
        continue;
      }
      if ((field == RouteField.WAYPOINT_ALL_PATHS || field == RouteField.LOAD_BALANCING_MATCH)
          && c.getOp() == ConstraintOp.EQ
          && Boolean.FALSE.equals(c.getRhs().getBoolValue())) {
        continue;
      }
      for (Prefix p : lhs.getTarget().getMembers()) {
        String routeCoord = lhs.getVrf() + "|" + lhs.getDevice() + "|" + lhs.getStage() + "|" + p;
        if (absentRouteCoords.contains(routeCoord)) {
          conflicts.add(routeCoord + ": PRESENT==false conflicts with [" + c + "]");
        }
      }
    }

    // Check per-field equality, numeric interval, and set membership contradictions.
    for (Map.Entry<String, List<SymbolicConstraint>> entry : byCoordinate.entrySet()) {
      String coord = entry.getKey();
      List<SymbolicConstraint> group = entry.getValue();
      if (group.size() < 2) {
        continue;
      }
      checkEqualityAndSetContradictions(coord, group, conflicts);
      checkNumericIntervalContradictions(coord, group, conflicts);
    }
    return conflicts;
  }

  private static void checkEqualityAndSetContradictions(
      String coord, List<SymbolicConstraint> group, List<String> conflicts) {
    ConstraintValue requiredEq = null;
    Set<ConstraintValue> forbiddenEq = new HashSet<>();
    Set<String> requiredElements = new HashSet<>();
    Set<String> forbiddenElements = new HashSet<>();

    for (SymbolicConstraint c : group) {
      ConstraintOp op = c.getOp();
      ConstraintValue rhs = c.getRhs();
      if (rhs.getKind() == ConstraintValue.Kind.RELATIVE_REF) {
        continue;
      }
      if (op == ConstraintOp.EQ) {
        if (requiredEq != null && !requiredEq.equals(rhs)) {
          conflicts.add(coord + ": conflicting EQ values [" + requiredEq + "] vs [" + rhs + "]");
        }
        requiredEq = rhs;
      } else if (op == ConstraintOp.NE) {
        forbiddenEq.add(rhs);
      } else if (op == ConstraintOp.CONTAINS) {
        requiredElements.add(rhs.canonicalKey());
      } else if (op == ConstraintOp.NOT_CONTAINS) {
        forbiddenElements.add(rhs.canonicalKey());
      } else if (op == ConstraintOp.CONTAINS_ALL) {
        for (String s : rhs.getStringSet()) {
          requiredElements.add("STR:" + s);
        }
        rhs.getCommunitySet().forEach(cm -> requiredElements.add("COMM:" + cm));
      } else if (op == ConstraintOp.DISJOINT_FROM) {
        for (String s : rhs.getStringSet()) {
          forbiddenElements.add("STR:" + s);
        }
        rhs.getCommunitySet().forEach(cm -> forbiddenElements.add("COMM:" + cm));
      }
    }

    if (requiredEq != null && forbiddenEq.contains(requiredEq)) {
      conflicts.add(coord + ": value [" + requiredEq + "] both required (EQ) and forbidden (NE)");
    }
    if (!Collections.disjoint(requiredElements, forbiddenElements)) {
      conflicts.add(coord + ": element both required (CONTAINS) and forbidden (NOT_CONTAINS)");
    }
  }

  private static void checkNumericIntervalContradictions(
      String coord, List<SymbolicConstraint> group, List<String> conflicts) {
    long minVal = Long.MIN_VALUE;
    long maxVal = Long.MAX_VALUE;
    Set<Long> excluded = new HashSet<>();
    boolean hasNumeric = false;

    for (SymbolicConstraint c : group) {
      if (c.getRhs().getKind() != ConstraintValue.Kind.LONG) {
        continue;
      }
      long v = c.getRhs().getLongValue();
      hasNumeric = true;
      switch (c.getOp()) {
        case EQ:
          minVal = Math.max(minVal, v);
          maxVal = Math.min(maxVal, v);
          break;
        case GE:
          minVal = Math.max(minVal, v);
          break;
        case GT:
          minVal = v == Long.MAX_VALUE ? Long.MAX_VALUE : Math.max(minVal, v + 1L);
          if (v == Long.MAX_VALUE) {
            maxVal = Long.MIN_VALUE;
          }
          break;
        case LE:
          maxVal = Math.min(maxVal, v);
          break;
        case LT:
          maxVal = v == Long.MIN_VALUE ? Long.MIN_VALUE : Math.min(maxVal, v - 1L);
          if (v == Long.MIN_VALUE) {
            minVal = Long.MAX_VALUE;
          }
          break;
        case NE:
          excluded.add(v);
          break;
        default:
          break;
      }
    }

    if (!hasNumeric) {
      return;
    }
    if (minVal > maxVal || (minVal == maxVal && excluded.contains(minVal))) {
      conflicts.add(coord + ": unsatisfiable numeric interval [" + minVal + ", " + maxVal + "]");
    }
  }

  private static String rmClauseIdentity(StarLoomEdit edit) {
    return edit.getDevice()
        + "|"
        + edit.getTargetObject()
        + "|RM_CLAUSE|"
        + edit.getParams().get("seq");
  }

  private static String aclLineIdentity(StarLoomEdit edit) {
    Map<String, String> p = edit.getParams();
    String idx = p.getOrDefault("index", p.getOrDefault("lineIndex", ""));
    return edit.getDevice() + "|" + edit.getTargetObject() + "|ACL_LINE|" + idx;
  }

  /**
   * Identifies the logical single-writer slot of an edit across all edit domains so incompatible
   * concurrent writes are rejected before Stage 3 IBDP re-propagation.
   */
  private static String writeSlotKey(StarLoomEdit edit) {
    Map<String, String> p = edit.getParams();
    String vrf = p.getOrDefault("vrf", Configuration.DEFAULT_VRF_NAME);
    String base = edit.getDevice() + "|" + edit.getTargetObject();
    switch (edit.getKind()) {
      case ADD_EBGP_PEER:
      case ADD_IBGP_PEER:
        String peer = p.getOrDefault("peerDevice", edit.getTargetObject());
        String a = edit.getDevice().compareTo(peer) <= 0 ? edit.getDevice() : peer;
        String b = edit.getDevice().compareTo(peer) <= 0 ? peer : edit.getDevice();
        return a + "<->" + b + "|VRF|" + vrf + "|BGP_PEER";
      case ADD_BGP_NETWORK:
        return edit.getDevice() + "|VRF|" + vrf + "|BGP_NET|" + p.get("prefix");
      case ADD_STATIC_ROUTE:
      case DELETE_STATIC_ROUTE:
        String nh = p.getOrDefault("nextHopIp", "") + "|" + p.getOrDefault("nextHopInterface", "");
        return edit.getDevice() + "|VRF|" + vrf + "|STATIC|" + p.get("prefix") + "|" + nh;
      case SET_OSPF_COST:
        return base + "|OSPF_COST";
      case SET_OSPF_PASSIVE:
        return base + "|OSPF_PASSIVE";
      case SET_ISIS_METRIC:
        return base + "|ISIS_METRIC|" + p.getOrDefault("level", "both");
      case CREATE_PREFIX_LIST:
        return base + "|CREATE_PL";
      case CREATE_COMMUNITY_LIST:
        return base + "|CREATE_CL";
      case CREATE_ROUTE_MAP:
        return base + "|CREATE_RM";
      case CREATE_ACL:
        return base + "|CREATE_ACL";
      case ATTACH_PEER_POLICY:
      case DETACH_PEER_POLICY:
        return edit.getDevice()
            + "|VRF|"
            + vrf
            + "|PEER_POLICY|"
            + p.get("peerDevice")
            + "|"
            + p.get("direction");
      case ATTACH_INTERFACE_ACL:
      case DETACH_INTERFACE_ACL:
        return base + "|IFACE_ACL|" + p.get("direction");
      case ADD_PREFIX_LIST_ENTRY:
        return base
            + "|PL_ENTRY|"
            + p.get("prefix")
            + "|"
            + p.getOrDefault("ge", "")
            + "|"
            + p.getOrDefault("le", "");
      case ADD_COMMUNITY_LIST_ENTRY:
        return base + "|CL_ENTRY|" + p.get("community");
      case ADD_RM_CLAUSE:
      case DELETE_RM_CLAUSE:
      case FLIP_RM_CLAUSE:
        return rmClauseIdentity(edit);
      case REBIND_RM_OBJECT:
        return base
            + "|RM_REBIND|"
            + p.get("seq")
            + "|"
            + p.get("objectType")
            + "|"
            + p.get("oldObject");
      case SET_RM_ATTRIBUTE:
        return base + "|RM_ATTR|" + p.get("seq") + "|" + p.get("attribute");
      case ADD_ACL_LINE:
      case DELETE_ACL_LINE:
      case FLIP_ACL_LINE:
        return aclLineIdentity(edit);
      default:
        return null;
    }
  }
}
