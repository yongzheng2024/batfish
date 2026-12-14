package org.batfish.starloom.reactive;

import static com.google.common.base.Preconditions.checkArgument;
import static java.util.Objects.requireNonNull;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableSortedSet;
import java.math.BigInteger;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Collection;
import java.util.Collections;
import java.util.Deque;
import java.util.HashSet;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Locale;
import java.util.Map;
import java.util.Set;
import java.util.SortedSet;
import java.util.TreeMap;
import java.util.TreeSet;
import javax.annotation.Nonnull;
import javax.annotation.Nullable;
import org.batfish.datamodel.Configuration;
import org.batfish.datamodel.Prefix;
import org.batfish.starloom.model.NetworkIntent;
import org.batfish.starloom.model.ReactiveMessage.FailureReason;
import org.batfish.starloom.model.ReactiveMessage.Option;
import org.batfish.starloom.model.ReactiveMessage.QueryMode;
import org.batfish.starloom.model.ReactiveMessage.ReactiveQuery;
import org.batfish.starloom.model.ReactiveMessage.ReactiveReply;
import org.batfish.starloom.model.StarLoomEdit;
import org.batfish.starloom.model.SymbolicConstraint;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintOp;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintValue;
import org.batfish.starloom.model.SymbolicConstraint.ObservationPoint;
import org.batfish.starloom.model.SymbolicConstraint.ObservationStage;
import org.batfish.starloom.model.SymbolicConstraint.RouteField;

/**
 * Distributed reactive message dispatcher enforcing branch/endpoint fencing, idempotent
 * deduplication caching (without poisoning cache with transient, path-dependent, or cutoff-tainted
 * subtree replies), mode-aware device-VRF-prefix cycle detection, hop/message budgets, and
 * optimistic concurrency + assumption consistency checks when merging options across device slices.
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

  /**
   * Branch-independent memoization cache shared across multiple {@link ReactiveMessenger}
   * dispatches operating over the same immutable expansion state.
   *
   * <p>Stores only completely untainted replies (zero cycle, hop-depth, or budget cutoffs anywhere
   * in their derivation subtree) together with their exact {@code maxRelativeDepth} and {@code
   * touchedDevicePrefixes}, ensuring sound reuse without masking cycles or hop-depth limits.
   */
  public static final class SharedReplyCache {
    static final class Entry {
      final ReactiveReply reply;
      final int maxRelativeDepth;
      final Set<String> touchedDevicePrefixes;

      Entry(ReactiveReply reply, int maxRelativeDepth, Set<String> touchedDevicePrefixes) {
        this.reply = reply;
        this.maxRelativeDepth = maxRelativeDepth;
        this.touchedDevicePrefixes = touchedDevicePrefixes;
      }
    }

    private final Map<String, Entry> _entries = new LinkedHashMap<>();

    @Nullable
    Entry get(String key) {
      return _entries.get(key);
    }

    void put(String key, Entry entry) {
      _entries.put(key, entry);
    }

    public int size() {
      return _entries.size();
    }
  }

  private static final class FrameState {
    boolean tainted;
    final int entryHopDepth;
    int maxDescendantHopDepth;
    final Set<String> touchedDevicePrefixes = new HashSet<>();

    FrameState(int entryHopDepth) {
      this.entryHopDepth = entryHopDepth;
      this.maxDescendantHopDepth = entryHopDepth;
    }
  }

  @Nonnull private final String _branchId;
  private final int _maxHopDepth;
  private final int _maxMessages;
  @Nonnull private final QueryHandler _handler;
  @Nonnull private final Map<String, SharedReplyCache.Entry> _cache;
  @Nullable private final SharedReplyCache _sharedCache;
  @Nonnull private final Set<String> _activeCallStack;
  @Nonnull private final Set<String> _activeDevicePrefixStack;
  @Nonnull private final Deque<FrameState> _frameStack;

  private int _totalDispatched;
  private int _cacheHits;
  private int _cycleCount;
  private int _depthCutoffs;
  private int _budgetCutoffs;
  private int _querySeq;
  private int _maxObservedHopDepth;

  public ReactiveMessenger(
      @Nonnull String branchId, int maxHopDepth, int maxMessages, @Nonnull QueryHandler handler) {
    this(branchId, maxHopDepth, maxMessages, handler, null);
  }

  public ReactiveMessenger(
      @Nonnull String branchId,
      int maxHopDepth,
      int maxMessages,
      @Nonnull QueryHandler handler,
      @Nullable SharedReplyCache sharedCache) {
    _branchId = requireNonNull(branchId, "branchId");
    checkArgument(!_branchId.trim().isEmpty(), "branchId must not be blank");
    checkArgument(maxHopDepth >= 0, "maxHopDepth must be >= 0");
    checkArgument(maxMessages > 0, "maxMessages must be > 0");
    _maxHopDepth = maxHopDepth;
    _maxMessages = maxMessages;
    _handler = requireNonNull(handler, "handler");
    _cache = new LinkedHashMap<>();
    _sharedCache = sharedCache;
    _activeCallStack = new LinkedHashSet<>();
    _activeDevicePrefixStack = new LinkedHashSet<>();
    _frameStack = new ArrayDeque<>();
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

  /** Returns the deepest hop depth observed across all dispatched queries and reused subtrees. */
  public int getMaxObservedHopDepth() {
    return _maxObservedHopDepth;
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

    // 2. Mode-aware cycle detection:
    // - Always reject exact recursive replay of an active query (both REQUEST and OFFER).
    // - For REQUEST, check whether target provider (to) is already active on (vrf, prefix).
    // - For OFFER, check whether offering provider (from) is already active on (vrf, prefix) so an
    //   active consumer (to) can evaluate incoming candidate offers without false cycle cutoffs.
    String probedEndpoint = query.getMode() == QueryMode.REQUEST ? query.getTo() : query.getFrom();
    if (_activeCallStack.contains(cacheKey)
        || hasActiveDevicePrefixCycle(probedEndpoint, vrf, scopePrefixes)) {
      _cycleCount++;
      taintActiveAncestors();
      return ReactiveReply.unknown(query, FailureReason.CYCLE);
    }

    // 3. Idempotent deduplication cache hit (only non-transient, cutoff-free replies are stored,
    // and both local and shared hits enforce hop-depth, active-frame, and caller cycle guards).
    SharedReplyCache.Entry localCached = _cache.get(cacheKey);
    if (localCached != null && canReuseCacheEntry(query, localCached, vrf, scopePrefixes)) {
      _cacheHits++;
      int reachedDepth = query.getHopDepth() + localCached.maxRelativeDepth;
      if (reachedDepth > _maxObservedHopDepth) {
        _maxObservedHopDepth = reachedDepth;
      }
      propagateSubtreeStatsToAncestors(reachedDepth, localCached.touchedDevicePrefixes);
      return localCached.reply.reboundTo(query);
    }

    String sharedKey = _sharedCache == null ? null : query.sharedCacheKey();
    if (_sharedCache != null && sharedKey != null) {
      SharedReplyCache.Entry shared = _sharedCache.get(sharedKey);
      if (shared != null && canReuseCacheEntry(query, shared, vrf, scopePrefixes)) {
        _cacheHits++;
        int reachedDepth = query.getHopDepth() + shared.maxRelativeDepth;
        if (reachedDepth > _maxObservedHopDepth) {
          _maxObservedHopDepth = reachedDepth;
        }
        propagateSubtreeStatsToAncestors(reachedDepth, shared.touchedDevicePrefixes);
        return shared.reply.reboundTo(query);
      }
    }

    // 4. Hop depth and message budget bounds (transient cutoffs, never cached).
    if (query.getHopDepth() > _maxHopDepth) {
      _depthCutoffs++;
      taintActiveAncestors();
      return ReactiveReply.unknown(query, FailureReason.DEPTH_LIMIT);
    }
    if (_totalDispatched >= _maxMessages) {
      _budgetCutoffs++;
      taintActiveAncestors();
      return ReactiveReply.unknown(query, FailureReason.BUDGET_EXCEEDED);
    }

    _totalDispatched++;
    if (query.getHopDepth() > _maxObservedHopDepth) {
      _maxObservedHopDepth = query.getHopDepth();
    }
    _activeCallStack.add(cacheKey);
    List<String> pushedDevicePrefixes = pushActiveDevicePrefixes(query, vrf, scopePrefixes);
    FrameState currentFrame = new FrameState(query.getHopDepth());
    for (Prefix p : scopePrefixes) {
      currentFrame.touchedDevicePrefixes.add(devicePrefixKey(probedEndpoint, vrf, p));
    }
    _frameStack.push(currentFrame);

    ReactiveReply reply;
    try {
      reply = requireNonNull(_handler.handle(query, this), "QueryHandler returned null reply");
    } finally {
      _frameStack.pop();
      _activeCallStack.remove(cacheKey);
      _activeDevicePrefixStack.removeAll(pushedDevicePrefixes);
    }

    // Propagate subtree depth & visited device-prefixes to active parent frames.
    if (currentFrame.maxDescendantHopDepth > _maxObservedHopDepth) {
      _maxObservedHopDepth = currentFrame.maxDescendantHopDepth;
    }
    propagateSubtreeStatsToAncestors(
        currentFrame.maxDescendantHopDepth, currentFrame.touchedDevicePrefixes);

    // Validate complete reply fencing (branchId, queryId, and reversed sender/recipient).
    if (!query.getBranchId().equals(reply.getBranchId())
        || !query.getQueryId().equals(reply.getQueryId())
        || !query.getTo().equals(reply.getFrom())
        || !query.getFrom().equals(reply.getTo())) {
      return ReactiveReply.invalid(query, FailureReason.STALE_BRANCH);
    }

    // Propagate both local and handler-reported transient cutoffs to all active ancestors.
    boolean replyIsTransient =
        reply.getReason() != null && reply.getReason().isTransientOrPathDependent();
    if (replyIsTransient || currentFrame.tainted) {
      taintActiveAncestors();
    } else if (reply.isCacheable()) {
      int relDepth = Math.max(0, currentFrame.maxDescendantHopDepth - currentFrame.entryHopDepth);
      SharedReplyCache.Entry entry =
          new SharedReplyCache.Entry(
              reply, relDepth, new HashSet<>(currentFrame.touchedDevicePrefixes));
      _cache.put(cacheKey, entry);
      if (_sharedCache != null && sharedKey != null) {
        _sharedCache.put(sharedKey, entry);
      }
    }
    return reply;
  }

  private boolean canReuseCacheEntry(
      ReactiveQuery query, SharedReplyCache.Entry entry, String vrf, Set<Prefix> scopePrefixes) {
    if (query.getHopDepth() + entry.maxRelativeDepth > _maxHopDepth) {
      return false;
    }
    if (!isDisjointFromActiveFrames(entry.touchedDevicePrefixes)) {
      return false;
    }
    if (query.getMode() == QueryMode.REQUEST) {
      for (Prefix p : scopePrefixes) {
        if (entry.touchedDevicePrefixes.contains(devicePrefixKey(query.getFrom(), vrf, p))) {
          return false;
        }
      }
    }
    return true;
  }

  private void taintActiveAncestors() {
    for (FrameState frame : _frameStack) {
      frame.tainted = true;
    }
  }

  private boolean isDisjointFromActiveFrames(Set<String> touched) {
    if (_activeDevicePrefixStack.isEmpty() || touched.isEmpty()) {
      return true;
    }
    for (String key : touched) {
      if (_activeDevicePrefixStack.contains(key)) {
        return false;
      }
    }
    return true;
  }

  private void propagateSubtreeStatsToAncestors(int maxHopDepth, Set<String> touched) {
    for (FrameState frame : _frameStack) {
      if (maxHopDepth > frame.maxDescendantHopDepth) {
        frame.maxDescendantHopDepth = maxHopDepth;
      }
      frame.touchedDevicePrefixes.addAll(touched);
    }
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
      if (query.getMode() == QueryMode.REQUEST) {
        String fromKey = devicePrefixKey(query.getFrom(), vrf, p);
        if (_activeDevicePrefixStack.add(fromKey)) {
          pushed.add(fromKey);
        }
        String toKey = devicePrefixKey(query.getTo(), vrf, p);
        if (_activeDevicePrefixStack.add(toKey)) {
          pushed.add(toKey);
        }
      } else {
        // OFFER probes candidate provider (from) while consumer (to) may already be active.
        String providerKey = devicePrefixKey(query.getFrom(), vrf, p);
        if (_activeDevicePrefixStack.add(providerKey)) {
          pushed.add(providerKey);
        }
      }
    }
    return pushed;
  }

  private static String devicePrefixKey(String device, String vrf, Prefix prefix) {
    return device + "|" + vrf + "|" + prefix;
  }

  /**
   * Merges candidate {@link Option}s from one or more device slices, checking Write-Write conflicts
   * (including cross-slot delete-vs-mutate, static selector overlaps, and ACL positional shifts),
   * Read-Write hazards on shared configuration objects, and direct symbolic assumption
   * contradictions.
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

    // 1. Detect Write-Write conflicts on single-writer slots and cross-edit interactions.
    Map<String, StarLoomEdit> byWriteSlot = new TreeMap<>();
    Set<String> deletedRmClauses = new HashSet<>();
    Map<String, List<StarLoomEdit>> staticAddsByScope = new LinkedHashMap<>();
    Map<String, List<StarLoomEdit>> staticDeletesByScope = new LinkedHashMap<>();
    Map<String, List<StarLoomEdit>> aclEditsByTarget = new LinkedHashMap<>();
    List<String> conflicts = new ArrayList<>();

    for (StarLoomEdit edit : normalized) {
      for (String slot : writeSlotKeys(edit)) {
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
      } else if (edit.getKind() == StarLoomEdit.Kind.ADD_STATIC_ROUTE) {
        staticAddsByScope.computeIfAbsent(staticScopeKey(edit), k -> new ArrayList<>()).add(edit);
      } else if (edit.getKind() == StarLoomEdit.Kind.DELETE_STATIC_ROUTE) {
        staticDeletesByScope
            .computeIfAbsent(staticScopeKey(edit), k -> new ArrayList<>())
            .add(edit);
      } else if (edit.getKind() == StarLoomEdit.Kind.ADD_ACL_LINE
          || edit.getKind() == StarLoomEdit.Kind.DELETE_ACL_LINE
          || edit.getKind() == StarLoomEdit.Kind.FLIP_ACL_LINE) {
        aclEditsByTarget
            .computeIfAbsent(
                edit.getDevice() + "|" + edit.getTargetObject(), k -> new ArrayList<>())
            .add(edit);
      }
    }

    // 1b. Route-map clause delete-vs-mutate conflicts.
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
        default:
          break;
      }
    }

    // 1c. Static route add-vs-delete selector overlap conflicts.
    for (Map.Entry<String, List<StarLoomEdit>> e : staticAddsByScope.entrySet()) {
      List<StarLoomEdit> deletes = staticDeletesByScope.get(e.getKey());
      if (deletes == null) {
        continue;
      }
      for (StarLoomEdit add : e.getValue()) {
        for (StarLoomEdit del : deletes) {
          if (staticDeleteMatchesAdd(del, add)) {
            conflicts.add(
                e.getKey()
                    + ": ["
                    + add.getDescription()
                    + "] conflicts with ["
                    + del.getDescription()
                    + "]");
          }
        }
      }
    }

    // 1d. ACL positional index shift and delete-vs-mutate conflicts.
    for (Map.Entry<String, List<StarLoomEdit>> e : aclEditsByTarget.entrySet()) {
      List<StarLoomEdit> aclEdits = e.getValue();
      for (int i = 0; i < aclEdits.size(); i++) {
        StarLoomEdit first = aclEdits.get(i);
        if (first.getKind() != StarLoomEdit.Kind.DELETE_ACL_LINE
            && first.getKind() != StarLoomEdit.Kind.ADD_ACL_LINE) {
          continue;
        }
        Integer shiftIdx = parseAclIndex(first);
        if (shiftIdx == null) {
          continue;
        }
        for (int j = 0; j < aclEdits.size(); j++) {
          if (i == j) {
            continue;
          }
          StarLoomEdit other = aclEdits.get(j);
          if (first.canonicalKey().equals(other.canonicalKey())) {
            continue;
          }
          Integer otherIdx = parseAclIndex(other);
          if (otherIdx != null && otherIdx >= shiftIdx) {
            conflicts.add(
                e.getKey()
                    + ": ["
                    + first.getDescription()
                    + "] shifts/conflicts with ["
                    + other.getDescription()
                    + "]");
          }
        }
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
        if (lhs.getField() == RouteField.PRESENT && isBooleanFalse(c)) {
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
      if (lhs.getStage() == ObservationStage.FORWARDING
          && (field == RouteField.WAYPOINT_ALL_PATHS
              || field == RouteField.LOAD_BALANCING_MATCH
              || field == RouteField.DATA_PLANE_PERMITTED)
          && isBooleanFalse(c)) {
        continue;
      }
      for (Prefix p : lhs.getTarget().getMembers()) {
        String routeCoord = lhs.getVrf() + "|" + lhs.getDevice() + "|" + lhs.getStage() + "|" + p;
        if (absentRouteCoords.contains(routeCoord)) {
          conflicts.add(routeCoord + ": PRESENT==false conflicts with [" + c + "]");
        }
      }
    }

    // Check per-field equality, set membership, and numeric interval contradictions.
    for (Map.Entry<String, List<SymbolicConstraint>> entry : byCoordinate.entrySet()) {
      String coord = entry.getKey();
      List<SymbolicConstraint> group = entry.getValue();
      checkNumericIntervalContradictions(coord, group, conflicts);
      if (group.size() < 2) {
        continue;
      }
      checkEqualityAndSetContradictions(coord, group, conflicts);
    }
    return conflicts;
  }

  private static boolean isBooleanFalse(SymbolicConstraint c) {
    if (c.getRhs().getKind() != ConstraintValue.Kind.BOOLEAN) {
      return false;
    }
    return (c.getOp() == ConstraintOp.EQ && Boolean.FALSE.equals(c.getRhs().getBoolValue()))
        || (c.getOp() == ConstraintOp.NE && Boolean.TRUE.equals(c.getRhs().getBoolValue()));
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
      if (rhs.getKind() == ConstraintValue.Kind.BOOLEAN) {
        ConstraintValue normalizedBool = ConstraintValue.ofBool(!isBooleanFalse(c));
        if (requiredEq != null && !requiredEq.equals(normalizedBool)) {
          conflicts.add(coord + ": conflicting boolean constraints");
        }
        requiredEq = normalizedBool;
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

    // Validate exact set equality against required and forbidden element constraints.
    if (requiredEq != null
        && (requiredEq.getKind() == ConstraintValue.Kind.STRING_SET
            || requiredEq.getKind() == ConstraintValue.Kind.COMMUNITY_SET)) {
      Set<String> exactMembers = new HashSet<>();
      for (String s : requiredEq.getStringSet()) {
        exactMembers.add("STR:" + s);
      }
      requiredEq.getCommunitySet().forEach(cm -> exactMembers.add("COMM:" + cm));
      for (String req : requiredElements) {
        if (!exactMembers.contains(req)) {
          conflicts.add(coord + ": exact set " + requiredEq + " does not contain required " + req);
        }
      }
      for (String forb : forbiddenElements) {
        if (exactMembers.contains(forb)) {
          conflicts.add(coord + ": exact set " + requiredEq + " contains forbidden " + forb);
        }
      }
    }
  }

  private static void checkNumericIntervalContradictions(
      String coord, List<SymbolicConstraint> group, List<String> conflicts) {
    long minVal = Long.MIN_VALUE;
    long maxVal = Long.MAX_VALUE;
    Set<Long> excluded = new HashSet<>();
    boolean hasNumeric = false;
    boolean impossible = false;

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
          if (v == Long.MAX_VALUE) {
            impossible = true;
          } else {
            minVal = Math.max(minVal, v + 1L);
          }
          break;
        case LE:
          maxVal = Math.min(maxVal, v);
          break;
        case LT:
          if (v == Long.MIN_VALUE) {
            impossible = true;
          } else {
            maxVal = Math.min(maxVal, v - 1L);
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
    if (impossible || minVal > maxVal) {
      conflicts.add(coord + ": unsatisfiable numeric interval [" + minVal + ", " + maxVal + "]");
      return;
    }
    if (!excluded.isEmpty()) {
      long excludedInRange = 0L;
      for (long ex : excluded) {
        if (ex >= minVal && ex <= maxVal) {
          excludedInRange++;
        }
      }
      BigInteger intervalCount =
          BigInteger.valueOf(maxVal).subtract(BigInteger.valueOf(minVal)).add(BigInteger.ONE);
      if (BigInteger.valueOf(excludedInRange).compareTo(intervalCount) >= 0) {
        conflicts.add(
            coord + ": excluded values cover entire interval [" + minVal + "," + maxVal + "]");
      }
    }
  }

  private static String staticScopeKey(StarLoomEdit edit) {
    Map<String, String> p = edit.getParams();
    String vrf = p.getOrDefault("vrf", Configuration.DEFAULT_VRF_NAME);
    return edit.getDevice() + "|VRF|" + vrf + "|STATIC|" + p.get("prefix");
  }

  private static boolean staticDeleteMatchesAdd(StarLoomEdit del, StarLoomEdit add) {
    Map<String, String> dp = del.getParams();
    Map<String, String> ap = add.getParams();
    String delNhIp = dp.get("nextHopIp");
    if (delNhIp != null && !delNhIp.trim().isEmpty()) {
      if (!delNhIp.trim().equals(ap.get("nextHopIp"))) {
        return false;
      }
    }
    String delNhIface = dp.get("nextHopInterface");
    if (delNhIface != null && !delNhIface.trim().isEmpty()) {
      if (!delNhIface.trim().equals(ap.get("nextHopInterface"))) {
        return false;
      }
    }
    String delAdmin = dp.get("admin");
    if (delAdmin != null && !delAdmin.trim().isEmpty()) {
      String addAdmin = ap.getOrDefault("admin", "1").trim();
      if (!delAdmin.trim().equals(addAdmin)) {
        return false;
      }
    }
    return true;
  }

  private static String rmClauseIdentity(StarLoomEdit edit) {
    return edit.getDevice()
        + "|"
        + edit.getTargetObject()
        + "|RM_CLAUSE|"
        + edit.getParams().get("seq");
  }

  @Nullable
  private static Integer parseAclIndex(StarLoomEdit edit) {
    Map<String, String> p = edit.getParams();
    String raw = p.getOrDefault("index", p.get("lineIndex"));
    if (raw == null || raw.trim().isEmpty()) {
      return null;
    }
    try {
      return Integer.parseInt(raw.trim());
    } catch (NumberFormatException e) {
      return null;
    }
  }

  private static String normalizePeerDirection(@Nullable String raw) {
    if (raw == null) {
      return "";
    }
    String d = raw.trim().toLowerCase(Locale.ROOT);
    if ("import".equals(d) || "in".equals(d)) {
      return "in";
    }
    if ("export".equals(d) || "out".equals(d)) {
      return "out";
    }
    return d;
  }

  private static String normalizeAclDirection(@Nullable String raw) {
    if (raw == null) {
      return "";
    }
    String d = raw.trim().toLowerCase(Locale.ROOT);
    if ("incoming".equals(d) || "in".equals(d)) {
      return "in";
    }
    if ("outgoing".equals(d) || "out".equals(d)) {
      return "out";
    }
    return d;
  }

  private static String normalizeRouteMapAttribute(@Nullable String raw) {
    if (raw == null) {
      return "";
    }
    String a = raw.trim().toLowerCase(Locale.ROOT);
    if ("metric".equals(a)) {
      return "med";
    }
    return a;
  }

  private static String normalizePrefixRangeKey(Map<String, String> p) {
    String rawPfx = p.get("prefix");
    if (rawPfx == null) {
      return "";
    }
    String geStr = p.get("ge");
    String leStr = p.get("le");
    try {
      Prefix pfx = Prefix.parse(rawPfx.trim());
      int baseLen = pfx.getPrefixLength();
      boolean hasGe = geStr != null && !geStr.trim().isEmpty();
      boolean hasLe = leStr != null && !leStr.trim().isEmpty();
      int minLen = hasGe ? Integer.parseInt(geStr.trim()) : baseLen;
      int maxLen;
      if (hasLe) {
        maxLen = Integer.parseInt(leStr.trim());
      } else if (hasGe) {
        maxLen = Prefix.MAX_PREFIX_LENGTH;
      } else {
        maxLen = baseLen;
      }
      return pfx + "|" + minLen + ".." + maxLen;
    } catch (IllegalArgumentException e) {
      return rawPfx.trim()
          + "|ge="
          + (geStr == null ? "" : geStr.trim())
          + "|le="
          + (leStr == null ? "" : leStr.trim());
    }
  }

  private static String normalizeCommunitySetKey(Map<String, String> p) {
    String raw = p.getOrDefault("communities", p.getOrDefault("community", ""));
    Set<String> sorted = new TreeSet<>();
    for (String token : raw.split("[,\\s]+")) {
      String trimmed = token.trim();
      if (!trimmed.isEmpty()) {
        sorted.add(trimmed);
      }
    }
    return sorted.toString();
  }

  /**
   * Identifies the logical single-writer slot(s) of an edit across all edit domains so incompatible
   * concurrent writes are rejected before Stage 3 IBDP re-propagation.
   */
  private static List<String> writeSlotKeys(StarLoomEdit edit) {
    Map<String, String> p = edit.getParams();
    String vrf = p.getOrDefault("vrf", Configuration.DEFAULT_VRF_NAME);
    String base = edit.getDevice() + "|" + edit.getTargetObject();
    switch (edit.getKind()) {
      case ADD_EBGP_PEER:
      case ADD_IBGP_PEER:
        String peer = p.getOrDefault("peerDevice", edit.getTargetObject());
        String a = edit.getDevice().compareTo(peer) <= 0 ? edit.getDevice() : peer;
        String b = edit.getDevice().compareTo(peer) <= 0 ? peer : edit.getDevice();
        return Collections.singletonList(a + "<->" + b + "|VRF|" + vrf + "|BGP_PEER");
      case ADD_BGP_NETWORK:
        return Collections.singletonList(
            edit.getDevice() + "|VRF|" + vrf + "|BGP_NET|" + p.get("prefix"));
      case ADD_STATIC_ROUTE:
        String nh =
            p.getOrDefault("nextHopIp", "")
                + "|"
                + p.getOrDefault("nextHopInterface", "")
                + "|"
                + p.getOrDefault("admin", "1");
        return Collections.singletonList(staticScopeKey(edit) + "|ADD|" + nh);
      case DELETE_STATIC_ROUTE:
        return Collections.emptyList();
      case SET_OSPF_COST:
        return Collections.singletonList(base + "|OSPF_COST");
      case SET_OSPF_PASSIVE:
        return Collections.singletonList(base + "|OSPF_PASSIVE");
      case SET_ISIS_METRIC:
        String level = p.getOrDefault("level", "both").trim().toLowerCase(Locale.ROOT);
        if ("both".equals(level) || level.isEmpty()) {
          return ImmutableList.of(base + "|ISIS_METRIC|l1", base + "|ISIS_METRIC|l2");
        }
        if ("level-1".equals(level) || "l1".equals(level)) {
          return Collections.singletonList(base + "|ISIS_METRIC|l1");
        }
        if ("level-2".equals(level) || "l2".equals(level)) {
          return Collections.singletonList(base + "|ISIS_METRIC|l2");
        }
        return Collections.singletonList(base + "|ISIS_METRIC|" + level);
      case CREATE_PREFIX_LIST:
        return Collections.singletonList(base + "|CREATE_PL");
      case CREATE_COMMUNITY_LIST:
        return Collections.singletonList(base + "|CREATE_CL");
      case CREATE_ROUTE_MAP:
        return Collections.singletonList(base + "|CREATE_RM");
      case CREATE_ACL:
        return Collections.singletonList(base + "|CREATE_ACL");
      case ATTACH_PEER_POLICY:
      case DETACH_PEER_POLICY:
        return Collections.singletonList(
            edit.getDevice()
                + "|VRF|"
                + vrf
                + "|PEER_POLICY|"
                + p.get("peerDevice")
                + "|"
                + normalizePeerDirection(p.get("direction")));
      case ATTACH_INTERFACE_ACL:
      case DETACH_INTERFACE_ACL:
        return Collections.singletonList(
            base + "|IFACE_ACL|" + normalizeAclDirection(p.get("direction")));
      case ADD_PREFIX_LIST_ENTRY:
        return Collections.singletonList(base + "|PL_ENTRY|" + normalizePrefixRangeKey(p));
      case ADD_COMMUNITY_LIST_ENTRY:
        return Collections.singletonList(base + "|CL_ENTRY|" + normalizeCommunitySetKey(p));
      case ADD_RM_CLAUSE:
      case DELETE_RM_CLAUSE:
      case FLIP_RM_CLAUSE:
        return Collections.singletonList(rmClauseIdentity(edit));
      case REBIND_RM_OBJECT:
        String objType =
            p.getOrDefault("objectType", "prefix_list").trim().toLowerCase(Locale.ROOT);
        return Collections.singletonList(
            base + "|RM_REBIND|" + p.get("seq") + "|" + objType + "|" + p.get("oldObject"));
      case SET_RM_ATTRIBUTE:
        return Collections.singletonList(
            base
                + "|RM_ATTR|"
                + p.get("seq")
                + "|"
                + normalizeRouteMapAttribute(p.get("attribute")));
      case ADD_ACL_LINE:
      case DELETE_ACL_LINE:
      case FLIP_ACL_LINE:
        Integer idx = parseAclIndex(edit);
        return idx == null
            ? Collections.emptyList()
            : Collections.singletonList(base + "|ACL_LINE|" + idx);
      default:
        return Collections.emptyList();
    }
  }
}
