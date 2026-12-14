package org.batfish.starloom.reactive;

import static com.google.common.base.Preconditions.checkArgument;
import static java.util.Objects.requireNonNull;

import com.google.common.collect.ImmutableList;
import java.util.ArrayList;
import java.util.Collection;
import java.util.Comparator;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import javax.annotation.Nonnull;
import org.batfish.datamodel.Prefix;
import org.batfish.starloom.model.NetworkIntent;
import org.batfish.starloom.model.PrefixTarget;
import org.batfish.starloom.model.ReactiveMessage.FailureReason;
import org.batfish.starloom.model.ReactiveMessage.Option;
import org.batfish.starloom.model.ReactiveMessage.QueryMode;
import org.batfish.starloom.model.ReactiveMessage.ReactiveQuery;
import org.batfish.starloom.model.ReactiveMessage.ReactiveReply;
import org.batfish.starloom.model.StarLoomEdit;
import org.batfish.starloom.model.SymbolicConstraint;
import org.batfish.starloom.model.SymbolicConstraint.ObservationPoint;
import org.batfish.starloom.sim.BatfishSimulationAdapter.SimulationSnapshot;
import org.batfish.starloom.sim.PolicySliceInspector;

/**
 * Pure-Java, pluggable single-device {@link ReactiveMessenger.QueryHandler} coordinating all
 * registered {@link ReactiveRepairContributor}s over one immutable {@link SimulationSnapshot}.
 *
 * <p>Enforces pointwise universal (conjunctive) semantics over multi-prefix {@link PrefixTarget}s
 * and multi-constraint {@code prove} sets by merging per-member candidate options through {@link
 * ReactiveMessenger#mergeOptions}, rejecting write-write edit conflicts and contradictory symbolic
 * assumptions before Stage 3 IBDP re-propagation.
 */
public final class ReactiveDeviceHandler implements ReactiveMessenger.QueryHandler {

  public static final int DEFAULT_MAX_OPTIONS_PER_GOAL = 24;
  public static final int DEFAULT_MAX_COMBINED_OPTIONS = 48;

  @Nonnull private final ReactiveContext _ctx;
  @Nonnull private final ImmutableList<ReactiveRepairContributor> _contributors;
  private final int _maxOptionsPerGoal;
  private final int _maxCombinedOptions;

  /** Creates a handler with all five built-in protocol/data-plane contributors. */
  public ReactiveDeviceHandler(
      @Nonnull SimulationSnapshot snapshot,
      @Nonnull PolicySliceInspector inspector,
      @Nonnull List<NetworkIntent> intactIntents) {
    this(
        new ReactiveContext(snapshot, inspector, intactIntents),
        defaultContributors(),
        DEFAULT_MAX_OPTIONS_PER_GOAL,
        DEFAULT_MAX_COMBINED_OPTIONS);
  }

  /** Creates a handler with a custom pluggable list of {@link ReactiveRepairContributor}s. */
  public ReactiveDeviceHandler(
      @Nonnull ReactiveContext ctx,
      @Nonnull List<ReactiveRepairContributor> contributors,
      int maxOptionsPerGoal,
      int maxCombinedOptions) {
    _ctx = requireNonNull(ctx, "ctx");
    _contributors = ImmutableList.copyOf(requireNonNull(contributors, "contributors"));
    checkArgument(!_contributors.isEmpty(), "At least one ReactiveRepairContributor is required");
    checkArgument(maxOptionsPerGoal > 0, "maxOptionsPerGoal must be > 0");
    checkArgument(maxCombinedOptions > 0, "maxCombinedOptions must be > 0");
    _maxOptionsPerGoal = maxOptionsPerGoal;
    _maxCombinedOptions = maxCombinedOptions;
  }

  /** Returns the five default protocol-agnostic contributors covering all StarLoom edit domains. */
  @Nonnull
  public static List<ReactiveRepairContributor> defaultContributors() {
    return ImmutableList.of(
        new BgpPolicyRepairContributor(),
        new MissingChannelRepairContributor(),
        new IgpRepairContributor(),
        new StaticRouteRepairContributor(),
        new AclRepairContributor());
  }

  @Nonnull
  public ReactiveContext getContext() {
    return _ctx;
  }

  @Nonnull
  public List<ReactiveRepairContributor> getContributors() {
    return _contributors;
  }

  @Override
  @Nonnull
  public ReactiveReply handle(@Nonnull ReactiveQuery query, @Nonnull ReactiveMessenger messenger) {
    requireNonNull(query, "query");
    requireNonNull(messenger, "messenger");

    // 1. Short-circuit if every demanded constraint already holds on this snapshot.
    if (_ctx.getEvaluator().evaluateAll(query.getProve())) {
      return ReactiveReply.observed(query, query.getProve());
    }

    // 2. Reject directly contradictory or transitively unsatisfiable goal sets across all members
    // before pruning already-satisfied constraints.
    Option proveEnvelope =
        new Option(
            "prove_check",
            query.getProve(),
            ImmutableList.of(),
            ImmutableList.of(),
            ImmutableList.of(),
            ImmutableList.of(),
            ImmutableList.of());
    if (!ReactiveMessenger.mergeOptions(ImmutableList.of(proveEnvelope)).isCompatible()
        || !ReactiveAnalysisSupport.areNumericConstraintsSatisfiable(query.getProve())) {
      return ReactiveReply.unknown(query, FailureReason.NO_WITNESS);
    }

    if (query.getMode() == QueryMode.OFFER) {
      return handleOffer(query, messenger);
    }
    return handleRequest(query, messenger);
  }

  private ReactiveReply handleOffer(ReactiveQuery query, ReactiveMessenger messenger) {
    Map<String, Option> out = new LinkedHashMap<>();
    for (ReactiveRepairContributor contributor : _contributors) {
      contributor.contributeOffer(query, _ctx, messenger, out);
    }
    if (out.isEmpty()) {
      return ReactiveReply.unknown(query, FailureReason.NO_INPUT);
    }
    List<Option> sorted = sortByCostAndBundle(out.values());
    return ReactiveReply.conditional(query, sorted);
  }

  private ReactiveReply handleRequest(ReactiveQuery query, ReactiveMessenger messenger) {
    String device = query.getTo();
    if (!_ctx.getSnapshot().getConfigurations().containsKey(device)) {
      return ReactiveReply.unknown(query, FailureReason.INVALID_REQUEST);
    }

    // Expand every unsatisfied (constraint, memberPrefix) pair conjunctively (pointwise universal).
    boolean cacheRootGoal =
        query.getHopDepth() == 0 && "engine_trigger".equals(query.getFrom());
    List<List<Option>> conjunctiveGroups = new ArrayList<>();
    for (SymbolicConstraint goal : query.getProve()) {
      for (Prefix member : goal.getLhs().getTarget().getMembers()) {
        SymbolicConstraint memberGoal = specializeForMember(goal, member);
        if (_ctx.getEvaluator().evaluate(memberGoal)) {
          continue;
        }
        String rootGoalKey =
            cacheRootGoal ? device + "|" + memberGoal.canonicalKey() : null;
        ReactiveContext.RootGoalCacheEntry cachedEntry =
            rootGoalKey == null ? null : _ctx.getRootGoalEntry(rootGoalKey);
        List<Option> memberOptions =
            cachedEntry != null && cachedEntry.getRequiredHopDepth() <= messenger.getMaxHopDepth()
                ? cachedEntry.getOptions()
                : null;
        if (memberOptions == null) {
          int prevCutoffs =
              messenger.getDepthCutoffs()
                  + messenger.getBudgetCutoffs()
                  + messenger.getCycleCount();
          int prevMaxDepth = messenger.getMaxObservedHopDepth();
          memberOptions = collectDiverseOptions(query, memberGoal, member, messenger);
          int curCutoffs =
              messenger.getDepthCutoffs()
                  + messenger.getBudgetCutoffs()
                  + messenger.getCycleCount();
          if (rootGoalKey != null && curCutoffs == prevCutoffs) {
            int requiredDepth = Math.max(prevMaxDepth, messenger.getMaxObservedHopDepth());
            _ctx.putRootGoalEntry(rootGoalKey, memberOptions, requiredDepth);
          }
        }
        if (memberOptions.isEmpty()) {
          return ReactiveReply.unknown(query, FailureReason.NO_WITNESS);
        }
        conjunctiveGroups.add(memberOptions);
      }
    }

    if (conjunctiveGroups.isEmpty()) {
      return ReactiveReply.observed(query, query.getProve());
    }

    List<Option> combined = combineConjunctively(conjunctiveGroups, query.getProve());
    if (combined.isEmpty()) {
      return ReactiveReply.unknown(query, FailureReason.NO_WITNESS);
    }
    return ReactiveReply.conditional(query, combined);
  }

  /**
   * Collects options across all contributors while preserving domain diversity under the per-goal
   * beam cap so no repair family is starved by a single verbose contributor.
   */
  private List<Option> collectDiverseOptions(
      ReactiveQuery query,
      SymbolicConstraint memberGoal,
      Prefix memberPrefix,
      ReactiveMessenger messenger) {
    Map<String, List<Option>> byContributor = new LinkedHashMap<>();
    Map<String, Option> globalDedup = new LinkedHashMap<>();

    for (ReactiveRepairContributor contributor : _contributors) {
      Map<String, Option> local = new LinkedHashMap<>();
      contributor.contributeRequest(query, memberGoal, memberPrefix, _ctx, messenger, local);
      if (!local.isEmpty()) {
        List<Option> sortedLocal = sortByCostAndBundle(local.values());
        byContributor.put(contributor.getName(), sortedLocal);
        for (Option opt : sortedLocal) {
          _ctx.recordOption(globalDedup, opt);
        }
      }
    }

    if (globalDedup.size() <= _maxOptionsPerGoal) {
      return sortByCostAndBundle(globalDedup.values());
    }

    // Guarantee at least the best option from each contributing domain, then fill by lowest cost.
    Map<String, Option> selected = new LinkedHashMap<>();
    for (List<Option> domainOpts : byContributor.values()) {
      if (!domainOpts.isEmpty()) {
        _ctx.recordOption(selected, domainOpts.get(0));
      }
    }
    for (Option opt : sortByCostAndBundle(globalDedup.values())) {
      if (selected.size() >= _maxOptionsPerGoal) {
        break;
      }
      _ctx.recordOption(selected, opt);
    }
    return sortByCostAndBundle(selected.values());
  }

  private List<Option> combineConjunctively(
      List<List<Option>> conjunctiveGroups, Collection<SymbolicConstraint> fullProve) {
    List<Option> current = conjunctiveGroups.get(0);
    for (int i = 1; i < conjunctiveGroups.size(); i++) {
      Map<String, Option> next = new LinkedHashMap<>();
      List<Option> rightList = conjunctiveGroups.get(i);
      for (Option left : current) {
        for (Option right : rightList) {
          ReactiveMessenger.MergeResult merged =
              ReactiveMessenger.mergeOptions(ImmutableList.of(left, right));
          if (!merged.isCompatible()) {
            continue;
          }
          _ctx.recordOption(
              next,
              new Option(
                  _ctx.nextTrialId("conj"),
                  merged.getMergedAssumes(),
                  fullProve,
                  merged.getMergedEdits(),
                  merged.getMergedReadObjects(),
                  merged.getMergedWrittenObjects(),
                  merged.getMergedResidualViolations()));
        }
      }
      current = sortByCostAndBundle(next.values());
      if (current.size() > _maxCombinedOptions) {
        current = new ArrayList<>(current.subList(0, _maxCombinedOptions));
      }
      if (current.isEmpty()) {
        return current;
      }
    }
    return current;
  }

  private static SymbolicConstraint specializeForMember(SymbolicConstraint goal, Prefix member) {
    ObservationPoint lhs = goal.getLhs();
    if (lhs.getTarget().getMembers().size() == 1 && lhs.getTarget().contains(member)) {
      return goal;
    }
    ObservationPoint singlePt =
        new ObservationPoint(
            lhs.getVrf(),
            lhs.getDevice(),
            lhs.getStage(),
            PrefixTarget.of(member),
            lhs.getField(),
            lhs.getQualifier());
    return new SymbolicConstraint(singlePt, goal.getOp(), goal.getRhs());
  }

  private static List<Option> sortByCostAndBundle(Collection<Option> options) {
    List<Option> sorted = new ArrayList<>(options);
    sorted.sort(
        Comparator.comparingInt(Option::getEditCost)
            .thenComparing(o -> StarLoomEdit.bundleKey(o.getEdits()))
            .thenComparing(o -> o.getAssume().toString()));
    return sorted;
  }
}
