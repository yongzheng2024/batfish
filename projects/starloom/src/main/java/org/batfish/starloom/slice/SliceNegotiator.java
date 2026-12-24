package org.batfish.starloom.slice;

import static java.util.Objects.requireNonNull;

import com.google.common.collect.ImmutableList;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Collections;
import java.util.Comparator;
import java.util.Deque;
import java.util.HashSet;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.PriorityQueue;
import java.util.Set;
import java.util.TreeSet;
import javax.annotation.Nonnull;
import javax.annotation.Nullable;
import org.batfish.datamodel.Prefix;
import org.batfish.starloom.slice.SliceModel.BestRoute;
import org.batfish.starloom.slice.SliceModel.Goal;
import org.batfish.starloom.slice.SliceModel.LocalIntent;
import org.batfish.starloom.slice.SliceModel.OfferMessage;
import org.batfish.starloom.slice.SliceModel.ReplyMessage;
import org.batfish.starloom.slice.SliceModel.RequestMessage;
import org.batfish.starloom.slice.SliceModel.SliceAction;
import org.batfish.starloom.slice.SliceNetwork.ConvergedState;
import org.batfish.starloom.slice.SlicePE.PlanState;
import org.batfish.starloom.slice.SlicePE.ProposedOptions;
import org.batfish.starloom.slice.SlicePE.SliceEvalResult;

/**
 * Bounded best-first distributed negotiator orchestrating {@code REQUEST | OFFER(side-effect) |
 * REPLY} over a {@link SliceNetwork}.
 */
public final class SliceNegotiator {

  /** Tunable search bounds for deterministic negotiation. */
  public static final class SearchConfig {
    public final int maxCost;
    public final int maxRequestHops;
    public final int maxExpansions;

    public SearchConfig(int maxCost, int maxRequestHops, int maxExpansions) {
      this.maxCost = maxCost;
      this.maxRequestHops = maxRequestHops;
      this.maxExpansions = maxExpansions;
    }

    public static SearchConfig defaults() {
      return new SearchConfig(6, 4, 200);
    }
  }

  /** Complete transparent output of one distributed negotiation run. */
  public static final class NegotiationResult {
    public final boolean solved;
    @Nonnull public final ConvergedState baseline;
    @Nullable public final ConvergedState solution;
    @Nonnull public final ImmutableList<RequestMessage> requestsTrace;
    @Nonnull public final ImmutableList<OfferMessage> offersTrace;
    @Nonnull public final ImmutableList<ReplyMessage> repliesTrace;
    public final int expansions;
    public final int simulations;

    public NegotiationResult(
        boolean solved,
        @Nonnull ConvergedState baseline,
        @Nullable ConvergedState solution,
        @Nonnull List<RequestMessage> requestsTrace,
        @Nonnull List<OfferMessage> offersTrace,
        @Nonnull List<ReplyMessage> repliesTrace,
        int expansions,
        int simulations) {
      this.solved = solved;
      this.baseline = requireNonNull(baseline, "baseline");
      this.solution = solution;
      this.requestsTrace = ImmutableList.copyOf(requestsTrace);
      this.offersTrace = ImmutableList.copyOf(offersTrace);
      this.repliesTrace = ImmutableList.copyOf(repliesTrace);
      this.expansions = expansions;
      this.simulations = simulations;
    }
  }

  private static final class SearchNode {
    final PlanState plan;
    final ConvergedState state;
    final int brokenCount;
    final int cost;

    SearchNode(PlanState plan, ConvergedState state) {
      this.plan = plan;
      this.state = state;
      this.brokenCount = state.brokenIntents.size();
      this.cost = plan.totalCost();
    }
  }

  private static final class RequestFrame {
    final String router;
    final Goal goal;
    final int depth;

    RequestFrame(String router, Goal goal, int depth) {
      this.router = router;
      this.goal = goal;
      this.depth = depth;
    }
  }

  private SliceNegotiator() {}

  /** Solves all broken intents in {@code network} via minimum-cost distributed negotiation. */
  @Nonnull
  public static NegotiationResult solve(
      @Nonnull SliceNetwork network, @Nonnull SearchConfig config) {
    List<RequestMessage> requestsTrace = new ArrayList<>();
    List<OfferMessage> offersTrace = new ArrayList<>();
    List<ReplyMessage> repliesTrace = new ArrayList<>();

    ConvergedState baseline =
        network.converge(PlanState.empty(), null, null, null, null, null);
    Set<LocalIntent> baselineBroken = new LinkedHashSet<>(baseline.brokenIntents);
    Set<LocalIntent> baselineIntact = new LinkedHashSet<>();
    for (LocalIntent intent : network.allIntents) {
      if (!baselineBroken.contains(intent)) {
        baselineIntact.add(intent);
      }
    }

    if (baseline.allIntentsSatisfied()) {
      return new NegotiationResult(
          true, baseline, baseline, requestsTrace, offersTrace, repliesTrace, 0, 1);
    }

    PriorityQueue<SearchNode> pq =
        new PriorityQueue<>(
            Comparator.comparingInt((SearchNode n) -> n.cost)
                .thenComparingInt(n -> n.brokenCount)
                .thenComparing(n -> n.plan.canonicalKey()));
    Set<String> visitedPlans = new HashSet<>();
    pq.add(new SearchNode(PlanState.empty(), baseline));
    visitedPlans.add(PlanState.empty().canonicalKey());

    int expansions = 0;
    int simulations = 1;

    while (!pq.isEmpty() && expansions < config.maxExpansions) {
      SearchNode node = pq.poll();
      if (node.state.allIntentsSatisfied()) {
        return new NegotiationResult(
            true,
            baseline,
            node.state,
            requestsTrace,
            offersTrace,
            repliesTrace,
            expansions,
            simulations);
      }
      expansions++;

      // Pick the highest-priority broken intent (if an intact intent was temporarily disrupted by
      // OPEN_NEIGHBOR, repair that intact filter first so the new neighbor stays clean!).
      LocalIntent target = selectNextBrokenIntent(node.state);
      List<Goal> initialGoals = goalsForIntent(target, node.state);

      // Distributed REQUEST expansion starting at target.device (bounded hops).
      List<List<SliceAction>> candidateBundles = new ArrayList<>();
      Set<String> seenRequestKey = new HashSet<>();
      Deque<RequestFrame> reqQueue = new ArrayDeque<>();
      for (Goal g : initialGoals) {
        String key = target.device + "|" + g;
        if (seenRequestKey.add(key)) {
          reqQueue.addLast(new RequestFrame(target.device, g, 0));
        }
      }

      while (!reqQueue.isEmpty()) {
        RequestFrame frame = reqQueue.pollFirst();
        SlicePE pe = network.slices.get(frame.router);
        if (pe == null) {
          continue;
        }
        SliceEvalResult eval = node.state.evalsByPrefix.get(target.prefix).get(frame.router);
        if (eval == null) {
          continue;
        }
        ProposedOptions proposed =
            pe.proposeOptions(
                target.prefix,
                frame.goal,
                eval,
                node.state.peerBestsFor(frame.router, target.prefix),
                network.configs,
                node.plan);
        candidateBundles.addAll(proposed.localActionBundles);

        if (frame.depth < config.maxRequestHops) {
          for (RequestMessage req : proposed.upstreamRequests) {
            String key = req.to + "|" + req.goal;
            if (seenRequestKey.add(key)) {
              requestsTrace.add(req);
              reqQueue.addLast(new RequestFrame(req.to, req.goal, frame.depth + 1));
            }
          }
        }
      }

      // Evaluate each candidate bundle via OFFER(primary, side-effect) wavefront + REPLY audit.
      for (List<SliceAction> bundle : candidateBundles) {
        if (bundle.isEmpty()) {
          continue;
        }
        PlanState nextPlan = node.plan.withActions(bundle);
        if (nextPlan.totalCost() > config.maxCost) {
          continue;
        }
        if (!visitedPlans.add(nextPlan.canonicalKey())) {
          continue;
        }

        boolean crossPrefixAction = hasCrossPrefixAction(bundle);
        Set<Prefix> dirtyPrefixes = crossPrefixAction ? null : collectActionPrefixes(bundle, target.prefix);

        ConvergedState nextState =
            network.converge(
                nextPlan,
                dirtyPrefixes,
                node.state,
                baselineIntact,
                target.device,
                target.prefix);
        simulations++;
        offersTrace.addAll(nextState.offersEmitted);
        repliesTrace.addAll(nextState.replies);

        if (!nextState.converged || !nextState.fibAcyclic) {
          repliesTrace.add(
              ReplyMessage.reject(
                  target.device,
                  target.device,
                  target.prefix,
                  !nextState.converged
                      ? "oscillation"
                      : String.join("; ", nextState.cycleErrors)));
          continue;
        }

        // Strict REPLY(REJECT) pruning:
        // 1. If a non-neighbor-opening action breaks any baseline intact intent -> REJECT!
        // 2. If OPEN_NEIGHBOR breaks an intact intent on another prefix Q, allow ONLY if it
        //    actually fixed target (so the next step can add per-prefix DENY on Q!).
        boolean targetFixed = !nextState.brokenIntents.contains(target);
        if (!nextState.brokenIntactIntents.isEmpty()) {
          if (!opensNeighbor(bundle) || !targetFixed) {
            continue;
          }
        }

        // Must make real progress (reduce broken count OR fix target OR open a needed neighbor).
        boolean madeProgress =
            nextState.brokenIntents.size() < node.brokenCount
                || targetFixed
                || opensNeighbor(bundle)
                || enablesMultipath(bundle);
        if (!madeProgress) {
          repliesTrace.add(
              ReplyMessage.reject(
                  target.device,
                  target.device,
                  target.prefix,
                  "no progress on broken intent " + target.id));
          continue;
        }

        repliesTrace.add(
            ReplyMessage.accept(
                target.device, target.device, target.prefix, Collections.emptyList()));
        pq.add(new SearchNode(nextPlan, nextState));
      }
    }

    return new NegotiationResult(
        false, baseline, null, requestsTrace, offersTrace, repliesTrace, expansions, simulations);
  }

  private static LocalIntent selectNextBrokenIntent(ConvergedState state) {
    // 1. Repair any disrupted intact intent first (e.g., per-prefix filter after OPEN_NEIGHBOR).
    if (!state.brokenIntactIntents.isEmpty()) {
      return state.brokenIntactIntents.get(0);
    }
    // 2. Otherwise pick deterministically: REACHABLE / LOAD_BALANCING / NEXT_HOPS / WAYPOINT / ISOLATED.
    List<LocalIntent> sorted = new ArrayList<>(state.brokenIntents);
    sorted.sort(
        Comparator.comparingInt((LocalIntent i) -> intentPriority(i.kind))
            .thenComparing(i -> i.prefix)
            .thenComparing(i -> i.device));
    return sorted.get(0);
  }

  private static int intentPriority(LocalIntent.Kind kind) {
    switch (kind) {
      case ISOLATED:
        return 0;
      case REACHABLE:
        return 1;
      case LOAD_BALANCING:
        return 2;
      case NEXT_HOPS_EQUAL:
        return 3;
      case WAYPOINT:
        return 4;
      default:
        return 5;
    }
  }

  private static List<Goal> goalsForIntent(LocalIntent intent, ConvergedState state) {
    switch (intent.kind) {
      case ISOLATED:
        return Collections.singletonList(Goal.absent());
      case REACHABLE:
        return Collections.singletonList(Goal.reachable());
      case LOAD_BALANCING:
        return Collections.singletonList(Goal.selectKPaths(intent.expectedCount));
      case NEXT_HOPS_EQUAL:
        return Collections.singletonList(Goal.selectExactPeers(intent.expectedPeers));
      case WAYPOINT:
        List<Goal> goals = new ArrayList<>();
        BestRoute cur = state.bestOf(intent.device, intent.prefix);
        if (!cur.isPresent()) {
          goals.add(Goal.reachable());
        } else if (intent.waypoint != null) {
          goals.add(Goal.selectExactPeers(Collections.singleton(intent.waypoint)));
          for (String nh : cur.selectedPeers()) {
            if (!nh.equals(intent.waypoint)) {
              goals.add(Goal.avoidPeer(nh));
            }
          }
        }
        return goals;
      default:
        return Collections.emptyList();
    }
  }

  private static boolean hasCrossPrefixAction(List<SliceAction> bundle) {
    for (SliceAction a : bundle) {
      if (a.kind == SliceAction.Kind.OPEN_NEIGHBOR || a.kind == SliceAction.Kind.SET_MULTIPATH) {
        return true;
      }
    }
    return false;
  }

  private static boolean opensNeighbor(List<SliceAction> bundle) {
    for (SliceAction a : bundle) {
      if (a.kind == SliceAction.Kind.OPEN_NEIGHBOR) {
        return true;
      }
    }
    return false;
  }

  private static boolean enablesMultipath(List<SliceAction> bundle) {
    for (SliceAction a : bundle) {
      if (a.kind == SliceAction.Kind.SET_MULTIPATH) {
        return true;
      }
    }
    return false;
  }

  private static Set<Prefix> collectActionPrefixes(List<SliceAction> bundle, Prefix fallback) {
    Set<Prefix> out = new TreeSet<>();
    for (SliceAction a : bundle) {
      if (a.prefix != null) {
        out.add(a.prefix);
      }
    }
    if (out.isEmpty()) {
      out.add(fallback);
    }
    return out;
  }
}
