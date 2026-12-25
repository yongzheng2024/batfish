package org.batfish.starloom.slice;

import com.google.common.collect.ImmutableSortedSet;
import java.util.ArrayList;
import java.util.Collections;
import java.util.HashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.TreeMap;
import java.util.TreeSet;
import javax.annotation.Nonnull;
import org.batfish.datamodel.Configuration;
import org.batfish.datamodel.Prefix;
import org.batfish.datamodel.bgp.community.StandardCommunity;
import org.batfish.starloom.core.CapabilityProfile.CertificationStatus;
import org.batfish.starloom.core.CertifiedContract;
import org.batfish.starloom.core.CertifiedContract.BehaviorContract;
import org.batfish.starloom.core.CertifiedContract.PeerBoundaryAssumption;
import org.batfish.starloom.core.CertifiedContract.RealizabilityCertificate;
import org.batfish.starloom.core.CertifiedContract.RouteCase;
import org.batfish.starloom.core.CertifiedContract.SynthesisBundle;
import org.batfish.starloom.core.ObservationRef;
import org.batfish.starloom.core.ObservationRef.Field;
import org.batfish.starloom.core.SymbolicExpr.AffineConstraint;
import org.batfish.starloom.core.SymbolicExpr.ConstantSource;
import org.batfish.starloom.core.SymbolicExpr.Op;
import org.batfish.starloom.core.SymbolicExpr.Value;
import org.batfish.starloom.slice.PolicyPathAnalyzer.EdgeTransferResult;
import org.batfish.starloom.slice.SliceModel.BestRoute;
import org.batfish.starloom.slice.SliceModel.LocalIntent;
import org.batfish.starloom.slice.SliceModel.SliceAction;
import org.batfish.starloom.slice.SliceModel.SymbolicRoute;
import org.batfish.starloom.slice.SliceNegotiator.NegotiationResult;
import org.batfish.starloom.slice.SliceNetwork.ConvergedState;
import org.batfish.starloom.slice.SlicePE.PlanState;
import org.batfish.starloom.slice.SlicePE.SliceEvalResult;

/**
 * Bidirectional Backward Demand Pullback synthesizing minimal, strict 1-hop, multipath-aware {@code
 * OVERALL_BEST} {@link BehaviorContract}s ({@code A_R => G_R}) directly from a converged {@link
 * NegotiationResult}.
 *
 * <p>Properties guaranteed by construction:
 *
 * <ul>
 *   <li>Every {@link PeerBoundaryAssumption} and assumption in {@code A_R} references strictly
 *       direct neighbors of {@code R} (zero 2-hop leakage).
 *   <li>Every community guard (e.g., {@code 500:200}) stops pulling back at the exact router that
 *       unconditionally sets it (e.g., {@code r2}'s {@code R2_IN_FROM_ISP2}).
 *   <li>Unconsumed {@code as_path_len} and {@code communities} guarantees are never emitted (so
 *       downstream leaf routers like {@code r3}, {@code customer1}, {@code customer2} stay minimal
 *       and upstream origin root lengths {@code k} stay completely symbolic/free!).
 *   <li>No configuration-object lock-in: {@link BehaviorContract} exposes only pure Router-Slice
 *       I/O, {@code modified} status, and optional protocol-level {@code affectedEdges} hints.
 * </ul>
 */
public final class SliceContractBuilder {

  private static final String VRF = Configuration.DEFAULT_VRF_NAME;
  private static final String SEMANTICS_PROFILE = "EBGP_SLICE_OVERALL_BEST_V2";

  private SliceContractBuilder() {}

  /** Forward-propagated exact concrete route fields on UNCHANGED closed routers. */
  private static final class ForwardConcrete {
    @javax.annotation.Nullable final Long asPathLen;
    @javax.annotation.Nullable final ImmutableSortedSet<StandardCommunity> communities;

    ForwardConcrete(
        @javax.annotation.Nullable Long asPathLen,
        @javax.annotation.Nullable Set<StandardCommunity> communities) {
      this.asPathLen = asPathLen;
      this.communities = communities != null ? ImmutableSortedSet.copyOf(communities) : null;
    }
  }

  /** Per-(router, prefix) demanded obligations propagated backward from intents. */
  private static final class PrefixDemands {
    boolean present;
    boolean absent;
    boolean fibNextHops;
    /** Exact concrete AS-path length demanded when forward propagation proved it constant. */
    boolean concreteAsPathLen;
    /** Exact concrete community set demanded when forward propagation proved it constant. */
    boolean concreteCommunities;
    final Set<StandardCommunity> commPresent = new TreeSet<>();
    final Set<StandardCommunity> commAbsent = new TreeSet<>();
    /** Direct 1-hop length relation demanded on this router: this.best.len == peer.best.len + offset. */
    final Map<String, Long> relLenToPeer = new TreeMap<>();
    /** Origin root equality demanded ONLY when sibling non-nested origins must match. */
    boolean anchorOriginLenZero;

    boolean isEmpty() {
      return !present
          && !absent
          && !fibNextHops
          && !concreteAsPathLen
          && !concreteCommunities
          && commPresent.isEmpty()
          && commAbsent.isEmpty()
          && relLenToPeer.isEmpty()
          && !anchorOriginLenZero;
    }
  }

  /** Synthesizes a {@link SynthesisBundle} covering all routers in {@code network}. */
  @Nonnull
  public static SynthesisBundle buildContracts(
      @Nonnull SliceNetwork network, @Nonnull NegotiationResult result) {
    if (!result.solved || result.solution == null) {
      throw new IllegalArgumentException("Cannot build contracts from an unsolved NegotiationResult");
    }
    ConvergedState conv = result.solution;
    PlanState plan = conv.plan;
    Set<LocalIntent> baselineBroken = new LinkedHashSet<>(result.baseline.brokenIntents);

    // 1. Forward Pass: exact concrete AS-path length & community set propagation along UNCHANGED
    //    closed routers rooted at local originations (modified routers or unknown external origins
    //    stay symbolic!).
    Map<String, Map<Prefix, ForwardConcrete>> concrete =
        computeForwardConcreteRoutes(network, conv, plan);

    // 2. Seed demands directly from all intents (both repaired and intact).
    Map<String, Map<Prefix, PrefixDemands>> demands = new TreeMap<>();
    Map<String, Set<Prefix>> repairPrefixesByDev = new TreeMap<>();
    Map<String, Set<Prefix>> protectedPrefixesByDev = new TreeMap<>();
    Map<String, Set<String>> coveredIntentsByDev = new TreeMap<>();
    for (String r : network.slices.keySet()) {
      demands.put(r, new TreeMap<>());
      repairPrefixesByDev.put(r, new TreeSet<>());
      protectedPrefixesByDev.put(r, new TreeSet<>());
      coveredIntentsByDev.put(r, new TreeSet<>());
    }

    for (LocalIntent intent : network.allIntents) {
      PrefixDemands d = demandsFor(demands, intent.device, intent.prefix);
      coveredIntentsByDev.get(intent.device).add(intent.id);
      if (baselineBroken.contains(intent)) {
        repairPrefixesByDev.get(intent.device).add(intent.prefix);
      } else {
        protectedPrefixesByDev.get(intent.device).add(intent.prefix);
      }
      switch (intent.kind) {
        case REACHABLE:
          d.present = true;
          break;
        case ISOLATED:
          d.absent = true;
          break;
        case LOAD_BALANCING:
        case NEXT_HOPS_EQUAL:
          d.present = true;
          d.fibNextHops = true;
          break;
        case WAYPOINT:
          d.present = true;
          d.fibNextHops = true;
          seedWaypointChain(intent.device, intent.waypoint, intent.prefix, conv, demands);
          break;
        default:
          break;
      }
    }

    // 2. Collect relational assumptions A_R while running Backward Demand Pullback to fixed point!
    Map<String, Set<AffineConstraint>> assumptionsByDev = new TreeMap<>();
    Map<String, Set<String>> providersByDev = new TreeMap<>();
    for (String r : network.slices.keySet()) {
      assumptionsByDev.put(r, new LinkedHashSet<>());
      providersByDev.put(r, new TreeSet<>());
    }

    boolean changed = true;
    int guardIter = 0;
    while (changed && guardIter < 32) {
      changed = false;
      guardIter++;
      for (String r : network.slices.keySet()) {
        boolean rModified = plan.isSliceModified(r);
        for (Prefix p : network.trackedPrefixes) {
          PrefixDemands d = demands.get(r).get(p);
          if (d == null || d.isEmpty()) {
            continue;
          }
          SliceEvalResult eval = conv.evalsByPrefix.get(p).get(r);
          if (eval == null) {
            continue;
          }
          BestRoute best = eval.bestRoute;

          // Forward-Closed Concrete Peer Boundary (Option 1):
          // For EVERY UPSTREAM_ADVERTISES peer whose upstream derivation tree is UNCHANGED,
          // expose its exact forward-propagated concrete AS-path length & community set in A_r
          // and pull those concrete obligations back to G_peer so all unchanged boundaries are
          // uniform, minimal, and formally verifiable!
          for (String peer : eval.activePeers) {
            BestRoute pb = conv.bestOf(peer, p);
            if (!pb.isPresent() || pb.selectedPeers().contains(r)) {
              continue;
            }
            EdgeTransferResult per = eval.edgeResults.get(peer);
            if (per != null && per.loopBlocked) {
              continue;
            }
            ForwardConcrete pfc = concreteOf(concrete, peer, p);
            if (pfc == null) {
              continue;
            }
            if (pfc.asPathLen != null) {
              if (addConcreteAsPathLen(demands, peer, p)) {
                changed = true;
              }
              assumptionsByDev
                  .get(r)
                  .add(
                      new AffineConstraint(
                          ObservationRef.bestRoute(peer, p, Field.AS_PATH_LEN),
                          Op.EQ,
                          Value.ofLong(pfc.asPathLen, ConstantSource.PROTOCOL_SEMANTICS)));
            }
            if (pfc.communities != null) {
              if (addConcreteCommunities(demands, peer, p)) {
                changed = true;
              }
              assumptionsByDev
                  .get(r)
                  .add(
                      new AffineConstraint(
                          ObservationRef.bestRoute(peer, p, Field.COMMUNITIES),
                          Op.EQ,
                          Value.ofCommunitySet(pfc.communities)));
            }
          }

          // Pullback A: ABSENT demand on (r, p).
          if (d.absent && !best.isPresent()) {
            for (String peer : eval.activePeers) {
              BestRoute pb = conv.bestOf(peer, p);
              boolean peerDeniedByPlan = hasEdgeDeny(plan, r, peer, p);
              if (!pb.isPresent()) {
                // Only rely on peer being absent if r itself didn't explicitly deny peer!
                if (!peerDeniedByPlan) {
                  if (addAbsent(demands, peer, p)) {
                    changed = true;
                  }
                  providersByDev.get(r).add(peer);
                  assumptionsByDev
                      .get(r)
                      .add(
                          new AffineConstraint(
                              ObservationRef.bestRoute(peer, p, Field.PRESENT),
                              Op.EQ,
                              Value.ofBool(false)));
                }
              } else {
                EdgeTransferResult er = eval.edgeResults.get(peer);
                if (er != null && !er.permitted && !er.loopBlocked && !rModified) {
                  // UNCHANGED slice policy denied peer (e.g., R1_OUT_TO_ISP1 drops 500:200)!
                  providersByDev.get(r).add(peer);
                  for (StandardCommunity c : er.requiredPresentComms) {
                    if (addCommPresent(demands, peer, p, c)) {
                      changed = true;
                    }
                    assumptionsByDev
                        .get(r)
                        .add(
                            new AffineConstraint(
                                ObservationRef.bestRoute(peer, p, Field.COMMUNITIES),
                                Op.CONTAINS,
                                Value.ofCommunity(c)));
                  }
                  for (StandardCommunity c : er.requiredAbsentComms) {
                    if (addCommAbsent(demands, peer, p, c)) {
                      changed = true;
                    }
                    assumptionsByDev
                        .get(r)
                        .add(
                            new AffineConstraint(
                                ObservationRef.bestRoute(peer, p, Field.COMMUNITIES),
                                Op.NOT_CONTAINS,
                                Value.ofCommunity(c)));
                  }
                }
              }
            }
          }

          // Pullback B: PRESENT / FIB / CONCRETE_LEN / CONCRETE_COMM / COMMUNITY / REL_LEN demands.
          if ((d.present
                  || d.fibNextHops
                  || d.concreteAsPathLen
                  || d.concreteCommunities
                  || !d.commPresent.isEmpty()
                  || !d.commAbsent.isEmpty()
                  || !d.relLenToPeer.isEmpty())
              && best.isPresent()
              && !best.locallyOriginated) {
            List<String> winners = new ArrayList<>(best.selectedPeers());
            for (String w : winners) {
              providersByDev.get(r).add(w);
              if (addPresent(demands, w, p)) {
                changed = true;
              }
              assumptionsByDev
                  .get(r)
                  .add(
                      new AffineConstraint(
                          ObservationRef.bestRoute(w, p, Field.PRESENT),
                          Op.EQ,
                          Value.ofBool(true)));
              if (d.concreteAsPathLen) {
                Long wConcrete = concreteLenOf(concrete, w, p);
                if (wConcrete != null) {
                  if (addConcreteAsPathLen(demands, w, p)) {
                    changed = true;
                  }
                  assumptionsByDev
                      .get(r)
                      .add(
                          new AffineConstraint(
                              ObservationRef.bestRoute(w, p, Field.AS_PATH_LEN),
                              Op.EQ,
                              Value.ofLong(wConcrete, ConstantSource.PROTOCOL_SEMANTICS)));
                }
              }
              if (d.concreteCommunities) {
                ImmutableSortedSet<StandardCommunity> wComms = concreteCommsOf(concrete, w, p);
                if (wComms != null) {
                  if (addConcreteCommunities(demands, w, p)) {
                    changed = true;
                  }
                  assumptionsByDev
                      .get(r)
                      .add(
                          new AffineConstraint(
                              ObservationRef.bestRoute(w, p, Field.COMMUNITIES),
                              Op.EQ,
                              Value.ofCommunitySet(wComms)));
                }
              }

              EdgeTransferResult er = eval.edgeResults.get(w);
              boolean edgePermittedOverride = hasEdgePermit(plan, r, w, p);
              if (er != null && er.permitted) {
                if (!edgePermittedOverride) {
                  for (StandardCommunity c : er.requiredPresentComms) {
                    if (addCommPresent(demands, w, p, c)) {
                      changed = true;
                    }
                    assumptionsByDev
                        .get(r)
                        .add(
                            new AffineConstraint(
                                ObservationRef.bestRoute(w, p, Field.COMMUNITIES),
                                Op.CONTAINS,
                                Value.ofCommunity(c)));
                  }
                  for (StandardCommunity c : er.requiredAbsentComms) {
                    if (addCommAbsent(demands, w, p, c)) {
                      changed = true;
                    }
                    assumptionsByDev
                        .get(r)
                        .add(
                            new AffineConstraint(
                                ObservationRef.bestRoute(w, p, Field.COMMUNITIES),
                                Op.NOT_CONTAINS,
                                Value.ofCommunity(c)));
                  }
                }
                // Pullback demanded communities through w -> r (stopping at unconditional setter!).
                for (StandardCommunity c : d.commPresent) {
                  if (!er.addedComms.contains(c)) {
                    if (addCommPresent(demands, w, p, c)) {
                      changed = true;
                    }
                    assumptionsByDev
                        .get(r)
                        .add(
                            new AffineConstraint(
                                ObservationRef.bestRoute(w, p, Field.COMMUNITIES),
                                Op.CONTAINS,
                                Value.ofCommunity(c)));
                  }
                }
                for (StandardCommunity c : d.commAbsent) {
                  if (!er.removedComms.contains(c) && !er.replacedAllComms) {
                    if (addCommAbsent(demands, w, p, c)) {
                      changed = true;
                    }
                    assumptionsByDev
                        .get(r)
                        .add(
                            new AffineConstraint(
                                ObservationRef.bestRoute(w, p, Field.COMMUNITIES),
                                Op.NOT_CONTAINS,
                                Value.ofCommunity(c)));
                  }
                }
              }
            }

            // Pullback B2: For any non-winning upstream peer u whose route is DENIED by an
            // unmodified policy inside Slice(r) (e.g., R1_OUT_TO_R3 denying 400:100 in example1),
            // pull back u's denial community guards so Slice(r) excludes phantom bypass branches
            // during downstream SpecLoom quantifier elimination!
            for (String u : eval.activePeers) {
              if (winners.contains(u)) {
                continue;
              }
              BestRoute ub = conv.bestOf(u, p);
              if (!ub.isPresent() || ub.selectedPeers().contains(r)) {
                continue;
              }
              EdgeTransferResult uer = eval.edgeResults.get(u);
              if (uer != null && !uer.permitted && !uer.loopBlocked && !hasEdgeDeny(plan, r, u, p)) {
                providersByDev.get(r).add(u);
                for (StandardCommunity c : uer.requiredPresentComms) {
                  if (addCommPresent(demands, u, p, c)) {
                    changed = true;
                  }
                  assumptionsByDev
                      .get(r)
                      .add(
                          new AffineConstraint(
                              ObservationRef.bestRoute(u, p, Field.COMMUNITIES),
                              Op.CONTAINS,
                              Value.ofCommunity(c)));
                }
                for (StandardCommunity c : uer.requiredAbsentComms) {
                  if (addCommAbsent(demands, u, p, c)) {
                    changed = true;
                  }
                  assumptionsByDev
                      .get(r)
                      .add(
                          new AffineConstraint(
                              ObservationRef.bestRoute(u, p, Field.COMMUNITIES),
                              Op.NOT_CONTAINS,
                              Value.ofCommunity(c)));
                }
              }
            }

            // Pullback C: Multi-peer ECMP & competitor beating constraints (strictly 1-hop!).
            // Bidirectional intersection (Forward ∩ Backward):
            //   - When Forward Pass proved BOTH compared peers have exact concrete lengths (all
            //     upstream hops UNCHANGED local originations), emit concrete 1-hop equalities.
            //   - Otherwise (upstream MODIFIED or external symbolic origin), keep symbolic
            //     1-hop relational constraints.
            boolean selectionSensitive =
                d.fibNextHops
                    || d.concreteAsPathLen
                    || d.concreteCommunities
                    || !d.relLenToPeer.isEmpty()
                    || !d.commPresent.isEmpty()
                    || !d.commAbsent.isEmpty();
            if (selectionSensitive && !winners.isEmpty()) {
              String w0 = winners.get(0);
              SymbolicRoute r0 = best.winnersByPeer.get(w0);
              long w0PeerLen = conv.bestOf(w0, p).exportBest.asPathLen();
              Long w0Concrete = concreteLenOf(concrete, w0, p);
              EdgeTransferResult er0 = eval.edgeResults.get(w0);
              long w0Prepend = er0 != null ? er0.totalPrependDelta : 1L;

              // Equalize sibling ECMP winners w_i against w0.
              if (d.fibNextHops) {
                for (int i = 1; i < winners.size(); i++) {
                  String wi = winners.get(i);
                  long wiPeerLen = conv.bestOf(wi, p).exportBest.asPathLen();
                  Long wiConcrete = concreteLenOf(concrete, wi, p);
                  if (w0Concrete != null && wiConcrete != null) {
                    assumptionsByDev
                        .get(r)
                        .add(
                            new AffineConstraint(
                                ObservationRef.bestRoute(w0, p, Field.AS_PATH_LEN),
                                Op.EQ,
                                Value.ofLong(w0Concrete, ConstantSource.PROTOCOL_SEMANTICS)));
                    assumptionsByDev
                        .get(r)
                        .add(
                            new AffineConstraint(
                                ObservationRef.bestRoute(wi, p, Field.AS_PATH_LEN),
                                Op.EQ,
                                Value.ofLong(wiConcrete, ConstantSource.PROTOCOL_SEMANTICS)));
                    if (addConcreteAsPathLen(demands, w0, p)) {
                      changed = true;
                    }
                    if (addConcreteAsPathLen(demands, wi, p)) {
                      changed = true;
                    }
                  } else {
                    long delta = wiPeerLen - w0PeerLen;
                    assumptionsByDev
                        .get(r)
                        .add(
                            new AffineConstraint(
                                ObservationRef.bestRoute(wi, p, Field.AS_PATH_LEN),
                                Op.EQ,
                                Value.relativeRef(
                                    ObservationRef.bestRoute(w0, p, Field.AS_PATH_LEN), delta)));
                    if (pullBackPeerLenRelation(wi, w0, delta, p, conv, demands)) {
                      changed = true;
                    }
                  }
                }
              }

              // Strictly beat or exclude any non-winning active peer u so isolated Slice(r)
              // guarantees selecting winners W (passes SpecLens Check 2 Violation=UNSAT!).
              for (String u : eval.activePeers) {
                if (winners.contains(u)) {
                  continue;
                }
                BestRoute ub = conv.bestOf(u, p);
                if (!ub.isPresent()) {
                  assumptionsByDev
                      .get(r)
                      .add(
                          new AffineConstraint(
                              ObservationRef.bestRoute(u, p, Field.PRESENT),
                              Op.EQ,
                              Value.ofBool(false)));
                  if (addAbsent(demands, u, p)) {
                    changed = true;
                  }
                  continue;
                }
                if (ub.selectedPeers().contains(r)) {
                  // u forwards to r (DOWNSTREAM_LOOP_BLOCKED: CF(u->r) == true), so u->r is
                  // already blocked from being imported back into r.
                  continue;
                }
                EdgeTransferResult uer = eval.edgeResults.get(u);
                if (uer == null || !uer.permitted || uer.importedRoute == null) {
                  continue;
                }
                SymbolicRoute ur = uer.importedRoute;
                if (ur.localPref == r0.localPref) {
                  Long uConcrete = concreteLenOf(concrete, u, p);
                  if (w0Concrete != null && uConcrete != null) {
                    assumptionsByDev
                        .get(r)
                        .add(
                            new AffineConstraint(
                                ObservationRef.bestRoute(w0, p, Field.AS_PATH_LEN),
                                Op.EQ,
                                Value.ofLong(w0Concrete, ConstantSource.PROTOCOL_SEMANTICS)));
                    assumptionsByDev
                        .get(r)
                        .add(
                            new AffineConstraint(
                                ObservationRef.bestRoute(u, p, Field.AS_PATH_LEN),
                                Op.EQ,
                                Value.ofLong(uConcrete, ConstantSource.PROTOCOL_SEMANTICS)));
                    if (addConcreteAsPathLen(demands, w0, p)) {
                      changed = true;
                    }
                    if (addConcreteAsPathLen(demands, u, p)) {
                      changed = true;
                    }
                  } else {
                    long uPrepend = uer.totalPrependDelta;
                    // Need: w0.len + w0Prepend < u.len + uPrepend <=> w0.len < u.len + (uPrepend - w0Prepend)
                    long offset = uPrepend - w0Prepend;
                    assumptionsByDev
                        .get(r)
                        .add(
                            new AffineConstraint(
                                ObservationRef.bestRoute(w0, p, Field.AS_PATH_LEN),
                                Op.LT,
                                Value.relativeRef(
                                    ObservationRef.bestRoute(u, p, Field.AS_PATH_LEN), offset)));
                  }
                }
              }
            }
          }
        }
      }
    }

    // 3. Assemble clean, pure Router-Slice BehaviorContract per router!
    Map<String, CertifiedContract> contracts = new TreeMap<>();
    for (String r : network.slices.keySet()) {
      boolean modified = plan.isSliceModified(r);
      Set<String> affectedEdges = collectAffectedEdges(plan, r);
      Set<AffineConstraint> guarantees = new LinkedHashSet<>();
      Map<Prefix, List<RouteCase>> routeCasesByPrefix = new TreeMap<>();
      List<PeerBoundaryAssumption> peerBounds = new ArrayList<>();

      for (Prefix p : network.trackedPrefixes) {
        SliceEvalResult eval = conv.evalsByPrefix.get(p).get(r);
        if (eval == null) {
          continue;
        }
        BestRoute best = eval.bestRoute;
        PrefixDemands d = demands.get(r).get(p);

        // Build Guarantees G_R (strictly demand-driven: zero unconsumed attributes!).
        Set<AffineConstraint> bestCaseConstraints = new LinkedHashSet<>();
        if (d != null && d.absent && !best.isPresent()) {
          AffineConstraint abs =
              new AffineConstraint(
                  ObservationRef.bestRoute(r, p, Field.PRESENT), Op.EQ, Value.ofBool(false));
          guarantees.add(abs);
          routeCasesByPrefix.put(p, Collections.emptyList());
        } else if (d != null && !d.isEmpty() && best.isPresent()) {
          AffineConstraint pres =
              new AffineConstraint(
                  ObservationRef.bestRoute(r, p, Field.PRESENT), Op.EQ, Value.ofBool(true));
          guarantees.add(pres);
          bestCaseConstraints.add(pres);

          if (d.fibNextHops) {
            guarantees.add(
                new AffineConstraint(
                    ObservationRef.forwarding(r, p, Field.NEXT_HOPS),
                    Op.EQ,
                    Value.ofStringSet(best.selectedPeers())));
            guarantees.add(
                new AffineConstraint(
                    ObservationRef.forwarding(r, p, Field.NEXT_HOP_COUNT),
                    Op.EQ,
                    Value.ofLong(best.selectedPeers().size(), ConstantSource.USER_SPEC)));
          }
          if (d.concreteCommunities && concreteCommsOf(concrete, r, p) != null) {
            AffineConstraint cc =
                new AffineConstraint(
                    ObservationRef.bestRoute(r, p, Field.COMMUNITIES),
                    Op.EQ,
                    Value.ofCommunitySet(concreteCommsOf(concrete, r, p)));
            guarantees.add(cc);
            bestCaseConstraints.add(cc);
          } else {
            for (StandardCommunity c : d.commPresent) {
              AffineConstraint cc =
                  new AffineConstraint(
                      ObservationRef.bestRoute(r, p, Field.COMMUNITIES),
                      Op.CONTAINS,
                      Value.ofCommunity(c));
              guarantees.add(cc);
              bestCaseConstraints.add(cc);
            }
            for (StandardCommunity c : d.commAbsent) {
              AffineConstraint cc =
                  new AffineConstraint(
                      ObservationRef.bestRoute(r, p, Field.COMMUNITIES),
                      Op.NOT_CONTAINS,
                      Value.ofCommunity(c));
              guarantees.add(cc);
              bestCaseConstraints.add(cc);
            }
          }
          if (d.concreteAsPathLen) {
            Long myConcrete = concreteLenOf(concrete, r, p);
            if (myConcrete != null) {
              AffineConstraint cl =
                  new AffineConstraint(
                      ObservationRef.bestRoute(r, p, Field.AS_PATH_LEN),
                      Op.EQ,
                      Value.ofLong(myConcrete, ConstantSource.PROTOCOL_SEMANTICS));
              guarantees.add(cl);
              bestCaseConstraints.add(cl);
            }
          } else {
            for (Map.Entry<String, Long> re : d.relLenToPeer.entrySet()) {
              AffineConstraint rl =
                  new AffineConstraint(
                      ObservationRef.bestRoute(r, p, Field.AS_PATH_LEN),
                      Op.EQ,
                      Value.relativeRef(
                          ObservationRef.bestRoute(re.getKey(), p, Field.AS_PATH_LEN),
                          re.getValue()));
              guarantees.add(rl);
              bestCaseConstraints.add(rl);
            }
            if (d.anchorOriginLenZero && best.locallyOriginated) {
              AffineConstraint oz =
                  new AffineConstraint(
                      ObservationRef.bestRoute(r, p, Field.AS_PATH_LEN),
                      Op.EQ,
                      Value.ofLong(0L, ConstantSource.PROTOCOL_SEMANTICS));
              guarantees.add(oz);
              bestCaseConstraints.add(oz);
            }
          }

          // Build multipath OR RouteCases strictly from demanded constraints!
          List<RouteCase> cases = new ArrayList<>();
          if (best.locallyOriginated && best.localRoute != null) {
            cases.add(
                new RouteCase(r, p, null, bestCaseConstraints, best.localRoute.originChain));
          } else {
            for (Map.Entry<String, SymbolicRoute> we : best.winnersByPeer.entrySet()) {
              cases.add(
                  new RouteCase(r, p, we.getKey(), bestCaseConstraints, we.getValue().originChain));
            }
          }
          routeCasesByPrefix.put(p, cases);
        } else if (!best.isPresent()) {
          routeCasesByPrefix.put(p, Collections.emptyList());
        } else {
          // Undemanded present prefix (still provide minimal present RouteCase for completeness).
          List<RouteCase> cases = new ArrayList<>();
          AffineConstraint pres =
              new AffineConstraint(
                  ObservationRef.bestRoute(r, p, Field.PRESENT), Op.EQ, Value.ofBool(true));
          if (best.locallyOriginated && best.localRoute != null) {
            cases.add(
                new RouteCase(r, p, null, Collections.singleton(pres), best.localRoute.originChain));
          } else {
            for (Map.Entry<String, SymbolicRoute> we : best.winnersByPeer.entrySet()) {
              cases.add(
                  new RouteCase(
                      r, p, we.getKey(), Collections.singleton(pres), we.getValue().originChain));
            }
          }
          routeCasesByPrefix.put(p, cases);
        }

        // Build exhaustive strict 1-hop PeerBoundaryAssumptions for all active peers of r!
        for (String peer : eval.activePeers) {
          BestRoute pb = conv.bestOf(peer, p);
          boolean peerForwardsToR = pb.isPresent() && pb.selectedPeers().contains(r);
          if (!pb.isPresent()) {
            peerBounds.add(
                new PeerBoundaryAssumption(
                    peer, p, PeerBoundaryAssumption.Role.ABSENT, false, Collections.emptyList()));
          } else {
            EdgeTransferResult er = eval.edgeResults.get(peer);
            boolean loopBlocked = peerForwardsToR || (er != null && er.loopBlocked);
            PeerBoundaryAssumption.Role role =
                loopBlocked
                    ? PeerBoundaryAssumption.Role.DOWNSTREAM_LOOP_BLOCKED
                    : PeerBoundaryAssumption.Role.UPSTREAM_ADVERTISES;
            // Project peer's RouteCases strictly to 1-hop unary constraints (zero 2-hop leakage!).
            Set<AffineConstraint> peerUnary =
                projectPeerUnaryConstraints(peer, p, demands.get(peer).get(p), concrete);
            List<RouteCase> pCases = new ArrayList<>();
            if (pb.locallyOriginated && pb.localRoute != null) {
              pCases.add(new RouteCase(peer, p, null, peerUnary, pb.localRoute.originChain));
            } else {
              for (Map.Entry<String, SymbolicRoute> pwe : pb.winnersByPeer.entrySet()) {
                pCases.add(
                    new RouteCase(peer, p, pwe.getKey(), peerUnary, pwe.getValue().originChain));
              }
            }
            peerBounds.add(
                new PeerBoundaryAssumption(peer, p, role, peerForwardsToR, pCases));
          }
        }
      }

      // Deduplicate redundant CONTAINS/NOT_CONTAINS in A_r when exact COMMUNITIES EQ is present.
      Set<AffineConstraint> cleanedAssumptions = pruneRedundantCommAssumptions(assumptionsByDev.get(r));

      BehaviorContract bc =
          new BehaviorContract(
              r,
              VRF,
              SEMANTICS_PROFILE,
              modified,
              affectedEdges,
              repairPrefixesByDev.get(r),
              protectedPrefixesByDev.get(r),
              cleanedAssumptions,
              guarantees,
              coveredIntentsByDev.get(r),
              routeCasesByPrefix,
              peerBounds);

      List<String> notes = new ArrayList<>();
      notes.add("Synthesized via eBGP SlicePE REQUEST|OFFER|REPLY + Backward Demand Pullback");
      for (SliceAction act : plan.actions) {
        if (act.sliceOwner.equals(r)
            || (act.kind == SliceAction.Kind.OPEN_NEIGHBOR && r.equals(act.peer))) {
          notes.add("witness: " + act);
        }
      }

      RealizabilityCertificate cert =
          new RealizabilityCertificate(
              Collections.emptyList(),
              providersByDev.get(r),
              CertificationStatus.CERTIFIED,
              notes);

      contracts.put(r, new CertifiedContract(bc, cert));
    }

    // 4. Independent compositional & 1-hop encapsulation audit.
    List<String> errors = verify1HopEncapsulation(network, contracts, conv);
    boolean ok = errors.isEmpty() && conv.fibAcyclic && conv.allIntentsSatisfied();

    return new SynthesisBundle(
        contracts,
        ok ? CertificationStatus.CERTIFIED : CertificationStatus.UNKNOWN,
        ok,
        conv.fibAcyclic,
        errors);
  }

  /**
   * Pushes a 1-hop length relation {@code a.best[p].len == b.best[p].len + delta} backward ONLY
   * onto the minimal upstream router(s) needed to discharge it (keeping root lengths free when
   * {@code a} directly learns from {@code b}!).
   */
  private static boolean pullBackPeerLenRelation(
      String a,
      String b,
      long delta,
      Prefix p,
      ConvergedState conv,
      Map<String, Map<Prefix, PrefixDemands>> demands) {
    BestRoute ba = conv.bestOf(a, p);
    BestRoute bb = conv.bestOf(b, p);
    if (!ba.isPresent() || !bb.isPresent()) {
      return false;
    }
    // Case 1: a directly learns p from b (e.g., r1 learns 203.0.113.0/24 from r2)!
    // Then ONLY G_a needs `a.best.len == b.best.len + delta`; b and origin stay 100% free!
    if (ba.selectedPeers().contains(b)) {
      PrefixDemands da = demandsFor(demands, a, p);
      Long prev = da.relLenToPeer.put(b, delta);
      return prev == null || prev != delta;
    }
    // Case 2: b directly learns p from a!
    if (bb.selectedPeers().contains(a)) {
      PrefixDemands db = demandsFor(demands, b, p);
      Long prev = db.relLenToPeer.put(a, -delta);
      return prev == null || prev != -delta;
    }
    // Case 3: a and b come from separate upstream chains (e.g., r1<-isp1 and r2<-isp2 on 192.0.2/24).
    // Chain 1-hop relative length steps up each branch until origins!
    boolean changed = false;
    changed |= anchorChainToOrigin(a, p, conv, demands);
    changed |= anchorChainToOrigin(b, p, conv, demands);
    return changed;
  }

  private static boolean anchorChainToOrigin(
      String start,
      Prefix p,
      ConvergedState conv,
      Map<String, Map<Prefix, PrefixDemands>> demands) {
    boolean changed = false;
    String cur = start;
    Set<String> seen = new LinkedHashSet<>();
    while (seen.add(cur)) {
      BestRoute br = conv.bestOf(cur, p);
      if (!br.isPresent()) {
        break;
      }
      PrefixDemands d = demandsFor(demands, cur, p);
      if (br.locallyOriginated) {
        if (!d.anchorOriginLenZero) {
          d.anchorOriginLenZero = true;
          changed = true;
        }
        break;
      }
      if (br.selectedPeers().isEmpty()) {
        break;
      }
      String up = br.selectedPeers().first();
      BestRoute upBr = conv.bestOf(up, p);
      if (!upBr.isPresent()) {
        break;
      }
      long step = br.exportBest.asPathLen() - upBr.exportBest.asPathLen();
      Long prev = d.relLenToPeer.put(up, step);
      if (prev == null || prev != step) {
        changed = true;
      }
      cur = up;
    }
    return changed;
  }

  private static void seedWaypointChain(
      String start,
      String waypoint,
      Prefix p,
      ConvergedState conv,
      Map<String, Map<Prefix, PrefixDemands>> demands) {
    Set<String> visited = new LinkedHashSet<>();
    List<String> queue = new ArrayList<>();
    queue.add(start);
    for (int i = 0; i < queue.size(); i++) {
      String cur = queue.get(i);
      if (!visited.add(cur) || cur.equals(waypoint)) {
        continue;
      }
      PrefixDemands d = demandsFor(demands, cur, p);
      d.present = true;
      d.fibNextHops = true;
      BestRoute br = conv.bestOf(cur, p);
      if (br.isPresent() && !br.locallyOriginated) {
        queue.addAll(br.selectedPeers());
      }
    }
  }

  /**
   * Forward Pass: computes exact concrete {@code OVERALL_BEST} AS-path lengths and community sets
   * for every {@code (router, prefix)} whose entire upstream derivation tree consists exclusively
   * of UNCHANGED closed routers rooted at local originations. Modified routers (and anything
   * downstream of them, or external unknown origins) stay {@code null} (symbolic).
   */
  private static Map<String, Map<Prefix, ForwardConcrete>> computeForwardConcreteRoutes(
      SliceNetwork network, ConvergedState conv, PlanState plan) {
    Map<String, Map<Prefix, ForwardConcrete>> out = new TreeMap<>();
    for (String r : network.slices.keySet()) {
      out.put(r, new TreeMap<>());
    }
    boolean changed = true;
    int iter = 0;
    while (changed && iter < 32) {
      changed = false;
      iter++;
      for (String r : network.slices.keySet()) {
        if (plan.isSliceModified(r)) {
          continue;
        }
        for (Prefix p : network.trackedPrefixes) {
          SliceEvalResult eval = conv.evalsByPrefix.get(p).get(r);
          if (eval == null || !eval.bestRoute.isPresent()) {
            continue;
          }
          BestRoute best = eval.bestRoute;
          ForwardConcrete prev = out.get(r).get(p);
          Long nextLen = prev != null ? prev.asPathLen : null;
          ImmutableSortedSet<StandardCommunity> nextComms = prev != null ? prev.communities : null;

          if (best.locallyOriginated) {
            if (nextLen == null) {
              nextLen = best.exportBest.asPathLen();
            }
            if (nextComms == null) {
              nextComms = ImmutableSortedSet.copyOf(best.exportBest.communities);
            }
          } else if (!best.selectedPeers().isEmpty()) {
            if (nextLen == null) {
              Long agreedLen = null;
              boolean allLen = true;
              for (String w : best.selectedPeers()) {
                Long wLen = concreteLenOf(out, w, p);
                EdgeTransferResult er = eval.edgeResults.get(w);
                if (wLen == null || er == null || !er.permitted) {
                  allLen = false;
                  break;
                }
                long hopLen = wLen + er.totalPrependDelta;
                if (agreedLen == null) {
                  agreedLen = hopLen;
                } else if (agreedLen != hopLen) {
                  allLen = false;
                  break;
                }
              }
              if (allLen && agreedLen != null) {
                nextLen = agreedLen;
              }
            }
            if (nextComms == null) {
              ImmutableSortedSet<StandardCommunity> agreedComms = null;
              boolean allComms = true;
              for (String w : best.selectedPeers()) {
                ImmutableSortedSet<StandardCommunity> wComms = concreteCommsOf(out, w, p);
                EdgeTransferResult er = eval.edgeResults.get(w);
                if (wComms == null || er == null || !er.permitted || er.importedRoute == null) {
                  allComms = false;
                  break;
                }
                ImmutableSortedSet<StandardCommunity> hopComms =
                    ImmutableSortedSet.copyOf(er.importedRoute.communities);
                if (agreedComms == null) {
                  agreedComms = hopComms;
                } else if (!agreedComms.equals(hopComms)) {
                  allComms = false;
                  break;
                }
              }
              if (allComms && agreedComms != null) {
                nextComms = agreedComms;
              }
            }
          }

          if (nextLen != null || nextComms != null) {
            boolean updated =
                prev == null
                    || (prev.asPathLen == null && nextLen != null)
                    || (prev.communities == null && nextComms != null);
            if (updated) {
              out.get(r).put(p, new ForwardConcrete(nextLen, nextComms));
              changed = true;
            }
          }
        }
      }
    }
    return out;
  }

  @javax.annotation.Nullable
  private static ForwardConcrete concreteOf(
      Map<String, Map<Prefix, ForwardConcrete>> concrete, String dev, Prefix p) {
    Map<Prefix, ForwardConcrete> byP = concrete.get(dev);
    return byP != null ? byP.get(p) : null;
  }

  @javax.annotation.Nullable
  private static Long concreteLenOf(
      Map<String, Map<Prefix, ForwardConcrete>> concrete, String dev, Prefix p) {
    ForwardConcrete fc = concreteOf(concrete, dev, p);
    return fc != null ? fc.asPathLen : null;
  }

  @javax.annotation.Nullable
  private static ImmutableSortedSet<StandardCommunity> concreteCommsOf(
      Map<String, Map<Prefix, ForwardConcrete>> concrete, String dev, Prefix p) {
    ForwardConcrete fc = concreteOf(concrete, dev, p);
    return fc != null ? fc.communities : null;
  }

  private static boolean addConcreteAsPathLen(
      Map<String, Map<Prefix, PrefixDemands>> demands, String dev, Prefix p) {
    PrefixDemands d = demandsFor(demands, dev, p);
    if (!d.concreteAsPathLen) {
      d.concreteAsPathLen = true;
      return true;
    }
    return false;
  }

  private static boolean addConcreteCommunities(
      Map<String, Map<Prefix, PrefixDemands>> demands, String dev, Prefix p) {
    PrefixDemands d = demandsFor(demands, dev, p);
    if (!d.concreteCommunities) {
      d.concreteCommunities = true;
      return true;
    }
    return false;
  }

  private static Set<AffineConstraint> pruneRedundantCommAssumptions(
      Set<AffineConstraint> assumptions) {
    Set<String> exactCommKeys = new TreeSet<>();
    for (AffineConstraint a : assumptions) {
      if (a.getLhs().getField() == Field.COMMUNITIES && a.getOp() == Op.EQ) {
        exactCommKeys.add(a.getLhs().getOwner() + "|" + a.getLhs().getRouteKey().getPrefix());
      }
    }
    if (exactCommKeys.isEmpty()) {
      return assumptions;
    }
    Set<AffineConstraint> out = new LinkedHashSet<>();
    for (AffineConstraint a : assumptions) {
      if (a.getLhs().getField() == Field.COMMUNITIES
          && (a.getOp() == Op.CONTAINS || a.getOp() == Op.NOT_CONTAINS)
          && exactCommKeys.contains(
              a.getLhs().getOwner() + "|" + a.getLhs().getRouteKey().getPrefix())) {
        continue;
      }
      out.add(a);
    }
    return out;
  }

  private static Set<AffineConstraint> projectPeerUnaryConstraints(
      String peer,
      Prefix p,
      PrefixDemands peerDemands,
      Map<String, Map<Prefix, ForwardConcrete>> concrete) {
    Set<AffineConstraint> out = new LinkedHashSet<>();
    out.add(
        new AffineConstraint(
            ObservationRef.bestRoute(peer, p, Field.PRESENT), Op.EQ, Value.ofBool(true)));
    if (peerDemands != null) {
      if (peerDemands.concreteAsPathLen) {
        Long pLen = concreteLenOf(concrete, peer, p);
        if (pLen != null) {
          out.add(
              new AffineConstraint(
                  ObservationRef.bestRoute(peer, p, Field.AS_PATH_LEN),
                  Op.EQ,
                  Value.ofLong(pLen, ConstantSource.PROTOCOL_SEMANTICS)));
        }
      }
      ImmutableSortedSet<StandardCommunity> pComms =
          peerDemands.concreteCommunities ? concreteCommsOf(concrete, peer, p) : null;
      if (pComms != null) {
        out.add(
            new AffineConstraint(
                ObservationRef.bestRoute(peer, p, Field.COMMUNITIES),
                Op.EQ,
                Value.ofCommunitySet(pComms)));
      } else {
        for (StandardCommunity c : peerDemands.commPresent) {
          out.add(
              new AffineConstraint(
                  ObservationRef.bestRoute(peer, p, Field.COMMUNITIES),
                  Op.CONTAINS,
                  Value.ofCommunity(c)));
        }
        for (StandardCommunity c : peerDemands.commAbsent) {
          out.add(
              new AffineConstraint(
                  ObservationRef.bestRoute(peer, p, Field.COMMUNITIES),
                  Op.NOT_CONTAINS,
                  Value.ofCommunity(c)));
        }
      }
    }
    return out;
  }

  private static Set<String> collectAffectedEdges(PlanState plan, String router) {
    Set<String> edges = new TreeSet<>();
    for (SliceAction act : plan.actions) {
      if (act.kind == SliceAction.Kind.MODIFY_EDGE_TRANSFER && act.sliceOwner.equals(router)) {
        edges.add(act.peer + "->" + router + " (EBGP)");
      } else if (act.kind == SliceAction.Kind.OPEN_NEIGHBOR) {
        if (act.sliceOwner.equals(router)) {
          edges.add(act.peer + "<->" + router + " (EBGP, OPEN_NEIGHBOR)");
        } else if (router.equals(act.peer)) {
          edges.add(act.sliceOwner + "<->" + router + " (EBGP, OPEN_NEIGHBOR)");
        }
      } else if (act.kind == SliceAction.Kind.SET_MULTIPATH && act.sliceOwner.equals(router)) {
        edges.add(router + " (MULTIPATH)");
      } else if (act.kind == SliceAction.Kind.ORIGINATE_PREFIX && act.sliceOwner.equals(router)) {
        edges.add(router + " (ORIGINATE " + act.prefix + ")");
      }
    }
    return edges;
  }

  private static List<String> verify1HopEncapsulation(
      SliceNetwork network,
      Map<String, CertifiedContract> contracts,
      ConvergedState conv) {
    List<String> errors = new ArrayList<>();
    Map<String, Set<String>> directPeersByDev = new HashMap<>();
    for (String r : network.slices.keySet()) {
      SlicePE pe = network.slices.get(r);
      directPeersByDev.put(r, pe.effectiveActiveEdges(conv.plan).keySet());
    }
    for (Map.Entry<String, CertifiedContract> e : contracts.entrySet()) {
      String r = e.getKey();
      Set<String> allowedPeers = directPeersByDev.getOrDefault(r, Collections.emptySet());
      BehaviorContract bc = e.getValue().getBehaviorContract();
      for (AffineConstraint a : bc.getAssumptions()) {
        if (!allowedPeers.contains(a.getLhs().getOwner())) {
          errors.add("2-hop LHS assumption leak in A_" + r + ": " + a);
        }
        if (a.getRhs().getRefObs() != null
            && !allowedPeers.contains(a.getRhs().getRefObs().getOwner())) {
          errors.add("2-hop RHS assumption leak in A_" + r + ": " + a);
        }
      }
      for (PeerBoundaryAssumption pba : bc.getPeerBoundaryAssumptions()) {
        if (!allowedPeers.contains(pba.getPeer())) {
          errors.add("Non-direct peer boundary in A_" + r + ": " + pba.getPeer());
        }
        for (RouteCase rc : pba.getPeerRouteCases()) {
          for (AffineConstraint c : rc.getRouteConstraints()) {
            if (!c.getLhs().getOwner().equals(pba.getPeer())) {
              errors.add("Foreign LHS in PeerBoundaryAssumption(" + r + "): " + c);
            }
            if (c.getRhs().getRefObs() != null) {
              errors.add("2-hop relative ref in PeerBoundaryAssumption(" + r + "): " + c);
            }
          }
        }
      }
    }
    return errors;
  }

  private static boolean hasEdgeDeny(PlanState plan, String owner, String peer, Prefix p) {
    for (SliceAction a : plan.edgeOverrides(owner, peer, p)) {
      if (a.edgeOp == SliceAction.EdgeOp.DENY) {
        return true;
      }
    }
    return false;
  }

  private static boolean hasEdgePermit(PlanState plan, String owner, String peer, Prefix p) {
    for (SliceAction a : plan.edgeOverrides(owner, peer, p)) {
      if (a.edgeOp == SliceAction.EdgeOp.PERMIT) {
        return true;
      }
    }
    return false;
  }

  private static PrefixDemands demandsFor(
      Map<String, Map<Prefix, PrefixDemands>> demands, String dev, Prefix p) {
    return demands.get(dev).computeIfAbsent(p, k -> new PrefixDemands());
  }

  private static boolean addPresent(
      Map<String, Map<Prefix, PrefixDemands>> demands, String dev, Prefix p) {
    PrefixDemands d = demandsFor(demands, dev, p);
    if (!d.present) {
      d.present = true;
      return true;
    }
    return false;
  }

  private static boolean addAbsent(
      Map<String, Map<Prefix, PrefixDemands>> demands, String dev, Prefix p) {
    PrefixDemands d = demandsFor(demands, dev, p);
    if (!d.absent) {
      d.absent = true;
      return true;
    }
    return false;
  }

  private static boolean addCommPresent(
      Map<String, Map<Prefix, PrefixDemands>> demands,
      String dev,
      Prefix p,
      StandardCommunity comm) {
    return demandsFor(demands, dev, p).commPresent.add(comm);
  }

  private static boolean addCommAbsent(
      Map<String, Map<Prefix, PrefixDemands>> demands,
      String dev,
      Prefix p,
      StandardCommunity comm) {
    return demandsFor(demands, dev, p).commAbsent.add(comm);
  }
}
