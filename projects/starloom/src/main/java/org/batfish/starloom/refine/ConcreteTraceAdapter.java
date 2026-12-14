package org.batfish.starloom.refine;

import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Collections;
import java.util.Deque;
import java.util.HashSet;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Objects;
import java.util.Set;
import java.util.SortedSet;
import java.util.TreeMap;
import java.util.TreeSet;
import javax.annotation.Nonnull;
import javax.annotation.Nullable;
import org.batfish.datamodel.AbstractRoute;
import org.batfish.datamodel.BgpActivePeerConfig;
import org.batfish.datamodel.BgpProcess;
import org.batfish.datamodel.Bgpv4Route;
import org.batfish.datamodel.Configuration;
import org.batfish.datamodel.Interface;
import org.batfish.datamodel.Ip;
import org.batfish.datamodel.Prefix;
import org.batfish.datamodel.RoutingProtocol;
import org.batfish.datamodel.Vrf;
import org.batfish.datamodel.bgp.community.StandardCommunity;
import org.batfish.datamodel.routing_policy.RoutingPolicy;
import org.batfish.starloom.edit.PolicyEditApplier;
import org.batfish.starloom.edit.PolicyEditApplier.ClauseView;
import org.batfish.starloom.model.DeviceContract;
import org.batfish.starloom.model.NetworkIntent;
import org.batfish.starloom.model.StarLoomEdit;
import org.batfish.starloom.model.SymbolicConstraint;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintValue;
import org.batfish.starloom.model.SymbolicConstraint.ObservationPoint;
import org.batfish.starloom.model.SymbolicConstraint.ObservationStage;
import org.batfish.starloom.reactive.ConstraintEvaluator;
import org.batfish.starloom.reactive.ContractSynthesizer.DerivationStep;
import org.batfish.starloom.reactive.ReactiveContext;
import org.batfish.starloom.refine.BidirectionalContractRefiner.BgpEdgeSummary;
import org.batfish.starloom.refine.BidirectionalContractRefiner.ContractSeeds;
import org.batfish.starloom.refine.BidirectionalContractRefiner.SymbolicSimulationTrace;
import org.batfish.starloom.sim.BatfishSimulationAdapter.SimulationSnapshot;
import org.batfish.starloom.sim.ForwardingGraph;
import org.batfish.starloom.sim.PolicySliceInspector;
import org.batfish.starloom.sim.PolicySliceInspector.ClauseTrace;
import org.batfish.starloom.sim.PolicySliceInspector.ConfigUsage;
import org.batfish.starloom.sym.SymbolicRepairPlan;
import org.batfish.starloom.sym.SymbolicRouteState;

/**
 * Adapts a converged concrete Batfish {@link SimulationSnapshot} (Path A) into a standard {@link
 * SymbolicSimulationTrace} so both Path A and Path B share the exact same Pillar 3 {@link
 * BidirectionalContractRefiner} and {@link DifferenceLogicProver} engine.
 */
public final class ConcreteTraceAdapter {

  private ConcreteTraceAdapter() {}

  /** Converts a converged concrete snapshot and reactive derivation steps into a Pillar 3 trace. */
  @Nonnull
  public static SymbolicSimulationTrace fromConcreteSnapshot(
      @Nonnull SimulationSnapshot snap,
      @Nonnull PolicySliceInspector inspector,
      @Nonnull List<NetworkIntent> allIntents,
      @Nonnull List<NetworkIntent> initiallyViolatedIntents,
      @Nonnull List<StarLoomEdit> appliedEdits,
      @Nonnull List<DerivationStep> derivationSteps) {
    ConstraintEvaluator eval = new ConstraintEvaluator(snap);
    Set<NetworkIntent> violatedSet = new HashSet<>(initiallyViolatedIntents);

    Map<String, Set<String>> repairedObjectsByContract = new LinkedHashMap<>();
    Set<String> localizedTargets = new TreeSet<>();
    for (StarLoomEdit edit : appliedEdits) {
      String objKey = editObjectKey(edit);
      localizedTargets.add(objKey.replace(':', '|'));
      for (String vrf : resolveEditVrfs(edit, objKey, snap, inspector, derivationSteps)) {
        repairedObjectsByContract
            .computeIfAbsent(
                DeviceContract.contractKey(edit.getDevice(), vrf), k -> new TreeSet<>())
            .add(objKey);
      }
    }
    for (DerivationStep step : derivationSteps) {
      for (String written : step.getOption().getWrittenObjects()) {
        recordWrittenObject(
            repairedObjectsByContract, localizedTargets, snap, written, step.getTriggerVrf());
      }
    }

    Map<String, Set<SymbolicConstraint>> guaranteesByContract = new LinkedHashMap<>();
    Map<String, Set<SymbolicConstraint>> assumptionsByContract = new LinkedHashMap<>();
    Set<Prefix> targetPrefixes = new TreeSet<>();
    for (NetworkIntent intent : initiallyViolatedIntents) {
      targetPrefixes.addAll(intent.getTarget().getMembers());
    }
    for (DerivationStep step : derivationSteps) {
      String consumerKey =
          DeviceContract.contractKey(step.getTriggerDevice(), step.getTriggerVrf());
      for (SymbolicConstraint obs : step.getOption().getObserved()) {
        if (!eval.evaluate(obs)) {
          continue;
        }
        String ownerKey =
            DeviceContract.contractKey(obs.getLhs().getDevice(), obs.getLhs().getVrf());
        guaranteesByContract
            .computeIfAbsent(ownerKey, k -> new LinkedHashSet<>())
            .add(obs);
        targetPrefixes.addAll(obs.getLhs().getTarget().getMembers());
      }
      for (SymbolicConstraint a : step.getOption().getAssume()) {
        if (!eval.evaluate(a)) {
          continue;
        }
        String lhsDev = a.getLhs().getDevice();
        if (lhsDev.equals(step.getTriggerDevice())) {
          guaranteesByContract
              .computeIfAbsent(consumerKey, k -> new LinkedHashSet<>())
              .add(a);
          targetPrefixes.addAll(a.getLhs().getTarget().getMembers());
        } else if (a.getLhs().getStage() == ObservationStage.BEST_ROUTE
            && !referencesDownstreamPeer(a, step.getTriggerDevice(), snap)) {
          assumptionsByContract
              .computeIfAbsent(consumerKey, k -> new LinkedHashSet<>())
              .add(a);
          targetPrefixes.addAll(a.getLhs().getTarget().getMembers());
          if (a.getRhs().getKind() == ConstraintValue.Kind.RELATIVE_REF
              && a.getRhs().getRefPoint() != null) {
            targetPrefixes.addAll(a.getRhs().getRefPoint().getTarget().getMembers());
          }
        }
      }
    }

    boolean hasActiveWork =
        !initiallyViolatedIntents.isEmpty()
            || !appliedEdits.isEmpty()
            || !derivationSteps.isEmpty();
    Set<Prefix> simulatedPrefixes = new TreeSet<>(targetPrefixes);
    if (hasActiveWork) {
      for (String target : localizedTargets) {
        simulatedPrefixes.addAll(inspector.getPrefixesForConfig(target));
        for (ConfigUsage u : inspector.getUsagesForConfig(target)) {
          simulatedPrefixes.add(u.prefix);
        }
      }
      for (NetworkIntent intent : allIntents) {
        if (!violatedSet.contains(intent)) {
          for (Prefix m : intent.getTarget().getMembers()) {
            if (simulatedPrefixes.contains(m)) {
              targetPrefixes.add(m);
            }
          }
        }
      }
      targetPrefixes.addAll(simulatedPrefixes);
    }

    SymbolicRepairPlan.Builder planBuilder = SymbolicRepairPlan.builder();
    planBuilder.addLocalizedTargets(localizedTargets);
    planBuilder.addTargetPrefixes(targetPrefixes);
    SymbolicRepairPlan plan = planBuilder.build();

    Map<String, List<BgpEdgeSummary>> bgpEdgesByVrf = new LinkedHashMap<>();
    Set<String> ibgpEdgePairKeys = new HashSet<>();
    collectConcreteBgpEdges(snap, bgpEdgesByVrf, ibgpEdgePairKeys);

    Map<String, SymbolicRouteState> convergedRoutes = new TreeMap<>();
    Map<String, SortedSet<String>> selectedNextHops = new TreeMap<>();
    Map<String, Map<String, SymbolicRouteState>> importedByNode = new LinkedHashMap<>();
    Map<String, Set<StandardCommunity>> matchedCommsByEdge = new LinkedHashMap<>();
    Map<String, Set<StandardCommunity>> excludedCommsByEdge = new LinkedHashMap<>();
    Set<String> exactCommunityGuardEdges = new HashSet<>();
    Map<String, Long> edgeAsDeltaByEdge = new LinkedHashMap<>();
    Set<String> ibgpEdgeKeys = new HashSet<>();
    Set<String> edgeOverwroteMed = new HashSet<>();
    Set<String> edgeOverwroteLp = new HashSet<>();
    Map<String, Map<String, SortedSet<String>>> forwardingByVrfPrefix = new LinkedHashMap<>();

    Set<String> activeVrfs = new TreeSet<>();
    for (Configuration cfg : snap.getConfigurations().values()) {
      activeVrfs.addAll(cfg.getVrfs().keySet());
    }

    for (String vrf : activeVrfs) {
      for (Prefix p : targetPrefixes) {
        ForwardingGraph fg = snap.getForwardingGraphs(vrf).get(p);
        Map<String, SortedSet<String>> adj = new TreeMap<>();
        for (String dev : snap.getConfigurations().keySet()) {
          String nk = SymbolicRepairPlan.nodeKey(dev, vrf, p);
          AbstractRoute best = eval.findOverallBestRoute(dev, vrf, p);
          SortedSet<String> fwdNhs = new TreeSet<>();
          if (fg != null) {
            for (String target : fg.getForwardedTargets(dev)) {
              if (!target.equals(dev) && snap.getConfigurations().containsKey(target)) {
                fwdNhs.add(target);
              }
            }
          }
          adj.put(dev, fwdNhs);
          if (best != null) {
            SortedSet<String> nhs = new TreeSet<>();
            if (best instanceof Bgpv4Route) {
              nhs.addAll(findSelectedBgpAdvertisers(dev, vrf, p, (Bgpv4Route) best, snap));
            }
            if (nhs.isEmpty()) {
              nhs.addAll(fwdNhs);
            }
            if (nhs.isEmpty()
                && best.getProtocol() != RoutingProtocol.CONNECTED
                && best.getProtocol() != RoutingProtocol.LOCAL
                && best.getProtocol() != RoutingProtocol.STATIC) {
              String up = findUpstreamProvider(dev, vrf, p, best, snap);
              if (up != null && !up.equals(dev)) {
                nhs.add(up);
              }
            }
            String nhPeer = nhs.isEmpty() ? null : nhs.first();
            String orig = nhs.isEmpty() ? dev : null;
            convergedRoutes.put(nk, SymbolicRouteState.fromConcreteRoute(best, nhPeer, orig));
            if (!nhs.isEmpty()) {
              selectedNextHops.put(nk, nhs);
            }
          }
        }
        forwardingByVrfPrefix.put(vrf + "|" + p, adj);

        // Populate BGP peer candidates (RIB + accepted traces), AS deltas, overwrites, and guards.
        for (BgpEdgeSummary e : bgpEdgesByVrf.getOrDefault(vrf, Collections.emptyList())) {
          String ek = SymbolicRepairPlan.edgeKey(vrf, e.sender, e.receiver, p);
          boolean isIbgp = ibgpEdgePairKeys.contains(vrf + "|" + e.sender + "|" + e.receiver);
          if (isIbgp) {
            ibgpEdgeKeys.add(ek);
          } else {
            edgeOverwroteMed.add(ek);
            edgeOverwroteLp.add(ek);
          }

          Bgpv4Route senderBest = inspector.getBgpBest(vrf, e.sender, p);
          ClauseTrace expTrace = inspector.getExportTrace(vrf, e.sender, e.receiver, p);
          ClauseTrace impTrace = inspector.getImportTrace(vrf, e.receiver, e.sender, p);
          ClauseView expCv = resolveClauseView(snap, e.sender, expTrace);
          ClauseView impCv = resolveClauseView(snap, e.receiver, impTrace);
          if ((expCv != null && expCv.med != null) || (impCv != null && impCv.med != null)) {
            edgeOverwroteMed.add(ek);
          }
          if ((expCv != null && expCv.localPref != null)
              || (impCv != null && impCv.localPref != null)) {
            edgeOverwroteLp.add(ek);
          }

          if (senderBest != null) {
            recordConcreteEdgeCommunityGuards(
                snap,
                e,
                senderBest,
                expTrace,
                impTrace,
                expCv,
                matchedCommsByEdge,
                excludedCommsByEdge,
                exactCommunityGuardEdges,
                ek);
          }

          Bgpv4Route candidate = findImportedBgpCandidate(snap, e, p, expTrace, impTrace);
          if (candidate != null) {
            String recNk = SymbolicRepairPlan.nodeKey(e.receiver, vrf, p);
            importedByNode
                .computeIfAbsent(recNk, k -> new TreeMap<>())
                .put(e.sender, SymbolicRouteState.fromConcreteRoute(candidate, e.sender, e.sender));
            if (senderBest != null) {
              long delta =
                  (long) candidate.getAsPath().length() - (long) senderBest.getAsPath().length();
              edgeAsDeltaByEdge.put(ek, delta);
            }
          }
        }
      }
    }

    ContractSeeds seeds =
        new ContractSeeds(repairedObjectsByContract, guaranteesByContract, assumptionsByContract);
    return new SymbolicSimulationTrace(
        snap,
        inspector,
        plan,
        allIntents,
        initiallyViolatedIntents,
        violatedSet,
        targetPrefixes,
        convergedRoutes,
        selectedNextHops,
        importedByNode,
        Collections.emptyMap(),
        matchedCommsByEdge,
        excludedCommsByEdge,
        exactCommunityGuardEdges,
        edgeAsDeltaByEdge,
        ibgpEdgeKeys,
        edgeOverwroteMed,
        edgeOverwroteLp,
        bgpEdgesByVrf,
        forwardingByVrfPrefix,
        Collections.emptySet(),
        eval,
        seeds);
  }

  private static void collectConcreteBgpEdges(
      SimulationSnapshot snap,
      Map<String, List<BgpEdgeSummary>> bgpEdgesByVrf,
      Set<String> ibgpEdgePairKeys) {
    Map<Ip, Set<String>> ipOwners = snap.getIpOwners();
    for (Configuration cfg : snap.getConfigurations().values()) {
      String dev = cfg.getHostname();
      for (Map.Entry<String, Vrf> ve : cfg.getVrfs().entrySet()) {
        String vrfName = ve.getKey();
        BgpProcess bgp = ve.getValue().getBgpProcess();
        if (bgp == null) {
          continue;
        }
        for (BgpActivePeerConfig peer : bgp.getActiveNeighbors().values()) {
          Ip peerIp = peer.getPeerAddress();
          if (peerIp == null) {
            continue;
          }
          for (String peerDev : ipOwners.getOrDefault(peerIp, Collections.emptySet())) {
            if (peerDev.equals(dev) || !snap.getConfigurations().containsKey(peerDev)) {
              continue;
            }
            BgpActivePeerConfig revPeer =
                findReversePeer(snap.getConfigurations().get(peerDev), vrfName, peer.getLocalIp());
            if (revPeer == null) {
              continue;
            }
            String exportRm =
                peer.getIpv4UnicastAddressFamily() == null
                    ? null
                    : peer.getIpv4UnicastAddressFamily().getExportPolicy();
            String importRm =
                revPeer.getIpv4UnicastAddressFamily() == null
                    ? null
                    : revPeer.getIpv4UnicastAddressFamily().getImportPolicy();
            bgpEdgesByVrf
                .computeIfAbsent(vrfName, k -> new ArrayList<>())
                .add(new BgpEdgeSummary(vrfName, dev, peerDev, exportRm, importRm));
            if (peer.getLocalAs() != null
                && revPeer.getLocalAs() != null
                && peer.getLocalAs().equals(revPeer.getLocalAs())) {
              ibgpEdgePairKeys.add(vrfName + "|" + dev + "|" + peerDev);
            }
          }
        }
      }
    }
  }

  @Nullable
  private static BgpActivePeerConfig findReversePeer(
      @Nullable Configuration peerCfg, String vrfName, @Nullable Ip localIp) {
    if (peerCfg == null || localIp == null) {
      return null;
    }
    Vrf vrf = peerCfg.getVrfs().get(vrfName);
    if (vrf == null || vrf.getBgpProcess() == null) {
      return null;
    }
    for (BgpActivePeerConfig p : vrf.getBgpProcess().getActiveNeighbors().values()) {
      if (localIp.equals(p.getPeerAddress())) {
        return p;
      }
    }
    return null;
  }

  private static void recordConcreteEdgeCommunityGuards(
      SimulationSnapshot snap,
      BgpEdgeSummary e,
      Bgpv4Route senderBest,
      @Nullable ClauseTrace expTrace,
      @Nullable ClauseTrace impTrace,
      @Nullable ClauseView expCv,
      Map<String, Set<StandardCommunity>> matchedCommsByEdge,
      Map<String, Set<StandardCommunity>> excludedCommsByEdge,
      Set<String> exactCommunityGuardEdges,
      String ek) {
    Set<StandardCommunity> peerComms = senderBest.getStandardCommunities();
    Configuration senderCfg = snap.getConfigurations().get(e.sender);
    Configuration receiverCfg = snap.getConfigurations().get(e.receiver);
    if (expTrace != null && senderCfg != null) {
      SortedSet<StandardCommunity> pos =
          CommunityPathConditionExtractor.extractPositiveMatchedCommunities(
              senderCfg, expTrace, peerComms);
      if (!pos.isEmpty()) {
        matchedCommsByEdge.computeIfAbsent(ek, k -> new TreeSet<>()).addAll(pos);
      }
      Set<StandardCommunity> inComms =
          expTrace.inputRoute != null ? expTrace.inputRoute.getStandardCommunities() : peerComms;
      SortedSet<StandardCommunity> neg =
          CommunityPathConditionExtractor.extractNegativeBypassedCommunities(
              senderCfg, expTrace, inComms);
      if (!neg.isEmpty()) {
        excludedCommsByEdge.computeIfAbsent(ek, k -> new TreeSet<>()).addAll(neg);
      }
      if (CommunityPathConditionExtractor.hasUnenumerableBypassedCommunityGuard(
          senderCfg, expTrace)) {
        exactCommunityGuardEdges.add(ek);
      }
    }
    if (impTrace != null && receiverCfg != null) {
      SortedSet<StandardCommunity> pos =
          CommunityPathConditionExtractor.extractPositiveMatchedCommunities(
              receiverCfg, impTrace, peerComms);
      if (!pos.isEmpty()) {
        matchedCommsByEdge.computeIfAbsent(ek, k -> new TreeSet<>()).addAll(pos);
      }
      Set<StandardCommunity> inComms =
          impTrace.inputRoute != null ? impTrace.inputRoute.getStandardCommunities() : peerComms;
      for (StandardCommunity excluded :
          CommunityPathConditionExtractor.extractNegativeBypassedCommunities(
              receiverCfg, impTrace, inComms)) {
        if (expTrace != null
            && CommunityPathConditionExtractor.clauseStripsCommunity(senderCfg, expCv, excluded)) {
          continue;
        }
        excludedCommsByEdge.computeIfAbsent(ek, k -> new TreeSet<>()).add(excluded);
      }
      if (CommunityPathConditionExtractor.hasUnenumerableBypassedCommunityGuard(
          receiverCfg, impTrace)) {
        exactCommunityGuardEdges.add(ek);
      }
    }
  }

  private static SortedSet<String> findSelectedBgpAdvertisers(
      String device, String vrf, Prefix prefix, Bgpv4Route best, SimulationSnapshot snap) {
    SortedSet<String> advertisers = new TreeSet<>();
    Map<Ip, Set<String>> ipOwners = snap.getIpOwners();
    for (Bgpv4Route r : snap.getBgpRoutes(device, vrf)) {
      if (!prefix.equals(r.getNetwork())) {
        continue;
      }
      if (r.getLocalPreference() != best.getLocalPreference()
          || r.getAsPath().length() != best.getAsPath().length()
          || !Objects.equals(r.getMetric(), best.getMetric())) {
        continue;
      }
      Ip recvIp = r.getReceivedFromIp();
      if (recvIp == null || Ip.ZERO.equals(recvIp) || Ip.AUTO.equals(recvIp)) {
        continue;
      }
      for (String owner : ipOwners.getOrDefault(recvIp, Collections.emptySet())) {
        if (!owner.equals(device) && snap.getConfigurations().containsKey(owner)) {
          advertisers.add(owner);
        }
      }
    }
    return advertisers;
  }

  @Nullable
  private static Bgpv4Route findImportedBgpCandidate(
      SimulationSnapshot snap,
      BgpEdgeSummary e,
      Prefix p,
      @Nullable ClauseTrace expTrace,
      @Nullable ClauseTrace impTrace) {
    Map<Ip, Set<String>> ipOwners = snap.getIpOwners();
    for (Bgpv4Route r : snap.getBgpRoutes(e.receiver, e.vrf)) {
      if (!r.getNetwork().equals(p)) {
        continue;
      }
      Ip recvIp = r.getReceivedFromIp();
      if (recvIp != null
          && !Ip.ZERO.equals(recvIp)
          && ipOwners.getOrDefault(recvIp, Collections.emptySet()).contains(e.sender)) {
        return r;
      }
    }
    if (impTrace != null && impTrace.accepted && impTrace.outputRoute != null) {
      return impTrace.outputRoute;
    }
    if (impTrace == null && expTrace != null && expTrace.accepted && expTrace.outputRoute != null) {
      return expTrace.outputRoute;
    }
    return null;
  }

  @Nullable
  private static ClauseView resolveClauseView(
      SimulationSnapshot snap, String owner, @Nullable ClauseTrace trace) {
    if (trace == null || trace.policyName == null || trace.matchedSeq == null) {
      return null;
    }
    Configuration cfg = snap.getConfigurations().get(owner);
    if (cfg == null) {
      return null;
    }
    RoutingPolicy pol = cfg.getRoutingPolicies().get(trace.policyName);
    if (pol == null) {
      return null;
    }
    for (ClauseView cv : PolicyEditApplier.extractClauses(pol)) {
      if (cv.seq == trace.matchedSeq) {
        return cv;
      }
    }
    return null;
  }

  @Nullable
  private static String findUpstreamProvider(
      String device, String vrf, Prefix prefix, AbstractRoute best, SimulationSnapshot snap) {
    Map<Ip, Set<String>> ipOwners = snap.getIpOwners();
    if (best instanceof Bgpv4Route) {
      Ip recvIp = ((Bgpv4Route) best).getReceivedFromIp();
      if (recvIp != null && !Ip.ZERO.equals(recvIp) && !Ip.AUTO.equals(recvIp)) {
        for (String owner : ipOwners.getOrDefault(recvIp, Collections.emptySet())) {
          if (!owner.equals(device)) {
            return owner;
          }
        }
      }
    }
    Ip nhIp = best.getNextHopIp();
    if (nhIp != null && !Ip.ZERO.equals(nhIp) && !Ip.AUTO.equals(nhIp)) {
      for (String owner : ipOwners.getOrDefault(nhIp, Collections.emptySet())) {
        if (!owner.equals(device)) {
          return owner;
        }
      }
    }
    ForwardingGraph graph = snap.getForwardingGraphs(vrf).get(prefix);
    if (graph != null) {
      for (String nh : graph.getForwardedTargets(device)) {
        if (!nh.equals(device) && snap.getConfigurations().containsKey(nh)) {
          return nh;
        }
      }
    }
    return null;
  }

  private static boolean referencesDownstreamPeer(
      SymbolicConstraint assumption, String consumerDevice, SimulationSnapshot snap) {
    ObservationPoint lhs = assumption.getLhs();
    for (Prefix p : lhs.getTarget().getMembers()) {
      if (!lhs.getDevice().equals(consumerDevice)
          && isDownstreamInForwardingGraph(
              lhs.getDevice(), consumerDevice, lhs.getVrf(), p, snap)) {
        return true;
      }
    }
    if (assumption.getRhs().getKind() == ConstraintValue.Kind.RELATIVE_REF) {
      ObservationPoint ref = assumption.getRhs().getRefPoint();
      if (ref != null && !ref.getDevice().equals(consumerDevice)) {
        for (Prefix p : ref.getTarget().getMembers()) {
          if (isDownstreamInForwardingGraph(
              ref.getDevice(), consumerDevice, ref.getVrf(), p, snap)) {
            return true;
          }
        }
      }
    }
    return false;
  }

  private static boolean isDownstreamInForwardingGraph(
      String candidateNeighbor,
      String consumerDevice,
      String vrf,
      Prefix prefix,
      SimulationSnapshot snap) {
    ForwardingGraph graph = snap.getForwardingGraphs(vrf).get(prefix);
    if (graph == null) {
      return false;
    }
    Set<String> seen = new HashSet<>();
    Deque<String> q = new ArrayDeque<>();
    seen.add(candidateNeighbor);
    q.add(candidateNeighbor);
    while (!q.isEmpty()) {
      String cur = q.poll();
      for (String nxt : graph.getForwardedTargets(cur)) {
        if (consumerDevice.equals(nxt)) {
          return true;
        }
        if (seen.add(nxt)) {
          q.add(nxt);
        }
      }
    }
    return false;
  }

  private static Set<String> resolveEditVrfs(
      StarLoomEdit edit,
      String objKey,
      SimulationSnapshot snap,
      PolicySliceInspector inspector,
      List<DerivationStep> derivationSteps) {
    String explicitVrf = edit.getParams().get("vrf");
    if (explicitVrf != null && !explicitVrf.trim().isEmpty()) {
      return Collections.singleton(explicitVrf.trim());
    }
    Configuration devCfg = snap.getConfigurations().get(edit.getDevice());
    Set<String> resolved = new TreeSet<>();
    String pipeKey = objKey.replace(':', '|');

    for (String binding : inspector.getPolicyBindingsForConfig(pipeKey)) {
      String[] parts = binding.split("\\|", 4);
      if (parts.length >= 2 && (devCfg == null || devCfg.getVrfs().containsKey(parts[1]))) {
        resolved.add(parts[1]);
      }
    }
    if (resolved.isEmpty()) {
      for (String sliceKey : inspector.getAffectedConsumerSlicesForConfig(pipeKey)) {
        int sep = sliceKey.indexOf('|');
        if (sep > 0) {
          String vrf = sliceKey.substring(sep + 1);
          if (devCfg == null || devCfg.getVrfs().containsKey(vrf)) {
            resolved.add(vrf);
          }
        }
      }
    }
    for (DerivationStep step : derivationSteps) {
      boolean matchesStep = step.getOption().getEdits().contains(edit);
      if (!matchesStep) {
        for (String written : step.getOption().getWrittenObjects()) {
          if (pipeKey.equals(written.replace(':', '|'))) {
            matchesStep = true;
            break;
          }
        }
      }
      if (matchesStep && (devCfg == null || devCfg.getVrfs().containsKey(step.getTriggerVrf()))) {
        resolved.add(step.getTriggerVrf());
      }
    }
    if (resolved.isEmpty() && devCfg != null) {
      String ifaceName = edit.getParams().get("interface");
      if (ifaceName == null) {
        ifaceName = edit.getTargetObject();
      }
      Interface iface = devCfg.getAllInterfaces().get(ifaceName);
      if (iface != null && iface.getVrfName() != null) {
        resolved.add(iface.getVrfName());
      }
    }
    if (resolved.isEmpty()) {
      resolved.add(Configuration.DEFAULT_VRF_NAME);
    }
    return resolved;
  }

  private static void recordWrittenObject(
      Map<String, Set<String>> repairedObjectsByContract,
      Set<String> localizedTargets,
      SimulationSnapshot snap,
      String written,
      String fallbackTriggerVrf) {
    String[] parts = written.indexOf('|') > 0 ? written.split("\\|", 3) : written.split(":", 3);
    if (parts.length < 2 || parts[0].isEmpty()) {
      return;
    }
    String dev = parts[0];
    Configuration devCfg = snap.getConfigurations().get(dev);
    if (devCfg == null) {
      return;
    }
    String kind = parts[1];
    String objName = parts.length >= 3 ? parts[2] : "";
    String targetVrf;
    if (("bgp".equals(kind) || "static".equals(kind)) && devCfg.getVrfs().containsKey(objName)) {
      targetVrf = objName;
    } else if (devCfg.getVrfs().containsKey(fallbackTriggerVrf)) {
      targetVrf = fallbackTriggerVrf;
    } else {
      targetVrf = Configuration.DEFAULT_VRF_NAME;
    }
    repairedObjectsByContract
        .computeIfAbsent(DeviceContract.contractKey(dev, targetVrf), k -> new TreeSet<>())
        .add(written);
    localizedTargets.add(written.replace(':', '|'));
  }

  private static String editObjectKey(StarLoomEdit edit) {
    switch (edit.getKind()) {
      case CREATE_PREFIX_LIST:
      case ADD_PREFIX_LIST_ENTRY:
        return ReactiveContext.objectId(edit.getDevice(), "prefix_list", edit.getTargetObject());
      case CREATE_COMMUNITY_LIST:
      case ADD_COMMUNITY_LIST_ENTRY:
        return ReactiveContext.objectId(edit.getDevice(), "community_list", edit.getTargetObject());
      case CREATE_ROUTE_MAP:
      case ADD_RM_CLAUSE:
      case DELETE_RM_CLAUSE:
      case FLIP_RM_CLAUSE:
      case REBIND_RM_OBJECT:
      case SET_RM_ATTRIBUTE:
        return ReactiveContext.objectId(edit.getDevice(), "route_map", edit.getTargetObject());
      case CREATE_ACL:
      case ADD_ACL_LINE:
      case DELETE_ACL_LINE:
      case FLIP_ACL_LINE:
        return ReactiveContext.objectId(edit.getDevice(), "acl", edit.getTargetObject());
      case ATTACH_INTERFACE_ACL:
      case DETACH_INTERFACE_ACL:
        return ReactiveContext.objectId(edit.getDevice(), "iface_acl", edit.getTargetObject());
      case ADD_EBGP_PEER:
      case ADD_IBGP_PEER:
      case ATTACH_PEER_POLICY:
      case DETACH_PEER_POLICY:
        return ReactiveContext.objectId(edit.getDevice(), "bgp_peer", edit.getTargetObject());
      case ADD_BGP_NETWORK:
        return ReactiveContext.objectId(edit.getDevice(), "bgp_network", edit.getTargetObject());
      case ADD_STATIC_ROUTE:
      case DELETE_STATIC_ROUTE:
        return ReactiveContext.objectId(
            edit.getDevice(),
            "static",
            edit.getParams().getOrDefault("vrf", Configuration.DEFAULT_VRF_NAME));
      case SET_OSPF_COST:
      case SET_OSPF_PASSIVE:
        return ReactiveContext.objectId(edit.getDevice(), "ospf", edit.getTargetObject());
      case SET_ISIS_METRIC:
        return ReactiveContext.objectId(edit.getDevice(), "isis", edit.getTargetObject());
      default:
        return ReactiveContext.objectId(
            edit.getDevice(),
            edit.getKind().getDomain().name().toLowerCase(),
            edit.getTargetObject());
    }
  }
}
