package org.batfish.starloom.reactive;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableMap;
import com.google.common.collect.ImmutableSet;
import java.util.ArrayList;
import java.util.Collection;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Locale;
import java.util.Map;
import java.util.Set;
import java.util.TreeSet;
import javax.annotation.Nonnull;
import javax.annotation.Nullable;
import org.batfish.datamodel.BgpActivePeerConfig;
import org.batfish.datamodel.Bgpv4Route;
import org.batfish.datamodel.CommunityList;
import org.batfish.datamodel.Configuration;
import org.batfish.datamodel.Ip;
import org.batfish.datamodel.LineAction;
import org.batfish.datamodel.Prefix;
import org.batfish.datamodel.Route;
import org.batfish.datamodel.RouteFilterLine;
import org.batfish.datamodel.RouteFilterList;
import org.batfish.datamodel.bgp.community.StandardCommunity;
import org.batfish.datamodel.routing_policy.Environment;
import org.batfish.datamodel.routing_policy.RoutingPolicy;
import org.batfish.starloom.edit.PolicyEditApplier;
import org.batfish.starloom.edit.PolicyEditApplier.ClauseView;
import org.batfish.starloom.model.NetworkIntent;
import org.batfish.starloom.model.PrefixTarget;
import org.batfish.starloom.model.ReactiveMessage.Option;
import org.batfish.starloom.model.StarLoomEdit;
import org.batfish.starloom.model.SymbolicConstraint;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintOp;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintValue;
import org.batfish.starloom.model.SymbolicConstraint.ObservationPoint;
import org.batfish.starloom.model.SymbolicConstraint.RouteField;
import org.batfish.starloom.reactive.ReactiveAnalysisSupport.BindingRequirement;
import org.batfish.starloom.reactive.ReactiveAnalysisSupport.SharedObjectVerdict;
import org.batfish.starloom.sim.PolicySliceInspector;
import org.batfish.starloom.sim.PolicySliceInspector.CheckedCommunityList;
import org.batfish.starloom.sim.PolicySliceInspector.CheckedPrefixList;
import org.batfish.starloom.sim.PolicySliceInspector.ClauseTrace;
import org.batfish.starloom.sim.PolicySliceInspector.ConfigUsage;

/**
 * Policy-object repair helper extracted from {@link BgpPolicyRepairContributor}.
 *
 * <p>Handles route-map clause unblocking, deny insertion, attribute setting, orthogonal policy
 * creation, and shared-object ({@code prefix-list} / {@code community-list}) conflict detection,
 * rebinding, and splitting while preserving all protected intact prefixes.
 */
final class PolicyObjectRepairHelper {

  private PolicyObjectRepairHelper() {}

  static void proposeUnblockPolicyEdits(
      String owner,
      String peer,
      String direction,
      ClauseTrace trace,
      Prefix prefix,
      SymbolicConstraint peerAssume,
      SymbolicConstraint goal,
      ReactiveContext ctx,
      Map<String, Option> outOptions) {
    if (trace.policyName == null) {
      return;
    }
    Configuration ownerCfg = ctx.getSnapshot().getConfigurations().get(owner);
    if (ownerCfg == null) {
      return;
    }
    String rmName = trace.policyName;
    RoutingPolicy policy = ownerCfg.getRoutingPolicies().get(rmName);
    if (policy == null) {
      return;
    }
    List<ClauseView> clauses = PolicyEditApplier.extractClauses(policy);
    String rmObj = ReactiveContext.objectId(owner, "route_map", rmName);

    if ("deny".equals(trace.matchedAction) && trace.matchedSeq != null) {
      proposeUnblockExplicitDeny(
          owner,
          ownerCfg,
          peer,
          direction,
          rmName,
          rmObj,
          clauses,
          trace.matchedSeq,
          trace.inputRoute,
          prefix,
          peerAssume,
          goal,
          ctx,
          outOptions);
      return;
    }

    int beforeImplicitCount = outOptions.size();

    // If rmName is shared across multiple consumer slices (e.g., export route-map attached to
    // multiple downstream peers), also offer a dedicated per-peer route-map clone permitting
    // prefix so sibling peers keep the untouched shared route-map.
    if (isSharedAcrossPolicyBindings(rmObj, ctx)) {
      proposeSharedRouteMapUnblockSplit(
          owner,
          ownerCfg,
          peer,
          direction,
          rmName,
          rmObj,
          clauses,
          null,
          prefix,
          peerAssume,
          goal,
          ctx,
          outOptions);
    }

    // Implicit deny: inspect checked prefix-lists with shared-object conflict protection.
    for (CheckedPrefixList cpl : trace.checkedPrefixLists) {
      if (cpl.matched) {
        continue;
      }
      ClauseView cv = findClause(clauses, cpl.seq);
      if (cv == null || cv.action != LineAction.PERMIT) {
        continue;
      }
      proposePrefixListUnblock(
          ownerCfg,
          trace,
          clauses,
          cv,
          cpl.name,
          ImmutableList.of(peerAssume),
          goal,
          ctx,
          outOptions);
    }

    // Implicit deny: inspect checked community-lists when route carries communities.
    for (CheckedCommunityList ccl : trace.checkedCommunityLists) {
      if (ccl.matched) {
        continue;
      }
      ClauseView cv = findClause(clauses, ccl.seq);
      if (cv == null || cv.action != LineAction.PERMIT) {
        continue;
      }
      proposeCommunityListUnblock(
          owner,
          ownerCfg,
          rmName,
          rmObj,
          ccl.seq,
          ccl.name,
          trace.inputRoute.getStandardCommunities(),
          peerAssume,
          goal,
          ctx,
          outOptions);
    }

    // In abstract behavioral mode, skip the synthetic append-clause fallback when an existing
    // checked prefix-list / community-list clause already produced an unblock action on rmName.
    if (ctx.isAbstractBehavioral() && outOptions.size() > beforeImplicitCount) {
      return;
    }

    // Fallback: append a dedicated permit clause at the end of rmName.
    int nextSeq = clauses.isEmpty() ? 10 : clauses.get(clauses.size() - 1).seq + 10;
    String newPl =
        ReactiveContext.uniquePrefixListName(
            ownerCfg, "SL_ADD_" + ReactiveContext.sanitize(prefix.toString()));
    StarLoomEdit createPl =
        new StarLoomEdit(
            StarLoomEdit.Kind.CREATE_PREFIX_LIST,
            owner,
            newPl,
            ImmutableMap.of("action", "PERMIT", "prefixes", prefix.toString()),
            "create prefix-list " + newPl + " for " + prefix);
    StarLoomEdit addClause =
        new StarLoomEdit(
            StarLoomEdit.Kind.ADD_RM_CLAUSE,
            owner,
            rmName,
            ImmutableMap.of(
                "seq", Integer.toString(nextSeq), "action", "PERMIT", "matchPrefixLists", newPl),
            "append permit clause " + nextSeq + " to " + owner + ":" + rmName);
    ctx.recordOption(
        outOptions,
        new Option(
            ctx.nextTrialId("append_permit"),
            ImmutableList.of(peerAssume),
            ImmutableList.of(goal),
            ImmutableList.of(createPl, addClause),
            ImmutableList.of(rmObj),
            ImmutableList.of(rmObj, ReactiveContext.objectId(owner, "prefix_list", newPl)),
            ImmutableList.of()));
  }

  private static void proposeUnblockExplicitDeny(
      String owner,
      Configuration ownerCfg,
      String peer,
      String direction,
      String rmName,
      String rmObj,
      List<ClauseView> clauses,
      int denySeq,
      Bgpv4Route inputRoute,
      Prefix prefix,
      SymbolicConstraint peerAssume,
      SymbolicConstraint goal,
      ReactiveContext ctx,
      Map<String, Option> outOptions) {
    boolean protectsIsolation =
        isDenyClauseProtectingIsolation(owner, rmName, denySeq, peer, direction, prefix, ctx);
    boolean sharedAcrossPeers = isSharedAcrossPolicyBindings(rmObj, ctx);
    if (!protectsIsolation) {
      boolean abstractMode = ctx.isAbstractBehavioral();
      ClauseView subsequentPermit =
          abstractMode
              ? findSubsequentPermittingClause(ownerCfg, clauses, denySeq, inputRoute, direction)
              : null;
      boolean subsequentPermits = subsequentPermit != null;
      boolean subsequentPreservesAttributes =
          subsequentPermit != null && !clauseMutatesAttributes(subsequentPermit);
      if (!abstractMode || subsequentPermits) {
        StarLoomEdit del =
            new StarLoomEdit(
                StarLoomEdit.Kind.DELETE_RM_CLAUSE,
                owner,
                rmName,
                ImmutableMap.of("seq", Integer.toString(denySeq)),
                "delete blocking deny clause " + denySeq + " in " + owner + ":" + rmName);
        ctx.recordOption(
            outOptions,
            new Option(
                ctx.nextTrialId("del_deny"),
                ImmutableList.of(peerAssume),
                ImmutableList.of(goal),
                ImmutableList.of(del),
                ImmutableList.of(rmObj),
                ImmutableList.of(rmObj),
                ImmutableList.of()));
      }

      if (!abstractMode || !subsequentPreservesAttributes) {
        StarLoomEdit flip =
            new StarLoomEdit(
                StarLoomEdit.Kind.FLIP_RM_CLAUSE,
                owner,
                rmName,
                ImmutableMap.of("seq", Integer.toString(denySeq)),
                "flip deny clause " + denySeq + " to permit in " + owner + ":" + rmName);
        ctx.recordOption(
            outOptions,
            new Option(
                ctx.nextTrialId("flip_deny"),
                ImmutableList.of(peerAssume),
                ImmutableList.of(goal),
                ImmutableList.of(flip),
                ImmutableList.of(rmObj),
                ImmutableList.of(rmObj),
                ImmutableList.of()));
      }
    }

    if (sharedAcrossPeers) {
      proposeSharedRouteMapUnblockSplit(
          owner,
          ownerCfg,
          peer,
          direction,
          rmName,
          rmObj,
          clauses,
          denySeq,
          prefix,
          peerAssume,
          goal,
          ctx,
          outOptions);
    }

    if (ctx.isAbstractBehavioral() && !protectsIsolation) {
      return;
    }

    Integer beforeSeq = findFreeSeqBefore(clauses, denySeq);
    if (beforeSeq != null) {
      String newPl =
          ReactiveContext.uniquePrefixListName(
              ownerCfg, "SL_PERMIT_" + ReactiveContext.sanitize(prefix.toString()));
      StarLoomEdit createPl =
          new StarLoomEdit(
              StarLoomEdit.Kind.CREATE_PREFIX_LIST,
              owner,
              newPl,
              ImmutableMap.of("action", "PERMIT", "prefixes", prefix.toString()),
              "create permit prefix-list " + newPl + " for " + prefix);
      StarLoomEdit addPermit =
          new StarLoomEdit(
              StarLoomEdit.Kind.ADD_RM_CLAUSE,
              owner,
              rmName,
              ImmutableMap.of(
                  "seq",
                  Integer.toString(beforeSeq),
                  "action",
                  "PERMIT",
                  "matchPrefixLists",
                  newPl),
              "insert permit clause " + beforeSeq + " for " + prefix + " in " + rmName);
      ctx.recordOption(
          outOptions,
          new Option(
              ctx.nextTrialId("insert_permit"),
              ImmutableList.of(peerAssume),
              ImmutableList.of(goal),
              ImmutableList.of(createPl, addPermit),
              ImmutableList.of(rmObj),
              ImmutableList.of(rmObj, ReactiveContext.objectId(owner, "prefix_list", newPl)),
              ImmutableList.of()));
    }
  }

  /**
   * Checks earlier unmatched {@code PERMIT} clauses in {@code trace} that already carry the exact
   * target attribute transformation ({@code desiredPrepend} or {@code desiredLocalPref}) and
   * proposes prefix-list rebinding / splitting so the traced prefix is redirected into that
   * specialized clause.
   */
  static void proposeUnmatchedSpecializedClauseRedirect(
      @Nullable ClauseTrace trace,
      @Nullable Integer desiredPrepend,
      @Nullable Long desiredLocalPref,
      Collection<SymbolicConstraint> assumes,
      SymbolicConstraint goal,
      ReactiveContext ctx,
      Map<String, Option> outOptions) {
    if (trace == null || trace.policyName == null || trace.checkedPrefixLists.isEmpty()) {
      return;
    }
    Configuration ownerCfg = ctx.getSnapshot().getConfigurations().get(trace.ownerDevice);
    if (ownerCfg == null) {
      return;
    }
    String rmName = trace.policyName;
    RoutingPolicy policy = ownerCfg.getRoutingPolicies().get(rmName);
    if (policy == null) {
      return;
    }
    List<ClauseView> clauses = PolicyEditApplier.extractClauses(policy);
    int matchedSeq = trace.matchedSeq == null ? Integer.MAX_VALUE : trace.matchedSeq;

    for (CheckedPrefixList cpl : trace.checkedPrefixLists) {
      if (cpl.matched || cpl.seq >= matchedSeq) {
        continue;
      }
      ClauseView cv = findClause(clauses, cpl.seq);
      if (cv == null || cv.action != LineAction.PERMIT) {
        continue;
      }
      boolean attrMatches = false;
      if (desiredPrepend != null && cv.prependAsns.size() == desiredPrepend) {
        attrMatches = true;
      }
      if (desiredLocalPref != null && desiredLocalPref.equals(cv.localPref)) {
        attrMatches = true;
      }
      if (!attrMatches) {
        continue;
      }
      proposePrefixListUnblock(
          ownerCfg, trace, clauses, cv, cpl.name, assumes, goal, ctx, outOptions);
    }
  }

  /** A prefix-list PERMIT satisfies the prefix test even when the enclosing clause denies. */
  private static Option extendPrefixList(
      String owner,
      String rmObj,
      String plName,
      Prefix prefix,
      Collection<SymbolicConstraint> assumes,
      SymbolicConstraint goal,
      ReactiveContext ctx) {
    String plObj = ReactiveContext.objectId(owner, "prefix_list", plName);
    StarLoomEdit addEntry =
        new StarLoomEdit(
            StarLoomEdit.Kind.ADD_PREFIX_LIST_ENTRY,
            owner,
            plName,
            ImmutableMap.of("action", "PERMIT", "prefix", prefix.toString()),
            "add " + prefix + " to prefix-list " + owner + ":" + plName);
    return new Option(
        ctx.nextTrialId("extend_pl"),
        assumes,
        ImmutableList.of(goal),
        ImmutableList.of(addEntry),
        ImmutableList.of(rmObj, plObj),
        ImmutableList.of(plObj),
        ImmutableList.of());
  }

  private static void proposePrefixListUnblock(
      Configuration ownerCfg,
      ClauseTrace trace,
      List<ClauseView> clauses,
      ClauseView clause,
      String plName,
      Collection<SymbolicConstraint> assumes,
      SymbolicConstraint goal,
      ReactiveContext ctx,
      Map<String, Option> outOptions) {
    String owner = trace.ownerDevice;
    String rmName = trace.policyName;
    String rmObj = ReactiveContext.objectId(owner, "route_map", rmName);
    int seq = clause.seq;
    Prefix prefix = trace.prefix;
    String plObj = ReactiveContext.objectId(owner, "prefix_list", plName);
    SharedObjectVerdict verdict = checkPrefixListEditability(owner, plName, prefix, true, ctx);
    RouteFilterList currentPl = ownerCfg.getRouteFilterLists().get(plName);
    boolean shadowedByEarlierSamePl = isPrefixListUsedByEarlierClause(clauses, seq, plName);

    if (verdict.isEditableInPlace()
        && !shadowedByEarlierSamePl
        && PolicySliceInspector.matchesAfterPrefixListAppend(ownerCfg, trace, clause, plName)) {
      ctx.recordOption(
          outOptions, extendPrefixList(owner, rmObj, plName, prefix, assumes, goal, ctx));
      if (ctx.isAbstractBehavioral() && !isSharedAcrossPolicyBindings(plObj, ctx)) {
        return;
      }
    }
    Set<Prefix> preservedPrefixes =
        collectPreservedPrefixes(
            owner,
            trace.peerDevice,
            bindingDirection(trace),
            rmName,
            seq,
            plName,
            currentPl,
            shadowedByEarlierSamePl,
            ctx);

    for (Map.Entry<String, RouteFilterList> e : ownerCfg.getRouteFilterLists().entrySet()) {
      String candPlName = e.getKey();
      if (candPlName.equals(plName) || candPlName.startsWith("~")) {
        continue;
      }
      RouteFilterList candPl = e.getValue();
      if (candPl.permits(prefix) && candidatePermitsAll(candPl, preservedPrefixes)) {
        StarLoomEdit rebind =
            new StarLoomEdit(
                StarLoomEdit.Kind.REBIND_RM_OBJECT,
                owner,
                rmName,
                ImmutableMap.of(
                    "seq",
                    Integer.toString(seq),
                    "objectType",
                    "prefix_list",
                    "oldObject",
                    plName,
                    "newObject",
                    candPlName),
                "rebind " + owner + ":" + rmName + " seq " + seq + " -> " + candPlName);
        ctx.recordOption(
            outOptions,
            new Option(
                ctx.nextTrialId("rebind_pl"),
                assumes,
                ImmutableList.of(goal),
                ImmutableList.of(rebind),
                ImmutableList.of(
                    rmObj, plObj, ReactiveContext.objectId(owner, "prefix_list", candPlName)),
                ImmutableList.of(rmObj),
                ImmutableList.of()));
      }
    }

    // Dedicated orthogonal split: Phase 1 CREATE_PREFIX_LIST (preserving clause-scoped permitted
    // prefixes + target prefix) + Phase 3 REBIND_RM_OBJECT.
    Set<String> splitPrefixes = new TreeSet<>();
    splitPrefixes.add(prefix.toString());
    for (Prefix preserved : preservedPrefixes) {
      splitPrefixes.add(preserved.toString());
    }
    if (currentPl != null && !shadowedByEarlierSamePl) {
      for (RouteFilterLine line : currentPl.getLines()) {
        if (line.getAction() == LineAction.PERMIT
            && Ip.ZERO.equals(line.getIpWildcard().getWildcardMask())) {
          splitPrefixes.add(line.getIpWildcard().toPrefix().toString());
        }
      }
    }
    String newPlName = ReactiveContext.uniquePrefixListName(ownerCfg, plName + "_SPLIT");
    StarLoomEdit createSplit =
        new StarLoomEdit(
            StarLoomEdit.Kind.CREATE_PREFIX_LIST,
            owner,
            newPlName,
            ImmutableMap.of("action", "PERMIT", "prefixes", String.join(",", splitPrefixes)),
            "create split prefix-list " + newPlName);
    StarLoomEdit rebindSplit =
        new StarLoomEdit(
            StarLoomEdit.Kind.REBIND_RM_OBJECT,
            owner,
            rmName,
            ImmutableMap.of(
                "seq",
                Integer.toString(seq),
                "objectType",
                "prefix_list",
                "oldObject",
                plName,
                "newObject",
                newPlName),
            "rebind " + owner + ":" + rmName + " seq " + seq + " -> " + newPlName);
    ctx.recordOption(
        outOptions,
        new Option(
            ctx.nextTrialId("split_pl"),
            assumes,
            ImmutableList.of(goal),
            ImmutableList.of(createSplit, rebindSplit),
            ImmutableList.of(rmObj, plObj),
            ImmutableList.of(rmObj, ReactiveContext.objectId(owner, "prefix_list", newPlName)),
            ImmutableList.of()));
  }

  private static boolean isPrefixListUsedByEarlierClause(
      List<ClauseView> clauses, int seq, String plName) {
    for (ClauseView cv : clauses) {
      if (cv.seq < seq && cv.prefixLists.contains(plName)) {
        return true;
      }
    }
    return false;
  }

  private static void proposeCommunityListUnblock(
      String owner,
      Configuration ownerCfg,
      String rmName,
      String rmObj,
      int seq,
      String clName,
      Set<StandardCommunity> routeCommunities,
      SymbolicConstraint peerAssume,
      SymbolicConstraint goal,
      ReactiveContext ctx,
      Map<String, Option> outOptions) {
    if (routeCommunities.isEmpty()) {
      return;
    }
    String clObj = ReactiveContext.objectId(owner, "community_list", clName);
    StandardCommunity sample = routeCommunities.iterator().next();
    StarLoomEdit addComm =
        new StarLoomEdit(
            StarLoomEdit.Kind.ADD_COMMUNITY_LIST_ENTRY,
            owner,
            clName,
            ImmutableMap.of("action", "PERMIT", "communities", sample.toString()),
            "add community " + sample + " to community-list " + owner + ":" + clName);
    ctx.recordOption(
        outOptions,
        new Option(
            ctx.nextTrialId("extend_cl"),
            ImmutableList.of(peerAssume),
            ImmutableList.of(goal),
            ImmutableList.of(addComm),
            ImmutableList.of(rmObj, clObj),
            ImmutableList.of(clObj),
            ImmutableList.of()));

    for (Map.Entry<String, CommunityList> e : ownerCfg.getCommunityLists().entrySet()) {
      String candName = e.getKey();
      if (candName.equals(clName) || candName.startsWith("~")) {
        continue;
      }
      if (e.getValue().matchCommunity(null, sample)) {
        StarLoomEdit rebind =
            new StarLoomEdit(
                StarLoomEdit.Kind.REBIND_RM_OBJECT,
                owner,
                rmName,
                ImmutableMap.of(
                    "seq",
                    Integer.toString(seq),
                    "objectType",
                    "community_list",
                    "oldObject",
                    clName,
                    "newObject",
                    candName),
                "rebind " + owner + ":" + rmName + " seq " + seq + " -> " + candName);
        ctx.recordOption(
            outOptions,
            new Option(
                ctx.nextTrialId("rebind_cl"),
                ImmutableList.of(peerAssume),
                ImmutableList.of(goal),
                ImmutableList.of(rebind),
                ImmutableList.of(
                    rmObj, clObj, ReactiveContext.objectId(owner, "community_list", candName)),
                ImmutableList.of(rmObj),
                ImmutableList.of()));
      }
    }
  }

  /**
   * Builds one or more single-peer deny Options (with explicit {@code assumes} for soundness). When
   * the attached route-map is shared across multiple 2-stage consumer slices, emits both the
   * orthogonal per-peer route-map clone/split option and the in-place deny option so search can
   * pick the cheapest valid repair without breaking sibling consumers.
   */
  static List<Option> buildDenyPeerPrefixOptions(
      String owner,
      String peer,
      String direction,
      String vrf,
      Prefix prefix,
      Collection<SymbolicConstraint> assumes,
      SymbolicConstraint goal,
      ReactiveContext ctx) {
    Configuration ownerCfg = ctx.getSnapshot().getConfigurations().get(owner);
    if (ownerCfg == null) {
      return ImmutableList.of();
    }
    BgpActivePeerConfig peerCfg = ctx.getInspector().getPeerConfig(vrf, owner, peer);
    if (peerCfg == null || peerCfg.getIpv4UnicastAddressFamily() == null) {
      return ImmutableList.of();
    }
    String rawPolicy =
        "out".equals(direction)
            ? peerCfg.getIpv4UnicastAddressFamily().getExportPolicy()
            : peerCfg.getIpv4UnicastAddressFamily().getImportPolicy();
    String rmName = PolicyEditApplier.extractSourceExportRouteMap(ownerCfg, rawPolicy);

    String denyPl =
        ReactiveContext.uniquePrefixListName(
            ownerCfg, "SL_DENY_" + ReactiveContext.sanitize(prefix.toString()));
    StarLoomEdit createDenyPl =
        new StarLoomEdit(
            StarLoomEdit.Kind.CREATE_PREFIX_LIST,
            owner,
            denyPl,
            ImmutableMap.of("action", "PERMIT", "prefixes", prefix.toString()),
            "create match prefix-list " + denyPl + " for denying " + prefix);

    if (rmName != null && ownerCfg.getRoutingPolicies().containsKey(rmName)) {
      List<Option> results = new ArrayList<>();
      List<ClauseView> clauses =
          PolicyEditApplier.extractClauses(ownerCfg.getRoutingPolicies().get(rmName));
      String rmObj = ReactiveContext.objectId(owner, "route_map", rmName);
      if (isSharedAcrossPolicyBindings(rmObj, ctx)) {
        // Clone shared route-map onto a dedicated per-peer route-map with DENY prefix prepended
        // so sibling peers sharing rmName are never impacted.
        String newRm =
            ReactiveContext.uniqueRouteMapName(
                ownerCfg, rmName + "_" + peer.toUpperCase(Locale.ROOT));
        List<StarLoomEdit> splitEdits = new ArrayList<>();
        splitEdits.add(createDenyPl);
        splitEdits.add(
            new StarLoomEdit(
                StarLoomEdit.Kind.CREATE_ROUTE_MAP,
                owner,
                newRm,
                ImmutableMap.of(),
                "clone shared route-map " + rmName + " -> " + newRm + " for " + peer));
        splitEdits.add(
            new StarLoomEdit(
                StarLoomEdit.Kind.ATTACH_PEER_POLICY,
                owner,
                newRm,
                ImmutableMap.of(
                    "vrf", vrf, "peerDevice", peer, "direction", direction, "routeMap", newRm),
                "attach " + newRm + " " + direction + " to " + peer + " on " + owner));
        int denySeq = 5;
        int offset = 0;
        if (!clauses.isEmpty() && clauses.get(0).seq <= denySeq) {
          offset = 10;
        }
        splitEdits.add(
            new StarLoomEdit(
                StarLoomEdit.Kind.ADD_RM_CLAUSE,
                owner,
                newRm,
                ImmutableMap.of(
                    "seq", Integer.toString(denySeq), "action", "DENY", "matchPrefixLists", denyPl),
                "deny " + prefix + " in " + newRm));
        appendClonedClauseEdits(owner, newRm, clauses, offset, null, null, null, null, splitEdits);
        String bgpObj = ReactiveContext.objectId(owner, "bgp", vrf);
        results.add(
            new Option(
                ctx.nextTrialId("split_deny_rm"),
                assumes,
                ImmutableList.of(goal),
                splitEdits,
                ImmutableList.of(rmObj, bgpObj),
                ImmutableList.of(
                    ReactiveContext.objectId(owner, "prefix_list", denyPl),
                    ReactiveContext.objectId(owner, "route_map", newRm),
                    bgpObj),
                ImmutableList.of()));
      }
      // Reuse a deny clause that the accepted route actually passed. A later clause is
      // unreachable, and an earlier match in the list would shadow an appended exact permit.
      ClauseTrace trace = peerTrace(ctx, vrf, owner, peer, direction, prefix);
      if (trace != null && trace.accepted && rmName.equals(trace.policyName)) {
        for (CheckedPrefixList checked : trace.checkedPrefixLists) {
          ClauseView clause = findClause(clauses, checked.seq);
          if (!checked.matched
              && clause != null
              && clause.action == LineAction.DENY
              && !isPrefixListUsedByEarlierClause(clauses, checked.seq, checked.name)
              && PolicySliceInspector.matchesAfterPrefixListAppend(
                  ownerCfg, trace, clause, checked.name)) {
            results.add(extendPrefixList(owner, rmObj, checked.name, prefix, assumes, goal, ctx));
          }
        }
      }
      int firstSeq = clauses.isEmpty() ? 10 : clauses.get(0).seq;
      int denySeq = firstSeq > 1 ? Math.max(1, firstSeq - 5) : 1;
      if (!hasClauseSeq(clauses, denySeq)) {
        StarLoomEdit addDeny =
            new StarLoomEdit(
                StarLoomEdit.Kind.ADD_RM_CLAUSE,
                owner,
                rmName,
                ImmutableMap.of(
                    "seq", Integer.toString(denySeq), "action", "DENY", "matchPrefixLists", denyPl),
                "insert deny clause " + denySeq + " for " + prefix + " in " + owner + ":" + rmName);
        results.add(
            new Option(
                ctx.nextTrialId("deny_rm"),
                assumes,
                ImmutableList.of(goal),
                ImmutableList.of(createDenyPl, addDeny),
                ImmutableList.of(rmObj),
                ImmutableList.of(rmObj, ReactiveContext.objectId(owner, "prefix_list", denyPl)),
                ImmutableList.of()));
      }
      return results;
    }

    String newRm =
        ReactiveContext.uniqueRouteMapName(
            ownerCfg, "SL_FILTER_" + peer.toUpperCase(Locale.ROOT) + "_" + direction);
    StarLoomEdit createRm =
        new StarLoomEdit(
            StarLoomEdit.Kind.CREATE_ROUTE_MAP,
            owner,
            newRm,
            ImmutableMap.of(),
            "create filter route-map " + newRm + " on " + owner);
    StarLoomEdit attach =
        new StarLoomEdit(
            StarLoomEdit.Kind.ATTACH_PEER_POLICY,
            owner,
            newRm,
            ImmutableMap.of(
                "vrf", vrf, "peerDevice", peer, "direction", direction, "routeMap", newRm),
            "attach " + newRm + " " + direction + " to " + peer + " on " + owner);
    StarLoomEdit denyClause =
        new StarLoomEdit(
            StarLoomEdit.Kind.ADD_RM_CLAUSE,
            owner,
            newRm,
            ImmutableMap.of("seq", "10", "action", "DENY", "matchPrefixLists", denyPl),
            "deny " + prefix + " in " + newRm);
    StarLoomEdit permitAll =
        new StarLoomEdit(
            StarLoomEdit.Kind.ADD_RM_CLAUSE,
            owner,
            newRm,
            ImmutableMap.of("seq", "20", "action", "PERMIT"),
            "permit remaining prefixes in " + newRm);
    String bgpObj = ReactiveContext.objectId(owner, "bgp", vrf);
    return ImmutableList.of(
        new Option(
            ctx.nextTrialId("create_deny_rm"),
            assumes,
            ImmutableList.of(goal),
            ImmutableList.of(createDenyPl, createRm, attach, denyClause, permitAll),
            ImmutableList.of(bgpObj),
            ImmutableList.of(
                ReactiveContext.objectId(owner, "prefix_list", denyPl),
                ReactiveContext.objectId(owner, "route_map", newRm),
                bgpObj),
            ImmutableList.of()));
  }

  /** Builds a single-peer deny Option (preferring orthogonal split when route-map is shared). */
  @Nullable
  static Option buildDenyPeerPrefixOption(
      String owner,
      String peer,
      String direction,
      String vrf,
      Prefix prefix,
      Collection<SymbolicConstraint> assumes,
      SymbolicConstraint goal,
      ReactiveContext ctx) {
    List<Option> opts =
        buildDenyPeerPrefixOptions(owner, peer, direction, vrf, prefix, assumes, goal, ctx);
    return opts.isEmpty() ? null : opts.get(0);
  }

  /** Builds edits setting a route-map attribute on an existing or newly synthesized peer policy. */
  @Nonnull
  static List<StarLoomEdit> buildSetAttributeEdits(
      String owner,
      String peer,
      String direction,
      String vrf,
      Prefix prefix,
      String attribute,
      String value,
      @Nullable ClauseTrace trace,
      ReactiveContext ctx,
      Set<String> readObjs,
      Set<String> writtenObjs) {
    Configuration ownerCfg = ctx.getSnapshot().getConfigurations().get(owner);
    if (ownerCfg == null) {
      return ImmutableList.of();
    }
    if (trace != null && trace.policyName != null && trace.matchedSeq != null) {
      StarLoomEdit setAttr =
          new StarLoomEdit(
              StarLoomEdit.Kind.SET_RM_ATTRIBUTE,
              owner,
              trace.policyName,
              ImmutableMap.of(
                  "seq",
                  Integer.toString(trace.matchedSeq),
                  "attribute",
                  attribute,
                  "value",
                  value),
              "set " + attribute + "=" + value + " on " + owner + ":" + trace.policyName);
      String rmObj = ReactiveContext.objectId(owner, "route_map", trace.policyName);
      readObjs.add(rmObj);
      writtenObjs.add(rmObj);
      return ImmutableList.of(setAttr);
    }

    String newPl =
        ReactiveContext.uniquePrefixListName(
            ownerCfg, "SL_ATTR_" + ReactiveContext.sanitize(prefix.toString()));
    String newRm =
        ReactiveContext.uniqueRouteMapName(
            ownerCfg, "SL_SET_" + peer.toUpperCase(Locale.ROOT) + "_" + direction);
    StarLoomEdit createPl =
        new StarLoomEdit(
            StarLoomEdit.Kind.CREATE_PREFIX_LIST,
            owner,
            newPl,
            ImmutableMap.of("action", "PERMIT", "prefixes", prefix.toString()),
            "create prefix-list " + newPl);
    StarLoomEdit createRm =
        new StarLoomEdit(
            StarLoomEdit.Kind.CREATE_ROUTE_MAP,
            owner,
            newRm,
            ImmutableMap.of(),
            "create route-map " + newRm);
    StarLoomEdit attach =
        new StarLoomEdit(
            StarLoomEdit.Kind.ATTACH_PEER_POLICY,
            owner,
            newRm,
            ImmutableMap.of(
                "vrf", vrf, "peerDevice", peer, "direction", direction, "routeMap", newRm),
            "attach " + newRm + " " + direction + " to " + peer);
    StarLoomEdit clause =
        new StarLoomEdit(
            StarLoomEdit.Kind.ADD_RM_CLAUSE,
            owner,
            newRm,
            ImmutableMap.of("seq", "10", "action", "PERMIT", "matchPrefixLists", newPl),
            "add permit clause 10 in " + newRm);
    StarLoomEdit setAttr =
        new StarLoomEdit(
            StarLoomEdit.Kind.SET_RM_ATTRIBUTE,
            owner,
            newRm,
            ImmutableMap.of("seq", "10", "attribute", attribute, "value", value),
            "set " + attribute + "=" + value + " in " + newRm);
    StarLoomEdit permitRest =
        new StarLoomEdit(
            StarLoomEdit.Kind.ADD_RM_CLAUSE,
            owner,
            newRm,
            ImmutableMap.of("seq", "20", "action", "PERMIT"),
            "permit remaining prefixes in " + newRm);
    String bgpObj = ReactiveContext.objectId(owner, "bgp", vrf);
    readObjs.add(bgpObj);
    writtenObjs.add(ReactiveContext.objectId(owner, "prefix_list", newPl));
    writtenObjs.add(ReactiveContext.objectId(owner, "route_map", newRm));
    writtenObjs.add(bgpObj);
    return ImmutableList.of(createPl, createRm, attach, clause, setAttr, permitRest);
  }

  /**
   * Two independent kinds of sharing can make a whole-clause attribute change too broad. A more
   * specific clause isolates one prefix. A dedicated route-map isolates one peer. Offer both
   * together when a shared binding needs the two restrictions.
   */
  static void proposeRouteMapAttributeSplit(
      String vrf,
      String attribute,
      String value,
      @Nullable ClauseTrace trace,
      Collection<SymbolicConstraint> assumes,
      SymbolicConstraint goal,
      ReactiveContext ctx,
      Map<String, Option> outOptions) {
    if (trace == null || trace.policyName == null || trace.matchedSeq == null) {
      return;
    }
    String owner = trace.ownerDevice;
    String peer = trace.peerDevice;
    String direction = bindingDirection(trace);
    String rmName = trace.policyName;
    String rmObj = ReactiveContext.objectId(owner, "route_map", rmName);
    boolean sharedByPeers = isSharedAcrossPolicyBindings(rmObj, ctx);
    boolean sharedByPrefixes = false;
    for (Prefix other : ctx.getInspector().getPrefixesForConfig(rmObj)) {
      if (!other.equals(trace.prefix)) {
        ClauseTrace sibling = peerTrace(ctx, vrf, owner, peer, direction, other);
        if (sibling != null
            && rmName.equals(sibling.policyName)
            && trace.matchedSeq.equals(sibling.matchedSeq)) {
          sharedByPrefixes = true;
          break;
        }
      }
    }
    if (!sharedByPeers && !sharedByPrefixes) {
      return;
    }
    Configuration ownerCfg = ctx.getSnapshot().getConfigurations().get(owner);
    if (ownerCfg == null) {
      return;
    }
    RoutingPolicy policy = ownerCfg.getRoutingPolicies().get(rmName);
    if (policy == null) {
      return;
    }
    List<ClauseView> clauses = PolicyEditApplier.extractClauses(policy);
    int matchedIdx = findClauseIndex(clauses, trace.matchedSeq);
    if (matchedIdx < 0) {
      return;
    }
    ClauseView matched = clauses.get(matchedIdx);
    String specPl =
        ReactiveContext.uniquePrefixListName(
            ownerCfg, "SL_SPEC_" + ReactiveContext.sanitize(trace.prefix.toString()));
    String plObj = ReactiveContext.objectId(owner, "prefix_list", specPl);
    StarLoomEdit createPl =
        new StarLoomEdit(
            StarLoomEdit.Kind.CREATE_PREFIX_LIST,
            owner,
            specPl,
            ImmutableMap.of("action", "PERMIT", "prefixes", trace.prefix.toString()),
            "create prefix-list " + specPl + " for " + trace.prefix);
    int[] seqPlan = computeInsertionSeqAndTailOffset(clauses, matchedIdx);
    int specSeq = seqPlan[0];
    int tailOffset = seqPlan[1];
    // In-place insertion must preserve the order and sequence numbers of every existing clause.
    if (sharedByPrefixes && tailOffset == 0 && matched.asPathExprs.isEmpty()) {
      List<StarLoomEdit> edits = new ArrayList<>();
      edits.add(createPl);
      appendClauseEdits(
          owner, rmName, specSeq, matched, ImmutableList.of(specPl), attribute, value, edits);
      ctx.recordOption(
          outOptions,
          new Option(
              ctx.nextTrialId("specialize_attr_rm"),
              assumes,
              ImmutableList.of(goal),
              edits,
              ImmutableList.of(rmObj),
              ImmutableList.of(rmObj, plObj),
              ImmutableList.of()));
    }
    if (!sharedByPeers) {
      return;
    }

    String newRm =
        ReactiveContext.uniqueRouteMapName(ownerCfg, rmName + "_" + peer.toUpperCase(Locale.ROOT));
    String bgpObj = ReactiveContext.objectId(owner, "bgp", vrf);
    String newRmObj = ReactiveContext.objectId(owner, "route_map", newRm);
    List<StarLoomEdit> clone =
        ImmutableList.of(
            new StarLoomEdit(
                StarLoomEdit.Kind.CREATE_ROUTE_MAP,
                owner,
                newRm,
                ImmutableMap.of(),
                "clone shared route-map " + rmName + " -> " + newRm + " for " + peer),
            new StarLoomEdit(
                StarLoomEdit.Kind.ATTACH_PEER_POLICY,
                owner,
                newRm,
                ImmutableMap.of(
                    "vrf", vrf, "peerDevice", peer, "direction", direction, "routeMap", newRm),
                "attach " + newRm + " " + direction + " to " + peer + " on " + owner));
    List<StarLoomEdit> splitEdits = new ArrayList<>(clone);
    appendClonedClauseEdits(
        owner, newRm, clauses, 0, null, trace.matchedSeq, attribute, value, splitEdits);
    ctx.recordOption(
        outOptions,
        new Option(
            ctx.nextTrialId("split_attr_rm"),
            assumes,
            ImmutableList.of(goal),
            splitEdits,
            ImmutableList.of(rmObj, bgpObj),
            ImmutableList.of(newRmObj, bgpObj),
            ImmutableList.of()));

    List<StarLoomEdit> specEdits = new ArrayList<>(clone);
    specEdits.add(createPl);
    appendClonedClauseEdits(
        owner, newRm, clauses.subList(0, matchedIdx), 0, null, null, null, null, specEdits);
    appendClauseEdits(
        owner, newRm, specSeq, matched, ImmutableList.of(specPl), attribute, value, specEdits);
    appendClonedClauseEdits(
        owner,
        newRm,
        clauses.subList(matchedIdx, clauses.size()),
        tailOffset,
        null,
        null,
        null,
        null,
        specEdits);
    ctx.recordOption(
        outOptions,
        new Option(
            ctx.nextTrialId("split_spec_attr_rm"),
            assumes,
            ImmutableList.of(goal),
            specEdits,
            ImmutableList.of(rmObj, bgpObj),
            ImmutableList.of(plObj, newRmObj, bgpObj),
            ImmutableList.of()));
  }

  private static void proposeSharedRouteMapUnblockSplit(
      String owner,
      Configuration ownerCfg,
      String peer,
      String direction,
      String rmName,
      String rmObj,
      List<ClauseView> clauses,
      @Nullable Integer skipDenySeq,
      Prefix prefix,
      SymbolicConstraint peerAssume,
      SymbolicConstraint goal,
      ReactiveContext ctx,
      Map<String, Option> outOptions) {
    String vrf = goal.getLhs().getVrf();
    String newRm =
        ReactiveContext.uniqueRouteMapName(ownerCfg, rmName + "_" + peer.toUpperCase(Locale.ROOT));
    List<StarLoomEdit> splitEdits = new ArrayList<>();
    Set<String> writtenObjs = new LinkedHashSet<>();
    String bgpObj = ReactiveContext.objectId(owner, "bgp", vrf);
    writtenObjs.add(ReactiveContext.objectId(owner, "route_map", newRm));
    writtenObjs.add(bgpObj);

    splitEdits.add(
        new StarLoomEdit(
            StarLoomEdit.Kind.CREATE_ROUTE_MAP,
            owner,
            newRm,
            ImmutableMap.of(),
            "clone shared route-map " + rmName + " -> " + newRm + " for " + peer));
    splitEdits.add(
        new StarLoomEdit(
            StarLoomEdit.Kind.ATTACH_PEER_POLICY,
            owner,
            newRm,
            ImmutableMap.of(
                "vrf", vrf, "peerDevice", peer, "direction", direction, "routeMap", newRm),
            "attach " + newRm + " " + direction + " to " + peer + " on " + owner));

    // Preserve ALL existing clauses on the dedicated per-peer route-map and insert an exact-prefix
    // PERMIT exception ahead of the blocking deny (or at the head for implicit deny). This
    // guarantees
    // exact-prefix admission while keeping unrelated prefixes denied and preserving sibling routes.
    String newPl =
        ReactiveContext.uniquePrefixListName(
            ownerCfg, "SL_PERMIT_" + ReactiveContext.sanitize(prefix.toString()));
    writtenObjs.add(ReactiveContext.objectId(owner, "prefix_list", newPl));
    splitEdits.add(
        new StarLoomEdit(
            StarLoomEdit.Kind.CREATE_PREFIX_LIST,
            owner,
            newPl,
            ImmutableMap.of("action", "PERMIT", "prefixes", prefix.toString()),
            "create permit prefix-list " + newPl + " for " + prefix));
    int insertIdx = skipDenySeq == null ? 0 : Math.max(0, findClauseIndex(clauses, skipDenySeq));
    int[] seqPlan = computeInsertionSeqAndTailOffset(clauses, insertIdx);
    int permitSeq = seqPlan[0];
    int tailOffset = seqPlan[1];
    appendClonedClauseEdits(
        owner, newRm, clauses.subList(0, insertIdx), 0, null, null, null, null, splitEdits);
    splitEdits.add(
        new StarLoomEdit(
            StarLoomEdit.Kind.ADD_RM_CLAUSE,
            owner,
            newRm,
            ImmutableMap.of(
                "seq", Integer.toString(permitSeq), "action", "PERMIT", "matchPrefixLists", newPl),
            "permit " + prefix + " in dedicated " + newRm));
    appendClonedClauseEdits(
        owner,
        newRm,
        clauses.subList(insertIdx, clauses.size()),
        tailOffset,
        null,
        null,
        null,
        null,
        splitEdits);

    ctx.recordOption(
        outOptions,
        new Option(
            ctx.nextTrialId("split_unblock_rm"),
            ImmutableList.of(peerAssume),
            ImmutableList.of(goal),
            splitEdits,
            ImmutableList.of(rmObj, bgpObj),
            writtenObjs,
            ImmutableList.of()));
  }

  private static int findClauseIndex(List<ClauseView> clauses, int seq) {
    for (int i = 0; i < clauses.size(); i++) {
      if (clauses.get(i).seq == seq) {
        return i;
      }
    }
    return -1;
  }

  /**
   * Computes {@code [insertSeq, tailOffset]} so inserting a new clause immediately before {@code
   * clauses.get(insertIdx)} produces strictly increasing, collision-free sequence numbers while
   * keeping all clauses prior to {@code insertIdx} at their original sequence numbers.
   */
  private static int[] computeInsertionSeqAndTailOffset(List<ClauseView> clauses, int insertIdx) {
    if (clauses.isEmpty() || insertIdx >= clauses.size()) {
      int nextSeq = clauses.isEmpty() ? 10 : clauses.get(clauses.size() - 1).seq + 10;
      return new int[] {nextSeq, 0};
    }
    int targetSeq = clauses.get(insertIdx).seq;
    if (insertIdx == 0) {
      int insertSeq = Math.max(1, Math.min(5, targetSeq - 1));
      int offset = targetSeq <= insertSeq ? 10 : 0;
      return new int[] {insertSeq, offset};
    }
    int prevSeq = clauses.get(insertIdx - 1).seq;
    if (targetSeq - prevSeq > 1) {
      return new int[] {prevSeq + 1, 0};
    }
    int insertSeq = prevSeq + 5;
    int offset = insertSeq - targetSeq + 5;
    return new int[] {insertSeq, offset};
  }

  private static void appendClonedClauseEdits(
      String owner,
      String targetRm,
      List<ClauseView> clauses,
      int seqOffset,
      @Nullable Integer skipSeq,
      @Nullable Integer overrideSeq,
      @Nullable String overrideAttr,
      @Nullable String overrideValue,
      List<StarLoomEdit> outEdits) {
    for (ClauseView cv : clauses) {
      if (skipSeq != null && cv.seq == skipSeq) {
        continue;
      }
      boolean overridingThis = overrideSeq != null && cv.seq == overrideSeq && overrideAttr != null;
      appendClauseEdits(
          owner,
          targetRm,
          cv.seq + seqOffset,
          cv,
          cv.prefixLists,
          overridingThis ? overrideAttr : null,
          overridingThis ? overrideValue : null,
          outEdits);
    }
  }

  private static void appendClauseEdits(
      String owner,
      String targetRm,
      int seq,
      ClauseView cv,
      List<String> prefixLists,
      @Nullable String overrideAttr,
      @Nullable String overrideValue,
      List<StarLoomEdit> outEdits) {
    Map<String, String> params = new LinkedHashMap<>();
    params.put("seq", Integer.toString(seq));
    params.put("action", cv.action.name());
    if (!prefixLists.isEmpty()) {
      params.put("matchPrefixLists", String.join(",", prefixLists));
    }
    if (!cv.communityLists.isEmpty()) {
      params.put("matchCommunityLists", String.join(",", cv.communityLists));
    }
    if (!cv.asPathLists.isEmpty()) {
      params.put("matchAsPathLists", String.join(",", cv.asPathLists));
    }
    outEdits.add(
        new StarLoomEdit(
            StarLoomEdit.Kind.ADD_RM_CLAUSE,
            owner,
            targetRm,
            params,
            "clone clause " + cv.seq + " into " + targetRm + " at " + seq));
    appendPreservedClauseAttributes(
        owner, targetRm, seq, cv, overrideAttr, overrideValue, outEdits);
  }

  private static void appendPreservedClauseAttributes(
      String owner,
      String targetRm,
      int seq,
      ClauseView cv,
      @Nullable String overrideAttr,
      @Nullable String overrideValue,
      List<StarLoomEdit> outEdits) {
    boolean overriding = overrideAttr != null;
    if (!cv.prependAsns.isEmpty()
        && !(overriding && "asPathPrepend".equalsIgnoreCase(overrideAttr))) {
      StringBuilder sb = new StringBuilder();
      for (int i = 0; i < cv.prependAsns.size(); i++) {
        if (i > 0) {
          sb.append(' ');
        }
        sb.append(cv.prependAsns.get(i));
      }
      outEdits.add(
          new StarLoomEdit(
              StarLoomEdit.Kind.SET_RM_ATTRIBUTE,
              owner,
              targetRm,
              ImmutableMap.of(
                  "seq",
                  Integer.toString(seq),
                  "attribute",
                  "asPathPrepend",
                  "value",
                  sb.toString()),
              "preserve prepend on cloned clause " + seq));
    }
    if (cv.localPref != null && !(overriding && "localPref".equalsIgnoreCase(overrideAttr))) {
      outEdits.add(
          new StarLoomEdit(
              StarLoomEdit.Kind.SET_RM_ATTRIBUTE,
              owner,
              targetRm,
              ImmutableMap.of(
                  "seq",
                  Integer.toString(seq),
                  "attribute",
                  "localPref",
                  "value",
                  Long.toString(cv.localPref)),
              "preserve localPref on cloned clause " + seq));
    }
    if (cv.med != null && !(overriding && "med".equalsIgnoreCase(overrideAttr))) {
      outEdits.add(
          new StarLoomEdit(
              StarLoomEdit.Kind.SET_RM_ATTRIBUTE,
              owner,
              targetRm,
              ImmutableMap.of(
                  "seq", Integer.toString(seq), "attribute", "med", "value", Long.toString(cv.med)),
              "preserve med on cloned clause " + seq));
    }
    if (cv.deleteAllCommunities
        && !(overriding && "deleteAllCommunities".equalsIgnoreCase(overrideAttr))) {
      outEdits.add(
          new StarLoomEdit(
              StarLoomEdit.Kind.SET_RM_ATTRIBUTE,
              owner,
              targetRm,
              ImmutableMap.of(
                  "seq",
                  Integer.toString(seq),
                  "attribute",
                  "deleteAllCommunities",
                  "value",
                  "true"),
              "preserve deleteAllCommunities on cloned clause " + seq));
    }
    if (!cv.setCommunities.isEmpty()
        && !(overriding && "setCommunity".equalsIgnoreCase(overrideAttr))) {
      outEdits.add(
          new StarLoomEdit(
              StarLoomEdit.Kind.SET_RM_ATTRIBUTE,
              owner,
              targetRm,
              ImmutableMap.of(
                  "seq",
                  Integer.toString(seq),
                  "attribute",
                  "setCommunity",
                  "value",
                  String.join(",", cv.setCommunities)),
              "preserve setCommunity on cloned clause " + seq));
    }
    if (!cv.addCommunities.isEmpty()
        && !(overriding && "addCommunity".equalsIgnoreCase(overrideAttr))) {
      outEdits.add(
          new StarLoomEdit(
              StarLoomEdit.Kind.SET_RM_ATTRIBUTE,
              owner,
              targetRm,
              ImmutableMap.of(
                  "seq",
                  Integer.toString(seq),
                  "attribute",
                  "addCommunity",
                  "value",
                  String.join(",", cv.addCommunities)),
              "preserve addCommunity on cloned clause " + seq));
    }
    if (!cv.deleteCommunities.isEmpty()
        && !(overriding && "deleteCommunity".equalsIgnoreCase(overrideAttr))) {
      outEdits.add(
          new StarLoomEdit(
              StarLoomEdit.Kind.SET_RM_ATTRIBUTE,
              owner,
              targetRm,
              ImmutableMap.of(
                  "seq",
                  Integer.toString(seq),
                  "attribute",
                  "deleteCommunity",
                  "value",
                  String.join(",", cv.deleteCommunities)),
              "preserve deleteCommunity on cloned clause " + seq));
    }
    if (!cv.deleteCommunityLists.isEmpty()
        && !(overriding && "deleteCommunityList".equalsIgnoreCase(overrideAttr))) {
      outEdits.add(
          new StarLoomEdit(
              StarLoomEdit.Kind.SET_RM_ATTRIBUTE,
              owner,
              targetRm,
              ImmutableMap.of(
                  "seq",
                  Integer.toString(seq),
                  "attribute",
                  "deleteCommunityList",
                  "value",
                  String.join(",", cv.deleteCommunityLists)),
              "preserve deleteCommunityList on cloned clause " + seq));
    }
    if (overriding && overrideValue != null) {
      outEdits.add(
          new StarLoomEdit(
              StarLoomEdit.Kind.SET_RM_ATTRIBUTE,
              owner,
              targetRm,
              ImmutableMap.of(
                  "seq", Integer.toString(seq), "attribute", overrideAttr, "value", overrideValue),
              "set " + overrideAttr + "=" + overrideValue + " on cloned clause " + seq));
    }
  }

  static boolean isSharedAcrossPolicyBindings(String configObj, ReactiveContext ctx) {
    return ctx.getInspector().getPolicyBindingsForConfig(configObj).size() > 1
        || ctx.getInspector().getAffectedConsumerSlicesForConfig(configObj).size() > 1;
  }

  private static String bindingDirection(ClauseTrace trace) {
    return "export".equals(trace.direction) ? "out" : "in";
  }

  @Nullable
  private static ClauseTrace peerTrace(
      ReactiveContext ctx, String vrf, String owner, String peer, String direction, Prefix prefix) {
    return "out".equals(direction)
        ? ctx.getInspector().getExportTrace(vrf, owner, peer, prefix)
        : ctx.getInspector().getImportTrace(vrf, owner, peer, prefix);
  }

  static void proposeSetPeerAttribute(
      String owner,
      String peer,
      String direction,
      String vrf,
      Prefix prefix,
      String attribute,
      String value,
      SymbolicConstraint goal,
      ReactiveContext ctx,
      Map<String, Option> outOptions) {
    String sourcePeer = "out".equals(direction) ? owner : peer;
    SymbolicConstraint presentAssume =
        new SymbolicConstraint(
            ObservationPoint.bestRoute(
                vrf, sourcePeer, PrefixTarget.of(prefix), RouteField.PRESENT),
            ConstraintOp.EQ,
            ConstraintValue.ofBool(true));
    ClauseTrace trace = peerTrace(ctx, vrf, owner, peer, direction, prefix);
    Set<String> readObjs = new LinkedHashSet<>();
    Set<String> writtenObjs = new LinkedHashSet<>();
    List<StarLoomEdit> edits =
        buildSetAttributeEdits(
            owner,
            peer,
            direction,
            vrf,
            prefix,
            attribute,
            value,
            trace,
            ctx,
            readObjs,
            writtenObjs);
    if (!edits.isEmpty()) {
      ctx.recordOption(
          outOptions,
          new Option(
              ctx.nextTrialId("set_" + attribute),
              ImmutableList.of(presentAssume),
              ImmutableList.of(goal),
              edits,
              readObjs,
              writtenObjs,
              ImmutableList.of()));
    }
    proposeRouteMapAttributeSplit(
        vrf, attribute, value, trace, ImmutableList.of(presentAssume), goal, ctx, outOptions);
  }

  private static SharedObjectVerdict checkPrefixListEditability(
      String owner, String plName, Prefix targetPrefix, boolean desiredMatch, ReactiveContext ctx) {
    List<BindingRequirement> reqs = new ArrayList<>();
    reqs.add(new BindingRequirement("repair", targetPrefix, desiredMatch));

    Configuration cfg = ctx.getSnapshot().getConfigurations().get(owner);
    if (cfg != null) {
      int referencingPeers = countPeersReferencingPrefixList(cfg, owner, plName, ctx);
      if (referencingPeers > 1) {
        for (NetworkIntent intact : ctx.getIntactIntents()) {
          if (intact.getTarget().contains(targetPrefix)
              && ("isolation".equals(intact.getCategory())
                  || "waypointing".equals(intact.getCategory()))) {
            reqs.add(new BindingRequirement("intact:" + intact.getId(), targetPrefix, false));
          }
        }
      }
      for (RoutingPolicy pol : cfg.getRoutingPolicies().values()) {
        if (pol.getName().startsWith("~")) {
          continue;
        }
        for (ClauseView cv : PolicyEditApplier.extractClauses(pol)) {
          if (cv.prefixLists.contains(plName) && cv.action == LineAction.DENY) {
            reqs.add(
                new BindingRequirement(
                    "deny_binding:" + pol.getName() + ":" + cv.seq, targetPrefix, false));
          }
        }
      }
    }
    return ReactiveAnalysisSupport.checkSharedObjectEditability(reqs);
  }

  private static Set<Prefix> collectPreservedPrefixes(
      String owner,
      String peer,
      String direction,
      String rmName,
      int seq,
      String plName,
      @Nullable RouteFilterList currentPl,
      boolean shadowedByEarlierSamePl,
      ReactiveContext ctx) {
    if (currentPl == null) {
      return ImmutableSet.of();
    }
    Set<Prefix> candidates = new LinkedHashSet<>();
    candidates.addAll(
        ctx.getInspector()
            .getPrefixesForConfig(PolicySliceInspector.configKey(owner, "prefix_list", plName)));
    candidates.addAll(
        ctx.getInspector()
            .getPrefixesForConfig(PolicySliceInspector.configKey(owner, "route_map", rmName)));
    for (NetworkIntent intact : ctx.getIntactIntents()) {
      candidates.addAll(intact.getTarget().getMembers());
    }

    Set<Prefix> preserved = new LinkedHashSet<>();
    for (Prefix p : candidates) {
      if (!currentPl.permits(p)) {
        continue;
      }
      // If an earlier clause in the same route-map also matches plName, check whether p actually
      // matched clause `seq` (prefixes handled by an earlier clause do not depend on clause `seq`).
      if (shadowedByEarlierSamePl) {
        ClauseTrace tr =
            "out".equals(direction)
                ? ctx.getInspector().getExportTrace(owner, peer, p)
                : ctx.getInspector().getImportTrace(owner, peer, p);
        if (tr == null
            || !rmName.equals(tr.policyName)
            || !Integer.valueOf(seq).equals(tr.matchedSeq)) {
          continue;
        }
      }
      for (NetworkIntent intact : ctx.getIntactIntents()) {
        if (intact.getTarget().contains(p)) {
          preserved.add(p);
          break;
        }
      }
    }
    return preserved;
  }

  private static boolean candidatePermitsAll(RouteFilterList cand, Set<Prefix> required) {
    for (Prefix p : required) {
      if (!cand.permits(p)) {
        return false;
      }
    }
    return true;
  }

  private static int countPeersReferencingPrefixList(
      Configuration cfg, String owner, String plName, ReactiveContext ctx) {
    int count = 0;
    for (String peer : ctx.getInspector().getActivePeerDevices(owner)) {
      BgpActivePeerConfig pc = ctx.getInspector().getPeerConfig(owner, peer);
      if (pc == null || pc.getIpv4UnicastAddressFamily() == null) {
        continue;
      }
      String expRm =
          PolicyEditApplier.extractSourceExportRouteMap(
              cfg, pc.getIpv4UnicastAddressFamily().getExportPolicy());
      String impRm = pc.getIpv4UnicastAddressFamily().getImportPolicy();
      if (policyReferencesPrefixList(cfg, expRm, plName)
          || policyReferencesPrefixList(cfg, impRm, plName)) {
        count++;
      }
    }
    return count;
  }

  private static boolean policyReferencesPrefixList(
      Configuration cfg, @Nullable String rmName, String plName) {
    if (rmName == null) {
      return false;
    }
    RoutingPolicy pol = cfg.getRoutingPolicies().get(rmName);
    if (pol == null) {
      return false;
    }
    for (ClauseView cv : PolicyEditApplier.extractClauses(pol)) {
      if (cv.prefixLists.contains(plName)) {
        return true;
      }
    }
    return false;
  }

  private static boolean isDenyClauseProtectingIsolation(
      String owner,
      String rmName,
      int seq,
      String peer,
      String direction,
      Prefix targetPrefix,
      ReactiveContext ctx) {
    // Check ALL directional usages of rmName on owner across all VRFs and both in/out directions:
    // - on the target edge: protects isolation for any OTHER prefix p != targetPrefix;
    // - on any sibling edge sharing rmName: protects isolation for ANY prefix (including
    //   targetPrefix itself!).
    String rmKey = PolicySliceInspector.configKey(owner, "route_map", rmName);
    for (ConfigUsage usage : ctx.getInspector().getUsagesForConfig(rmKey)) {
      String uDir = "export".equals(usage.direction) ? "out" : "in";
      String receiverDev = usage.getConsumerDevice();
      boolean sameEdge = usage.peerDevice.equals(peer) && uDir.equals(direction);
      for (NetworkIntent intact : ctx.getIntactIntents()) {
        if (!"isolation".equals(intact.getCategory()) || !intact.getVrf().equals(usage.vrf)) {
          continue;
        }
        if (!intact.getTarget().getMembers().contains(usage.prefix)) {
          continue;
        }
        if (sameEdge && usage.prefix.equals(targetPrefix)) {
          continue;
        }
        if (!isLayer3Connected(receiverDev, intact.getDevice(), ctx)) {
          continue;
        }
        ClauseTrace tr =
            "export".equals(usage.direction)
                ? ctx.getInspector()
                    .getExportTrace(usage.vrf, owner, usage.peerDevice, usage.prefix)
                : ctx.getInspector()
                    .getImportTrace(usage.vrf, owner, usage.peerDevice, usage.prefix);
        if (tr != null
            && !tr.accepted
            && rmName.equals(tr.policyName)
            && Integer.valueOf(seq).equals(tr.matchedSeq)) {
          return true;
        }
      }
    }
    return false;
  }

  private static boolean isLayer3Connected(String src, String dst, ReactiveContext ctx) {
    if (src.equals(dst)) {
      return true;
    }
    Set<String> visited = new LinkedHashSet<>();
    java.util.Deque<String> queue = new java.util.ArrayDeque<>();
    visited.add(src);
    queue.add(src);
    while (!queue.isEmpty()) {
      String cur = queue.poll();
      for (String nbr : ctx.getInspector().getPhysicalL3Neighbors(cur)) {
        if (dst.equals(nbr)) {
          return true;
        }
        if (visited.add(nbr)) {
          queue.add(nbr);
        }
      }
    }
    return false;
  }

  @Nullable
  private static Integer findFreeSeqBefore(List<ClauseView> clauses, int denySeq) {
    int prevSeq = 0;
    for (ClauseView cv : clauses) {
      if (cv.seq < denySeq && cv.seq > prevSeq) {
        prevSeq = cv.seq;
      }
    }
    int preferred = denySeq - 5;
    if (preferred > prevSeq && preferred < denySeq && !hasClauseSeq(clauses, preferred)) {
      return preferred;
    }
    if (denySeq - prevSeq > 1) {
      return prevSeq + (denySeq - prevSeq) / 2;
    }
    // Contiguous clauses immediately precede denySeq (e.g., 9 and 10). Since trace reached
    // denySeq, no earlier clause matched targetPrefix, so any earlier free seq in [1, denySeq-1]
    // safely permits targetPrefix without altering any other prefix.
    for (int cand = denySeq - 1; cand >= 1; cand--) {
      if (!hasClauseSeq(clauses, cand)) {
        return cand;
      }
    }
    return null;
  }

  @Nullable
  static ClauseView resolveMatchedClause(
      String owner, @Nullable ClauseTrace trace, ReactiveContext ctx) {
    if (trace == null || trace.policyName == null || trace.matchedSeq == null) {
      return null;
    }
    Configuration cfg = ctx.getSnapshot().getConfigurations().get(owner);
    if (cfg == null) {
      return null;
    }
    RoutingPolicy pol = cfg.getRoutingPolicies().get(trace.policyName);
    if (pol == null) {
      return null;
    }
    return findClause(PolicyEditApplier.extractClauses(pol), trace.matchedSeq);
  }

  private static boolean hasClauseSeq(List<ClauseView> clauses, int seq) {
    return findClause(clauses, seq) != null;
  }

  /**
   * Returns the first subsequent clause matching {@code inputRoute} after {@code denySeq} iff that
   * clause has action {@code PERMIT}; otherwise returns {@code null} (meaning deleting {@code
   * denySeq} still denies {@code inputRoute}).
   */
  @Nullable
  private static ClauseView findSubsequentPermittingClause(
      Configuration ownerCfg,
      List<ClauseView> clauses,
      int denySeq,
      Bgpv4Route inputRoute,
      String direction) {
    Environment.Direction envDir =
        "out".equalsIgnoreCase(direction) ? Environment.Direction.OUT : Environment.Direction.IN;
    for (ClauseView cv : clauses) {
      if (cv.seq <= denySeq) {
        continue;
      }
      Bgpv4Route.Builder outBuilder = inputRoute.toBuilder();
      if (envDir == Environment.Direction.OUT) {
        outBuilder.setNextHopIp(Route.UNSET_ROUTE_NEXT_HOP_IP);
      }
      Environment env =
          Environment.builder(ownerCfg)
              .setOriginalRoute(inputRoute)
              .setOutputRoute(outBuilder)
              .setDirection(envDir)
              .build();
      if (cv.ifStmt.getGuard().evaluate(env).getBooleanValue()) {
        return cv.action == LineAction.PERMIT ? cv : null;
      }
    }
    return null;
  }

  /**
   * Returns {@code true} iff {@code cv} modifies BGP route attributes (LP, MED, AS-path prepend, or
   * communities), making fall-through deletion behaviorally distinct from a bare permit flip.
   */
  private static boolean clauseMutatesAttributes(ClauseView cv) {
    return !cv.prependAsns.isEmpty()
        || cv.localPref != null
        || cv.med != null
        || !cv.setCommunities.isEmpty()
        || !cv.addCommunities.isEmpty()
        || !cv.deleteCommunities.isEmpty()
        || !cv.deleteCommunityLists.isEmpty()
        || cv.deleteAllCommunities;
  }

  private static ClauseView findClause(List<ClauseView> clauses, int seq) {
    for (ClauseView cv : clauses) {
      if (cv.seq == seq) {
        return cv;
      }
    }
    return null;
  }
}
