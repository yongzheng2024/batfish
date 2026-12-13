package org.batfish.starloom.reactive;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableMap;
import com.google.common.collect.ImmutableSet;
import java.util.ArrayList;
import java.util.Collection;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Locale;
import java.util.Map;
import java.util.Set;
import java.util.TreeSet;
import javax.annotation.Nonnull;
import javax.annotation.Nullable;
import org.batfish.datamodel.BgpActivePeerConfig;
import org.batfish.datamodel.CommunityList;
import org.batfish.datamodel.Configuration;
import org.batfish.datamodel.Ip;
import org.batfish.datamodel.LineAction;
import org.batfish.datamodel.Prefix;
import org.batfish.datamodel.RouteFilterLine;
import org.batfish.datamodel.RouteFilterList;
import org.batfish.datamodel.bgp.community.StandardCommunity;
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
          prefix,
          peerAssume,
          goal,
          ctx,
          outOptions);
      return;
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
          owner,
          ownerCfg,
          peer,
          direction,
          rmName,
          rmObj,
          clauses,
          cpl.seq,
          cpl.name,
          prefix,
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
      Prefix prefix,
      SymbolicConstraint peerAssume,
      SymbolicConstraint goal,
      ReactiveContext ctx,
      Map<String, Option> outOptions) {
    boolean protectsIsolation =
        isDenyClauseProtectingIsolation(owner, rmName, denySeq, peer, direction, prefix, ctx);
    if (!protectsIsolation) {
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
   * proposes prefix-list rebinding / splitting so {@code prefix} is redirected into that
   * specialized clause.
   */
  static void proposeUnmatchedSpecializedClauseRedirect(
      String owner,
      String peer,
      String direction,
      @Nullable ClauseTrace trace,
      Prefix prefix,
      @Nullable Integer desiredPrepend,
      @Nullable Long desiredLocalPref,
      Collection<SymbolicConstraint> assumes,
      SymbolicConstraint goal,
      ReactiveContext ctx,
      Map<String, Option> outOptions) {
    if (trace == null || trace.policyName == null || trace.checkedPrefixLists.isEmpty()) {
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
    int matchedSeq = trace.matchedSeq == null ? Integer.MAX_VALUE : trace.matchedSeq;
    String rmObj = ReactiveContext.objectId(owner, "route_map", rmName);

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
          owner,
          ownerCfg,
          peer,
          direction,
          rmName,
          rmObj,
          clauses,
          cpl.seq,
          cpl.name,
          prefix,
          assumes,
          goal,
          ctx,
          outOptions);
    }
  }

  private static void proposePrefixListUnblock(
      String owner,
      Configuration ownerCfg,
      String peer,
      String direction,
      String rmName,
      String rmObj,
      List<ClauseView> clauses,
      int seq,
      String plName,
      Prefix prefix,
      Collection<SymbolicConstraint> assumes,
      SymbolicConstraint goal,
      ReactiveContext ctx,
      Map<String, Option> outOptions) {
    String plObj = ReactiveContext.objectId(owner, "prefix_list", plName);
    SharedObjectVerdict verdict = checkPrefixListEditability(owner, plName, prefix, true, ctx);
    boolean shadowedByEarlierSamePl = isPrefixListUsedByEarlierClause(clauses, seq, plName);

    if (verdict.isEditableInPlace() && !shadowedByEarlierSamePl) {
      StarLoomEdit addEntry =
          new StarLoomEdit(
              StarLoomEdit.Kind.ADD_PREFIX_LIST_ENTRY,
              owner,
              plName,
              ImmutableMap.of("action", "PERMIT", "prefix", prefix.toString()),
              "add " + prefix + " to prefix-list " + owner + ":" + plName);
      ctx.recordOption(
          outOptions,
          new Option(
              ctx.nextTrialId("extend_pl"),
              assumes,
              ImmutableList.of(goal),
              ImmutableList.of(addEntry),
              ImmutableList.of(rmObj, plObj),
              ImmutableList.of(plObj),
              ImmutableList.of()));
    }

    RouteFilterList currentPl = ownerCfg.getRouteFilterLists().get(plName);
    Set<Prefix> preservedPrefixes =
        collectPreservedPrefixes(
            owner, peer, direction, rmName, seq, plName, currentPl, shadowedByEarlierSamePl, ctx);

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

  /** Builds a single-peer deny Option (with explicit {@code assumes} for soundness). */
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
    Configuration ownerCfg = ctx.getSnapshot().getConfigurations().get(owner);
    if (ownerCfg == null) {
      return null;
    }
    BgpActivePeerConfig peerCfg = ctx.getInspector().getPeerConfig(owner, peer);
    if (peerCfg == null || peerCfg.getIpv4UnicastAddressFamily() == null) {
      return null;
    }
    String rawPolicy =
        "out".equals(direction)
            ? peerCfg.getIpv4UnicastAddressFamily().getExportPolicy()
            : peerCfg.getIpv4UnicastAddressFamily().getImportPolicy();
    String rmName =
        "out".equals(direction)
            ? PolicyEditApplier.extractSourceExportRouteMap(ownerCfg, rawPolicy)
            : rawPolicy;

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
      List<ClauseView> clauses =
          PolicyEditApplier.extractClauses(ownerCfg.getRoutingPolicies().get(rmName));
      int firstSeq = clauses.isEmpty() ? 10 : clauses.get(0).seq;
      int denySeq = firstSeq > 1 ? Math.max(1, firstSeq - 5) : 1;
      if (hasClauseSeq(clauses, denySeq)) {
        return null;
      }
      StarLoomEdit addDeny =
          new StarLoomEdit(
              StarLoomEdit.Kind.ADD_RM_CLAUSE,
              owner,
              rmName,
              ImmutableMap.of(
                  "seq", Integer.toString(denySeq), "action", "DENY", "matchPrefixLists", denyPl),
              "insert deny clause " + denySeq + " for " + prefix + " in " + owner + ":" + rmName);
      String rmObj = ReactiveContext.objectId(owner, "route_map", rmName);
      return new Option(
          ctx.nextTrialId("deny_rm"),
          assumes,
          ImmutableList.of(goal),
          ImmutableList.of(createDenyPl, addDeny),
          ImmutableList.of(rmObj),
          ImmutableList.of(rmObj, ReactiveContext.objectId(owner, "prefix_list", denyPl)),
          ImmutableList.of());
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
    return new Option(
        ctx.nextTrialId("create_deny_rm"),
        assumes,
        ImmutableList.of(goal),
        ImmutableList.of(createDenyPl, createRm, attach, denyClause, permitAll),
        ImmutableList.of(bgpObj),
        ImmutableList.of(
            ReactiveContext.objectId(owner, "prefix_list", denyPl),
            ReactiveContext.objectId(owner, "route_map", newRm),
            bgpObj),
        ImmutableList.of());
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
    ClauseTrace trace =
        "out".equals(direction)
            ? ctx.getInspector().getExportTrace(owner, peer, prefix)
            : ctx.getInspector().getImportTrace(owner, peer, prefix);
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
    String receiverDev = "out".equals(direction) ? peer : owner;
    for (NetworkIntent intact : ctx.getIntactIntents()) {
      if (!"isolation".equals(intact.getCategory())) {
        continue;
      }
      // Only treat this deny clause as protecting intact's isolation if intact.getDevice() is
      // reachable from the receiving side of this edge in the L3 topology.
      if (!isLayer3Connected(receiverDev, intact.getDevice(), ctx)) {
        continue;
      }
      for (Prefix p : intact.getTarget().getMembers()) {
        if (p.equals(targetPrefix)) {
          continue;
        }
        ClauseTrace tr =
            "out".equals(direction)
                ? ctx.getInspector().getExportTrace(owner, peer, p)
                : ctx.getInspector().getImportTrace(owner, peer, p);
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

  @Nullable
  private static ClauseView findClause(List<ClauseView> clauses, int seq) {
    for (ClauseView cv : clauses) {
      if (cv.seq == seq) {
        return cv;
      }
    }
    return null;
  }
}
