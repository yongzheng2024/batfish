package org.batfish.starloom.slice;

import static java.util.Objects.requireNonNull;

import com.google.common.collect.ImmutableSortedSet;
import java.util.ArrayList;
import java.util.Collections;
import java.util.List;
import java.util.Set;
import java.util.SortedSet;
import java.util.TreeSet;
import javax.annotation.Nonnull;
import javax.annotation.Nullable;
import org.batfish.datamodel.AsPath;
import org.batfish.datamodel.AsSet;
import org.batfish.datamodel.Configuration;
import org.batfish.datamodel.Ip;
import org.batfish.datamodel.bgp.community.StandardCommunity;
import org.batfish.starloom.core.BgpAttributeRules;
import org.batfish.starloom.core.BgpAttributeRules.BgpEdgeParams;
import org.batfish.starloom.core.BgpAttributeRules.BgpRouteAttrs;
import org.batfish.starloom.core.BgpAttributeRules.PreExportResult;
import org.batfish.starloom.core.DeviceSemantics;
import org.batfish.starloom.core.DeviceSemantics.PolicyEvalTrace;
import org.batfish.starloom.slice.SliceModel.SliceAction;
import org.batfish.starloom.slice.SliceModel.SliceAction.EdgeOp;
import org.batfish.starloom.slice.SliceModel.SymbolicRoute;

/**
 * Evaluates one directed eBGP edge transfer pipeline {@code R_IN_FROM_P o P_OUT_TO_R} owned by
 * {@code Slice(R)}, using real Batfish routing policies and extracting exact path guards.
 *
 * <p>Handles three regimes uniformly:
 *
 * <ol>
 *   <li>Existing attached policies (export on {@code P} and/or import on {@code R});
 *   <li>Missing policy slots ({@code null} export/import policy = identity permit-all);
 *   <li>Candidate {@link SliceAction} edge overrides applied on top of baseline transfer.
 * </ol>
 */
public final class PolicyPathAnalyzer {

  private PolicyPathAnalyzer() {}

  /** Complete result of evaluating edge {@code sender -> receiver} on one {@link SymbolicRoute}. */
  public static final class EdgeTransferResult {
    public final boolean permitted;
    public final boolean loopBlocked;
    @Nullable public final SymbolicRoute importedRoute;
    public final long totalPrependDelta;
    public final boolean overwroteLocalPref;
    public final boolean overwroteMed;
    /** Exact communities on {@code sender.best} required to stay present for this path. */
    @Nonnull public final ImmutableSortedSet<StandardCommunity> requiredPresentComms;
    /** Exact communities on {@code sender.best} required to stay absent for this path. */
    @Nonnull public final ImmutableSortedSet<StandardCommunity> requiredAbsentComms;
    /** Communities unconditionally added on this edge (stops backward community pullback!). */
    @Nonnull public final ImmutableSortedSet<StandardCommunity> addedComms;
    /** Communities unconditionally removed/replaced on this edge. */
    @Nonnull public final ImmutableSortedSet<StandardCommunity> removedComms;
    public final boolean replacedAllComms;

    public EdgeTransferResult(
        boolean permitted,
        boolean loopBlocked,
        @Nullable SymbolicRoute importedRoute,
        long totalPrependDelta,
        boolean overwroteLocalPref,
        boolean overwroteMed,
        @Nonnull Set<StandardCommunity> requiredPresentComms,
        @Nonnull Set<StandardCommunity> requiredAbsentComms,
        @Nonnull Set<StandardCommunity> addedComms,
        @Nonnull Set<StandardCommunity> removedComms,
        boolean replacedAllComms) {
      this.permitted = permitted;
      this.loopBlocked = loopBlocked;
      this.importedRoute = importedRoute;
      this.totalPrependDelta = totalPrependDelta;
      this.overwroteLocalPref = overwroteLocalPref;
      this.overwroteMed = overwroteMed;
      this.requiredPresentComms = ImmutableSortedSet.copyOf(requiredPresentComms);
      this.requiredAbsentComms = ImmutableSortedSet.copyOf(requiredAbsentComms);
      this.addedComms = ImmutableSortedSet.copyOf(addedComms);
      this.removedComms = ImmutableSortedSet.copyOf(removedComms);
      this.replacedAllComms = replacedAllComms;
    }

    public static EdgeTransferResult loopBlocked() {
      return new EdgeTransferResult(
          false,
          true,
          null,
          0L,
          false,
          false,
          Collections.emptySet(),
          Collections.emptySet(),
          Collections.emptySet(),
          Collections.emptySet(),
          false);
    }

    public static EdgeTransferResult denied(
        Set<StandardCommunity> reqPresent, Set<StandardCommunity> reqAbsent) {
      return new EdgeTransferResult(
          false,
          false,
          null,
          0L,
          false,
          false,
          reqPresent,
          reqAbsent,
          Collections.emptySet(),
          Collections.emptySet(),
          false);
    }
  }

  /** Immutable descriptor for one directed eBGP edge {@code peer -> sliceOwner} inside {@code Slice(sliceOwner)}. */
  public static final class EbgpEdgeSpec {
    @Nonnull public final String peer;
    @Nonnull public final String sliceOwner;
    public final long peerAsn;
    public final long ownerAsn;
    public final boolean sendCommunity;
    @Nullable public final Ip peerLinkIp;
    @Nullable public final Ip peerRouterId;
    @Nullable public final Ip ownerRouterId;
    @Nullable public final String exportPolicyName;
    @Nullable public final String importPolicyName;
    public final boolean initiallyActive;

    public EbgpEdgeSpec(
        @Nonnull String peer,
        @Nonnull String sliceOwner,
        long peerAsn,
        long ownerAsn,
        boolean sendCommunity,
        @Nullable Ip peerLinkIp,
        @Nullable Ip peerRouterId,
        @Nullable Ip ownerRouterId,
        @Nullable String exportPolicyName,
        @Nullable String importPolicyName,
        boolean initiallyActive) {
      this.peer = requireNonNull(peer, "peer");
      this.sliceOwner = requireNonNull(sliceOwner, "sliceOwner");
      this.peerAsn = peerAsn;
      this.ownerAsn = ownerAsn;
      this.sendCommunity = sendCommunity;
      this.peerLinkIp = peerLinkIp;
      this.peerRouterId = peerRouterId;
      this.ownerRouterId = ownerRouterId;
      this.exportPolicyName = exportPolicyName;
      this.importPolicyName = importPolicyName;
      this.initiallyActive = initiallyActive;
    }

    public boolean isMissingImportPolicySlot() {
      return importPolicyName == null;
    }

    public boolean isMissingExportPolicySlot() {
      return exportPolicyName == null;
    }

    @Nonnull
    public BgpEdgeParams toEdgeParams() {
      return new BgpEdgeParams(
          true,
          peerAsn,
          ownerAsn,
          sendCommunity,
          true,
          peerLinkIp,
          peerRouterId,
          ownerRouterId,
          false,
          false,
          null,
          Collections.emptySet());
    }
  }

  /**
   * Evaluates {@code R_IN_FROM_P o P_OUT_TO_R} on {@code senderBest} with optional candidate {@link
   * SliceAction} overrides for this edge and prefix.
   */
  @Nonnull
  public static EdgeTransferResult evaluateEdge(
      @Nonnull EbgpEdgeSpec edge,
      @Nullable Configuration peerCfg,
      @Nullable Configuration ownerCfg,
      @Nonnull SymbolicRoute senderBest,
      @Nonnull List<SliceAction> edgeOverrides) {
    // RFC 4271 §9: eBGP AS-path loop prevention (independent of policies).
    if (senderBest.asPath.containsAs(edge.ownerAsn)) {
      return EdgeTransferResult.loopBlocked();
    }

    // Explicit DENY override short-circuits cleanly.
    boolean hasPermitOverride = false;
    long extraPrepend = 0L;
    Long overrideLp = null;
    Long overrideMed = null;
    Set<StandardCommunity> overrideAddComms = new TreeSet<>();
    Set<StandardCommunity> overrideRemoveComms = new TreeSet<>();
    for (SliceAction act : edgeOverrides) {
      if (act.kind != SliceAction.Kind.MODIFY_EDGE_TRANSFER || act.edgeOp == null) {
        continue;
      }
      if (act.edgeOp == EdgeOp.DENY) {
        return EdgeTransferResult.denied(Collections.emptySet(), Collections.emptySet());
      }
      switch (act.edgeOp) {
        case PERMIT:
          hasPermitOverride = true;
          break;
        case PREPEND:
          extraPrepend += act.numericParam;
          break;
        case SET_LP:
          overrideLp = act.numericParam;
          break;
        case SET_MED:
          overrideMed = act.numericParam;
          break;
        case ADD_COMMUNITY:
          if (act.communityParam != null) {
            overrideAddComms.add(act.communityParam);
          }
          break;
        case REMOVE_COMMUNITY:
          if (act.communityParam != null) {
            overrideRemoveComms.add(act.communityParam);
          }
          break;
        default:
          break;
      }
    }

    // Stage 1: RFC 4271 eBGP pre-export transform (resets LP=100, MED=0, prepends peerAsn once).
    BgpEdgeParams params = edge.toEdgeParams();
    PreExportResult preExp =
        BgpAttributeRules.preExportTransform(senderBest.toBgpRouteAttrs(edge.peerLinkIp), params);
    if (!preExp.isPermitted() || preExp.getAttrs() == null) {
      return EdgeTransferResult.denied(Collections.emptySet(), Collections.emptySet());
    }

    // Stage 2: Peer export policy P_OUT_TO_R (null = missing policy slot -> identity permit).
    PolicyEvalTrace expTrace =
        DeviceSemantics.evaluateBgpPolicy(
            peerCfg,
            edge.exportPolicyName,
            edge.sliceOwner,
            senderBest.prefix,
            preExp.getAttrs(),
            "out",
            true,
            edge.peerAsn,
            Collections.emptyList());

    Set<StandardCommunity> reqPresent = new TreeSet<>(expTrace.matchedCommunities);
    Set<StandardCommunity> reqAbsent = new TreeSet<>(expTrace.excludedBypassedCommunities);
    Set<StandardCommunity> added = new TreeSet<>(expTrace.addedCommunities);
    Set<StandardCommunity> removed = new TreeSet<>(expTrace.removedCommunities);
    boolean replacedAll = expTrace.replacedAllCommunities;

    BgpRouteAttrs wireAttrs;
    if (!expTrace.permitted || expTrace.outputAttrs == null) {
      if (!hasPermitOverride) {
        return EdgeTransferResult.denied(reqPresent, reqAbsent);
      }
      // Candidate PERMIT override rescues a baseline-denied route using pre-export attributes.
      wireAttrs = preExp.getAttrs();
      reqPresent.clear();
      reqAbsent.clear();
    } else {
      wireAttrs = expTrace.outputAttrs;
    }

    // Stage 3: Receiver pre-import + import policy R_IN_FROM_P (null = missing policy slot).
    BgpRouteAttrs preImp = BgpAttributeRules.preImportTransform(wireAttrs, params);
    PolicyEvalTrace impTrace =
        DeviceSemantics.evaluateBgpPolicy(
            ownerCfg,
            edge.importPolicyName,
            edge.peer,
            senderBest.prefix,
            preImp,
            "in",
            true,
            edge.ownerAsn,
            Collections.emptyList());

    // Pull back import community guards through export community mutations!
    for (StandardCommunity c : impTrace.matchedCommunities) {
      if (!added.contains(c) && !replacedAll) {
        reqPresent.add(c);
      }
    }
    for (StandardCommunity c : impTrace.excludedBypassedCommunities) {
      if (!removed.contains(c) && !replacedAll) {
        reqAbsent.add(c);
      }
    }

    BgpRouteAttrs postImp;
    if (!impTrace.permitted || impTrace.outputAttrs == null) {
      if (!hasPermitOverride) {
        return EdgeTransferResult.denied(reqPresent, reqAbsent);
      }
      postImp = preImp;
      reqPresent.clear();
      reqAbsent.clear();
    } else {
      postImp = impTrace.outputAttrs;
      if (impTrace.replacedAllCommunities) {
        replacedAll = true;
        added.clear();
        removed.clear();
      }
      added.addAll(impTrace.addedCommunities);
      removed.addAll(impTrace.removedCommunities);
    }

    // Apply candidate edge attribute overrides (PREPEND / SET_LP / SET_MED / COMM).
    SymbolicRoute out =
        SymbolicRoute.fromBgpRouteAttrs(senderBest.prefix, senderBest, postImp, edge.sliceOwner);
    long totalPrepend =
        1L + expTrace.effectivePrependDelta + impTrace.effectivePrependDelta + extraPrepend;
    boolean overwroteLp = impTrace.overwroteLocalPref || overrideLp != null;
    boolean overwroteMed = expTrace.overwroteMed || impTrace.overwroteMed || overrideMed != null;

    if (extraPrepend > 0 || overrideLp != null || overrideMed != null
        || !overrideAddComms.isEmpty() || !overrideRemoveComms.isEmpty()) {
      AsPath patchedPath = out.asPath;
      if (extraPrepend > 0) {
        List<AsSet> sets = new ArrayList<>();
        for (long i = 0; i < extraPrepend; i++) {
          sets.add(AsSet.of(edge.peerAsn));
        }
        sets.addAll(patchedPath.getAsSets());
        patchedPath = AsPath.of(sets);
      }
      SortedSet<StandardCommunity> patchedComms = new TreeSet<>(out.communities);
      patchedComms.addAll(overrideAddComms);
      patchedComms.removeAll(overrideRemoveComms);
      added.addAll(overrideAddComms);
      removed.addAll(overrideRemoveComms);
      out =
          new SymbolicRoute(
              out.prefix,
              out.originRouter,
              out.rootAsPathLen,
              out.affineOffset + extraPrepend,
              patchedPath,
              overrideLp != null ? overrideLp : out.localPref,
              overrideMed != null ? overrideMed : out.med,
              out.weight,
              patchedComms,
              out.originChain);
    }

    return new EdgeTransferResult(
        true,
        false,
        out,
        totalPrepend,
        overwroteLp,
        overwroteMed,
        reqPresent,
        reqAbsent,
        added,
        removed,
        replacedAll);
  }
}
