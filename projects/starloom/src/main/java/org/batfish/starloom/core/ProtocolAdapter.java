package org.batfish.starloom.core;

import static java.util.Objects.requireNonNull;

import com.google.common.collect.ImmutableList;
import java.math.BigInteger;
import java.util.Objects;
import javax.annotation.Nonnull;
import javax.annotation.Nullable;
import org.batfish.datamodel.Prefix;
import org.batfish.datamodel.RoutingProtocol;
import org.batfish.starloom.core.LocalDeviceView.ControlPeer;
import org.batfish.starloom.core.ObservationRef.ChannelKind;
import org.batfish.starloom.core.ObservationRef.Field;
import org.batfish.starloom.core.SymbolicExpr.DeltaRequirement;
import org.batfish.starloom.core.SymbolicExpr.Op;
import org.batfish.starloom.core.TransferRouteDiff.BaselineBehavior;
import org.batfish.starloom.core.TransferRouteDiff.CreationMode;
import org.batfish.starloom.core.TransferRouteDiff.LogicalPolicy;
import org.batfish.starloom.core.TransferRouteDiff.RepairObject;

/**
 * Unified protocol-algebra table for Distributed Reactive Analysis covering eBGP, iBGP, OSPF,
 * IS-IS, Static, and structured Redistribution.
 *
 * <p>Collapses {@code N intents x M protocols} special-case rules into {@code N + M} orthogonal
 * primitives:
 *
 * <ol>
 *   <li>Unified {@link RankVector} preference order across protocols ({@code present, -AD, LP,
 *       -AS_PATH_LEN, -MED, -IGP_METRIC});
 *   <li>Exact overflow-safe &amp; non-empty {@link PrependWindow} parameter feasibility;
 *   <li>Declarative backward pullback {@code T^{-1}_{u -> R}} table governing which demands pass
 *       through to upstream peers, stop at direct peer export, or pull back into underlay
 *       next-hop resolution; and
 *   <li>Shared {@link PolicyBindingSpec} factory for {@code EXISTING / CREATE / CLONE} policy
 *       objects.
 * </ol>
 */
public final class ProtocolAdapter {

  /** Maximum supported BGP AS-path prepend count for v1 transfer synthesis. */
  public static final long MAX_PREPEND = 16L;

  private ProtocolAdapter() {}

  /** Protocol family handled by {@link ProtocolAdapter}. */
  public enum ProtocolKind {
    EBGP,
    IBGP,
    OSPF,
    ISIS,
    STATIC,
    REDISTRIBUTION;

    @Nonnull
    public static ProtocolKind fromChannelKind(@Nonnull ChannelKind ck) {
      switch (ck) {
        case EBGP:
          return EBGP;
        case IBGP:
          return IBGP;
        case OSPF:
          return OSPF;
        case ISIS:
          return ISIS;
        default:
          throw new IllegalArgumentException("Unsupported ChannelKind: " + ck);
      }
    }

    @Nonnull
    public static ProtocolKind fromRoutingProtocol(@Nonnull RoutingProtocol rp) {
      switch (rp) {
        case BGP:
          return EBGP;
        case IBGP:
          return IBGP;
        case OSPF:
        case OSPF_IA:
        case OSPF_E1:
        case OSPF_E2:
          return OSPF;
        case ISIS_L1:
        case ISIS_L2:
          return ISIS;
        case STATIC:
          return STATIC;
        default:
          return REDISTRIBUTION;
      }
    }
  }

  /** Disposition of pulling a demand backward across a protocol edge {@code u -> R}. */
  public enum PullbackDisposition {
    /** Demand passes directly to upstream neighbor {@code u} via {@code REQUEST}. */
    PASSES_THROUGH,
    /** Demand may be satisfied on direct peer {@code u}'s export policy only (no further upstream). */
    DIRECT_EXPORT_ONLY,
    /** Protocol resets/strips this attribute at the boundary (e.g. LOCAL_PREF on eBGP). */
    BLOCKED_AT_BOUNDARY,
    /** Demand pulls back into underlay next-hop resolution (e.g. iBGP or Static next-hop IP). */
    UNDERLAY_NEXT_HOP
  }

  /**
   * Unified lexicographic route preference vector {@code rho(c) = (present, -AD, LP, -AS_PATH,
   * -MED, -IGP_METRIC)} shared across all routing protocols.
   */
  public static final class RankVector implements Comparable<RankVector> {
    private final boolean _present;
    private final long _adminDistance;
    private final long _localPref;
    private final long _asPathLen;
    private final long _med;
    private final long _igpMetric;

    public RankVector(
        boolean present,
        long adminDistance,
        long localPref,
        long asPathLen,
        long med,
        long igpMetric) {
      _present = present;
      _adminDistance = adminDistance;
      _localPref = localPref;
      _asPathLen = asPathLen;
      _med = med;
      _igpMetric = igpMetric;
    }

    public boolean isPresent() {
      return _present;
    }

    public long getAdminDistance() {
      return _adminDistance;
    }

    public long getLocalPref() {
      return _localPref;
    }

    public long getAsPathLen() {
      return _asPathLen;
    }

    public long getMed() {
      return _med;
    }

    public long getIgpMetric() {
      return _igpMetric;
    }

    /** Positive means {@code this} is strictly more preferred than {@code other}. */
    @Override
    public int compareTo(@Nonnull RankVector other) {
      if (_present != other._present) {
        return _present ? 1 : -1;
      }
      if (!_present) {
        return 0;
      }
      int c = Long.compare(other._adminDistance, _adminDistance);
      if (c != 0) {
        return c;
      }
      c = Long.compare(_localPref, other._localPref);
      if (c != 0) {
        return c;
      }
      c = Long.compare(other._asPathLen, _asPathLen);
      if (c != 0) {
        return c;
      }
      c = Long.compare(other._med, _med);
      if (c != 0) {
        return c;
      }
      return Long.compare(other._igpMetric, _igpMetric);
    }

    @Override
    public boolean equals(Object o) {
      if (this == o) {
        return true;
      }
      if (!(o instanceof RankVector)) {
        return false;
      }
      RankVector that = (RankVector) o;
      return _present == that._present
          && _adminDistance == that._adminDistance
          && _localPref == that._localPref
          && _asPathLen == that._asPathLen
          && _med == that._med
          && _igpMetric == that._igpMetric;
    }

    @Override
    public int hashCode() {
      return Objects.hash(_present, _adminDistance, _localPref, _asPathLen, _med, _igpMetric);
    }
  }

  /**
   * Overflow-safe, strictly non-empty BGP AS-path prepend feasibility window (fixes R3-11 &amp;
   * R3-12).
   */
  public static final class PrependWindow {
    public final boolean feasible;
    public final boolean zeroEditSatisfies;
    public final long chosenPrepend;
    public final long loPrepend;
    public final long hiPrepend;

    private PrependWindow(
        boolean feasible,
        boolean zeroEditSatisfies,
        long chosenPrepend,
        long loPrepend,
        long hiPrepend) {
      this.feasible = feasible;
      this.zeroEditSatisfies = zeroEditSatisfies;
      this.chosenPrepend = chosenPrepend;
      this.loPrepend = loPrepend;
      this.hiPrepend = hiPrepend;
    }

    @Nonnull
    public static PrependWindow infeasible() {
      return new PrependWindow(false, false, 0L, 0L, 0L);
    }
  }

  /**
   * Computes exact prepend feasibility and non-empty clamped interval {@code [lo, hi] subset [0,
   * MAX_PREPEND]} for {@code newPrepend op (curPrepend + delta)} using {@link BigInteger} math to
   * eliminate overflow and empty-interval bugs (R3-12).
   */
  @Nonnull
  public static PrependWindow computePrependWindow(long curPrepend, @Nonnull Op op, long delta) {
    BigInteger cur = BigInteger.valueOf(curPrepend);
    BigInteger target = cur.add(BigInteger.valueOf(delta));
    BigInteger zero = BigInteger.ZERO;
    BigInteger max = BigInteger.valueOf(MAX_PREPEND);

    BigInteger lo;
    BigInteger hi;
    boolean zeroSat;
    switch (op) {
      case EQ:
        lo = target;
        hi = target;
        zeroSat = cur.equals(target);
        break;
      case GE:
        lo = target.max(zero);
        hi = max;
        zeroSat = cur.compareTo(target) >= 0;
        break;
      case GT:
        lo = target.add(BigInteger.ONE).max(zero);
        hi = max;
        zeroSat = cur.compareTo(target) > 0;
        break;
      case LE:
        lo = zero;
        hi = target.min(max);
        zeroSat = cur.compareTo(target) <= 0;
        break;
      case LT:
        lo = zero;
        hi = target.subtract(BigInteger.ONE).min(max);
        zeroSat = cur.compareTo(target) < 0;
        break;
      case NE:
        zeroSat = !cur.equals(target);
        if (zeroSat) {
          return new PrependWindow(true, true, curPrepend, curPrepend, curPrepend);
        }
        // Try cur + 1 first (within [0, MAX_PREPEND]), else cur - 1 if >= 0.
        if (cur.add(BigInteger.ONE).compareTo(max) <= 0) {
          long chosen = curPrepend + 1L;
          return new PrependWindow(true, false, chosen, chosen, MAX_PREPEND);
        }
        if (cur.subtract(BigInteger.ONE).compareTo(zero) >= 0) {
          long chosen = curPrepend - 1L;
          return new PrependWindow(true, false, chosen, 0L, chosen);
        }
        return PrependWindow.infeasible();
      default:
        return PrependWindow.infeasible();
    }

    if (lo.compareTo(zero) < 0 || hi.compareTo(max) > 0 || lo.compareTo(hi) > 0) {
      return PrependWindow.infeasible();
    }
    long loL = lo.longValueExact();
    long hiL = hi.longValueExact();
    long chosen;
    if (zeroSat && curPrepend >= loL && curPrepend <= hiL) {
      chosen = curPrepend;
    } else if (op == Op.LE || op == Op.LT) {
      chosen = hiL;
    } else {
      chosen = loL;
    }
    return new PrependWindow(true, zeroSat, chosen, loL, hiL);
  }

  /**
   * Declarative protocol pullback table {@code T^{-1}_{u -> R}} governing how a demand on {@code
   * field} propagates backward across a {@code protocol} edge.
   */
  @Nonnull
  public static PullbackDisposition pullbackDisposition(
      @Nonnull ProtocolKind protocol, @Nonnull Field field) {
    requireNonNull(protocol, "protocol");
    requireNonNull(field, "field");
    switch (protocol) {
      case EBGP:
        switch (field) {
          case PRESENT:
          case AS_PATH_LEN:
          case COMMUNITIES:
            return PullbackDisposition.PASSES_THROUGH;
          case MED:
            return PullbackDisposition.DIRECT_EXPORT_ONLY;
          case LOCAL_PREF:
            return PullbackDisposition.BLOCKED_AT_BOUNDARY;
          default:
            return PullbackDisposition.BLOCKED_AT_BOUNDARY;
        }
      case IBGP:
        switch (field) {
          case PRESENT:
          case AS_PATH_LEN:
          case LOCAL_PREF:
          case MED:
          case COMMUNITIES:
            return PullbackDisposition.PASSES_THROUGH;
          case METRIC:
            return PullbackDisposition.UNDERLAY_NEXT_HOP;
          default:
            return PullbackDisposition.BLOCKED_AT_BOUNDARY;
        }
      case OSPF:
      case ISIS:
        switch (field) {
          case PRESENT:
          case METRIC:
            return PullbackDisposition.PASSES_THROUGH;
          default:
            return PullbackDisposition.BLOCKED_AT_BOUNDARY;
        }
      case STATIC:
        return field == Field.PRESENT
            ? PullbackDisposition.UNDERLAY_NEXT_HOP
            : PullbackDisposition.BLOCKED_AT_BOUNDARY;
      case REDISTRIBUTION:
        return (field == Field.PRESENT || field == Field.METRIC)
            ? PullbackDisposition.PASSES_THROUGH
            : PullbackDisposition.BLOCKED_AT_BOUNDARY;
      default:
        return PullbackDisposition.BLOCKED_AT_BOUNDARY;
    }
  }

  /**
   * Translates a demand on {@code target} into the corresponding upstream {@link DeltaRequirement}
   * on {@code upstreamPeer} if {@link #pullbackDisposition} permits passthrough, or returns {@code
   * null} if stopped at the boundary.
   */
  @Nullable
  public static DeltaRequirement pullbackDelta(
      @Nonnull ProtocolKind protocol,
      @Nonnull String localDevice,
      @Nonnull String upstreamPeer,
      @Nonnull ChannelKind upstreamChannel,
      @Nonnull Prefix prefix,
      @Nonnull DeltaRequirement demand) {
    Field field = demand.getTarget().getField();
    if (pullbackDisposition(protocol, field) != PullbackDisposition.PASSES_THROUGH) {
      return null;
    }
    ObservationRef upstreamObs =
        ObservationRef.advertisement(upstreamPeer, upstreamChannel, localDevice, prefix, field);
    if (demand.getMode() == DeltaRequirement.Mode.DELTA_FROM_BASELINE) {
      return DeltaRequirement.deltaFromBaseline(upstreamObs, demand.getOp(), demand.getValue().getLongValue());
    }
    return DeltaRequirement.explicitValue(upstreamObs, demand.getOp(), demand.getValue());
  }

  /** Resolved policy repair object + optional {@link LogicalPolicy} frame descriptor. */
  public static final class PolicyBindingSpec {
    @Nonnull public final RepairObject repairObject;
    @Nullable public final LogicalPolicy logicalPolicy;

    public PolicyBindingSpec(
        @Nonnull RepairObject repairObject, @Nullable LogicalPolicy logicalPolicy) {
      this.repairObject = requireNonNull(repairObject, "repairObject");
      this.logicalPolicy = logicalPolicy;
    }
  }

  /**
   * Shared factory resolving {@code EXISTING} vs {@code CREATE} policy objects for a BGP peer
   * attachment (eliminating duplicate boilerplate across negotiator handlers).
   */
  @Nonnull
  public static PolicyBindingSpec resolvePeerPolicy(
      @Nonnull String device,
      @Nonnull String peer,
      @Nullable ControlPeer cp,
      @Nonnull ChannelKind ck,
      @Nonnull String direction) {
    boolean isOut = "out".equalsIgnoreCase(direction);
    String existingRm =
        cp == null ? null : (isOut ? cp.getExportRouteMap() : cp.getImportRouteMap());
    if (existingRm != null) {
      return new PolicyBindingSpec(
          RepairObject.existingRouteMap(device, existingRm, ck, direction), null);
    }
    String tag = isOut ? "SL_OUT_" + peer : "SL_IN_" + peer;
    return new PolicyBindingSpec(
        RepairObject.newPeerPolicy(device, peer, ck, direction),
        new LogicalPolicy(
            device,
            "peer(" + peer + "," + direction + ")",
            CreationMode.CREATE,
            BaselineBehavior.PERMIT_ALL_IDENTITY,
            tag,
            null,
            ImmutableList.of(peer)));
  }
}
