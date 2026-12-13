package org.batfish.starloom.model;

import static com.google.common.base.Preconditions.checkArgument;
import static java.util.Objects.requireNonNull;

import com.google.common.collect.ImmutableSortedSet;
import java.util.Objects;
import java.util.Set;
import java.util.SortedSet;
import java.util.TreeSet;
import javax.annotation.Nonnull;
import org.batfish.datamodel.Prefix;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintValue;
import org.batfish.starloom.model.SymbolicConstraint.ObservationPoint;

/**
 * Immutable per-device symbolic Assume-Guarantee Interface ({@code A_R => G_R}) synthesized by
 * StarLoom for a single {@code (device, vrf)}.
 *
 * <p>{@link #getAssumptions()} ({@code A_R}) constrains neighbor {@code BEST_ROUTE} attributes
 * (including parameterized {@link ConstraintValue.Kind#RELATIVE_REF} relations). {@link
 * #getGuarantees()} ({@code G_R}) captures this device's verified control-forwarding decisions
 * ({@code FORWARDING}) together with its exported/overall {@code BEST_ROUTE} guarantees required by
 * downstream neighbors. {@link #getRepairedObjects()} identifies the configuration objects on
 * {@code device} modified in the repair, directly feeding single-device programmable synthesis.
 */
public final class DeviceContract {

  @Nonnull private final String _device;
  @Nonnull private final String _vrf;
  @Nonnull private final ImmutableSortedSet<Prefix> _repairPrefixes;
  @Nonnull private final ImmutableSortedSet<Prefix> _protectedPrefixes;
  @Nonnull private final ImmutableSortedSet<String> _repairedObjects;
  @Nonnull private final ImmutableSortedSet<SymbolicConstraint> _assumptions;
  @Nonnull private final ImmutableSortedSet<SymbolicConstraint> _guarantees;

  public DeviceContract(
      @Nonnull String device,
      @Nonnull String vrf,
      @Nonnull Set<Prefix> repairPrefixes,
      @Nonnull Set<Prefix> protectedPrefixes,
      @Nonnull Set<String> repairedObjects,
      @Nonnull Set<SymbolicConstraint> assumptions,
      @Nonnull Set<SymbolicConstraint> guarantees) {
    _device = requireNonNull(device, "device").trim();
    _vrf = requireNonNull(vrf, "vrf").trim();
    checkArgument(!_device.isEmpty(), "device must not be empty");
    checkArgument(!_vrf.isEmpty(), "vrf must not be empty");
    _repairPrefixes = ImmutableSortedSet.copyOf(requireNonNull(repairPrefixes, "repairPrefixes"));
    Set<Prefix> cleanProtected = new TreeSet<>(requireNonNull(protectedPrefixes, "protected"));
    cleanProtected.removeAll(_repairPrefixes);
    _protectedPrefixes = ImmutableSortedSet.copyOf(cleanProtected);
    _repairedObjects =
        ImmutableSortedSet.copyOf(requireNonNull(repairedObjects, "repairedObjects"));
    _assumptions = ImmutableSortedSet.copyOf(requireNonNull(assumptions, "assumptions"));
    _guarantees = ImmutableSortedSet.copyOf(requireNonNull(guarantees, "guarantees"));
  }

  @Nonnull
  public String getDevice() {
    return _device;
  }

  @Nonnull
  public String getVrf() {
    return _vrf;
  }

  /** Canonical {@code device|vrf} key for deterministic contract indexing. */
  @Nonnull
  public String getContractKey() {
    return contractKey(_device, _vrf);
  }

  @Nonnull
  public static String contractKey(@Nonnull String device, @Nonnull String vrf) {
    return requireNonNull(device, "device") + "|" + requireNonNull(vrf, "vrf");
  }

  @Nonnull
  public SortedSet<Prefix> getRepairPrefixes() {
    return _repairPrefixes;
  }

  @Nonnull
  public SortedSet<Prefix> getProtectedPrefixes() {
    return _protectedPrefixes;
  }

  /** Union of repaired and coupled intact prefixes scoped to this device contract. */
  @Nonnull
  public SortedSet<Prefix> getAllTargetPrefixes() {
    Set<Prefix> all = new TreeSet<>(_repairPrefixes);
    all.addAll(_protectedPrefixes);
    return ImmutableSortedSet.copyOf(all);
  }

  @Nonnull
  public SortedSet<String> getRepairedObjects() {
    return _repairedObjects;
  }

  public boolean isModified() {
    return !_repairedObjects.isEmpty();
  }

  /** Symbolic environment assumptions {@code A_R} over neighbor {@code BEST_ROUTE} attributes. */
  @Nonnull
  public SortedSet<SymbolicConstraint> getAssumptions() {
    return _assumptions;
  }

  /** Symbolic local guarantees {@code G_R} over this device's {@code BEST_ROUTE}/{@code FIB}. */
  @Nonnull
  public SortedSet<SymbolicConstraint> getGuarantees() {
    return _guarantees;
  }

  /** Returns all neighbor device names referenced by {@code A_R} (LHS or {@code RelativeRef}). */
  @Nonnull
  public SortedSet<String> getReferencedNeighbors() {
    Set<String> neighbors = new TreeSet<>();
    for (SymbolicConstraint a : _assumptions) {
      String lhsDev = a.getLhs().getDevice();
      if (!_device.equals(lhsDev)) {
        neighbors.add(lhsDev);
      }
      if (a.getRhs().getKind() == ConstraintValue.Kind.RELATIVE_REF) {
        ObservationPoint ref = a.getRhs().getRefPoint();
        if (ref != null && !_device.equals(ref.getDevice())) {
          neighbors.add(ref.getDevice());
        }
      }
    }
    return ImmutableSortedSet.copyOf(neighbors);
  }

  /** Formats this symbolic contract as a concise human- and LLM-readable block. */
  @Nonnull
  public String formatSummary() {
    StringBuilder sb = new StringBuilder();
    sb.append("DeviceContract(").append(_device).append(", vrf=").append(_vrf).append(")\n");
    sb.append("  repairedObjects: ").append(_repairedObjects).append('\n');
    sb.append("  repairPrefixes: ").append(_repairPrefixes).append('\n');
    sb.append("  protectedPrefixes: ").append(_protectedPrefixes).append('\n');
    sb.append("  assume (A_R):\n");
    if (_assumptions.isEmpty()) {
      sb.append("    true\n");
    } else {
      for (SymbolicConstraint a : _assumptions) {
        sb.append("    ").append(a.canonicalKey()).append('\n');
      }
    }
    sb.append("  guarantee (G_R):\n");
    if (_guarantees.isEmpty()) {
      sb.append("    true\n");
    } else {
      for (SymbolicConstraint g : _guarantees) {
        sb.append("    ").append(g.canonicalKey()).append('\n');
      }
    }
    return sb.toString();
  }

  @Override
  public boolean equals(Object o) {
    if (this == o) {
      return true;
    }
    if (!(o instanceof DeviceContract)) {
      return false;
    }
    DeviceContract that = (DeviceContract) o;
    return _device.equals(that._device)
        && _vrf.equals(that._vrf)
        && _repairPrefixes.equals(that._repairPrefixes)
        && _protectedPrefixes.equals(that._protectedPrefixes)
        && _repairedObjects.equals(that._repairedObjects)
        && _assumptions.equals(that._assumptions)
        && _guarantees.equals(that._guarantees);
  }

  @Override
  public int hashCode() {
    return Objects.hash(
        _device,
        _vrf,
        _repairPrefixes,
        _protectedPrefixes,
        _repairedObjects,
        _assumptions,
        _guarantees);
  }

  @Override
  public String toString() {
    return formatSummary();
  }
}
