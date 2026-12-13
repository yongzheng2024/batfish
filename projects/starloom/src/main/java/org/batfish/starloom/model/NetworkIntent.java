package org.batfish.starloom.model;

import static com.google.common.base.Preconditions.checkArgument;
import static java.util.Objects.requireNonNull;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableSortedSet;
import java.util.Collection;
import java.util.Objects;
import java.util.SortedSet;
import javax.annotation.Nonnull;
import javax.annotation.Nullable;
import org.batfish.datamodel.Configuration;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintOp;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintValue;
import org.batfish.starloom.model.SymbolicConstraint.ObservationPoint;
import org.batfish.starloom.model.SymbolicConstraint.RouteField;

/**
 * Property-agnostic network intent specification for StarLoom reactive localization and repair.
 *
 * <p>Decouples Stage 2/3 reactive analysis from any fixed set of forwarding predicates: a {@link
 * NetworkIntent} can express arbitrary control-plane ({@code BEST_ROUTE}) or data-plane ({@code
 * FORWARDING}) requirements over a single prefix, multi-prefix bundle, or PEC in any VRF, while
 * seamlessly adapting Cornetto {@link SpecPredicate}s via {@link #fromSpecPredicate}.
 */
public final class NetworkIntent implements Comparable<NetworkIntent> {

  @Nonnull private final String _id;
  @Nonnull private final String _category;
  @Nonnull private final String _device;
  @Nonnull private final String _vrf;
  @Nonnull private final PrefixTarget _target;
  @Nonnull private final ImmutableSortedSet<SymbolicConstraint> _goalConstraints;
  @Nullable private final SpecPredicate _sourcePredicate;

  public NetworkIntent(
      @Nonnull String id,
      @Nonnull String category,
      @Nonnull String device,
      @Nonnull String vrf,
      @Nonnull PrefixTarget target,
      @Nonnull Collection<SymbolicConstraint> goalConstraints,
      @Nullable SpecPredicate sourcePredicate) {
    _id = requireNonNull(id, "id");
    _category = requireNonNull(category, "category");
    _device = requireNonNull(device, "device");
    _vrf = requireNonNull(vrf, "vrf");
    _target = requireNonNull(target, "target");
    _goalConstraints =
        ImmutableSortedSet.copyOf(requireNonNull(goalConstraints, "goalConstraints"));
    _sourcePredicate = sourcePredicate;
    checkArgument(!_id.trim().isEmpty(), "id must not be blank");
    checkArgument(!_category.trim().isEmpty(), "category must not be blank");
    checkArgument(!_device.trim().isEmpty(), "device must not be blank");
    checkArgument(!_vrf.trim().isEmpty(), "vrf must not be blank");
    checkArgument(!_goalConstraints.isEmpty(), "goalConstraints must not be empty");
  }

  /** Creates a general constraint-based intent on the default VRF. */
  @Nonnull
  public static NetworkIntent ofConstraints(
      @Nonnull String id,
      @Nonnull String category,
      @Nonnull String device,
      @Nonnull PrefixTarget target,
      @Nonnull Collection<SymbolicConstraint> goalConstraints) {
    return new NetworkIntent(
        id, category, device, Configuration.DEFAULT_VRF_NAME, target, goalConstraints, null);
  }

  /** Creates a general constraint-based intent on an explicit VRF. */
  @Nonnull
  public static NetworkIntent ofConstraints(
      @Nonnull String id,
      @Nonnull String category,
      @Nonnull String device,
      @Nonnull String vrf,
      @Nonnull PrefixTarget target,
      @Nonnull Collection<SymbolicConstraint> goalConstraints) {
    return new NetworkIntent(id, category, device, vrf, target, goalConstraints, null);
  }

  /** Adapts a Cornetto {@link SpecPredicate} on the default VRF into a {@link NetworkIntent}. */
  @Nonnull
  public static NetworkIntent fromSpecPredicate(@Nonnull SpecPredicate pred) {
    return fromSpecPredicate(pred, Configuration.DEFAULT_VRF_NAME);
  }

  /**
   * Adapts a Cornetto {@link SpecPredicate} on {@code vrf} into a semantically equivalent {@link
   * NetworkIntent} whose {@link #getGoalConstraints()} exactly match {@link
   * SpecPredicate#expectedInRepaired()} under both positive and negative polarity.
   */
  @Nonnull
  public static NetworkIntent fromSpecPredicate(@Nonnull SpecPredicate pred, @Nonnull String vrf) {
    requireNonNull(pred, "pred");
    requireNonNull(vrf, "vrf");
    String node = pred.getNode();
    PrefixTarget target = PrefixTarget.of(pred.getPrefix());
    boolean wantTrue = pred.expectedInRepaired();
    SymbolicConstraint goal;

    switch (pred.getType()) {
      case REACHABILITY:
        goal =
            new SymbolicConstraint(
                ObservationPoint.forwarding(vrf, node, target, RouteField.PRESENT),
                ConstraintOp.EQ,
                ConstraintValue.ofBool(wantTrue));
        break;
      case ISOLATION:
        goal =
            new SymbolicConstraint(
                ObservationPoint.forwarding(vrf, node, target, RouteField.PRESENT),
                ConstraintOp.EQ,
                ConstraintValue.ofBool(!wantTrue));
        break;
      case WAYPOINTING:
        String waypoint = requireNonNull(pred.getWaypoint(), "waypoint");
        goal =
            new SymbolicConstraint(
                ObservationPoint.forwardingScoped(
                    vrf, node, target, RouteField.WAYPOINT_ALL_PATHS, waypoint),
                ConstraintOp.EQ,
                ConstraintValue.ofBool(wantTrue));
        break;
      case LOAD_BALANCING:
        int k = requireNonNull(pred.getNumRoutes(), "numRoutes");
        goal =
            new SymbolicConstraint(
                ObservationPoint.forwardingScoped(
                    vrf, node, target, RouteField.LOAD_BALANCING_MATCH, Integer.toString(k)),
                ConstraintOp.EQ,
                ConstraintValue.ofBool(wantTrue));
        break;
      default:
        throw new IllegalArgumentException("Unsupported SpecPredicate type: " + pred.getType());
    }

    String id =
        (wantTrue ? "" : "not_")
            + pred.getType().name().toLowerCase()
            + "("
            + vrf
            + ","
            + node
            + ","
            + pred.getPrefix()
            + (pred.getWaypoint() != null ? ",w=" + pred.getWaypoint() : "")
            + (pred.getNumRoutes() != null ? ",k=" + pred.getNumRoutes() : "")
            + ")";
    return new NetworkIntent(
        id, pred.getType().name().toLowerCase(), node, vrf, target, ImmutableList.of(goal), pred);
  }

  @Nonnull
  public String getId() {
    return _id;
  }

  @Nonnull
  public String getCategory() {
    return _category;
  }

  @Nonnull
  public String getDevice() {
    return _device;
  }

  @Nonnull
  public String getVrf() {
    return _vrf;
  }

  @Nonnull
  public PrefixTarget getTarget() {
    return _target;
  }

  @Nonnull
  public SortedSet<SymbolicConstraint> getGoalConstraints() {
    return _goalConstraints;
  }

  @Nullable
  public SpecPredicate getSourcePredicate() {
    return _sourcePredicate;
  }

  @Nonnull
  public String canonicalKey() {
    StringBuilder sb = new StringBuilder();
    sb.append(_id)
        .append('|')
        .append(_category)
        .append('|')
        .append(_vrf)
        .append('|')
        .append(_device)
        .append('|')
        .append(_target.canonicalKey())
        .append("|[");
    for (SymbolicConstraint c : _goalConstraints) {
      sb.append(c.canonicalKey()).append(';');
    }
    sb.append(']');
    return sb.toString();
  }

  @Override
  public int compareTo(@Nonnull NetworkIntent other) {
    int cmp = _id.compareTo(other._id);
    if (cmp != 0) {
      return cmp;
    }
    return canonicalKey().compareTo(other.canonicalKey());
  }

  @Override
  public String toString() {
    return _id;
  }

  @Override
  public boolean equals(Object o) {
    if (this == o) {
      return true;
    }
    if (!(o instanceof NetworkIntent)) {
      return false;
    }
    NetworkIntent that = (NetworkIntent) o;
    return _id.equals(that._id)
        && _category.equals(that._category)
        && _device.equals(that._device)
        && _vrf.equals(that._vrf)
        && _target.equals(that._target)
        && _goalConstraints.equals(that._goalConstraints)
        && Objects.equals(_sourcePredicate, that._sourcePredicate);
  }

  @Override
  public int hashCode() {
    return Objects.hash(_id, _category, _device, _vrf, _target, _goalConstraints, _sourcePredicate);
  }
}
