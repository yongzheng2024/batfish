package org.batfish.starloom.model;

import static com.google.common.base.Preconditions.checkArgument;
import static java.util.Objects.requireNonNull;

import com.google.common.collect.ImmutableSortedSet;
import java.util.Collection;
import java.util.Objects;
import java.util.SortedSet;
import javax.annotation.Nonnull;
import javax.annotation.Nullable;
import org.batfish.datamodel.Prefix;

/**
 * Target prefix scope for reactive messages and symbolic constraints.
 *
 * <p>Unifies single prefixes, multi-prefix bundles, and prefix equivalence classes (PECs) under
 * pointwise universal semantics: any constraint over a {@link PrefixTarget} holds iff it holds for
 * every concrete member prefix in {@link #getMembers()}.
 */
public final class PrefixTarget implements Comparable<PrefixTarget> {

  /** Classification of how member prefixes are grouped. */
  public enum Kind {
    SINGLE,
    BUNDLE,
    PEC
  }

  @Nonnull private final Kind _kind;
  @Nonnull private final String _label;
  @Nonnull private final ImmutableSortedSet<Prefix> _members;

  private PrefixTarget(
      @Nonnull Kind kind, @Nonnull String label, @Nonnull Collection<Prefix> members) {
    _kind = requireNonNull(kind, "kind");
    _label = requireNonNull(label, "label");
    _members = ImmutableSortedSet.copyOf(requireNonNull(members, "members"));
    checkArgument(!_members.isEmpty(), "PrefixTarget must contain at least one prefix");
    if (_kind == Kind.SINGLE) {
      checkArgument(_members.size() == 1, "SINGLE PrefixTarget must have exactly one prefix");
    }
  }

  /** Creates a single-prefix target. */
  @Nonnull
  public static PrefixTarget of(@Nonnull Prefix prefix) {
    requireNonNull(prefix, "prefix");
    return new PrefixTarget(Kind.SINGLE, prefix.toString(), ImmutableSortedSet.of(prefix));
  }

  /** Creates a multi-prefix bundle target (collapses to {@link Kind#SINGLE} if size is 1). */
  @Nonnull
  public static PrefixTarget bundle(@Nonnull Collection<Prefix> prefixes) {
    ImmutableSortedSet<Prefix> sorted = ImmutableSortedSet.copyOf(prefixes);
    checkArgument(!sorted.isEmpty(), "Prefix bundle must not be empty");
    if (sorted.size() == 1) {
      return of(sorted.first());
    }
    return new PrefixTarget(Kind.BUNDLE, "bundle:" + sorted, sorted);
  }

  /** Creates a named Prefix Equivalence Class (PEC) target with representative members. */
  @Nonnull
  public static PrefixTarget pec(@Nonnull String pecId, @Nonnull Collection<Prefix> members) {
    checkArgument(pecId != null && !pecId.trim().isEmpty(), "pecId must not be blank");
    return new PrefixTarget(Kind.PEC, "pec:" + pecId.trim(), members);
  }

  @Nonnull
  public Kind getKind() {
    return _kind;
  }

  @Nonnull
  public String getLabel() {
    return _label;
  }

  @Nonnull
  public SortedSet<Prefix> getMembers() {
    return _members;
  }

  /** Returns the deterministic representative prefix (the lowest member in canonical order). */
  @Nonnull
  public Prefix getRepresentative() {
    return _members.first();
  }

  public boolean contains(@Nonnull Prefix prefix) {
    return _members.contains(prefix);
  }

  /**
   * Splits out a subset of prefixes when an edit distinguishes members of this target.
   *
   * @return remaining target after removing {@code subset}, or {@code null} if nothing remains
   */
  @Nullable
  public PrefixTarget without(@Nonnull Collection<Prefix> subset) {
    ImmutableSortedSet.Builder<Prefix> remaining = ImmutableSortedSet.naturalOrder();
    for (Prefix member : _members) {
      if (!subset.contains(member)) {
        remaining.add(member);
      }
    }
    ImmutableSortedSet<Prefix> built = remaining.build();
    if (built.isEmpty()) {
      return null;
    }
    if (built.size() == _members.size()) {
      return this;
    }
    return built.size() == 1 ? of(built.first()) : bundle(built);
  }

  @Nonnull
  public String canonicalKey() {
    return _kind.name() + "|" + _label + "|" + _members;
  }

  @Override
  public int compareTo(@Nonnull PrefixTarget other) {
    int cmp = getRepresentative().compareTo(other.getRepresentative());
    if (cmp != 0) {
      return cmp;
    }
    return canonicalKey().compareTo(other.canonicalKey());
  }

  @Override
  public String toString() {
    return _label;
  }

  @Override
  public boolean equals(Object o) {
    if (this == o) {
      return true;
    }
    if (!(o instanceof PrefixTarget)) {
      return false;
    }
    PrefixTarget that = (PrefixTarget) o;
    return _kind == that._kind && _label.equals(that._label) && _members.equals(that._members);
  }

  @Override
  public int hashCode() {
    return Objects.hash(_kind, _label, _members);
  }
}
