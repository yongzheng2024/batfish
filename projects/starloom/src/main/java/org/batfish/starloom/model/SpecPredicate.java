package org.batfish.starloom.model;

import static com.google.common.base.Preconditions.checkArgument;
import static java.util.Objects.requireNonNull;

import java.io.BufferedReader;
import java.io.IOException;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.List;
import java.util.Locale;
import java.util.Objects;
import javax.annotation.Nonnull;
import javax.annotation.Nullable;
import org.batfish.datamodel.Prefix;

/**
 * A Cornetto-compatible forwarding predicate with target status 
 * (intact / broken_removed / broken_added).
 */
public final class SpecPredicate {

  public enum Type {
    REACHABILITY,
    ISOLATION,
    WAYPOINTING,
    LOAD_BALANCING;

    public static Type parse(String raw) {
      switch (raw.trim().toLowerCase(Locale.ROOT)) {
        case "reachability":
          return REACHABILITY;
        case "isolation":
          return ISOLATION;
        case "waypointing":
          return WAYPOINTING;
        case "load_balancing":
          return LOAD_BALANCING;
        default:
          throw new IllegalArgumentException("Unsupported predicate type: " + raw);
      }
    }
  }

  public enum SourceLabel {
    INTACT,
    BROKEN_REMOVED,
    BROKEN_ADDED;

    public static SourceLabel parse(String raw) {
      String norm = raw.trim().toLowerCase(Locale.ROOT);
      if (norm.equals("intact")) {
        return INTACT;
      }
      if (norm.equals("broken_removed") || norm.equals("broken_removed|intact")) {
        return BROKEN_REMOVED;
      }
      if (norm.equals("broken_added")) {
        return BROKEN_ADDED;
      }
      throw new IllegalArgumentException("Unsupported Cornetto source label: " + raw);
    }
  }

  @Nonnull private final Type _type;
  @Nonnull private final String _node;
  @Nonnull private final Prefix _prefix;
  @Nullable private final String _waypoint;
  @Nullable private final Integer _numRoutes;
  @Nonnull private final SourceLabel _sourceLabel;

  public SpecPredicate(
      @Nonnull Type type,
      @Nonnull String node,
      @Nonnull Prefix prefix,
      @Nullable String waypoint,
      @Nullable Integer numRoutes,
      @Nonnull SourceLabel sourceLabel) {
    _type = requireNonNull(type, "type");
    _node = requireNonNull(node, "node");
    _prefix = requireNonNull(prefix, "prefix");
    _waypoint = waypoint;
    _numRoutes = numRoutes;
    _sourceLabel = requireNonNull(sourceLabel, "sourceLabel");
    if (type == Type.WAYPOINTING) {
      checkArgument(waypoint != null && !waypoint.isEmpty(), "waypointing requires waypoint node");
    }
    if (type == Type.LOAD_BALANCING) {
      checkArgument(numRoutes != null && numRoutes > 1, "load_balancing requires numRoutes > 1");
    }
  }

  @Nonnull
  public Type getType() {
    return _type;
  }

  @Nonnull
  public String getNode() {
    return _node;
  }

  @Nonnull
  public Prefix getPrefix() {
    return _prefix;
  }

  @Nullable
  public String getWaypoint() {
    return _waypoint;
  }

  @Nullable
  public Integer getNumRoutes() {
    return _numRoutes;
  }

  @Nonnull
  public SourceLabel getSourceLabel() {
    return _sourceLabel;
  }

  /** Expected truth value in a repaired (golden) network. */
  public boolean expectedInRepaired() {
    return _sourceLabel == SourceLabel.INTACT || _sourceLabel == SourceLabel.BROKEN_REMOVED;
  }

  /** Truth value implied by the Cornetto CSV for the faulty baseline snapshot. */
  public boolean expectedInFaultyBaseline() {
    return _sourceLabel == SourceLabel.INTACT || _sourceLabel == SourceLabel.BROKEN_ADDED;
  }

  public static List<SpecPredicate> loadCornettoCsv(Path csvPath) throws IOException {
    List<SpecPredicate> result = new ArrayList<>();
    try (BufferedReader reader = Files.newBufferedReader(csvPath, StandardCharsets.UTF_8)) {
      String header = reader.readLine();
      if (header == null) {
        return result;
      }
      String line;
      while ((line = reader.readLine()) != null) {
        if (line.trim().isEmpty()) {
          continue;
        }
        String[] cols = line.split(",", -1);
        checkArgument(cols.length >= 6, "Malformed Cornetto CSV row: %s", line);
        Type type = Type.parse(cols[0]);
        String node = cols[1].trim();
        Prefix prefix = Prefix.parse(cols[2].trim());
        String waypoint = cols[3].trim().isEmpty() ? null : cols[3].trim();
        Integer numRoutes = cols[4].trim().isEmpty() ? null : Integer.parseInt(cols[4].trim());
        SourceLabel label = SourceLabel.parse(cols[5]);
        result.add(new SpecPredicate(type, node, prefix, waypoint, numRoutes, label));
      }
    }
    return result;
  }

  @Override
  public String toString() {
    String sign = expectedInRepaired() ? "" : "NOT ";
    StringBuilder sb = new StringBuilder();
    sb.append(sign)
        .append(_type.name().toLowerCase(Locale.ROOT))
        .append('(')
        .append(_node)
        .append(',')
        .append(_prefix);
    if (_waypoint != null) {
      sb.append(",w=").append(_waypoint);
    }
    if (_numRoutes != null) {
      sb.append(",k=").append(_numRoutes);
    }
    sb.append(")[").append(_sourceLabel.name().toLowerCase(Locale.ROOT)).append(']');
    return sb.toString();
  }

  @Override
  public boolean equals(Object o) {
    if (this == o) {
      return true;
    }
    if (!(o instanceof SpecPredicate)) {
      return false;
    }
    SpecPredicate that = (SpecPredicate) o;
    return _type == that._type
        && _node.equals(that._node)
        && _prefix.equals(that._prefix)
        && Objects.equals(_waypoint, that._waypoint)
        && Objects.equals(_numRoutes, that._numRoutes)
        && _sourceLabel == that._sourceLabel;
  }

  @Override
  public int hashCode() {
    return Objects.hash(_type, _node, _prefix, _waypoint, _numRoutes, _sourceLabel);
  }
}
