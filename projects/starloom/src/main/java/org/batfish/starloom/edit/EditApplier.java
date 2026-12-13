package org.batfish.starloom.edit;

import java.util.SortedMap;
import javax.annotation.Nonnull;
import org.batfish.datamodel.Configuration;
import org.batfish.datamodel.Topology;
import org.batfish.starloom.model.StarLoomEdit;

/**
 * Subsystem-specific applier for mutating cloned Batfish vendor-independent {@link Configuration}
 * objects within a single {@link StarLoomEdit.Domain}.
 */
public interface EditApplier {

  /** Returns the configuration domain handled by this applier. */
  @Nonnull
  StarLoomEdit.Domain getDomain();

  /** Returns {@code true} if this applier handles the given edit kind. */
  boolean supports(@Nonnull StarLoomEdit.Kind kind);

  /**
   * Applies {@code edit} in place on a freshly cloned, mutable {@code configs} map.
   *
   * @param configs mutable map of cloned device configurations keyed by hostname
   * @param layer3Topology Layer 3 topology of the snapshot prior to edit application
   * @param edit normalized edit to apply
   */
  void apply(
      @Nonnull SortedMap<String, Configuration> configs,
      @Nonnull Topology layer3Topology,
      @Nonnull StarLoomEdit edit);
}
