package org.batfish.starloom.reactive;

import java.util.Map;
import javax.annotation.Nonnull;
import org.batfish.datamodel.Prefix;
import org.batfish.starloom.model.ReactiveMessage.Option;
import org.batfish.starloom.model.ReactiveMessage.ReactiveQuery;
import org.batfish.starloom.model.SymbolicConstraint;

/**
 * Pluggable single-device slice repair contributor invoked by {@link ReactiveDeviceHandler}.
 *
 * <p>Separating protocol and data-plane repair logic into composable contributors (BGP/Policy,
 * Missing Channels, IGP, Static, ACL, or custom user protocols) keeps Step 3b modular, pure-Java,
 * and extensible without modifying the reactive dispatch loop.
 */
public interface ReactiveRepairContributor {

  /** Stable domain or contributor identifier used for diversity-preserving beam selection. */
  @Nonnull
  String getName();

  /**
   * Contributes candidate {@link Option}s for one unsatisfied {@link SymbolicConstraint} evaluated
   * at a concrete {@code memberPrefix} during a {@code REQUEST} query.
   */
  void contributeRequest(
      @Nonnull ReactiveQuery query,
      @Nonnull SymbolicConstraint goal,
      @Nonnull Prefix memberPrefix,
      @Nonnull ReactiveContext ctx,
      @Nonnull ReactiveMessenger messenger,
      @Nonnull Map<String, Option> outOptions);

  /**
   * Contributes candidate {@link Option}s evaluating an incoming {@code OFFER} supply probe.
   * Default implementation is a no-op for contributors that only handle {@code REQUEST} queries.
   */
  default void contributeOffer(
      @Nonnull ReactiveQuery query,
      @Nonnull ReactiveContext ctx,
      @Nonnull ReactiveMessenger messenger,
      @Nonnull Map<String, Option> outOptions) {}
}
