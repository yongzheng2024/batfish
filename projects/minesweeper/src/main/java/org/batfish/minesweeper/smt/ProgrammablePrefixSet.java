package org.batfish.minesweeper.smt;

/**
 * One named IPv4 prefix-list on one router in one packet-query slice. All evaluations share the
 * destination query, so the remaining input coordinate is the native prefix-length expression. This
 * is finite-call consistency, not joint coverage of distinct destination queries.
 */
final class ProgrammablePrefixSet extends ProgrammablePredicate {
  ProgrammablePrefixSet(Encoder encoder, String name) {
    super(encoder, name);
  }

  ProgrammablePrefixSet(Encoder encoder, String name, boolean fresh) {
    super(encoder, name, fresh);
  }
}
