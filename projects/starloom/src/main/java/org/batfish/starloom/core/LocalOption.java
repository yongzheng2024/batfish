package org.batfish.starloom.core;

import static com.google.common.base.Preconditions.checkArgument;
import static java.util.Objects.requireNonNull;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableSortedSet;
import java.util.Collection;
import java.util.List;
import java.util.Objects;
import java.util.SortedSet;
import javax.annotation.Nonnull;
import javax.annotation.Nullable;
import org.batfish.starloom.core.SymbolicExpr.AffineConstraint;

/**
 * Encapsulated single-device negotiation option and 4-state {@link ReplyStatus}.
 *
 * <p>Unlike legacy {@code Option}, {@link LocalOption}:
 *
 * <ul>
 *   <li>Contains <b>zero</b> concrete CLI {@code StarLoomEdit}s — only symbolic {@link
 *       TransferRouteDiff}s owned by {@code owner};
 *   <li>Carries lightweight {@code dependencyRefs} ({@code Set<String>} option IDs) instead of
 *       nesting full upstream subtrees, preserving strict device encapsulation and supporting
 *       multiple obligations per device;
 *   <li>Models zero-edit ("currently observed") candidates explicitly with their {@code
 *       inputAssumptions} and {@code readFootprint}, never treating a snapshot observation as an
 *       unconditional assumption-free guarantee.
 * </ul>
 */
public final class LocalOption {

  /** Clean 4-state negotiation reply status. */
  public enum ReplyStatus {
    /** One or more candidate {@link LocalOption}s returned (may include zero-edit options). */
    OPTIONS,
    /** Proven unsatisfiable relative to the declared capability and environment model (cacheable). */
    PROVEN_UNSAT,
    /** Search truncated, unsupported feature encountered, or no witness found (not cacheable if cutoff). */
    UNKNOWN,
    /** Protocol violation, fencing mismatch, or malformed query. */
    INVALID
  }

  /** Explicit enumeration completeness separate from {@link ReplyStatus}. */
  public enum Coverage {
    COMPLETE,
    PARTIAL
  }

  /** Structured reason when {@link ReplyStatus} is {@link ReplyStatus#UNKNOWN} or {@link ReplyStatus#INVALID}. */
  public enum FailureReason {
    NO_WITNESS,
    CYCLE,
    DEPTH_LIMIT,
    BUDGET_EXCEEDED,
    UNSUPPORTED_PROTOCOL_FEATURE,
    STALE_BRANCH,
    INVALID_REQUEST;

    public boolean isTransientOrPathDependent() {
      return this == CYCLE || this == DEPTH_LIMIT || this == BUDGET_EXCEEDED;
    }
  }

  @Nonnull private final String _optionId;
  @Nonnull private final String _owner;
  @Nonnull private final ImmutableSortedSet<TransferRouteDiff> _localDiffs;
  @Nonnull private final ImmutableSortedSet<AffineConstraint> _inputAssumptions;
  @Nonnull private final ImmutableSortedSet<AffineConstraint> _outputClaims;
  @Nonnull private final ImmutableSortedSet<String> _dependencyRefs;
  @Nonnull private final ImmutableSortedSet<String> _readFootprint;

  public LocalOption(
      @Nonnull String optionId,
      @Nonnull String owner,
      @Nonnull Collection<TransferRouteDiff> localDiffs,
      @Nonnull Collection<AffineConstraint> inputAssumptions,
      @Nonnull Collection<AffineConstraint> outputClaims,
      @Nonnull Collection<String> dependencyRefs,
      @Nonnull Collection<String> readFootprint) {
    _optionId = requireNonNull(optionId, "optionId").trim();
    _owner = requireNonNull(owner, "owner").trim();
    checkArgument(!_optionId.isEmpty(), "optionId must not be blank");
    checkArgument(!_owner.isEmpty(), "owner must not be blank");
    _localDiffs = ImmutableSortedSet.copyOf(requireNonNull(localDiffs, "localDiffs"));
    for (TransferRouteDiff d : _localDiffs) {
      checkArgument(
          _owner.equals(d.getTarget().getOwner()),
          "LocalOption on %s cannot own TransferRouteDiff for %s (encapsulation violation)",
          _owner,
          d.getTarget().getOwner());
    }
    _inputAssumptions =
        ImmutableSortedSet.copyOf(requireNonNull(inputAssumptions, "inputAssumptions"));
    _outputClaims = ImmutableSortedSet.copyOf(requireNonNull(outputClaims, "outputClaims"));
    for (AffineConstraint claim : _outputClaims) {
      checkArgument(
          _owner.equals(claim.getLhs().getOwner()),
          "LocalOption on %s cannot claim property owned by %s (encapsulation violation)",
          _owner,
          claim.getLhs().getOwner());
    }
    _dependencyRefs = ImmutableSortedSet.copyOf(requireNonNull(dependencyRefs, "dependencyRefs"));
    _readFootprint = ImmutableSortedSet.copyOf(requireNonNull(readFootprint, "readFootprint"));
  }

  @Nonnull
  public String getOptionId() {
    return _optionId;
  }

  @Nonnull
  public String getOwner() {
    return _owner;
  }

  @Nonnull
  public SortedSet<TransferRouteDiff> getLocalDiffs() {
    return _localDiffs;
  }

  public boolean isZeroEdit() {
    return _localDiffs.isEmpty();
  }

  /** Direct neighbor interface assumptions required for this option's {@link #getOutputClaims()}. */
  @Nonnull
  public SortedSet<AffineConstraint> getInputAssumptions() {
    return _inputAssumptions;
  }

  /** Claimed local output/forwarding properties (distinct from certified guarantees). */
  @Nonnull
  public SortedSet<AffineConstraint> getOutputClaims() {
    return _outputClaims;
  }

  /** Lightweight references to upstream/collaborator {@link LocalOption#getOptionId()}s. */
  @Nonnull
  public SortedSet<String> getDependencyRefs() {
    return _dependencyRefs;
  }

  /** Local objects or route coordinates read to justify this option (e.g. for invalidation checks). */
  @Nonnull
  public SortedSet<String> getReadFootprint() {
    return _readFootprint;
  }

  @Override
  public boolean equals(Object o) {
    if (this == o) {
      return true;
    }
    if (!(o instanceof LocalOption)) {
      return false;
    }
    LocalOption that = (LocalOption) o;
    return _optionId.equals(that._optionId)
        && _owner.equals(that._owner)
        && _localDiffs.equals(that._localDiffs)
        && _inputAssumptions.equals(that._inputAssumptions)
        && _outputClaims.equals(that._outputClaims)
        && _dependencyRefs.equals(that._dependencyRefs)
        && _readFootprint.equals(that._readFootprint);
  }

  @Override
  public int hashCode() {
    return Objects.hash(
        _optionId,
        _owner,
        _localDiffs,
        _inputAssumptions,
        _outputClaims,
        _dependencyRefs,
        _readFootprint);
  }

  /** Encapsulated reply message returned by a single device handler. */
  public static final class NegotiationReply {
    @Nonnull private final String _queryId;
    @Nonnull private final String _from;
    @Nonnull private final String _to;
    @Nonnull private final ReplyStatus _status;
    @Nonnull private final Coverage _coverage;
    @Nullable private final FailureReason _failureReason;
    @Nonnull private final ImmutableList<LocalOption> _options;

    public NegotiationReply(
        @Nonnull String queryId,
        @Nonnull String from,
        @Nonnull String to,
        @Nonnull ReplyStatus status,
        @Nullable FailureReason failureReason,
        @Nonnull List<LocalOption> options) {
      this(
          queryId,
          from,
          to,
          status,
          status == ReplyStatus.UNKNOWN ? Coverage.PARTIAL : Coverage.COMPLETE,
          failureReason,
          options);
    }

    public NegotiationReply(
        @Nonnull String queryId,
        @Nonnull String from,
        @Nonnull String to,
        @Nonnull ReplyStatus status,
        @Nonnull Coverage coverage,
        @Nullable FailureReason failureReason,
        @Nonnull List<LocalOption> options) {
      _queryId = requireNonNull(queryId, "queryId");
      _from = requireNonNull(from, "from");
      _to = requireNonNull(to, "to");
      _status = requireNonNull(status, "status");
      _coverage = requireNonNull(coverage, "coverage");
      _failureReason = failureReason;
      _options = ImmutableList.copyOf(requireNonNull(options, "options"));
      if (_status == ReplyStatus.OPTIONS) {
        checkArgument(!_options.isEmpty(), "OPTIONS reply must contain at least one LocalOption");
      }
      if (_status == ReplyStatus.UNKNOWN || _status == ReplyStatus.INVALID) {
        checkArgument(_failureReason != null, "%s reply must carry a FailureReason", _status);
      }
    }

    @Nonnull
    public Coverage getCoverage() {
      return _coverage;
    }

    @Nonnull
    public String getQueryId() {
      return _queryId;
    }

    @Nonnull
    public String getFrom() {
      return _from;
    }

    @Nonnull
    public String getTo() {
      return _to;
    }

    @Nonnull
    public ReplyStatus getStatus() {
      return _status;
    }

    @Nullable
    public FailureReason getFailureReason() {
      return _failureReason;
    }

    @Nonnull
    public List<LocalOption> getOptions() {
      return _options;
    }

    public boolean isCacheable() {
      return _status == ReplyStatus.OPTIONS
          || _status == ReplyStatus.PROVEN_UNSAT
          || (_status == ReplyStatus.UNKNOWN
              && _failureReason != null
              && !_failureReason.isTransientOrPathDependent());
    }
  }
}
