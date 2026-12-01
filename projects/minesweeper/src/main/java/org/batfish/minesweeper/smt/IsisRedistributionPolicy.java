package org.batfish.minesweeper.smt;

import java.util.HashSet;
import java.util.List;
import java.util.Set;
import java.util.TreeSet;
import org.batfish.common.BatfishException;
import org.batfish.datamodel.AbstractRoute;
import org.batfish.datamodel.AbstractRouteBuilder;
import org.batfish.datamodel.AnnotatedRoute;
import org.batfish.datamodel.Configuration;
import org.batfish.datamodel.Ip;
import org.batfish.datamodel.IsisRoute;
import org.batfish.datamodel.Prefix;
import org.batfish.datamodel.RouteFilterLine;
import org.batfish.datamodel.RouteFilterList;
import org.batfish.datamodel.RoutingProtocol;
import org.batfish.datamodel.routing_policy.RoutingPolicy;
import org.batfish.datamodel.routing_policy.expr.BooleanExpr;
import org.batfish.datamodel.routing_policy.expr.BooleanExprs;
import org.batfish.datamodel.routing_policy.expr.CallExpr;
import org.batfish.datamodel.routing_policy.expr.Conjunction;
import org.batfish.datamodel.routing_policy.expr.ConjunctionChain;
import org.batfish.datamodel.routing_policy.expr.DestinationNetwork;
import org.batfish.datamodel.routing_policy.expr.DestinationNetwork6;
import org.batfish.datamodel.routing_policy.expr.Disjunction;
import org.batfish.datamodel.routing_policy.expr.ExplicitPrefixSet;
import org.batfish.datamodel.routing_policy.expr.FirstMatchChain;
import org.batfish.datamodel.routing_policy.expr.LiteralIsisLevel;
import org.batfish.datamodel.routing_policy.expr.LiteralLong;
import org.batfish.datamodel.routing_policy.expr.MatchIpv4;
import org.batfish.datamodel.routing_policy.expr.MatchIpv6;
import org.batfish.datamodel.routing_policy.expr.MatchPrefix6Set;
import org.batfish.datamodel.routing_policy.expr.MatchPrefixSet;
import org.batfish.datamodel.routing_policy.expr.MatchProtocol;
import org.batfish.datamodel.routing_policy.expr.MatchTag;
import org.batfish.datamodel.routing_policy.expr.NamedPrefixSet;
import org.batfish.datamodel.routing_policy.expr.Not;
import org.batfish.datamodel.routing_policy.expr.PrefixSetExpr;
import org.batfish.datamodel.routing_policy.statement.If;
import org.batfish.datamodel.routing_policy.statement.SetDefaultPolicy;
import org.batfish.datamodel.routing_policy.statement.SetIsisLevel;
import org.batfish.datamodel.routing_policy.statement.SetMetric;
import org.batfish.datamodel.routing_policy.statement.Statement;
import org.batfish.datamodel.routing_policy.statement.Statements;
import org.batfish.dataplane.protocols.IsisProtocolHelper;

/**
 * Checked, fixed IPv4 export policies for connected/static redistribution.
 *
 * <p>Policies and their prefix lists are deliberately not repair variables yet. The supported
 * predicates depend only on protocol, address family, prefix, tag, and call context. Partitioning
 * all IPv4 prefix lengths and all tag comparisons at their boundaries therefore proves that no
 * other source protocol can be exported; testing just the current simulation RIB would not
 * establish this under failures.
 */
final class IsisRedistributionPolicy {
  final Set<String> policies = new HashSet<>();
  final Set<String> filters = new HashSet<>();
  private final Configuration _config;
  private final Set<String> _visiting = new HashSet<>();
  private final Set<Long> _boundaries = new TreeSet<>();
  private final Set<Long> _tags = new TreeSet<>(java.util.Arrays.asList(0L));

  IsisRedistributionPolicy(Configuration config) {
    _config = config;
    _boundaries.add(0L);
    _boundaries.add(1L << 32);
    if (config.getDefaultVrf().getIsisProcess() != null
        && config.getDefaultVrf().getIsisProcess().getExportPolicy() != null) {
      policy(config.getDefaultVrf().getIsisProcess().getExportPolicy());
    }
  }

  void validateSources() {
    if (policies.isEmpty()) {
      return;
    }
    Set<Prefix> representatives = new HashSet<>();
    for (int length = 0; length <= 32; length++) {
      long block = 1L << (32 - length);
      for (long boundary : _boundaries) {
        long start = ((boundary + block - 1) / block) * block;
        if (start < (1L << 32)) {
          representatives.add(Prefix.create(Ip.create(start), length));
        }
      }
    }
    for (RoutingProtocol protocol : RoutingProtocol.values()) {
      if (protocol == RoutingProtocol.CONNECTED
          || protocol == RoutingProtocol.STATIC
          || protocol == RoutingProtocol.ISIS_L1
          || protocol == RoutingProtocol.ISIS_L2
          || protocol == RoutingProtocol.ISIS_EL1
          || protocol == RoutingProtocol.ISIS_EL2) {
        continue;
      }
      for (Prefix prefix : representatives) {
        for (long tag : _tags) {
          if (export(new ProbeRoute(prefix, protocol, tag)) != null) {
            unsupported(
                "policy can redistribute " + protocol + " for " + prefix + " with tag " + tag);
          }
        }
      }
    }
  }

  IsisRoute export(AbstractRoute route) {
    return IsisProtocolHelper.exportNonIsisRouteToIsis(
        new AnnotatedRoute<>(route, Configuration.DEFAULT_VRF_NAME),
        _config.getDefaultVrf().getIsisProcess(),
        _config.getDefaultVrf().getIsisProcess().getLevel1() != null,
        _config);
  }

  private void policy(String name) {
    if (_visiting.contains(name)) {
      unsupported("recursive export policy " + name);
    }
    if (!policies.add(name)) {
      return;
    }
    RoutingPolicy policy = _config.getRoutingPolicies().get(name);
    if (policy == null) {
      unsupported("undefined export policy " + name);
    }
    _visiting.add(name);
    statements(policy.getStatements());
    _visiting.remove(name);
  }

  private void statements(List<Statement> statements) {
    for (Statement statement : statements) {
      if (statement instanceof If) {
        If branch = (If) statement;
        expression(branch.getGuard());
        statements(branch.getTrueStatements());
        statements(branch.getFalseStatements());
      } else if (statement instanceof SetDefaultPolicy) {
        policy(((SetDefaultPolicy) statement).getDefaultPolicy());
      } else if (statement instanceof SetMetric
          && ((SetMetric) statement).getMetric() instanceof LiteralLong) {
        long metric = ((LiteralLong) ((SetMetric) statement).getMetric()).getValue();
        if (metric < 0 || metric >= IsisSpfEncoder.INFINITY) {
          unsupported("export metric " + metric);
        }
      } else if (statement instanceof SetIsisLevel
          && ((SetIsisLevel) statement).getLevel() instanceof LiteralIsisLevel) {
        // The simulation helper normalizes protocol/admin to the requested output level.
      } else if (statement instanceof Statements.StaticStatement) {
        switch (((Statements.StaticStatement) statement).getType()) {
          case ExitAccept:
          case ExitReject:
          case Return:
          case ReturnTrue:
          case ReturnFalse:
          case FallThrough:
          case ReturnLocalDefaultAction:
          case SetDefaultActionAccept:
          case SetDefaultActionReject:
          case SetLocalDefaultActionAccept:
          case SetLocalDefaultActionReject:
            break;
          default:
            unsupported("export action " + statement);
        }
      } else {
        unsupported("export action " + statement.getClass().getSimpleName());
      }
    }
  }

  private void expression(BooleanExpr expression) {
    if (expression instanceof MatchProtocol
        || expression instanceof MatchIpv4
        || expression instanceof MatchIpv6
        || expression instanceof BooleanExprs.StaticBooleanExpr) {
      return;
    }
    if (expression instanceof MatchPrefix6Set
        && ((MatchPrefix6Set) expression).getPrefix() instanceof DestinationNetwork6) {
      return; // Always false on an IPv4 route, including inside negations and policy chains.
    }
    if (expression instanceof Conjunction) {
      ((Conjunction) expression).getConjuncts().forEach(this::expression);
    } else if (expression instanceof Disjunction) {
      ((Disjunction) expression).getDisjuncts().forEach(this::expression);
    } else if (expression instanceof Not) {
      expression(((Not) expression).getExpr());
    } else if (expression instanceof FirstMatchChain) {
      ((FirstMatchChain) expression).getSubroutines().forEach(this::expression);
    } else if (expression instanceof ConjunctionChain) {
      ((ConjunctionChain) expression).getSubroutines().forEach(this::expression);
    } else if (expression instanceof CallExpr) {
      policy(((CallExpr) expression).getCalledPolicyName());
    } else if (expression instanceof MatchTag
        && ((MatchTag) expression).getTag() instanceof LiteralLong) {
      // Literal comparisons are constant on the intervals between thresholds. Include each
      // threshold and both neighboring cells, guarding overflow at the signed-long endpoints.
      // This proof covers unseen routes too; current RIB tags alone would be unsound.
      long tag = ((LiteralLong) ((MatchTag) expression).getTag()).getValue();
      _tags.add(tag);
      if (tag > Long.MIN_VALUE) {
        _tags.add(tag - 1);
      }
      if (tag < Long.MAX_VALUE) {
        _tags.add(tag + 1);
      }
    } else if (expression instanceof MatchPrefixSet) {
      MatchPrefixSet match = (MatchPrefixSet) expression;
      if (!(match.getPrefix() instanceof DestinationNetwork)) {
        unsupported("non-destination prefix");
      }
      PrefixSetExpr set = match.getPrefixSet();
      if (set instanceof NamedPrefixSet) {
        String name = ((NamedPrefixSet) set).getName();
        filters.add(name);
        RouteFilterList list = _config.getRouteFilterLists().get(name);
        if (list == null) {
          unsupported("undefined IPv4 prefix list " + name);
        }
        for (RouteFilterLine line : list.getLines()) {
          if (!line.getIpWildcard().isPrefix()) {
            unsupported("non-contiguous prefix wildcard");
          }
          boundary(line.getIpWildcard().toPrefix());
        }
      } else if (set instanceof ExplicitPrefixSet) {
        ((ExplicitPrefixSet) set)
            .getPrefixSpace()
            .getPrefixRanges()
            .forEach(range -> boundary(range.getPrefix()));
      } else {
        unsupported("export prefix set " + set.getClass().getSimpleName());
      }
    } else {
      unsupported("export predicate " + expression.getClass().getSimpleName());
    }
  }

  private void boundary(Prefix prefix) {
    _boundaries.add(prefix.getStartIp().asLong());
    _boundaries.add(prefix.getEndIp().asLong() + 1);
  }

  private void unsupported(String feature) {
    throw new BatfishException(
        "Unsupported IS-IS symbolic encoding on " + _config.getHostname() + ": " + feature);
  }

  /** Only validated predicates can inspect this route; no BGP-specific attributes are read. */
  private static final class ProbeRoute extends AbstractRoute {
    private final RoutingProtocol _protocol;

    ProbeRoute(Prefix prefix, RoutingProtocol protocol, long tag) {
      super(prefix, 0, tag, false, false);
      _protocol = protocol;
    }

    @Override
    public RoutingProtocol getProtocol() {
      return _protocol;
    }

    @Override
    public Long getMetric() {
      return 0L;
    }

    @Override
    public boolean equals(Object other) {
      return this == other;
    }

    @Override
    public int hashCode() {
      return System.identityHashCode(this);
    }

    @Override
    public AbstractRouteBuilder<?, ?> toBuilder() {
      throw new UnsupportedOperationException();
    }
  }
}
