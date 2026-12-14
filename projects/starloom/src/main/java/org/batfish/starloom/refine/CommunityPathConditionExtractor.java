package org.batfish.starloom.refine;

import java.util.Collections;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Objects;
import java.util.Set;
import java.util.SortedSet;
import java.util.TreeMap;
import java.util.TreeSet;
import java.util.regex.Matcher;
import java.util.regex.Pattern;
import javax.annotation.Nonnull;
import javax.annotation.Nullable;
import org.batfish.datamodel.CommunityList;
import org.batfish.datamodel.CommunityListLine;
import org.batfish.datamodel.Configuration;
import org.batfish.datamodel.LineAction;
import org.batfish.datamodel.RegexCommunitySet;
import org.batfish.datamodel.bgp.community.Community;
import org.batfish.datamodel.bgp.community.StandardCommunity;
import org.batfish.datamodel.routing_policy.RoutingPolicy;
import org.batfish.datamodel.routing_policy.expr.CommunitySetExpr;
import org.batfish.datamodel.routing_policy.expr.Disjunction;
import org.batfish.datamodel.routing_policy.expr.LiteralCommunity;
import org.batfish.datamodel.routing_policy.expr.LiteralCommunityConjunction;
import org.batfish.datamodel.routing_policy.expr.LiteralCommunitySet;
import org.batfish.starloom.edit.PolicyEditApplier;
import org.batfish.starloom.edit.PolicyEditApplier.ClauseView;
import org.batfish.starloom.sim.PolicySliceInspector.CheckedCommunityList;
import org.batfish.starloom.sim.PolicySliceInspector.CheckedPrefixList;
import org.batfish.starloom.sim.PolicySliceInspector.ClauseTrace;

/**
 * Single source of truth for route-map community path conditions (Pillar 3 path-condition
 * completeness across both concrete {@link ClauseTrace}s and symbolic overlays):
 *
 * <ul>
 *   <li>Positive community guards ({@code c in COMMUNITIES}) required by the matched {@code PERMIT}
 *       or explicit {@code DENY} clause;
 *   <li>Negative community guards ({@code c not in COMMUNITIES}) required to prevent earlier
 *       bypassed clauses from prematurely shadowing the actual execution path; and
 *   <li>Community-stripping / semantic-equivalence predicates for transitive closure.
 * </ul>
 */
public final class CommunityPathConditionExtractor {

  private static final Pattern EXACT_STD_COMM_REGEX =
      Pattern.compile("^(?:\\^)?(?:\\(\\^\\| \\))?(\\d+):(\\d+)(?:\\(\\$\\| \\))?(?:\\$)?$");

  private CommunityPathConditionExtractor() {}

  /**
   * Extracts positive {@link StandardCommunity} guards matched on {@code trace.matchedSeq} (for
   * both {@code PERMIT} and explicit {@code DENY} clauses).
   */
  @Nonnull
  public static SortedSet<StandardCommunity> extractPositiveMatchedCommunities(
      @Nonnull Configuration ownerCfg,
      @Nonnull ClauseTrace trace,
      @Nonnull Set<StandardCommunity> inputComms) {
    SortedSet<StandardCommunity> out = new TreeSet<>();
    if (trace.matchedSeq == null || inputComms.isEmpty()) {
      return out;
    }
    for (CheckedCommunityList ccl : trace.checkedCommunityLists) {
      if (!ccl.matched || ccl.seq != trace.matchedSeq) {
        continue;
      }
      CommunityList cl = ownerCfg.getCommunityLists().get(ccl.name);
      if (cl == null) {
        continue;
      }
      for (StandardCommunity comm : inputComms) {
        if (cl.matchCommunities(null, Collections.singleton(comm))) {
          out.add(comm);
        }
      }
    }
    return out;
  }

  /**
   * Returns a minimal set of {@link StandardCommunity} values currently absent from {@code
   * presentComms} whose exclusion ({@code COMMUNITIES NOT_CONTAINS c}) keeps {@code cl} from
   * matching.
   */
  @Nonnull
  public static SortedSet<StandardCommunity> extractTriggeringCommunitiesToExclude(
      @Nullable CommunityList cl,
      @Nonnull Set<StandardCommunity> presentComms,
      @Nullable Set<StandardCommunity> extraEntries) {
    SortedSet<StandardCommunity> excluded = new TreeSet<>();
    if (cl != null) {
      for (CommunityListLine line : cl.getLines()) {
        if (line.getAction() != LineAction.PERMIT) {
          continue;
        }
        CommunitySetExpr expr = line.getMatchCondition();
        if (expr instanceof LiteralCommunity) {
          Community c = ((LiteralCommunity) expr).getCommunity();
          if (c instanceof StandardCommunity) {
            StandardCommunity sc = (StandardCommunity) c;
            if (!presentComms.contains(sc)
                && cl.matchCommunities(null, Collections.singleton(sc))) {
              excluded.add(sc);
            }
          }
        } else if (expr instanceof LiteralCommunitySet) {
          for (Community c : ((LiteralCommunitySet) expr).getCommunities()) {
            if (c instanceof StandardCommunity) {
              StandardCommunity sc = (StandardCommunity) c;
              if (!presentComms.contains(sc)
                  && cl.matchCommunities(null, Collections.singleton(sc))) {
                excluded.add(sc);
              }
            }
          }
        } else if (expr instanceof LiteralCommunityConjunction) {
          SortedSet<StandardCommunity> missing = new TreeSet<>();
          for (Community c : ((LiteralCommunityConjunction) expr).getRequiredCommunities()) {
            if (c instanceof StandardCommunity && !presentComms.contains(c)) {
              missing.add((StandardCommunity) c);
            }
          }
          // Excluding one absent member of a conjunction is sufficient and minimal.
          if (!missing.isEmpty() && Collections.disjoint(missing, excluded)) {
            excluded.add(missing.first());
          }
        } else if (expr instanceof RegexCommunitySet) {
          String regex = ((RegexCommunitySet) expr).getRegex();
          Matcher m = EXACT_STD_COMM_REGEX.matcher(regex.trim());
          if (m.matches()) {
            try {
              int hi = Integer.parseInt(m.group(1));
              int lo = Integer.parseInt(m.group(2));
              if (hi >= 0 && hi <= 65535 && lo >= 0 && lo <= 65535) {
                StandardCommunity sc = StandardCommunity.of(hi, lo);
                if (!presentComms.contains(sc)
                    && cl.matchCommunities(null, Collections.singleton(sc))) {
                  excluded.add(sc);
                }
              }
            } catch (NumberFormatException ignored) {
              // Non-standard numeric range; leave unconstrained.
            }
          }
        }
      }
    }
    if (extraEntries != null) {
      for (StandardCommunity sc : extraEntries) {
        if (!presentComms.contains(sc)) {
          excluded.add(sc);
        }
      }
    }
    return excluded;
  }

  /**
   * Extracts negative community path conditions ({@code c not in COMMUNITIES}) required to prevent
   * earlier bypassed clauses ({@code seq < matchedSeq}, or all clauses on implicit deny) in {@code
   * trace} from prematurely shadowing the route's actual execution path.
   */
  @Nonnull
  public static SortedSet<StandardCommunity> extractNegativeBypassedCommunities(
      @Nonnull Configuration ownerCfg,
      @Nonnull ClauseTrace trace,
      @Nonnull Set<StandardCommunity> inputComms) {
    SortedSet<StandardCommunity> out = new TreeSet<>();
    if (trace.policyName == null || trace.checkedCommunityLists.isEmpty()) {
      return out;
    }
    RoutingPolicy pol = ownerCfg.getRoutingPolicies().get(trace.policyName);
    if (pol == null) {
      return out;
    }
    Map<Integer, ClauseView> clauseBySeq = new TreeMap<>();
    for (ClauseView cv : PolicyEditApplier.extractClauses(pol)) {
      clauseBySeq.put(cv.seq, cv);
    }
    ClauseView matchedCv = trace.matchedSeq == null ? null : clauseBySeq.get(trace.matchedSeq);
    Set<Integer> prefixFailedSeqs = new HashSet<>();
    for (CheckedPrefixList cpl : trace.checkedPrefixLists) {
      if (!cpl.matched) {
        prefixFailedSeqs.add(cpl.seq);
      }
    }
    for (CheckedCommunityList ccl : trace.checkedCommunityLists) {
      if (ccl.matched) {
        continue;
      }
      if (trace.matchedSeq != null && ccl.seq >= trace.matchedSeq) {
        continue;
      }
      ClauseView cv = clauseBySeq.get(ccl.seq);
      if (cv != null
          && prefixFailedSeqs.contains(ccl.seq)
          && !(cv.ifStmt.getGuard() instanceof Disjunction)) {
        // Statically dead for this fixed prefix: no negative community constraint needed.
        continue;
      }
      if (matchedCv != null
          && trace.accepted
          && cv != null
          && cv.action == LineAction.PERMIT
          && hasSameRouteMutations(cv, matchedCv)) {
        // Semantically identical permit clause: firing it yields the exact same route.
        continue;
      }
      CommunityList cl = ownerCfg.getCommunityLists().get(ccl.name);
      out.addAll(extractTriggeringCommunitiesToExclude(cl, inputComms, null));
    }
    return out;
  }

  /** Returns {@code true} iff {@code a} and {@code b} apply identical route-attribute mutations. */
  public static boolean hasSameRouteMutations(@Nonnull ClauseView a, @Nonnull ClauseView b) {
    return a.prependAsns.equals(b.prependAsns)
        && Objects.equals(a.localPref, b.localPref)
        && Objects.equals(a.med, b.med)
        && a.setCommunities.equals(b.setCommunities)
        && a.addCommunities.equals(b.addCommunities)
        && a.deleteCommunities.equals(b.deleteCommunities)
        && a.deleteCommunityLists.equals(b.deleteCommunityLists)
        && a.deleteAllCommunities == b.deleteAllCommunities;
  }

  /** Returns {@code true} iff {@code clause} wipes or deletes {@code comm} on {@code ownerCfg}. */
  public static boolean clauseStripsCommunity(
      @Nullable Configuration ownerCfg,
      @Nullable ClauseView clause,
      @Nonnull StandardCommunity comm) {
    if (clause == null) {
      return false;
    }
    if (clause.deleteAllCommunities || !clause.setCommunities.isEmpty()) {
      return !clause.setCommunities.contains(comm.matchString());
    }
    if (clause.deleteCommunities.contains(comm.matchString())) {
      return true;
    }
    if (ownerCfg != null) {
      for (String dclName : clause.deleteCommunityLists) {
        CommunityList dcl = ownerCfg.getCommunityLists().get(dclName);
        if (dcl != null && dcl.matchCommunities(null, Collections.singleton(comm))) {
          return true;
        }
      }
    }
    return false;
  }

  /** Returns {@code true} iff every {@code PERMIT} clause of {@code rmName} strips {@code comm}. */
  public static boolean policyAlwaysStripsCommunity(
      @Nullable Configuration cfg, @Nullable String rmName, @Nonnull StandardCommunity comm) {
    if (cfg == null || rmName == null) {
      return false;
    }
    RoutingPolicy pol = cfg.getRoutingPolicies().get(rmName);
    if (pol == null) {
      return false;
    }
    List<ClauseView> clauses = PolicyEditApplier.extractClauses(pol);
    if (clauses.isEmpty()) {
      return false;
    }
    boolean anyPermit = false;
    for (ClauseView cv : clauses) {
      if (cv.action != LineAction.PERMIT) {
        continue;
      }
      anyPermit = true;
      if (!clauseStripsCommunity(cfg, cv, comm)) {
        return false;
      }
    }
    return anyPermit;
  }
}
