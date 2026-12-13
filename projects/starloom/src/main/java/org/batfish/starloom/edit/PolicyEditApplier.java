package org.batfish.starloom.edit;

import static com.google.common.base.Preconditions.checkArgument;

import com.google.common.collect.ImmutableList;
import java.util.ArrayList;
import java.util.Collections;
import java.util.Comparator;
import java.util.List;
import java.util.Locale;
import java.util.Map;
import java.util.SortedMap;
import java.util.regex.Matcher;
import java.util.regex.Pattern;
import javax.annotation.Nonnull;
import javax.annotation.Nullable;
import org.batfish.datamodel.CommunityList;
import org.batfish.datamodel.CommunityListLine;
import org.batfish.datamodel.Configuration;
import org.batfish.datamodel.IpWildcard;
import org.batfish.datamodel.LineAction;
import org.batfish.datamodel.Prefix;
import org.batfish.datamodel.RouteFilterLine;
import org.batfish.datamodel.RouteFilterList;
import org.batfish.datamodel.SubRange;
import org.batfish.datamodel.Topology;
import org.batfish.datamodel.bgp.community.Community;
import org.batfish.datamodel.bgp.community.StandardCommunity;
import org.batfish.datamodel.routing_policy.RoutingPolicy;
import org.batfish.datamodel.routing_policy.expr.AsPathSetExpr;
import org.batfish.datamodel.routing_policy.expr.BooleanExpr;
import org.batfish.datamodel.routing_policy.expr.BooleanExprs;
import org.batfish.datamodel.routing_policy.expr.CallExpr;
import org.batfish.datamodel.routing_policy.expr.CommunitySetExpr;
import org.batfish.datamodel.routing_policy.expr.Conjunction;
import org.batfish.datamodel.routing_policy.expr.DestinationNetwork;
import org.batfish.datamodel.routing_policy.expr.Disjunction;
import org.batfish.datamodel.routing_policy.expr.EmptyCommunitySetExpr;
import org.batfish.datamodel.routing_policy.expr.ExplicitAs;
import org.batfish.datamodel.routing_policy.expr.LiteralAsList;
import org.batfish.datamodel.routing_policy.expr.LiteralCommunity;
import org.batfish.datamodel.routing_policy.expr.LiteralCommunityConjunction;
import org.batfish.datamodel.routing_policy.expr.LiteralCommunitySet;
import org.batfish.datamodel.routing_policy.expr.LiteralLong;
import org.batfish.datamodel.routing_policy.expr.MatchAsPath;
import org.batfish.datamodel.routing_policy.expr.MatchCommunitySet;
import org.batfish.datamodel.routing_policy.expr.MatchPrefixSet;
import org.batfish.datamodel.routing_policy.expr.NamedAsPathSet;
import org.batfish.datamodel.routing_policy.expr.NamedCommunitySet;
import org.batfish.datamodel.routing_policy.expr.NamedPrefixSet;
import org.batfish.datamodel.routing_policy.expr.Not;
import org.batfish.datamodel.routing_policy.expr.WithEnvironmentExpr;
import org.batfish.datamodel.routing_policy.statement.AddCommunity;
import org.batfish.datamodel.routing_policy.statement.DeleteCommunity;
import org.batfish.datamodel.routing_policy.statement.If;
import org.batfish.datamodel.routing_policy.statement.PrependAsPath;
import org.batfish.datamodel.routing_policy.statement.SetCommunity;
import org.batfish.datamodel.routing_policy.statement.SetLocalPreference;
import org.batfish.datamodel.routing_policy.statement.SetMetric;
import org.batfish.datamodel.routing_policy.statement.Statement;
import org.batfish.datamodel.routing_policy.statement.Statements;
import org.batfish.starloom.model.StarLoomEdit;

/**
 * Protocol-agnostic {@link EditApplier} and AST inspection utilities for Batfish routing policies
 * ({@link RoutingPolicy}, {@link RouteFilterList}, and {@link CommunityList}).
 */
public final class PolicyEditApplier implements EditApplier {

  private static final Pattern CLAUSE_SEQ_PATTERN = Pattern.compile("~(\\d+)~$");
  private static final Pattern TRAIL_INT_PATTERN = Pattern.compile("(\\d+)$");

  /** Parsed view of one route-map clause inside a Batfish {@link RoutingPolicy} If-chain. */
  public static final class ClauseView {
    public final int seq;
    @Nonnull public final If ifStmt;
    @Nonnull public final LineAction action;
    @Nonnull public final List<String> prefixLists;
    @Nonnull public final List<String> communityLists;
    @Nonnull public final List<String> asPathLists;
    @Nonnull public final List<AsPathSetExpr> asPathExprs;
    @Nonnull public final List<Long> prependAsns;
    @Nullable public final Long localPref;
    @Nullable public final Long med;
    @Nonnull public final List<String> setCommunities;
    @Nonnull public final List<String> addCommunities;
    @Nonnull public final List<String> deleteCommunities;
    @Nonnull public final List<String> deleteCommunityLists;
    public final boolean deleteAllCommunities;

    ClauseView(
        int seq,
        If ifStmt,
        LineAction action,
        List<String> prefixLists,
        List<String> communityLists,
        List<String> asPathLists,
        List<AsPathSetExpr> asPathExprs,
        List<Long> prependAsns,
        @Nullable Long localPref,
        @Nullable Long med,
        List<String> setCommunities,
        List<String> addCommunities,
        List<String> deleteCommunities,
        List<String> deleteCommunityLists,
        boolean deleteAllCommunities) {
      this.seq = seq;
      this.ifStmt = ifStmt;
      this.action = action;
      this.prefixLists = ImmutableList.copyOf(prefixLists);
      this.communityLists = ImmutableList.copyOf(communityLists);
      this.asPathLists = ImmutableList.copyOf(asPathLists);
      this.asPathExprs = ImmutableList.copyOf(asPathExprs);
      this.prependAsns = ImmutableList.copyOf(prependAsns);
      this.localPref = localPref;
      this.med = med;
      this.setCommunities = ImmutableList.copyOf(setCommunities);
      this.addCommunities = ImmutableList.copyOf(addCommunities);
      this.deleteCommunities = ImmutableList.copyOf(deleteCommunities);
      this.deleteCommunityLists = ImmutableList.copyOf(deleteCommunityLists);
      this.deleteAllCommunities = deleteAllCommunities;
    }

    public boolean isCatchAll() {
      return prefixLists.isEmpty()
          && communityLists.isEmpty()
          && asPathLists.isEmpty()
          && asPathExprs.isEmpty();
    }
  }

  @Override
  @Nonnull
  public StarLoomEdit.Domain getDomain() {
    return StarLoomEdit.Domain.POLICY;
  }

  @Override
  public boolean supports(@Nonnull StarLoomEdit.Kind kind) {
    return kind.getDomain() == StarLoomEdit.Domain.POLICY;
  }

  @Override
  public void apply(
      @Nonnull SortedMap<String, Configuration> configs,
      @Nonnull Topology layer3Topology,
      @Nonnull StarLoomEdit edit) {
    Configuration config = configs.get(edit.getDevice());
    checkArgument(config != null, "Unknown device: %s", edit.getDevice());
    Map<String, String> p = edit.getParams();

    switch (edit.getKind()) {
      case CREATE_PREFIX_LIST:
        applyCreatePrefixList(
            config,
            edit.getTargetObject(),
            parseLineAction(p.get("action"), LineAction.PERMIT),
            parseStringList(p.get("prefixes")));
        break;
      case CREATE_COMMUNITY_LIST:
        applyCreateCommunityList(
            config,
            edit.getTargetObject(),
            parseLineAction(p.get("action"), LineAction.PERMIT),
            parseStringList(p.get("communities")));
        break;
      case CREATE_ROUTE_MAP:
        applyCreateRouteMap(config, edit.getTargetObject());
        break;
      case ADD_PREFIX_LIST_ENTRY:
        applyAddPrefixListEntry(
            config,
            edit.getTargetObject(),
            parseLineAction(p.get("action"), LineAction.PERMIT),
            Prefix.parse(p.get("prefix")),
            parseNullableInt(p.get("ge")),
            parseNullableInt(p.get("le")));
        break;
      case ADD_COMMUNITY_LIST_ENTRY:
        applyAddCommunityListEntry(
            config,
            edit.getTargetObject(),
            parseLineAction(p.get("action"), LineAction.PERMIT),
            parseCommunities(p.get("communities")));
        break;
      case ADD_RM_CLAUSE:
        applyAddRmClause(
            config,
            edit.getTargetObject(),
            Integer.parseInt(p.get("seq")),
            LineAction.valueOf(p.get("action")),
            parseStringList(p.get("matchPrefixLists")),
            parseStringList(p.get("matchCommunityLists")),
            parseStringList(p.get("matchAsPathLists")));
        break;
      case DELETE_RM_CLAUSE:
        applyDeleteRmClause(config, edit.getTargetObject(), Integer.parseInt(p.get("seq")));
        break;
      case FLIP_RM_CLAUSE:
        applyFlipRmClause(config, edit.getTargetObject(), Integer.parseInt(p.get("seq")));
        break;
      case REBIND_RM_OBJECT:
        applyRebindRmObject(
            config,
            edit.getTargetObject(),
            Integer.parseInt(p.get("seq")),
            p.getOrDefault("objectType", "prefix_list"),
            p.get("oldObject"),
            p.get("newObject"));
        break;
      case SET_RM_ATTRIBUTE:
        applySetRmAttribute(
            config,
            edit.getTargetObject(),
            Integer.parseInt(p.get("seq")),
            p.get("attribute"),
            p.get("value"));
        break;
      default:
        throw new IllegalArgumentException("Unsupported policy edit kind: " + edit.getKind());
    }
  }

  /** Unwraps a Batfish generated peer export policy to find the source route-map name, if any. */
  @Nullable
  public static String extractSourceExportRouteMap(
      Configuration config, @Nullable String exportPolicyName) {
    if (exportPolicyName == null) {
      return null;
    }
    RoutingPolicy policy = config.getRoutingPolicies().get(exportPolicyName);
    if (policy == null) {
      return null;
    }
    if (!exportPolicyName.startsWith("~")) {
      return exportPolicyName;
    }
    List<String> calls = new ArrayList<>();
    collectCallNames(policy.getStatements(), calls);
    for (String called : calls) {
      if (!called.startsWith("~") && config.getRoutingPolicies().containsKey(called)) {
        return called;
      }
    }
    return null;
  }

  private static void collectCallNames(List<Statement> stmts, List<String> out) {
    for (Statement s : stmts) {
      if (s instanceof If) {
        If ifStmt = (If) s;
        collectCallNamesFromBool(ifStmt.getGuard(), out);
        collectCallNames(ifStmt.getTrueStatements(), out);
        collectCallNames(ifStmt.getFalseStatements(), out);
      }
    }
  }

  private static void collectCallNamesFromBool(BooleanExpr expr, List<String> out) {
    if (expr instanceof CallExpr) {
      out.add(((CallExpr) expr).getCalledPolicyName());
    } else if (expr instanceof Conjunction) {
      for (BooleanExpr child : ((Conjunction) expr).getConjuncts()) {
        collectCallNamesFromBool(child, out);
      }
    } else if (expr instanceof Disjunction) {
      for (BooleanExpr child : ((Disjunction) expr).getDisjuncts()) {
        collectCallNamesFromBool(child, out);
      }
    } else if (expr instanceof Not) {
      collectCallNamesFromBool(((Not) expr).getExpr(), out);
    } else if (expr instanceof WithEnvironmentExpr) {
      collectCallNamesFromBool(((WithEnvironmentExpr) expr).getExpr(), out);
    }
  }

  /** Flattens a Batfish route-map {@link RoutingPolicy} right-nested If-chain into clauses. */
  public static List<ClauseView> extractClauses(RoutingPolicy policy) {
    List<ClauseView> clauses = new ArrayList<>();
    List<Statement> current = policy.getStatements();
    int fallbackSeq = 10;
    while (current != null && !current.isEmpty()) {
      If ifStmt = findFirstIf(current);
      if (ifStmt == null) {
        if (hasExplicitClauseTerminal(current)) {
          int seq = parseSeqFromStatements(current, fallbackSeq);
          If synthetic =
              new If(
                  "~" + seq + "~",
                  BooleanExprs.TRUE,
                  new ArrayList<>(current),
                  new ArrayList<>(
                      Collections.singletonList(
                          Statements.ReturnLocalDefaultAction.toStaticStatement())));
          LineAction action = inferClauseAction(synthetic.getTrueStatements());
          List<Long> prepends = extractPrependAsns(synthetic.getTrueStatements());
          Long localPref = extractLocalPref(synthetic.getTrueStatements());
          Long med = extractMed(synthetic.getTrueStatements());
          List<String> setComms = extractCommunities(synthetic.getTrueStatements(), "set");
          List<String> addComms = extractCommunities(synthetic.getTrueStatements(), "add");
          List<String> delComms = extractCommunities(synthetic.getTrueStatements(), "delete");
          List<String> delCommLists = extractDeleteCommunityLists(synthetic.getTrueStatements());
          boolean delAllComms = hasDeleteAllCommunities(synthetic.getTrueStatements());
          clauses.add(
              new ClauseView(
                  seq,
                  synthetic,
                  action,
                  Collections.emptyList(),
                  Collections.emptyList(),
                  Collections.emptyList(),
                  Collections.emptyList(),
                  prepends,
                  localPref,
                  med,
                  setComms,
                  addComms,
                  delComms,
                  delCommLists,
                  delAllComms));
        }
        break;
      }
      int seq = parseSeqFromComment(ifStmt.getComment(), fallbackSeq);
      fallbackSeq = seq + 10;
      LineAction action = inferClauseAction(ifStmt.getTrueStatements());
      List<String> pls = new ArrayList<>();
      List<String> cls = new ArrayList<>();
      List<String> apls = new ArrayList<>();
      List<AsPathSetExpr> apExprs = new ArrayList<>();
      extractMatchObjects(ifStmt.getGuard(), pls, cls, apls, apExprs);
      List<Long> prepends = extractPrependAsns(ifStmt.getTrueStatements());
      Long localPref = extractLocalPref(ifStmt.getTrueStatements());
      Long med = extractMed(ifStmt.getTrueStatements());
      List<String> setComms = extractCommunities(ifStmt.getTrueStatements(), "set");
      List<String> addComms = extractCommunities(ifStmt.getTrueStatements(), "add");
      List<String> delComms = extractCommunities(ifStmt.getTrueStatements(), "delete");
      List<String> delCommLists = extractDeleteCommunityLists(ifStmt.getTrueStatements());
      boolean delAllComms = hasDeleteAllCommunities(ifStmt.getTrueStatements());
      clauses.add(
          new ClauseView(
              seq,
              ifStmt,
              action,
              pls,
              cls,
              apls,
              apExprs,
              prepends,
              localPref,
              med,
              setComms,
              addComms,
              delComms,
              delCommLists,
              delAllComms));
      current = ifStmt.getFalseStatements();
    }
    return clauses;
  }

  private static boolean hasExplicitClauseTerminal(List<Statement> stmts) {
    for (Statement s : stmts) {
      if (isExplicitReturn(s)) {
        return true;
      }
    }
    return false;
  }

  private static boolean isExplicitReturn(Statement s) {
    return s.equals(Statements.ReturnTrue.toStaticStatement())
        || s.equals(Statements.ExitAccept.toStaticStatement())
        || s.equals(Statements.ReturnFalse.toStaticStatement())
        || s.equals(Statements.ExitReject.toStaticStatement());
  }

  private static int parseSeqFromStatements(List<Statement> stmts, int fallback) {
    for (Statement s : stmts) {
      int parsed = parseSeqFromComment(s.getComment(), -1);
      if (parsed >= 0) {
        return parsed;
      }
    }
    return fallback;
  }

  @Nullable
  private static If findFirstIf(List<Statement> stmts) {
    for (Statement s : stmts) {
      if (s instanceof If) {
        return (If) s;
      }
    }
    return null;
  }

  private static int parseSeqFromComment(@Nullable String comment, int fallback) {
    if (comment == null) {
      return fallback;
    }
    Matcher m = CLAUSE_SEQ_PATTERN.matcher(comment);
    if (m.find()) {
      return Integer.parseInt(m.group(1));
    }
    Matcher m2 = TRAIL_INT_PATTERN.matcher(comment.trim());
    if (m2.find()) {
      return Integer.parseInt(m2.group(1));
    }
    return fallback;
  }

  private static LineAction inferClauseAction(List<Statement> trueStmts) {
    for (Statement s : trueStmts) {
      if (s.equals(Statements.ReturnFalse.toStaticStatement())
          || s.equals(Statements.ExitReject.toStaticStatement())) {
        return LineAction.DENY;
      }
      if (s.equals(Statements.ReturnTrue.toStaticStatement())
          || s.equals(Statements.ExitAccept.toStaticStatement())) {
        return LineAction.PERMIT;
      }
    }
    return LineAction.PERMIT;
  }

  private static void extractMatchObjects(
      BooleanExpr expr,
      List<String> prefixLists,
      List<String> communityLists,
      List<String> asPathLists,
      List<AsPathSetExpr> asPathExprs) {
    if (expr instanceof MatchPrefixSet) {
      MatchPrefixSet mps = (MatchPrefixSet) expr;
      if (mps.getPrefixSet() instanceof NamedPrefixSet) {
        prefixLists.add(((NamedPrefixSet) mps.getPrefixSet()).getName());
      }
    } else if (expr instanceof MatchCommunitySet) {
      MatchCommunitySet mcs = (MatchCommunitySet) expr;
      if (mcs.getExpr() instanceof NamedCommunitySet) {
        communityLists.add(((NamedCommunitySet) mcs.getExpr()).getName());
      }
    } else if (expr instanceof MatchAsPath) {
      AsPathSetExpr apExpr = ((MatchAsPath) expr).getExpr();
      if (apExpr instanceof NamedAsPathSet) {
        asPathLists.add(((NamedAsPathSet) apExpr).getName());
      } else if (apExpr != null) {
        asPathExprs.add(apExpr);
      }
    } else if (expr instanceof Conjunction) {
      for (BooleanExpr c : ((Conjunction) expr).getConjuncts()) {
        extractMatchObjects(c, prefixLists, communityLists, asPathLists, asPathExprs);
      }
    } else if (expr instanceof Disjunction) {
      for (BooleanExpr d : ((Disjunction) expr).getDisjuncts()) {
        extractMatchObjects(d, prefixLists, communityLists, asPathLists, asPathExprs);
      }
    } else if (expr instanceof Not) {
      extractMatchObjects(
          ((Not) expr).getExpr(), prefixLists, communityLists, asPathLists, asPathExprs);
    }
  }

  private static List<Long> extractPrependAsns(List<Statement> stmts) {
    List<Long> asns = new ArrayList<>();
    for (Statement s : stmts) {
      if (s instanceof PrependAsPath) {
        PrependAsPath pap = (PrependAsPath) s;
        if (pap.getExpr() instanceof LiteralAsList) {
          LiteralAsList list = (LiteralAsList) pap.getExpr();
          list.getList()
              .forEach(
                  asExpr -> {
                    if (asExpr instanceof ExplicitAs) {
                      asns.add(((ExplicitAs) asExpr).getAs());
                    }
                  });
        }
      }
    }
    return asns;
  }

  @Nullable
  private static Long extractLocalPref(List<Statement> stmts) {
    for (Statement s : stmts) {
      if (s instanceof SetLocalPreference) {
        SetLocalPreference slp = (SetLocalPreference) s;
        if (slp.getLocalPreference() instanceof LiteralLong) {
          return ((LiteralLong) slp.getLocalPreference()).getValue();
        }
      }
    }
    return null;
  }

  @Nullable
  private static Long extractMed(List<Statement> stmts) {
    for (Statement s : stmts) {
      if (s instanceof SetMetric) {
        SetMetric sm = (SetMetric) s;
        if (sm.getMetric() instanceof LiteralLong) {
          return ((LiteralLong) sm.getMetric()).getValue();
        }
      }
    }
    return null;
  }

  private static List<String> extractCommunities(List<Statement> stmts, String mode) {
    List<String> out = new ArrayList<>();
    for (Statement s : stmts) {
      CommunitySetExpr expr = null;
      if ("set".equals(mode) && s instanceof SetCommunity) {
        expr = ((SetCommunity) s).getExpr();
      } else if ("add".equals(mode) && s instanceof AddCommunity) {
        expr = ((AddCommunity) s).getExpr();
      } else if ("delete".equals(mode) && s instanceof DeleteCommunity) {
        expr = ((DeleteCommunity) s).getExpr();
      }
      if (expr instanceof LiteralCommunitySet) {
        for (Community c : ((LiteralCommunitySet) expr).getCommunities()) {
          out.add(c.matchString());
        }
      } else if (expr instanceof LiteralCommunity) {
        out.add(((LiteralCommunity) expr).getCommunity().matchString());
      }
    }
    return out;
  }

  private static List<String> extractDeleteCommunityLists(List<Statement> stmts) {
    List<String> out = new ArrayList<>();
    for (Statement s : stmts) {
      if (s instanceof DeleteCommunity) {
        CommunitySetExpr expr = ((DeleteCommunity) s).getExpr();
        if (expr instanceof NamedCommunitySet) {
          out.add(((NamedCommunitySet) expr).getName());
        }
      }
    }
    return out;
  }

  private static boolean hasDeleteAllCommunities(List<Statement> stmts) {
    for (Statement s : stmts) {
      if (s.equals(Statements.DeleteAllCommunities.toStaticStatement())) {
        return true;
      }
      if (s instanceof SetCommunity
          && ((SetCommunity) s).getExpr() instanceof EmptyCommunitySetExpr) {
        return true;
      }
    }
    return false;
  }

  private static void applyCreatePrefixList(
      Configuration config, String plName, LineAction action, List<String> prefixes) {
    List<RouteFilterLine> lines = new ArrayList<>();
    for (String pStr : prefixes) {
      Prefix p = Prefix.parse(pStr);
      lines.add(
          new RouteFilterLine(
              action, IpWildcard.create(p), SubRange.singleton(p.getPrefixLength())));
    }
    config.getRouteFilterLists().put(plName, new RouteFilterList(plName, lines));
  }

  private static CommunitySetExpr buildCommunityMatchExpr(List<Community> communities) {
    checkArgument(!communities.isEmpty(), "Community list entry requires at least one community");
    return communities.size() == 1
        ? new LiteralCommunitySet(communities)
        : new LiteralCommunityConjunction(communities);
  }

  private static void applyCreateCommunityList(
      Configuration config, String clName, LineAction action, List<String> communities) {
    List<CommunityListLine> lines = new ArrayList<>();
    if (!communities.isEmpty()) {
      List<Community> parsed = new ArrayList<>();
      for (String raw : communities) {
        parsed.add(StandardCommunity.parse(raw));
      }
      lines.add(new CommunityListLine(action, buildCommunityMatchExpr(parsed)));
    }
    config.getCommunityLists().put(clName, new CommunityList(clName, lines, false));
  }

  private static void applyCreateRouteMap(Configuration config, String rmName) {
    if (config.getRoutingPolicies().containsKey(rmName)) {
      return;
    }
    RoutingPolicy policy =
        RoutingPolicy.builder()
            .setName(rmName)
            .setOwner(config)
            .setStatements(
                new ArrayList<>(
                    Collections.singletonList(
                        Statements.ReturnLocalDefaultAction.toStaticStatement())))
            .build();
    config.getRoutingPolicies().put(rmName, policy);
  }

  private static void applyAddPrefixListEntry(
      Configuration config,
      String plName,
      LineAction action,
      Prefix prefix,
      @Nullable Integer ge,
      @Nullable Integer le) {
    RouteFilterList existing = config.getRouteFilterLists().get(plName);
    List<RouteFilterLine> lines =
        existing == null ? new ArrayList<>() : new ArrayList<>(existing.getLines());
    int minLen = ge != null ? ge : prefix.getPrefixLength();
    int maxLen = le != null ? le : (ge != null ? Prefix.MAX_PREFIX_LENGTH : minLen);
    checkArgument(
        minLen >= prefix.getPrefixLength()
            && maxLen >= minLen
            && maxLen <= Prefix.MAX_PREFIX_LENGTH,
        "Invalid prefix-list length range [%s, %s] for %s",
        minLen,
        maxLen,
        prefix);
    lines.add(new RouteFilterLine(action, IpWildcard.create(prefix), new SubRange(minLen, maxLen)));
    config.getRouteFilterLists().put(plName, new RouteFilterList(plName, lines));
  }

  private static void applyAddCommunityListEntry(
      Configuration config, String clName, LineAction action, List<Community> communities) {
    CommunityList existing = config.getCommunityLists().get(clName);
    boolean invertMatch = existing != null && existing.getInvertMatch();
    List<CommunityListLine> lines =
        existing == null ? new ArrayList<>() : new ArrayList<>(existing.getLines());
    lines.add(new CommunityListLine(action, buildCommunityMatchExpr(communities)));
    config.getCommunityLists().put(clName, new CommunityList(clName, lines, invertMatch));
  }

  private static void applyAddRmClause(
      Configuration config,
      String rmName,
      int seq,
      LineAction action,
      List<String> matchPrefixLists,
      List<String> matchCommunityLists,
      List<String> matchAsPathLists) {
    RoutingPolicy policy = requirePolicy(config, rmName);
    List<ClauseView> clauses = extractClauses(policy);

    List<BooleanExpr> conjuncts = new ArrayList<>();
    if (!matchPrefixLists.isEmpty()) {
      List<BooleanExpr> plDisj = new ArrayList<>();
      for (String pl : matchPrefixLists) {
        plDisj.add(new MatchPrefixSet(DestinationNetwork.instance(), new NamedPrefixSet(pl)));
      }
      conjuncts.add(plDisj.size() == 1 ? plDisj.get(0) : new Disjunction(plDisj));
    }
    if (!matchCommunityLists.isEmpty()) {
      List<BooleanExpr> clDisj = new ArrayList<>();
      for (String cl : matchCommunityLists) {
        clDisj.add(new MatchCommunitySet(new NamedCommunitySet(cl)));
      }
      conjuncts.add(clDisj.size() == 1 ? clDisj.get(0) : new Disjunction(clDisj));
    }
    if (!matchAsPathLists.isEmpty()) {
      List<BooleanExpr> aplDisj = new ArrayList<>();
      for (String apl : matchAsPathLists) {
        aplDisj.add(new MatchAsPath(new NamedAsPathSet(apl)));
      }
      conjuncts.add(aplDisj.size() == 1 ? aplDisj.get(0) : new Disjunction(aplDisj));
    }
    BooleanExpr guard;
    if (conjuncts.isEmpty()) {
      guard = BooleanExprs.TRUE;
    } else if (conjuncts.size() == 1) {
      guard = conjuncts.get(0);
    } else {
      guard = new Conjunction(conjuncts);
    }

    List<Statement> trueStmts = new ArrayList<>();
    trueStmts.add(
        action == LineAction.PERMIT
            ? Statements.ReturnTrue.toStaticStatement()
            : Statements.ReturnFalse.toStaticStatement());
    If newClause = new If("~" + seq + "~", guard, trueStmts, new ArrayList<>());

    List<If> ordered = new ArrayList<>();
    List<Integer> seqs = new ArrayList<>();
    for (ClauseView cv : clauses) {
      if (cv.seq != seq) {
        ordered.add(cv.ifStmt);
        seqs.add(cv.seq);
      }
    }
    ordered.add(newClause);
    seqs.add(seq);

    List<Integer> idx = new ArrayList<>();
    for (int i = 0; i < ordered.size(); i++) {
      idx.add(i);
    }
    idx.sort(Comparator.comparingInt(seqs::get));
    List<If> sortedClauses = new ArrayList<>();
    for (int i : idx) {
      sortedClauses.add(ordered.get(i));
    }
    rebuildIfChain(policy, sortedClauses);
  }

  private static void applyDeleteRmClause(Configuration config, String rmName, int seq) {
    RoutingPolicy policy = requirePolicy(config, rmName);
    List<ClauseView> clauses = extractClauses(policy);
    List<If> remaining = new ArrayList<>();
    for (ClauseView cv : clauses) {
      if (cv.seq != seq) {
        remaining.add(cv.ifStmt);
      }
    }
    rebuildIfChain(policy, remaining);
  }

  private static void applyFlipRmClause(Configuration config, String rmName, int seq) {
    RoutingPolicy policy = requirePolicy(config, rmName);
    List<ClauseView> clauses = extractClauses(policy);
    ClauseView target = requireClause(clauses, rmName, seq);
    List<Statement> updated = new ArrayList<>();
    boolean replaced = false;
    for (Statement s : target.ifStmt.getTrueStatements()) {
      if (s.equals(Statements.ReturnTrue.toStaticStatement())
          || s.equals(Statements.ExitAccept.toStaticStatement())) {
        updated.add(Statements.ReturnFalse.toStaticStatement());
        replaced = true;
      } else if (s.equals(Statements.ReturnFalse.toStaticStatement())
          || s.equals(Statements.ExitReject.toStaticStatement())) {
        updated.add(Statements.ReturnTrue.toStaticStatement());
        replaced = true;
      } else {
        updated.add(s);
      }
    }
    if (!replaced) {
      updated.add(
          target.action == LineAction.PERMIT
              ? Statements.ReturnFalse.toStaticStatement()
              : Statements.ReturnTrue.toStaticStatement());
    }
    target.ifStmt.setTrueStatements(updated);
    persistClauses(policy, clauses);
  }

  private static void applyRebindRmObject(
      Configuration config,
      String rmName,
      int seq,
      String objectType,
      String oldObject,
      String newObject) {
    RoutingPolicy policy = requirePolicy(config, rmName);
    List<ClauseView> clauses = extractClauses(policy);
    ClauseView target = requireClause(clauses, rmName, seq);
    String normType = objectType.toLowerCase(Locale.ROOT);
    if ("prefix_list".equals(normType)) {
      target.ifStmt.setGuard(replaceNamedPrefixSet(target.ifStmt.getGuard(), oldObject, newObject));
    } else if ("community_list".equals(normType)) {
      target.ifStmt.setGuard(
          replaceNamedCommunitySet(target.ifStmt.getGuard(), oldObject, newObject));
    } else if ("as_path_list".equals(normType) || "aspathlist".equals(normType)) {
      target.ifStmt.setGuard(replaceNamedAsPathSet(target.ifStmt.getGuard(), oldObject, newObject));
    } else {
      throw new IllegalArgumentException("Unsupported rebind objectType: " + objectType);
    }
    persistClauses(policy, clauses);
  }

  private static void applySetRmAttribute(
      Configuration config, String rmName, int seq, String attribute, @Nullable String value) {
    RoutingPolicy policy = requirePolicy(config, rmName);
    List<ClauseView> clauses = extractClauses(policy);
    ClauseView target = requireClause(clauses, rmName, seq);
    checkArgument(attribute != null && !attribute.isEmpty(), "attribute must be specified");
    String norm = attribute.toLowerCase(Locale.ROOT);
    switch (norm) {
      case "aspathprepend":
      case "as_path_prepend":
      case "prepend":
        replaceClauseStatement(
            target.ifStmt, PrependAsPath.class, buildPrependStatement(parseLongList(value)));
        break;
      case "localpref":
      case "local_pref":
        replaceClauseStatement(
            target.ifStmt,
            SetLocalPreference.class,
            isBlank(value)
                ? null
                : new SetLocalPreference(new LiteralLong(Long.parseLong(value.trim()))));
        break;
      case "med":
      case "metric":
        replaceClauseStatement(
            target.ifStmt,
            SetMetric.class,
            isBlank(value) ? null : new SetMetric(new LiteralLong(Long.parseLong(value.trim()))));
        break;
      case "setcommunity":
      case "set_community":
        replaceClauseStatement(
            target.ifStmt,
            SetCommunity.class,
            isBlank(value)
                ? null
                : new SetCommunity(new LiteralCommunitySet(parseCommunities(value))));
        break;
      case "addcommunity":
      case "add_community":
        replaceClauseStatement(
            target.ifStmt,
            AddCommunity.class,
            isBlank(value)
                ? null
                : new AddCommunity(new LiteralCommunitySet(parseCommunities(value))));
        break;
      case "deletecommunity":
      case "delete_community":
        replaceClauseStatement(
            target.ifStmt,
            DeleteCommunity.class,
            isBlank(value)
                ? null
                : new DeleteCommunity(new LiteralCommunitySet(parseCommunities(value))));
        break;
      case "deletecommunitylist":
      case "delete_community_list":
        replaceNamedDeleteCommunities(target.ifStmt, parseStringList(value));
        break;
      case "deleteallcommunities":
      case "delete_all_communities":
        replaceDeleteAllCommunities(
            target.ifStmt, "true".equalsIgnoreCase(value == null ? "" : value.trim()));
        break;
      default:
        throw new IllegalArgumentException("Unsupported route-map attribute: " + attribute);
    }
    persistClauses(policy, clauses);
  }

  private static void persistClauses(RoutingPolicy policy, List<ClauseView> clauses) {
    List<If> ordered = new ArrayList<>(clauses.size());
    for (ClauseView cv : clauses) {
      ordered.add(cv.ifStmt);
    }
    rebuildIfChain(policy, ordered);
  }

  @Nullable
  private static Statement buildPrependStatement(List<Long> asns) {
    if (asns.isEmpty()) {
      return null;
    }
    List<org.batfish.datamodel.routing_policy.expr.AsExpr> exprs = new ArrayList<>();
    for (Long asn : asns) {
      exprs.add(new ExplicitAs(asn));
    }
    return new PrependAsPath(new LiteralAsList(exprs));
  }

  private static void replaceClauseStatement(
      If clause, Class<? extends Statement> stmtClass, @Nullable Statement replacement) {
    List<Statement> updated = new ArrayList<>();
    int firstMatchIdx = -1;
    for (Statement s : clause.getTrueStatements()) {
      if (stmtClass.isInstance(s)) {
        if (firstMatchIdx < 0) {
          firstMatchIdx = updated.size();
        }
      } else {
        updated.add(s);
      }
    }
    if (replacement != null) {
      if (firstMatchIdx >= 0) {
        updated.add(firstMatchIdx, replacement);
      } else if (replacement instanceof SetCommunity) {
        updated.add(0, replacement);
      } else {
        int insertAt = updated.size();
        for (int i = 0; i < updated.size(); i++) {
          if (isExplicitReturn(updated.get(i))) {
            insertAt = i;
            break;
          }
        }
        updated.add(insertAt, replacement);
      }
    }
    clause.setTrueStatements(updated);
  }

  private static void replaceNamedDeleteCommunities(If clause, List<String> listNames) {
    List<Statement> updated = new ArrayList<>();
    for (Statement s : clause.getTrueStatements()) {
      if (s instanceof DeleteCommunity
          && ((DeleteCommunity) s).getExpr() instanceof NamedCommunitySet) {
        continue;
      }
      updated.add(s);
    }
    if (!listNames.isEmpty()) {
      int insertAt = updated.size();
      for (int i = 0; i < updated.size(); i++) {
        if (isExplicitReturn(updated.get(i))) {
          insertAt = i;
          break;
        }
      }
      for (int i = listNames.size() - 1; i >= 0; i--) {
        updated.add(insertAt, new DeleteCommunity(new NamedCommunitySet(listNames.get(i))));
      }
    }
    clause.setTrueStatements(updated);
  }

  private static void replaceDeleteAllCommunities(If clause, boolean enabled) {
    List<Statement> updated = new ArrayList<>();
    for (Statement s : clause.getTrueStatements()) {
      if (s.equals(Statements.DeleteAllCommunities.toStaticStatement())) {
        continue;
      }
      updated.add(s);
    }
    if (enabled) {
      updated.add(0, Statements.DeleteAllCommunities.toStaticStatement());
    }
    clause.setTrueStatements(updated);
  }

  private static void rebuildIfChain(RoutingPolicy policy, List<If> orderedClauses) {
    if (orderedClauses.isEmpty()) {
      policy.setStatements(
          new ArrayList<>(
              Collections.singletonList(Statements.ReturnLocalDefaultAction.toStaticStatement())));
      return;
    }
    for (int i = 0; i < orderedClauses.size(); i++) {
      If cur = orderedClauses.get(i);
      if (i + 1 < orderedClauses.size()) {
        cur.setFalseStatements(
            new ArrayList<>(Collections.singletonList(orderedClauses.get(i + 1))));
      } else {
        cur.setFalseStatements(
            new ArrayList<>(
                Collections.singletonList(
                    Statements.ReturnLocalDefaultAction.toStaticStatement())));
      }
    }
    policy.setStatements(new ArrayList<>(Collections.singletonList(orderedClauses.get(0))));
  }

  private static BooleanExpr replaceNamedAsPathSet(BooleanExpr expr, String oldApl, String newApl) {
    if (expr instanceof MatchAsPath) {
      MatchAsPath map = (MatchAsPath) expr;
      if (map.getExpr() instanceof NamedAsPathSet
          && oldApl.equals(((NamedAsPathSet) map.getExpr()).getName())) {
        return new MatchAsPath(new NamedAsPathSet(newApl));
      }
      return expr;
    }
    if (expr instanceof Conjunction) {
      List<BooleanExpr> children = new ArrayList<>();
      for (BooleanExpr c : ((Conjunction) expr).getConjuncts()) {
        children.add(replaceNamedAsPathSet(c, oldApl, newApl));
      }
      return new Conjunction(children);
    }
    if (expr instanceof Disjunction) {
      List<BooleanExpr> children = new ArrayList<>();
      for (BooleanExpr d : ((Disjunction) expr).getDisjuncts()) {
        children.add(replaceNamedAsPathSet(d, oldApl, newApl));
      }
      return new Disjunction(children);
    }
    if (expr instanceof Not) {
      return new Not(replaceNamedAsPathSet(((Not) expr).getExpr(), oldApl, newApl));
    }
    return expr;
  }

  private static BooleanExpr replaceNamedPrefixSet(BooleanExpr expr, String oldPl, String newPl) {
    if (expr instanceof MatchPrefixSet) {
      MatchPrefixSet mps = (MatchPrefixSet) expr;
      if (mps.getPrefixSet() instanceof NamedPrefixSet
          && oldPl.equals(((NamedPrefixSet) mps.getPrefixSet()).getName())) {
        return new MatchPrefixSet(mps.getPrefix(), new NamedPrefixSet(newPl));
      }
      return expr;
    }
    if (expr instanceof Conjunction) {
      List<BooleanExpr> children = new ArrayList<>();
      for (BooleanExpr c : ((Conjunction) expr).getConjuncts()) {
        children.add(replaceNamedPrefixSet(c, oldPl, newPl));
      }
      return new Conjunction(children);
    }
    if (expr instanceof Disjunction) {
      List<BooleanExpr> children = new ArrayList<>();
      for (BooleanExpr d : ((Disjunction) expr).getDisjuncts()) {
        children.add(replaceNamedPrefixSet(d, oldPl, newPl));
      }
      return new Disjunction(children);
    }
    if (expr instanceof Not) {
      return new Not(replaceNamedPrefixSet(((Not) expr).getExpr(), oldPl, newPl));
    }
    return expr;
  }

  private static BooleanExpr replaceNamedCommunitySet(
      BooleanExpr expr, String oldCl, String newCl) {
    if (expr instanceof MatchCommunitySet) {
      MatchCommunitySet mcs = (MatchCommunitySet) expr;
      if (mcs.getExpr() instanceof NamedCommunitySet
          && oldCl.equals(((NamedCommunitySet) mcs.getExpr()).getName())) {
        return new MatchCommunitySet(new NamedCommunitySet(newCl));
      }
      return expr;
    }
    if (expr instanceof Conjunction) {
      List<BooleanExpr> children = new ArrayList<>();
      for (BooleanExpr c : ((Conjunction) expr).getConjuncts()) {
        children.add(replaceNamedCommunitySet(c, oldCl, newCl));
      }
      return new Conjunction(children);
    }
    if (expr instanceof Disjunction) {
      List<BooleanExpr> children = new ArrayList<>();
      for (BooleanExpr d : ((Disjunction) expr).getDisjuncts()) {
        children.add(replaceNamedCommunitySet(d, oldCl, newCl));
      }
      return new Disjunction(children);
    }
    if (expr instanceof Not) {
      return new Not(replaceNamedCommunitySet(((Not) expr).getExpr(), oldCl, newCl));
    }
    return expr;
  }

  private static RoutingPolicy requirePolicy(Configuration config, String rmName) {
    RoutingPolicy policy = config.getRoutingPolicies().get(rmName);
    checkArgument(policy != null, "RoutingPolicy %s not found on %s", rmName, config.getHostname());
    return policy;
  }

  private static ClauseView requireClause(List<ClauseView> clauses, String rmName, int seq) {
    for (ClauseView cv : clauses) {
      if (cv.seq == seq) {
        return cv;
      }
    }
    throw new IllegalArgumentException("Clause seq " + seq + " not found in " + rmName);
  }

  private static boolean isBlank(@Nullable String raw) {
    return raw == null || raw.trim().isEmpty();
  }

  @Nullable
  private static Integer parseNullableInt(@Nullable String raw) {
    return isBlank(raw) ? null : Integer.parseInt(raw.trim());
  }

  private static LineAction parseLineAction(@Nullable String raw, LineAction fallback) {
    return isBlank(raw) ? fallback : LineAction.valueOf(raw.trim().toUpperCase(Locale.ROOT));
  }

  private static List<Long> parseLongList(@Nullable String raw) {
    if (isBlank(raw)) {
      return Collections.emptyList();
    }
    List<Long> out = new ArrayList<>();
    for (String tok : raw.trim().split("[,\\s]+")) {
      if (!tok.isEmpty()) {
        out.add(Long.parseLong(tok));
      }
    }
    return out;
  }

  private static List<String> parseStringList(@Nullable String raw) {
    if (isBlank(raw)) {
      return Collections.emptyList();
    }
    List<String> out = new ArrayList<>();
    for (String tok : raw.trim().split(",")) {
      String t = tok.trim();
      if (!t.isEmpty()) {
        out.add(t);
      }
    }
    return out;
  }

  private static List<Community> parseCommunities(@Nullable String raw) {
    List<Community> out = new ArrayList<>();
    for (String tok : parseStringList(raw)) {
      out.add(StandardCommunity.parse(tok));
    }
    return out;
  }
}
