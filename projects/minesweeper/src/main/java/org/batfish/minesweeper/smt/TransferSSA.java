package org.batfish.minesweeper.smt;

import static org.batfish.minesweeper.CommunityVarCollector.collectCommunityVars;
import static org.batfish.minesweeper.bdd.CommunityVarConverter.toCommunityVar;

import com.google.common.collect.ImmutableMap;
import com.google.common.collect.Iterables;
import com.microsoft.z3.ArithExpr;
import com.microsoft.z3.BitVecExpr;
import com.microsoft.z3.BoolExpr;
import com.microsoft.z3.Expr;
import java.util.ArrayList;
import java.util.Collections;
import java.util.HashMap;
import java.util.HashSet;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.regex.Pattern;
import java.util.stream.Collectors;
import org.batfish.common.BatfishException;
import org.batfish.datamodel.*;
import org.batfish.datamodel.BgpActivePeerConfig;
import org.batfish.datamodel.Ip;
import org.batfish.datamodel.bgp.AddressFamilyCapabilities;
import org.batfish.datamodel.bgp.community.ExtendedCommunity;
import org.batfish.datamodel.bgp.community.StandardCommunity;
import org.batfish.datamodel.ospf.OspfMetricType;
import org.batfish.datamodel.routing_policy.RoutingPolicy;
import org.batfish.datamodel.routing_policy.communities.MatchCommunities;
import org.batfish.datamodel.routing_policy.communities.SetCommunities;
import org.batfish.datamodel.routing_policy.expr.AsExpr;
import org.batfish.datamodel.routing_policy.expr.AsPathListExpr;
import org.batfish.datamodel.routing_policy.expr.BgpPeerAddressNextHop;
import org.batfish.datamodel.routing_policy.expr.BooleanExpr;
import org.batfish.datamodel.routing_policy.expr.BooleanExprs;
import org.batfish.datamodel.routing_policy.expr.CallExpr;
import org.batfish.datamodel.routing_policy.expr.CommunitySetExpr;
import org.batfish.datamodel.routing_policy.expr.Conjunction;
import org.batfish.datamodel.routing_policy.expr.ConjunctionChain;
import org.batfish.datamodel.routing_policy.expr.DecrementLocalPreference;
import org.batfish.datamodel.routing_policy.expr.DecrementMetric;
import org.batfish.datamodel.routing_policy.expr.Disjunction;
import org.batfish.datamodel.routing_policy.expr.ExplicitAs;
import org.batfish.datamodel.routing_policy.expr.ExplicitPrefixSet;
import org.batfish.datamodel.routing_policy.expr.FirstMatchChain;
import org.batfish.datamodel.routing_policy.expr.IncrementLocalPreference;
import org.batfish.datamodel.routing_policy.expr.IncrementMetric;
import org.batfish.datamodel.routing_policy.expr.IntExpr;
import org.batfish.datamodel.routing_policy.expr.IpNextHop;
import org.batfish.datamodel.routing_policy.expr.LiteralAsList;
import org.batfish.datamodel.routing_policy.expr.LiteralCommunity;
import org.batfish.datamodel.routing_policy.expr.LiteralInt;
import org.batfish.datamodel.routing_policy.expr.LiteralLong;
import org.batfish.datamodel.routing_policy.expr.LocalAs;
import org.batfish.datamodel.routing_policy.expr.LongExpr;
import org.batfish.datamodel.routing_policy.expr.MatchAsPath;
import org.batfish.datamodel.routing_policy.expr.MatchCommunitySet;
import org.batfish.datamodel.routing_policy.expr.MatchIpv4;
import org.batfish.datamodel.routing_policy.expr.MatchIpv6;
import org.batfish.datamodel.routing_policy.expr.MatchPrefix6Set;
import org.batfish.datamodel.routing_policy.expr.MatchPrefixSet;
import org.batfish.datamodel.routing_policy.expr.MatchProtocol;
import org.batfish.datamodel.routing_policy.expr.MultipliedAs;
import org.batfish.datamodel.routing_policy.expr.NamedCommunitySet;
import org.batfish.datamodel.routing_policy.expr.NamedPrefixSet;
import org.batfish.datamodel.routing_policy.expr.NextHopExpr;
import org.batfish.datamodel.routing_policy.expr.Not;
import org.batfish.datamodel.routing_policy.expr.PrefixSetExpr;
import org.batfish.datamodel.routing_policy.expr.RemoteAs;
import org.batfish.datamodel.routing_policy.expr.SelfNextHop;
import org.batfish.datamodel.routing_policy.expr.UnchangedNextHop;
import org.batfish.datamodel.routing_policy.expr.WithEnvironmentExpr;
import org.batfish.datamodel.routing_policy.statement.AddCommunity;
import org.batfish.datamodel.routing_policy.statement.DeleteCommunity;
import org.batfish.datamodel.routing_policy.statement.If;
import org.batfish.datamodel.routing_policy.statement.PrependAsPath;
import org.batfish.datamodel.routing_policy.statement.SetCommunity;
import org.batfish.datamodel.routing_policy.statement.SetDefaultPolicy;
import org.batfish.datamodel.routing_policy.statement.SetLocalPreference;
import org.batfish.datamodel.routing_policy.statement.SetMetric;
import org.batfish.datamodel.routing_policy.statement.SetNextHop;
import org.batfish.datamodel.routing_policy.statement.SetOrigin;
import org.batfish.datamodel.routing_policy.statement.SetOspfMetricType;
import org.batfish.datamodel.routing_policy.statement.Statement;
import org.batfish.datamodel.routing_policy.statement.Statements.StaticStatement;
import org.batfish.minesweeper.CommunityVar;
import org.batfish.minesweeper.CommunityVar.Type;
import org.batfish.minesweeper.GraphEdge;
import org.batfish.minesweeper.OspfType;
import org.batfish.minesweeper.Protocol;
import org.batfish.minesweeper.TransferParam;
import org.batfish.minesweeper.TransferResult;
import org.batfish.minesweeper.collections.PList;
import org.batfish.minesweeper.utils.MsPair;

/**
 * Class that computes a symbolic transfer function between two symbolic control plane records. The
 * transfer function is used to encode both import and export filters.
 *
 * <p>Batfish represents the AST much like vendors where there is a simple imperative language for
 * matching fields and making modifications to fields. Since this is not a good fit for a
 * declarative symbolic encoding of the network, we convert this stateful representation into a
 * stateless representation.
 *
 * <p>The TransferSSA class makes policies stateless by converting the vendor-independent format to
 * a Static Single Assignment (SSA) form where all updates are reflected in new variables. Rather
 * than create a full control flow graph (CFG) as is typically done in SSA, we use a simple
 * conversion based on adding join points for every variable modified in an if statement.
 *
 * <p>The joint point defined as the [phi] function from SSA merges variables that may differ across
 * different branches of an if statement. For example, if there is the following filter:
 *
 * <p>if match(c1) then add community c2 else prepend path 2
 *
 * <p>Then this function will introduce a new variable at the end of the if statement that updates
 * the value of each variable modified based on the branch taken. For example:
 *
 * <p>c2' = (c1 ? true : c2) metric' = (c1 ? metric : metric + 2)
 RoutingPolicy.java *
 * <p>To model the return value of functions, we introduce three new variables: [fallthrough],
 * [returnValue] and [returnAssigned]. For example, if we have the following AST function in
 * Batfish:
 *
 * <p>function foo() if match(c1) then reject accept
 *
 * <p>This is modeled by introducing [returnValue] - the value that the function returns, and the
 * [returnAssigned] variable - whether a return or fallthrough statement has been hit so far in the
 * control flow.
 *
 * <p>Naturally, this kind of encoding can grow quite large since we introduce a large number of
 * extra variables. To make formula much simpler, we use a term size heuristic to inline variable
 * equalities when the inlined term will not be too large. Thus, additional variables are still
 * introduced, but only to keep the encoding compact. The 'simplify' and 'propagate-values' tactics
 * for z3 will further improve the encoding by removing any unnecessary variables. In this example,
 * the encoding will be simplified to [returnValue''' = not c1], which removes all intermediate
 * variables
 *
 * @author Ryan Beckett
 */
class TransferSSA {

  private static final int INLINE_NODE_BUDGET = 64;

  private static int id = 0;

  private EncoderSlice _enc;

  private Configuration _conf;

  private SymbolicRouteBV _current;

  private SymbolicRouteBV _other;

  private Protocol _proto;

  private List<Statement> _statements;

  private Interface _iface;

  private GraphEdge _graphEdge;

  private Map<Prefix, Boolean> _aggregates;

  private boolean _isExport;

  private ImmutableMap<CommunityVar, Integer> _commsIndex;

  TransferSSA(
      EncoderSlice encoderSlice,
      Configuration conf,
      SymbolicRouteBV other,
      SymbolicRouteBV current,
      Protocol proto,
      List<Statement> statements,
      GraphEdge ge,
      boolean isExport,
      ImmutableMap<CommunityVar, Integer> commsIndex) {
    _enc = encoderSlice;
    _conf = conf;
    _current = current;
    _other = other;
    _proto = proto;
    _statements = statements;
    _graphEdge = ge;
    _iface = ge.getStart();
    _isExport = isExport;
    _aggregates = null;
    _commsIndex = commsIndex;
  }

  /*
   * Returns and increments a unique id for adding additional SSA variables
   */
  private static int generateId() {
    int result = TransferSSA.id;
    TransferSSA.id = result + 1;
    return result;
  }

  /*
   * Determines whether to model each aggregate route as
   * suppressing a more specific, or including the more specific
   */
  private Map<Prefix, Boolean> aggregateRoutes() {
    Map<Prefix, Boolean> acc = new HashMap<>();
    String name = _conf.getHostname();
    List<GeneratedRoute> aggregates = _enc.getOptimizations().getRelevantAggregates().get(name);
    Set<Prefix> suppressed = _enc.getOptimizations().getSuppressedAggregates().get(name);
    for (GeneratedRoute gr : aggregates) {
      Prefix p = gr.getNetwork();
      acc.put(p, suppressed.contains(p));
    }
    return acc;
  }

  /*
   * Converts a route filter list to a boolean expression.
   */
  private BoolExpr matchFilterList(RouteFilterList x, SymbolicRouteBV other) {
    BoolExpr acc = _enc.mkFalse();

    List<RouteFilterLine> lines = new ArrayList<>(x.getLines());
    Collections.reverse(lines);

    // both or neither enable SMT variable
    boolean allEnableSmtVariable =
        Iterables.all(lines, RouteFilterLine::getEnableSmtVariable);
    boolean noneEnableSmtVariable =
        Iterables.all(lines, r -> !r.getEnableSmtVariable());
    if (!(allEnableSmtVariable || noneEnableSmtVariable)) {
      throw new BatfishException(
          "Inconsistent enableSmtVariable flags in List<RouteFilterLine>");
    }

    for (RouteFilterLine line : lines) {
      if (!line.getIpWildcard().isPrefix()) {
        throw new BatfishException("non-prefix IpWildcards are unsupported");
      }

      if (!line.getEnableSmtVariable())  {
        Prefix p = line.getIpWildcard().toPrefix();
        SubRange r = line.getLengthRange();
        PrefixRange range = new PrefixRange(p, r);
        BoolExpr matches = _enc.isRelevantFor(other.getPrefixLength(), range);
        BoolExpr action = _enc.mkBool(line.getAction() == LineAction.PERMIT);
        acc = _enc.mkIf(matches, action, acc);
      } else {
        Prefix p = line.getIpWildcard().toPrefixWithSymbolicVariables();
        SubRange r = line.getLengthRange();
        PrefixRange range = new PrefixRange(p, r);
        BoolExpr matches = _enc.isRelevantFor(other.getPrefixLength(), range);
        BoolExpr action = line.getConfigVarAction();
        acc = _enc.mkIf(matches, action, acc);
        // NOTE: symbolic encoding for the line enable
        // BoolExpr lineEnable = line.getConfigLineEnable();
        // acc = _enc.mkIf(_enc.mkAnd(lineEnable, matches), action, acc);
      }
    }

    return acc;
  }

  /*
   * Converts a prefix set to a boolean expression.
   */
  private TransferResult<BoolExpr, BoolExpr> matchPrefixSet(
      Configuration conf, MatchPrefixSet mps, SymbolicRouteBV other) {

    PrefixSetExpr e = mps.getPrefixSet();
    ArithExpr otherLen = other.getPrefixLength();

    TransferResult<BoolExpr, BoolExpr> result = new TransferResult<>();

    // BoolExpr lineEnable = mps.getConfigLineEnable();

    if (e instanceof ExplicitPrefixSet) {
      ExplicitPrefixSet x = (ExplicitPrefixSet) e;

      Set<PrefixRange> ranges = x.getPrefixSpace().getPrefixRanges();
      if (ranges.isEmpty()) {
        return result.setReturnValue(_enc.mkTrue());
      }

      // both or neither enable SMT variable
      boolean allEnableSmtVariable =
          Iterables.all(ranges, PrefixRange::getEnableSmtVariable);
      boolean noneEnableSmtVariable =
          Iterables.all(ranges, r -> !r.getEnableSmtVariable());
      if (!(allEnableSmtVariable || noneEnableSmtVariable)) {
        throw new BatfishException(
            "Inconsistent enableSmtVariable flags in Set<PrefixRange>");
      }

      // This is a total hack to deal with the fact that
      // we keep only a single FIB entry. Since BGP exporting a network
      // depends on the existence of an IGP route, we become more precise
      // by checking for static/connected/OSPF routes specifically.
      if (ranges.size() == 1) {
        for (PrefixRange r : ranges) {
          int start = r.getLengthRange().getStart();
          int end = r.getLengthRange().getEnd();
          Prefix pfx = r.getPrefix();

          if (start == end && start == pfx.getPrefixLength()) {
            String router = _conf.getHostname();
            Set<Prefix> origin = _enc.getOriginatedNetworks().get(router, Protocol.BGP);

            if (origin != null && origin.contains(pfx)) {
              // Compute static and connected routes
              Set<Prefix> ostatic = _enc.getOriginatedNetworks().get(router, Protocol.STATIC);
              Set<Prefix> oconn = _enc.getOriginatedNetworks().get(router, Protocol.CONNECTED);
              boolean hasStatic = ostatic != null && ostatic.contains(pfx);
              boolean hasConnected = oconn != null && oconn.contains(pfx);

              ArithExpr originLength;
              if (pfx.getEnableSmtVariable()) {
                originLength = pfx.getConfigVarLength();
              } else {
                originLength = _enc.mkInt(pfx.getPrefixLength());
              }

              if (hasStatic || hasConnected) {
                BoolExpr directRoute = _enc.isRelevantFor(originLength, r);
                ArithExpr newLength = _enc.mkIf(directRoute, originLength, otherLen);
                result = result.addChangedVariable("PREFIX-LEN", newLength);
                if (!mps.getEnableSmtVariable()) {
                  return result.setReturnValue(directRoute);
                } else {
                  return result.setReturnValue(directRoute);
                  // NOTE: symbolic encoding for the line enable
                  // directRoute = _enc.mkIf(lineEnable, directRoute, _enc.mkTrue());
                  // return result.setReturnValue(directRoute);
                }
              } else {
                // Also use network statement if OSPF has a route with the correct length
                SymbolicRouteBV rec = _enc.getBestNeighborPerProtocol(router, Protocol.OSPF);
                if (rec != null) {
                  BoolExpr ospfRelevant = _enc.isRelevantFor(rec.getPrefixLength(), r);
                  ArithExpr newLength = _enc.mkIf(ospfRelevant, originLength, otherLen);
                  result = result.addChangedVariable("PREFIX-LEN", newLength);
                  if (!mps.getEnableSmtVariable()) {
                    return result.setReturnValue(ospfRelevant);
                  } else {
                    return result.setReturnValue(ospfRelevant);
                    // NOTE: symbolic encoding for the line enable
                    // ospfRelevant = _enc.mkIf(lineEnable, ospfRelevant, _enc.mkTrue());
                    // return result.setReturnValue(ospfRelevant);
                  }
                }
              }
            }
          }
        }
      }

      // Compute if the other best route is relevant for this match statement
      BoolExpr acc = _enc.mkFalse();
      for (PrefixRange range : ranges) {
        acc = _enc.mkOr(acc, _enc.isRelevantFor(otherLen, range));
      }

      if (!mps.getEnableSmtVariable()) {
        return result.setReturnValue(acc);
      } else {
        return result.setReturnValue(acc);
        // NOTE: symbolic encoding for the line enable
        // acc = _enc.mkIf(lineEnable, acc, _enc.mkTrue());
        // return result.setReturnValue(acc);
      }

    } else if (e instanceof NamedPrefixSet) {
      NamedPrefixSet x = (NamedPrefixSet) e;
      String name = x.getName();
      RouteFilterList fl = conf.getRouteFilterLists().get(name);
      if (!mps.getEnableSmtVariable()) {
        return result.setReturnValue(matchFilterList(fl, other));
      } else {
        BoolExpr bgpRelevant = matchFilterList(fl, other);
        return result.setReturnValue(bgpRelevant);
        // NOTE: symbolic encoding for the line enable
        // bgpRelevant = _enc.mkIf(lineEnable, bgpRelevant, _enc.mkTrue());
        // return result.setReturnValue(bgpRelevant);
      }

    } else {
      throw new BatfishException("TODO: match prefix set: " + e);
    }
  }

  private String regexToString(String r) {
    char first = r.charAt(0);
    int len = r.length();
    char last = r.charAt(len - 1);
    if ((first == '^') && (last == '$')) {
      return r.substring(1,len-1);
    }
    return r;
  }

  // This code is copied and adapted from the `minesweeper-ibgp-new` branch of the Batfish repository:
  // https://github.com/batfish/batfish
  private BoolExpr matchCommunity(Map<CommunityVar, BoolExpr> comms, CommunityVar c) {
    Type commType = c.getType();
    String cstring = c.getRegex().toString();
    /* Equality check between exact matches. */
    BoolExpr cbool = comms.get(c);
    if (cbool != null) {
      return cbool;
    }
    // Regexp checking, if it's a regexp try to match it with a regexp or an exact.
    Map<CommunityVar, BoolExpr> exact = new HashMap<>();
    Map<CommunityVar, BoolExpr> regex = new HashMap<>();
    Map<CommunityVar, BoolExpr> other = new HashMap<>();
    for (Map.Entry<CommunityVar, BoolExpr> e : comms.entrySet()) {
      switch (e.getKey().getType()) {
        case EXACT:
          exact.put(e.getKey(), e.getValue());
          break;
        case REGEX:
          regex.put(e.getKey(), e.getValue());
          break;
        case OTHER:
          other.put(e.getKey(), e.getValue());
          break;
      }
    }

    if (commType.equals(Type.EXACT)) {
      // No point in checking the exact list, cbool would have caught it.
      for (Map.Entry<CommunityVar, BoolExpr> e : regex.entrySet()) {
        String ostring = regexToString(e.getKey().getRegex().toString());
        if (Pattern.matches(ostring, cstring)) {
          return e.getValue();
        }
      }
      for (Map.Entry<CommunityVar, BoolExpr> e : other.entrySet()) {
        String ostring = regexToString(e.getKey().getRegex().toString());
        if (Pattern.matches(ostring, cstring)) {
          return e.getValue();
        }
      }
    } else {
      // Other checking
      for (Map.Entry<CommunityVar, BoolExpr> e : exact.entrySet()) {
        String ostring = regexToString(e.getKey().getRegex().toString());
        if (Pattern.matches(cstring, ostring)) {
          return e.getValue();
        }
      }
      for (Map.Entry<CommunityVar, BoolExpr> e : regex.entrySet()) {
        String ostring = regexToString(e.getKey().getRegex().toString());
        if (cstring.equals(ostring)) {
          return e.getValue();
        }
      }
      for (Map.Entry<CommunityVar, BoolExpr> e : other.entrySet()) {
        String ostring = regexToString(e.getKey().getRegex().toString());
        if (cstring.equals(ostring)) {
          return e.getValue();
        }
      }
    }
    return null;
  }

  private BoolExpr matchCommunityExtend(SymbolicRouteBV other, CommunityVar cvar) {
    BoolExpr c1 = other.getCommunities().get(cvar);
    BoolExpr c2 = matchCommunity(other.getCommunities(), cvar);
    if (null != c1) {
      return c1;
    } else if (null != c2) {
      return c2;
    } else {
      throw new BatfishException(
          "TransferSSA.matchCommunityExtend: cannot match community in SymbolicRouteBV.");
    }
  }

  /**
   * Converts a community list to a boolean expression.
   */
  private BoolExpr matchCommunityList(CommunityList cl, SymbolicRouteBV other) {
    // List<CommunityListLine> lines = new ArrayList<>(cl.getLines());
    // Collections.reverse(lines);
    // BoolExpr acc = _enc.mkFalse();
    //
    // if (!cl.getEnableSmtVariable()) {
    //   for (CommunityListLine line : lines) {
    //     CommunityVar cvar = toCommunityVar(line.getMatchCondition());
    //     BoolExpr c = matchCommunityExtend(other, cvar);
    //     boolean action = (line.getAction() == LineAction.PERMIT);
    //     acc = _enc.mkIf(c, _enc.mkBool(action), acc);
    //   }
    // } else {
    //   for (CommunityListLine line : lines) {
    //     CommunityVar cvar = toCommunityVar(line.getMatchCondition());
    //     BoolExpr c = matchCommunityExtend(other, cvar);
    //
    //     BoolExpr community = null;
    //     CommunitySetExpr communitySetExpr = line.getMatchCondition();
    //     if (communitySetExpr instanceof RegexCommunitySet) {
    //       RegexCommunitySet rcs = (RegexCommunitySet) communitySetExpr;
    //       community = rcs.getConfigVarCommunity();
    //     } else if (communitySetExpr instanceof LiteralCommunity) {
    //       LiteralCommunity lc = (LiteralCommunity) communitySetExpr;
    //       community = lc.getConfigVarCommunity();
    //     } else {
    //       throw new BatfishException("Unimplemented community condition: " + communitySetExpr);
    //     }
    //     BoolExpr matchCommunityLine = _enc.mkEq(community, c);
    //     BoolExpr action = line.getConfigVarAction();
    //     // acc = _enc.mkIf(matchCommunityLine, action, acc);
    //     // NOTE: symbolic encoding for the line enable
    //     BoolExpr lineEnable = line.getConfigLineEnable();
    //     acc = _enc.mkIf(_enc.mkAnd(lineEnable, matchCommunityLine), action, acc);
    //   }
    // }
    //
    // return acc;

    // NOTE: modified match community list (BoolExpr -> BitVecExpr communities)

    List<CommunityListLine> lines = new ArrayList<>(cl.getLines());
    Collections.reverse(lines);
    BoolExpr acc = _enc.mkFalse();

    for (CommunityListLine line : lines) {
      CommunityVar cvar = toCommunityVar(line.getMatchCondition());
      List<CommunityVar> comms = new ArrayList<>();
      if (Type.REGEX == cvar.getType()) {
        comms = _enc.getGraph().getCommunityDependencies(cvar);
      } else {
        comms.add(cvar);
      }

      if (!cl.getEnableSmtVariable()) {
        BitVecExpr commsMask = SymbolicRouteBV.communitiesMask(_enc.getCtx(), _commsIndex, comms);
        BitVecExpr commsMatch = _enc.getCtx().mkBVAND(other.getCommunitiesBitVec(), commsMask);
        BoolExpr c = SymbolicRouteBV.communitiesMatch(_enc.getCtx(), commsMatch, _commsIndex.size());
        boolean action = (line.getAction() == LineAction.PERMIT);
        acc = _enc.mkIf(c, _enc.mkBool(action), acc);

      } else {
        BitVecExpr commsMask = null;
        for (CommunityVar ccvar : comms) {
          if (!ccvar.getLiteralValue().getEnableSmtVariable() ||
              null == ccvar.getLiteralValue().getConfigVarCommunity()) {
            throw new BatfishException("matchCommunityList: " +
                "does not have a config variable for communities");
          }
          // TODO: modify constraint (or X1 (or X2 (or X3 X4))) to (or X1 X2 X3 X4)
          BitVecExpr commMask = ccvar.getLiteralValue().getConfigVarCommunity();
          if (null == commsMask)  commsMask = commMask;
          else                    commsMask = _enc.getCtx().mkBVOR(commsMask, commMask);
        }

        BitVecExpr commsMatch = _enc.getCtx().mkBVAND(other.getCommunitiesBitVec(), commsMask);

        BoolExpr c = SymbolicRouteBV.communitiesMatch(_enc.getCtx(), commsMatch, _commsIndex.size());
        BoolExpr action = line.getConfigVarAction();
        acc = _enc.mkIf(c, action, acc);
        // NOTE: symbolic encoding for the line enable
        // BoolExpr lineEnable = line.getConfigLineEnable();
        // acc = _enc.mkIf(_enc.mkAnd(lineEnable, c), action, acc);
      }
    }

    return acc;
  }

  /**
   * Converts a community set to a boolean expression
   */
  private BoolExpr matchCommunitySet(Configuration conf, CommunitySetExpr e, SymbolicRouteBV other) {
    // if (e instanceof CommunityList) {
    //   Set<CommunityVar> comms = collectCommunityVars(conf, e);
    //   BoolExpr acc = _enc.mkTrue();
    //   for (CommunityVar comm : comms) {
    //     BoolExpr c = other.getCommunities().get(comm);
    //     if (c == null) {
    //       throw new BatfishException("matchCommunitySet: should not be null");
    //     }
    //     acc = _enc.mkAnd(acc, c);
    //   }
    //   return acc;
    // }
    //
    // if (e instanceof NamedCommunitySet) {
    //   NamedCommunitySet x = (NamedCommunitySet) e;
    //   CommunityList cl = conf.getCommunityLists().get(x.getName());
    //   return matchCommunityList(cl, other);
    // }
    //
    // throw new BatfishException("TODO: match community set");

    // NOTE: modified match community set (BoolExpr -> BitVec communities)

    if (e instanceof CommunityList) {
      return matchCommunityList((CommunityList) e, other);
    }

    if (e instanceof NamedCommunitySet) {
      NamedCommunitySet x = (NamedCommunitySet) e;
      CommunityList cl = conf.getCommunityLists().get(x.getName());
      return matchCommunityList(cl, other);
    }

    if (e instanceof LiteralCommunity) {
      LiteralCommunity x = (LiteralCommunity) e;
      CommunityVar cvar = toCommunityVar(x);
      List<CommunityVar> comms = new ArrayList<>();
      if (Type.REGEX == cvar.getType()) {
        comms = _enc.getGraph().getCommunityDependencies(cvar);
      } else {
        comms.add(cvar);
      }
      if (!e.getEnableSmtVariable()) {
        // FIXME: unimplemented
        return _enc.mkTrue();
      } else {
        BitVecExpr commsMask = SymbolicRouteBV.communitiesMask(_enc.getCtx(), _commsIndex, comms);
        BitVecExpr commsMatch = _enc.getCtx().mkBVAND(other.getCommunitiesBitVec(), commsMask);
        return SymbolicRouteBV.communitiesMatch(_enc.getCtx(), commsMatch, _commsIndex.size());
      }
    }

    throw new BatfishException("TODO: match community set");
  }

  /**
   * Expand community variables for add/set/delete community statements.
   */
  private Set<CommunityVar> resolveConfigurationCommunityVars(Set<CommunityVar> comms, String configVarPrefix) {
    Set<CommunityVar> resolved = new HashSet<>();
    for (CommunityVar cvar : comms) {
      if (cvar.getType() != CommunityVar.Type.REGEX) {
        if (CommunityVar.Type.OTHER == cvar.getType()) {
          continue;   // skip OTHER type community variables
        }
        resolved.add(cvar);
        continue;
      }

      List<CommunityVar> dependencies = _enc.getGraph().getCommunityDependencies(cvar);
      for (CommunityVar dep : dependencies) {
        if (dep.getType() == CommunityVar.Type.OTHER) {
          continue;   // skip OTHER type community variables
        }
        if (dep.getLiteralValue().getEnableSmtVariable()) {
          dep.cloneCommunity();
        }
        // symbolic configuration for community (regex dependencies)
        Encoder.initConfigurationConstantsComm(_enc.getEncoder(), dep, configVarPrefix);
        resolved.add(dep);
      }
    }
    return resolved;
  }

  /**
   * Configure communities (AddCommunity, SetCommunity, and DeleteCommunity)
   */
  private BitVecExpr configCommunities(
      TransferParam<SymbolicRouteBV> curP, TransferResult<BoolExpr, BoolExpr> curResult,
      boolean enableSmtVariable, BoolExpr lineEnable, Set<CommunityVar> comms,
      String configVarPrefix, String stmtName) {
    // resolve configuration and initConfigurationConstants
    comms = resolveConfigurationCommunityVars(comms, configVarPrefix);

    for (CommunityVar cvar : comms) {
      if (cvar.getType() == CommunityVar.Type.REGEX) {
        throw new BatfishException("configCommunities: " +
            stmtName + "does not support regex community " +
            "(dependencies already resolved to exact / other communities)");
      }
    }

    BitVecExpr commsMask = null;

    if (!enableSmtVariable) {
      commsMask = SymbolicRouteBV.communitiesMask(_enc.getCtx(), _commsIndex, comms);

    } else {
      for (CommunityVar cvar : comms) {
        if (!cvar.getLiteralValue().getEnableSmtVariable() ||
            null == cvar.getLiteralValue().getConfigVarCommunity()) {
          throw new BatfishException("configCommunities: " +
              stmtName + " does not have a config variable for communities");
        }
        // TODO: modify constraint (or X1 (or X2 (or X3 X4))) to (or X1 X2 X3 X4)
        BitVecExpr commMask = cvar.getLiteralValue().getConfigVarCommunity();
        if (null == commsMask)  commsMask = commMask;
        else                    commsMask = _enc.getCtx().mkBVOR(commsMask, commMask);
      }
    }

    if (null == commsMask) {
      throw new BatfishException("configCommunities: " + stmtName + "communities mask is null");
    }

    BitVecExpr commsBv = curP.getData().getCommunitiesBitVec();
    BitVecExpr commsBvUpdated = null;

    if (AddCommunity.class.getName().equals(stmtName)) {
      // commsBv OR commsMask will set the bits in commsMask and keep the rest unchanged.
      commsBvUpdated = _enc.getCtx().mkBVOR(commsBv, commsMask);

    } else if (SetCommunity.class.getName().equals(stmtName)) {
      // commsBV = commsMask will set the bits in commsMask and clear the rest.
      commsBvUpdated = commsMask;

    } else if (DeleteCommunity.class.getName().equals(stmtName)) {
      // commsBV AND (NOT commsMask) will clear the bits in commsMask and keep the rest unchanged.
      commsBvUpdated = _enc.getCtx().mkBVAND(commsBv, _enc.getCtx().mkBVNot(commsMask));

    } else {
      throw new BatfishException("configCommunities: " +
          "stmtName should be AddCommunity, SetCommunity, or DeleteCommunity");
    }

    BitVecExpr commsBvNew;
    if (AddCommunity.class.getName().equals(stmtName)) {
      // A write executes only in the active branch and before the policy returns.
      BoolExpr applyGuard =
          curP.getTermGuard() != null ? curP.getTermGuard() : _enc.mkTrue();
      commsBvNew =
          _enc.mkIf(
              _enc.mkAnd(applyGuard, _enc.mkNot(curResult.getReturnAssignedValue())),
              commsBvUpdated,
              commsBv);
    } else {
      commsBvNew = _enc.mkIf(curResult.getReturnAssignedValue(), commsBv, commsBvUpdated);
    }
    BitVecExpr x = null;
    if (!enableSmtVariable) {
      x = createBitVecVariableWith(curP, "COMMUNITIES", commsBvNew);
    } else {
      // if (null == lineEnable) {
      //   throw new BatfishException("configCommunities: " +
      //       stmtName + " enable SMT variable but line enable flag is null");
      // }
      BitVecExpr newX = createBitVecVariableWith(curP, "COMMUNITIES", commsBvNew);
      BitVecExpr oldX = curP.getData().getCommunitiesBitVec();
      x = newX;
      // NOTE: symbolic encoding for the line enable
      // x = _enc.mkIf(lineEnable, newX, oldX);
    }

    return x;
  }

  /*
   * Wrap a simple boolean expression return value in a transfer function result
   */
  private TransferResult<BoolExpr, BoolExpr> fromExpr(BoolExpr b) {
    return new TransferResult<BoolExpr, BoolExpr>()
        .setReturnAssignedValue(_enc.mkTrue())
        .setReturnValue(b);
  }

  private TransferResult<BoolExpr, BoolExpr> initialResult() {
    return new TransferResult<BoolExpr, BoolExpr>()
        .setReturnValue(_enc.mkFalse())
        .setFallthroughValue(_enc.mkFalse())
        .setReturnAssignedValue(_enc.mkFalse());
  }

  /*
   * Convert a Batfish AST boolean expression to a symbolic Z3 boolean expression
   * by performing inlining of stateful side effects.
   */
  private TransferResult<BoolExpr, BoolExpr> compute(
      BooleanExpr expr, TransferParam<SymbolicRouteBV> p) {
    TransferParam<SymbolicRouteBV> pCur = p;
    // TODO: right now everything is IPV4
    if (expr instanceof MatchIpv4) {
      pCur.debug("MatchIpv4");
      return fromExpr(_enc.mkTrue());
    }
    if (expr instanceof MatchIpv6) {
      pCur.debug("MatchIpv6");
      return fromExpr(_enc.mkFalse());
    }

    if (expr instanceof Conjunction) {
      pCur.debug("Conjunction");
      Conjunction c = (Conjunction) expr;
      BoolExpr acc = _enc.mkTrue();
      TransferResult<BoolExpr, BoolExpr> result = new TransferResult<>();
      for (BooleanExpr be : c.getConjuncts()) {
        TransferResult<BoolExpr, BoolExpr> r = compute(be, pCur.indent());
        result = result.addChangedVariables(r);
        acc = _enc.mkAnd(acc, r.getReturnValue());
      }
      pCur.debug("has changed variable");
      return result.setReturnValue(acc);
    }

    if (expr instanceof Disjunction) {
      pCur.debug("Disjunction");
      Disjunction d = (Disjunction) expr;
      BoolExpr acc = _enc.mkFalse();
      TransferResult<BoolExpr, BoolExpr> result = new TransferResult<>();
      for (BooleanExpr be : d.getDisjuncts()) {
        TransferResult<BoolExpr, BoolExpr> r = compute(be, pCur.indent());
        result = result.addChangedVariables(r);
        acc = _enc.mkOr(acc, r.getReturnValue());
      }
      pCur.debug("has changed variable");
      return result.setReturnValue(acc);
    }

    if (expr instanceof ConjunctionChain) {
      pCur.debug("ConjunctionChain");
      ConjunctionChain d = (ConjunctionChain) expr;
      List<BooleanExpr> conjuncts = new ArrayList<>(d.getSubroutines());
      if (pCur.getDefaultPolicy() != null) {
        BooleanExpr be = new CallExpr(pCur.getDefaultPolicy().getDefaultPolicy());
        conjuncts.add(be);
      }
      if (conjuncts.isEmpty()) {
        return fromExpr(_enc.mkTrue());
      } else {
        TransferResult<BoolExpr, BoolExpr> result = new TransferResult<>();
        BoolExpr acc = _enc.mkFalse();
        for (int i = conjuncts.size() - 1; i >= 0; i--) {
          BooleanExpr conjunct = conjuncts.get(i);
          TransferParam<SymbolicRouteBV> param =
              pCur.setDefaultPolicy(null).setChainContext(TransferParam.ChainContext.CONJUNCTION);
          TransferResult<BoolExpr, BoolExpr> r = compute(conjunct, param);
          result = result.addChangedVariables(r);
          acc = _enc.mkIf(r.getFallthroughValue(), acc, r.getReturnValue());
        }
        pCur.debug("ConjunctionChain Result: ", acc);
        return result.setReturnValue(acc);
      }
    }

    if (expr instanceof FirstMatchChain) {
      pCur.debug("FirstMatchChain");
      FirstMatchChain chain = (FirstMatchChain) expr;
      List<BooleanExpr> chainPolicies = new ArrayList<>(chain.getSubroutines());
      if (pCur.getDefaultPolicy() != null) {
        BooleanExpr be = new CallExpr(pCur.getDefaultPolicy().getDefaultPolicy());
        chainPolicies.add(be);
      }
      if (chainPolicies.isEmpty()) {
        // No identity for an empty FirstMatchChain; default policy should always be set.
        throw new BatfishException("Default policy is not set");
      }
      TransferResult<BoolExpr, BoolExpr> result = initialResult();
      BoolExpr active = _enc.mkTrue();
      BoolExpr accepted = _enc.mkFalse();
      Map<String, Expr> changedValues = new LinkedHashMap<>();
      // Juniper evaluates policies in order. Only paths that fall through may
      // execute the next policy, including its writes to route attributes.
      for (BooleanExpr policyMatcher : chainPolicies) {
        TransferParam<SymbolicRouteBV> param =
            pCur.deepCopy()
                .setDefaultPolicy(null)
                .setChainContext(TransferParam.ChainContext.CONJUNCTION)
                .indent();
        TransferResult<BoolExpr, BoolExpr> r = compute(policyMatcher, param);
        Set<String> seen = new HashSet<>();
        for (MsPair<String, Expr> changed : r.getChangedVariables()) {
          String name = changed.getFirst();
          // Changes are newest first; merge each attribute's final value once.
          if (name.equals("RETURN") || name.equals("FALLTHROUGH") || !seen.add(name)) {
            continue;
          }
          MsPair<Expr, Expr> merged =
              joinPoint(
                  pCur,
                  initialResult(),
                  active,
                  new MsPair<>(name, new MsPair<>(changed.getSecond(), null)));
          changedValues.put(name, merged.getFirst());
        }
        accepted = _enc.mkIf(active, r.getReturnValue(), accepted);
        active = _enc.mkAnd(active, r.getFallthroughValue());
      }
      for (Map.Entry<String, Expr> changed : changedValues.entrySet()) {
        result = result.addChangedVariable(changed.getKey(), changed.getValue());
      }
      return result.setReturnValue(accepted).setFallthroughValue(active);
    }

    if (expr instanceof Not) {
      pCur.debug("mkNot");
      Not n = (Not) expr;
      TransferResult<BoolExpr, BoolExpr> result = compute(n.getExpr(), pCur);
      return result.setReturnValue(_enc.mkNot(result.getReturnValue()));
    }

    if (expr instanceof MatchProtocol) {
      pCur.debug("MatchProtocol");
      MatchProtocol mp = (MatchProtocol) expr;
      Set<RoutingProtocol> rps = mp.getProtocols();
      if (rps.size() > 1) {
        // Hack: Minesweeper doesn't support MatchProtocol with multiple arguments.
        List<BooleanExpr> mps = rps.stream().map(MatchProtocol::new).collect(Collectors.toList());
        return compute(new Disjunction(mps), p);
      }
      RoutingProtocol rp = Iterables.getOnlyElement(mp.getProtocols());
      Protocol proto = Protocol.fromRoutingProtocol(rp);
      if (proto == null) {
        pCur.debug("MatchProtocol(" + rp.protocolName() + "): false");
        return fromExpr(_enc.mkFalse());
      }
      BoolExpr protoMatch = _other.isProtocol(proto);
      if (rp == RoutingProtocol.BGP || rp == RoutingProtocol.IBGP) {
        BoolExpr internal = sourceIsInternal();
        protoMatch =
            _enc.mkAnd(protoMatch, rp == RoutingProtocol.IBGP ? internal : _enc.mkNot(internal));
      }
      return fromExpr(protoMatch);
    }

    if (expr instanceof MatchPrefixSet) {
      pCur.debug("MatchPrefixSet");
      MatchPrefixSet mps = (MatchPrefixSet) expr;
      // For BGP, may change prefix length
      if (!mps.getEnableSmtVariable()) {
        TransferResult<BoolExpr, BoolExpr> result = matchPrefixSet(_conf, mps, pCur.getData());
        return result.setReturnAssignedValue(_enc.mkTrue());
      } else {
        // callee matchPrefixSet handle the line enable flag
        TransferResult<BoolExpr, BoolExpr> result = matchPrefixSet(_conf, mps, pCur.getData());
        return result.setReturnAssignedValue(_enc.mkTrue());
      }

    } else if (expr instanceof MatchPrefix6Set) {
      pCur.debug("MatchPrefix6Set");
      return fromExpr(_enc.mkFalse());

    } else if (expr instanceof CallExpr) {
      pCur.debug("CallExpr");
      // TODO: the call can modify certain fields, need to keep track of these variables
      CallExpr c = (CallExpr) expr;
      String name = c.getCalledPolicyName();
      RoutingPolicy pol = _conf.getRoutingPolicies().get(name);
      pCur = pCur.setCallContext(TransferParam.CallContext.EXPR_CALL);
      TransferResult<BoolExpr, BoolExpr> r =
          compute(pol.getStatements(), pCur.indent().enterScope(name), initialResult());
      // RoutingPolicy.call falls through when execution reaches the end without a return.
      r =
          r.setFallthroughValue(
              _enc.mkOr(r.getFallthroughValue(), _enc.mkNot(r.getReturnAssignedValue())));
      pCur.debug("CallExpr (return): ", r.getReturnValue());
      pCur.debug("CallExpr (fallthrough): ", r.getFallthroughValue());
      return r;

    } else if (expr instanceof WithEnvironmentExpr) {
      pCur.debug("WithEnvironmentExpr");
      // TODO: this is not correct
      WithEnvironmentExpr we = (WithEnvironmentExpr) expr;
      // TODO: postStatements() and preStatements()
      return compute(we.getExpr(), pCur);

    } else if (expr instanceof MatchCommunitySet) {
      pCur.debug("MatchCommunitySet");
      MatchCommunitySet mcs = (MatchCommunitySet) expr;
      return fromExpr(matchCommunitySet(_conf, mcs.getExpr(), communityMatchInput(pCur)));

    } else if (expr instanceof BooleanExprs.StaticBooleanExpr) {
      BooleanExprs.StaticBooleanExpr b = (BooleanExprs.StaticBooleanExpr) expr;
      switch (b.getType()) {
        case CallExprContext:
          pCur.debug("CallExprContext");
          return fromExpr(
              _enc.mkBool(pCur.getCallContext() == TransferParam.CallContext.EXPR_CALL));
        case CallStatementContext:
          pCur.debug("CallStmtContext");
          return fromExpr(
              _enc.mkBool(pCur.getCallContext() == TransferParam.CallContext.STMT_CALL));
        case True:
          pCur.debug("True");
          return fromExpr(_enc.mkTrue());
        case False:
          pCur.debug("False");
          return fromExpr(_enc.mkFalse());
        default:
          throw new BatfishException(
              "Unhandled " + BooleanExprs.class.getCanonicalName() + ": " + b.getType());
      }

    } else if (expr instanceof MatchAsPath) {
      pCur.debug("MatchAsPath");
      pCur.debug("Warning: use of unimplemented feature MatchAsPath");
      return fromExpr(_enc.mkFalse());

    } else if (expr instanceof MatchCommunities) {
      pCur.debug("MatchCommunities");
      pCur.debug("Warning: use of unimplemented feature MatchCommunities");
      return fromExpr(_enc.mkFalse());
    }

    String s = (_isExport ? "export" : "import");
    String msg =
        String.format(
            "Unimplemented feature %s for %s transfer function on interface %s",
            expr.toString(), s, _graphEdge.toString());

    throw new BatfishException(msg);
  }

  /*
   * Deal with the possibility of null variables due to optimizations
   */
  private ArithExpr getOrDefault(ArithExpr x, ArithExpr d) {
    if (x != null) {
      return x;
    }
    return d;
  }

  /*
   * Apply the effect of modifying a long value (e.g., to set the metric)
   */
  private ArithExpr applyLongExprModification(ArithExpr x, LongExpr e) {
    if (e instanceof LiteralLong) {
      LiteralLong z = (LiteralLong) e;
      if (z.getEnableSmtVariable()) {
        return z.getConfigVarLocalpreference();
      } else {
        return _enc.mkInt(z.getValue());
      }
    }
    if (e instanceof DecrementMetric) {
      DecrementMetric z = (DecrementMetric) e;
      if (z.getEnableSmtVariable()) {
        return z.getConfigVarLocalpreference();
      } else {
        return _enc.mkSub(x, _enc.mkInt(z.getSubtrahend()));
      }
    }
    if (e instanceof IncrementMetric) {
      IncrementMetric z = (IncrementMetric) e;
      if (z.getEnableSmtVariable()) {
        return z.getConfigVarLocalpreference();
      } else {
        return _enc.mkSum(x, _enc.mkInt(z.getAddend()));
      }
    }
    if (e instanceof IncrementLocalPreference) {
      IncrementLocalPreference z = (IncrementLocalPreference) e;
      if (z.getEnableSmtVariable()) {
        return z.getConfigVarLocalpreference();
      } else {
        return _enc.mkSum(x, _enc.mkInt(z.getAddend()));
      }
    }
    if (e instanceof DecrementLocalPreference) {
      DecrementLocalPreference z = (DecrementLocalPreference) e;
      if (z.getEnableSmtVariable()) {
        return z.getConfigVarLocalpreference();
      } else {
        return _enc.mkSub(x, _enc.mkInt(z.getSubtrahend()));
      }
    }
    throw new BatfishException("int expr transfer function: " + e);
  }

  /*
   * Create a constraint that the metric field does not overflow
   * for a given routing protocol.
   */
  private BoolExpr noOverflow(ArithExpr metric, Protocol proto) {
    if (!_enc.getEncoder().getQuestion().getModelOverflow()) {
      return _enc.mkTrue();
    }
    if (proto.isConnected()) {
      return _enc.mkTrue();
    }
    if (proto.isStatic()) {
      return _enc.mkTrue();
    }
    if (proto.isOspf()) {
      return _enc.mkLe(metric, _enc.mkInt(65535));
    }
    if (proto.isBgp()) {
      return _enc.mkLe(metric, _enc.mkInt(255));
    }
    throw new BatfishException("Encoding[noOverflow]: unrecognized protocol: " + proto.name());
  }

  /*
   * Compute how many times to prepend to a path from the AST
   */
  private int prependLength(AsPathListExpr expr) {
    if (expr instanceof MultipliedAs) {
      MultipliedAs x = (MultipliedAs) expr;
      IntExpr e = x.getNumber();
      LiteralInt i = (LiteralInt) e;
      return i.getValue();
    }
    if (expr instanceof LiteralAsList) {
      LiteralAsList x = (LiteralAsList) expr;
      return x.getList().size();
    }
    throw new BatfishException("Error[prependLength]: unreachable");
  }

  private long resolveAs(AsExpr expr) {
    if (expr instanceof ExplicitAs) {
      return ((ExplicitAs) expr).getAs();
    }
    if (expr instanceof LocalAs) {
      return getBgpNeighbor().getLocalAs();
    }
    if (expr instanceof RemoteAs) {
      return AsPathLayout.remoteAs(_enc.getGraph(), _graphEdge);
    }
    throw new BatfishException("Unsupported AS expression " + expr);
  }

  /** Update the set once for repeated prepends. The separate count still includes repetitions. */
  private TransferResult<BoolExpr, BoolExpr> prependAsPath(
      TransferParam<SymbolicRouteBV> p,
      TransferResult<BoolExpr, BoolExpr> result,
      PrependAsPath stmt) {
    AsPathListExpr expr = stmt.getExpr();
    ArithExpr count =
        stmt.getEnableSmtVariable() ? prependLengthVar(expr) : _enc.mkInt(prependLength(expr));
    SymbolicRouteBV route = p.getData();
    BoolExpr returned = result.getReturnAssignedValue();
    ArithExpr original = route.getAsPathLength();
    ArithExpr length =
        createArithVariableWith(
            p, "AS-PATH-LENGTH", _enc.mkIf(returned, original, _enc.mkSum(original, count)));
    route.setAsPathLength(length);
    result = result.addChangedVariable("AS-PATH-LENGTH", length);

    List<AsExpr> prepends =
        expr instanceof MultipliedAs
            ? Collections.singletonList(((MultipliedAs) expr).getExpr())
            : ((LiteralAsList) expr).getList();
    if (prepends.isEmpty()) {
      return result;
    }
    AsPathLayout layout = _enc.getEncoder().getAsPathLayout();
    BitVecExpr old = route.getAsPathMembers();
    BitVecExpr members = old;
    BoolExpr applied = _enc.mkAnd(_enc.mkNot(returned), _enc.mkGt(count, _enc.mkInt(0)));
    for (AsExpr as : prepends) {
      members = layout.prepend(_enc.getCtx(), members, resolveAs(as));
    }
    if (members != old) {
      members = createBitVecVariableWith(p, "AS-PATH-MEMBERS", _enc.mkIf(applied, members, old));
      route.setAsPathMembers(members);
      result = result.addChangedVariable("AS-PATH-MEMBERS", members);
    }
    if (route.getFirstAs() != null) {
      BitVecExpr first = _enc.getCtx().mkBV(resolveAs(prepends.get(0)), 32);
      first =
          createBitVecVariableWith(p, "FIRST-AS", _enc.mkIf(applied, first, route.getFirstAs()));
      route.setFirstAs(first);
      result = result.addChangedVariable("FIRST-AS", first);
    }
    return result;
  }

  private ArithExpr prependLengthVar(AsPathListExpr expr) {
    if (!expr.getEnableSmtVariable()) {
      throw new BatfishException("Encoding[prependLengthVar]: unreachable");
    }
    return expr.getConfigVarPrepend();
  }

  private BgpActivePeerConfig getBgpNeighbor() {
    return _enc.getGraph().findBgpNeighbor(_graphEdge);
  }

  private boolean isEbgpExport() {
    return _isExport && _proto.isBgp() && !_graphEdge.isAbstract();
  }

  /** Match the input route on Cisco, and the output builder on Juniper, as in Environment. */
  private SymbolicRouteBV communityMatchInput(TransferParam<SymbolicRouteBV> p) {
    switch (_conf.getConfigurationFormat()) {
      case JUNIPER:
      case JUNIPER_SWITCH:
      case FLAT_JUNIPER:
        return p.getData();
      default:
        return _other;
    }
  }

  /** Apply Batfish's pre-export community filtering before policy writes to the output. */
  private void initializeBgpCommunities(TransferParam<SymbolicRouteBV> p) {
    BitVecExpr input = p.getData().getCommunitiesBitVec();
    if (!_proto.isBgp() || !_isExport || input == null) {
      return;
    }
    AddressFamilyCapabilities capabilities =
        getBgpNeighbor().getIpv4UnicastAddressFamily().getAddressFamilyCapabilities();
    Set<CommunityVar> retained = new HashSet<>();
    for (CommunityVar community : _commsIndex.keySet()) {
      if (community.getLiteralValue() instanceof ExtendedCommunity) {
        if (capabilities.getSendExtendedCommunity()) {
          retained.add(community);
        }
      } else if (community.getLiteralValue() instanceof StandardCommunity
          || community.getType() == Type.OTHER) {
        // OTHER represents the standard-community regex remainder in this encoding.
        if (capabilities.getSendCommunity()) {
          retained.add(community);
        }
      }
    }
    p.getData()
        .setCommunitiesBitVec(
            _enc.getCtx()
                .mkBVAND(
                    input,
                    SymbolicRouteBV.communitiesMask(_enc.getCtx(), _commsIndex, retained)));
  }

  /** Bind only attributes belonging to the destination protocol. */
  private BoolExpr relateVariables(
      TransferParam<SymbolicRouteBV> p, TransferResult<BoolExpr, BoolExpr> result) {
    SymbolicRouteBV output = p.getData();
    BoolExpr common =
        _enc.mkAnd(
            _enc.safeEq(_current.getPermitted(), output.getPermitted()),
            _enc.safeEq(_current.getPrefixLength(), output.getPrefixLength()),
            _enc.safeEq(
                _current.getAdminDist(),
                getOrDefault(
                    output.getAdminDist(), _enc.defaultAdminDistance(_conf, _proto, output))),
            _enc.equalHistories(_current, output));
    BoolExpr valid;
    BoolExpr attributes;
    if (_proto.isBgp()) {
      valid = noOverflow(output.getAsPathLength(), _proto);
      if (!_isExport && _graphEdge.isAbstract() && output.getBgpState() != null) {
        valid =
            _enc.mkAnd(
                valid,
                _enc.nextHopResolved(_graphEdge.getRouter(), output.getBgpState().getNextHop()));
      }
      attributes = relateBgpAttributes(p);
    } else if (_proto.isOspf()) {
      valid = noOverflow(output.getOspfCost(), _proto);
      attributes = relateOspfAttributes(output, result.isChanged("OSPF-TYPE"));
    } else {
      throw new BatfishException("Unsupported transfer protocol: " + _proto.name());
    }
    return _enc.mkIf(valid, _enc.mkAnd(common, attributes), _enc.mkNot(_current.getPermitted()));
  }

  private BoolExpr relateBgpAttributes(TransferParam<SymbolicRouteBV> p) {
    SymbolicRouteBV route = p.getData();
    boolean internal = _graphEdge.isAbstract();
    BoolExpr igpCost = _enc.mkTrue();
    if (!_isExport && internal && route.getBgpState() != null) {
      // Resolve the advertised NEXT_HOP in the receiver's RIB.
      igpCost =
          _enc.safeEq(
              _current.getNextHopIgpCost(),
              _enc.nextHopIgpMetric(_graphEdge.getRouter(), route.getBgpState().getNextHop()));
    }
    // The sender AS goes in front of any explicit policy prepend.
    BitVecExpr members = route.getAsPathMembers();
    BitVecExpr first = route.getFirstAs();
    if (isEbgpExport()) {
      long localAs = getBgpNeighbor().getLocalAs();
      members = _enc.getEncoder().getAsPathLayout().prepend(_enc.getCtx(), members, localAs);
      if (first != null) {
        first = _enc.getCtx().mkBV(localAs, 32);
      }
    }
    // Only permitted records are consumed. Reuse the path expression across the two
    // ends of a session instead of introducing two full-width equality constraints.
    _current.setAsPathMembers(members);
    _current.setFirstAs(first);
    return _enc.mkAnd(
        _enc.safeEq(_current.getAsPathLength(), route.getAsPathLength()),
        _enc.safeEq(_current.getMed(), getOrDefault(route.getMed(), _enc.mkInt(_enc.defaultMed()))),
        _enc.safeEq(
            _current.getLocalPref(),
            getOrDefault(route.getLocalPref(), _enc.mkInt(_enc.defaultLocalPref()))),
        _enc.safeEq(_current.getBgpInternal(), _enc.mkBool(internal)),
        _enc.safeEq(_current.getCommunitiesBitVec(), route.getCommunitiesBitVec()),
        igpCost,
        relateBgpState(p));
  }

  private BoolExpr relateOspfAttributes(SymbolicRouteBV route, boolean typeChanged) {
    BoolExpr area = _enc.mkTrue();
    BoolExpr type = _enc.safeEqEnum(_current.getOspfType(), route.getOspfType());
    if (route.getOspfArea() != null && _iface.getOspfAreaName() != null) {
      area = _enc.safeEqEnum(_current.getOspfArea(), _iface.getOspfAreaName());
      if (!typeChanged && _current.getOspfType() != null && route.getOspfType() != null) {
        BoolExpr crossesArea =
            _enc.mkAnd(
                route.getOspfType().isInternal(),
                _enc.mkNot(route.getOspfArea().checkIfValue(_iface.getOspfAreaName())));
        type = _enc.mkIf(crossesArea, _current.getOspfType().checkIfValue(OspfType.OIA), type);
      }
    }
    return _enc.mkAnd(_enc.safeEq(_current.getOspfCost(), route.getOspfCost()), area, type);
  }

  /*
   * Create a new variable reflecting the final return value of the function
   */
  private TransferResult<BoolExpr, BoolExpr> returnValue(
      TransferParam<SymbolicRouteBV> p, TransferResult<BoolExpr, BoolExpr> r, boolean val) {
    BoolExpr b = _enc.mkIf(r.getReturnAssignedValue(), r.getReturnValue(), _enc.mkBool(val));
    BoolExpr newRet = createBoolVariableWith(p, "RETURN", b);
    return r.setReturnValue(newRet)
        .setReturnAssignedValue(_enc.mkTrue())
        .addChangedVariable("RETURN", newRet);
  }

  private TransferResult<BoolExpr, BoolExpr> fallthrough(
      TransferParam<SymbolicRouteBV> p, TransferResult<BoolExpr, BoolExpr> r) {
    BoolExpr b = _enc.mkIf(r.getReturnAssignedValue(), r.getFallthroughValue(), _enc.mkTrue());
    BoolExpr newFallthrough = createBoolVariableWith(p, "FALLTHROUGH", b);
    return r.setFallthroughValue(newFallthrough)
        .setReturnAssignedValue(_enc.mkTrue())
        .addChangedVariable("FALLTHROUGH", newFallthrough);
  }

  private static Expr routeAttribute(SymbolicRouteBV route, String name) {
    switch (name) {
      case "AS-PATH-MEMBERS":
        return route.getAsPathMembers();
      case "FIRST-AS":
        return route.getFirstAs();
      case "NEXT-HOP":
        return route.getBgpState().getNextHop();
      case "AS-PATH-LENGTH":
        return route.getAsPathLength();
      case "OSPF-COST":
        return route.getOspfCost();
      case "MED":
        return route.getMed();
      case "PREFIX-LEN":
        return route.getPrefixLength();
      case "ADMIN-DIST":
        return route.getAdminDist();
      case "LOCAL-PREF":
        return route.getLocalPref();
      case "OSPF-TYPE":
        return route.getOspfType().getBitVec();
      case "COMMUNITIES":
        return route.getCommunitiesBitVec();
      default:
        throw new BatfishException("Unknown route attribute " + name);
    }
  }

  private void updateSingleValue(TransferParam<SymbolicRouteBV> p, String variableName, Expr expr) {
    switch (variableName) {
      case "AS-PATH-MEMBERS":
        p.getData().setAsPathMembers((BitVecExpr) expr);
        break;
      case "FIRST-AS":
        p.getData().setFirstAs((BitVecExpr) expr);
        break;
      case "NEXT-HOP":
        p.getData().getBgpState().setNextHop((BitVecExpr) expr);
        break;
      case "AS-PATH-LENGTH":
        p.getData().setAsPathLength((ArithExpr) expr);
        break;
      case "OSPF-COST":
        p.getData().setOspfCost((ArithExpr) expr);
        break;
      case "MED":
        p.getData().setMed((ArithExpr) expr);
        break;
      case "PREFIX-LEN":
        p.getData().setPrefixLength((ArithExpr) expr);
        break;
      case "ADMIN-DIST":
        p.getData().setAdminDist((ArithExpr) expr);
        break;
      case "LOCAL-PREF":
        p.getData().setLocalPref((ArithExpr) expr);
        break;
      case "OSPF-TYPE":
        p.getData().getOspfType().setBitVec((BitVecExpr) expr);
        break;
      case "COMMUNITIES":
        p.getData().setCommunitiesBitVec((BitVecExpr) expr);
        break;
      case "RETURN":
      case "FALLTHROUGH":
        break;
      default:
        throw new BatfishException("Unimplemented: update for " + variableName);
    }
  }

  /*
   * The [phi] function from SSA that merges variables that may differ across
   * different branches of an If statement.
   */
  private MsPair<Expr, Expr> joinPoint(
      TransferParam<SymbolicRouteBV> p,
      TransferResult<BoolExpr, BoolExpr> r,
      BoolExpr guard,
      MsPair<String, MsPair<Expr, Expr>> values) {
    String variableName = values.getFirst();
    Expr trueBranch = values.getSecond().getFirst();
    Expr falseBranch = values.getSecond().getSecond();

    if (variableName.equals("RETURN") || variableName.equals("FALLTHROUGH")) {
      Expr t =
          (trueBranch == null
              ? _enc.mkFalse()
              : trueBranch); // can use False because the value has not been assigned
      Expr f = (falseBranch == null ? _enc.mkFalse() : falseBranch);
      Expr tass = (trueBranch == null ? r.getReturnAssignedValue() : _enc.mkTrue());
      Expr fass = (falseBranch == null ? r.getReturnAssignedValue() : _enc.mkTrue());
      BoolExpr newAss = _enc.mkIf(guard, (BoolExpr) tass, (BoolExpr) fass);
      BoolExpr retAss = createBoolVariableWith(p, "ASSIGNED", newAss);
      BoolExpr variable =
          (variableName.equals("RETURN") ? r.getReturnValue() : r.getFallthroughValue());
      BoolExpr newValue =
          _enc.mkIf(
              r.getReturnAssignedValue(), variable, _enc.mkIf(guard, (BoolExpr) t, (BoolExpr) f));
      BoolExpr ret = createBoolVariableWith(p, variableName, newValue);
      return new MsPair<>(ret, retAss);
    }

    // An untouched branch inherits the incoming value. A previous return freezes both branches.
    Expr original = routeAttribute(p.getData(), variableName);
    Expr selected =
        _enc.getCtx()
            .mkITE(
                guard,
                trueBranch == null ? original : trueBranch,
                falseBranch == null ? original : falseBranch);
    Expr value = _enc.getCtx().mkITE(r.getReturnAssignedValue(), original, selected);
    Expr merged =
        value instanceof BitVecExpr
            ? createBitVecVariableWith(p, variableName, (BitVecExpr) value)
            : createArithVariableWith(p, variableName, (ArithExpr) value);
    updateSingleValue(p, variableName, merged);
    return new MsPair<>(merged, null);
  }

  /*
   * Convert a list of statements into a Z3 boolean expression for the transfer function.
   */
  private TransferResult<BoolExpr, BoolExpr> compute(
      List<Statement> statements,
      TransferParam<SymbolicRouteBV> p,
      TransferResult<BoolExpr, BoolExpr> result) {
    TransferParam<SymbolicRouteBV> curP = p;
    TransferResult<BoolExpr, BoolExpr> curResult = result;
    boolean doesReturn = false;

    for (Statement stmt : statements) {

      if (stmt instanceof StaticStatement) {
        StaticStatement ss = (StaticStatement) stmt;

        switch (ss.getType()) {
          case ExitAccept:
            doesReturn = true;
            curP.debug("ExitAccept");
            curResult = returnValue(curP, curResult, true);
            break;

          case Unsuppress:
          case ReturnTrue:
            // TODO: implement proper unsuppression of routes covered by aggregates
            doesReturn = true;
            curP.debug("ReturnTrue");
            curResult = returnValue(curP, curResult, true);
            break;

          case ExitReject:
            doesReturn = true;
            curP.debug("ExitReject");
            curResult = returnValue(curP, curResult, false);
            break;

          case Suppress:
          case ReturnFalse:
            // TODO: implement proper suppression of routes covered by aggregates
            doesReturn = true;
            curP.debug("ReturnFalse");
            curResult = returnValue(curP, curResult, false);
            break;

          case SetDefaultActionAccept:
            curP.debug("SetDefaulActionAccept");
            curP = curP.setDefaultAccept(true);
            break;

          case SetDefaultActionReject:
            curP.debug("SetDefaultActionReject");
            curP = curP.setDefaultAccept(false);
            break;

          case SetLocalDefaultActionAccept:
            curP.debug("SetLocalDefaultActionAccept");
            curP = curP.setDefaultAcceptLocal(true);
            break;

          case SetLocalDefaultActionReject:
            curP.debug("SetLocalDefaultActionReject");
            curP = curP.setDefaultAcceptLocal(false);
            break;

          case ReturnLocalDefaultAction:
            curP.debug("ReturnLocalDefaultAction");
            // TODO: need to set local default action in an environment
            if (curP.getDefaultAcceptLocal()) {
              curResult = returnValue(curP, curResult, true);
            } else {
              curResult = returnValue(curP, curResult, false);
            }
            break;

          case FallThrough:
            curP.debug("Fallthrough");
            curResult = fallthrough(curP, curResult);
            break;

          case Return:
            // TODO: assumming this happens at the end of the function, so it is ignored for now.
            curP.debug("Return");
            break;

          case RemovePrivateAs:
            curP.debug("RemovePrivateAs");
            curP.debug("Warning: use of unimplemented feature RemovePrivateAs");
            break;

          default:
            throw new BatfishException("TODO: computeTransferFunction: " + ss.getType());
        }

      } else if (stmt instanceof If) {
        curP.debug("If");
        If i = (If) stmt;
        TransferResult<BoolExpr, BoolExpr> r = compute(i.getGuard(), curP);
        curResult = curResult.addChangedVariables(r);
        BoolExpr guard = (BoolExpr) r.getReturnValue();
        // entryEnable: all match lineEnables false -> skip entry (else branch)
        // guard = applyEntryEnable(i.getGuard(), guard);
        guard = (BoolExpr) guard.simplify();
        String str =
            guard.equals(_enc.mkTrue())
                ? "true"
                : guard.equals(_enc.mkFalse()) ? "false" : "symbolic";

        // If there are updates in the guard, add them to the parameter p before entering branches
        for (MsPair<String, Expr> changed : r.getChangedVariables()) {
          curP.debug("CHANGED: " + changed.getFirst());
          updateSingleValue(curP, changed.getFirst(), changed.getSecond());
        }

        curP.debug("guard: ", guard);
        // If we know the branch ahead of time, then specialize
        switch (str) {
          case "true":
            curP.debug("True Branch");
            // BUGFIX: propagate If guard to AddCommunity in this term
            curResult =
                compute(
                    i.getTrueStatements(), curP.indent().setTermGuard(_enc.mkTrue()), curResult);
            break;
          case "false":
            curP.debug("False Branch");
            curResult =
                compute(
                    i.getFalseStatements(), curP.indent().setTermGuard(_enc.mkTrue()), curResult);
            break;
          default:
            curP.debug("True Branch");
            // clear changed variables before proceeding
            TransferParam<SymbolicRouteBV> p1 =
                curP.indent().setData(curP.getData().copy()).setTermGuard(guard);
            TransferParam<SymbolicRouteBV> p2 =
                curP.indent().setData(curP.getData().copy()).setTermGuard(_enc.mkNot(guard));

            TransferResult<BoolExpr, BoolExpr> trueBranch =
                compute(i.getTrueStatements(), p1, initialResult());
            curP.debug("False Branch");
            TransferResult<BoolExpr, BoolExpr> falseBranch =
                compute(i.getFalseStatements(), p2, initialResult());
            curP.debug("JOIN");
            PList<MsPair<String, MsPair<Expr, Expr>>> pairs =
                trueBranch.mergeChangedVariables(falseBranch);

            // Extract and deal with the return value first so that other
            // variables have this reflected in their value
            int idx = pairs.find(pair -> pair.getFirst().equals("RETURN"));
            if (idx >= 0) {
              MsPair<String, MsPair<Expr, Expr>> ret = pairs.get(idx);
              pairs = pairs.minus(idx);
              pairs = pairs.plus(pairs.size(), ret);
            }

            for (MsPair<String, MsPair<Expr, Expr>> pair : pairs) {
              String s = pair.getFirst();
              curP.debug("CHANGED: " + s);
              MsPair<Expr, Expr> x = joinPoint(curP, curResult, guard, pair);
              curResult = curResult.addChangedVariable(s, x.getFirst());
              if (s.equals("RETURN")) {
                curResult =
                    curResult
                        .setReturnValue((BoolExpr) x.getFirst())
                        .setReturnAssignedValue((BoolExpr) x.getSecond());
              }
              if (s.equals("FALLTHROUGH")) {
                curResult =
                    curResult
                        .setFallthroughValue((BoolExpr) x.getFirst())
                        .setReturnAssignedValue((BoolExpr) x.getSecond());
              }
            }

            break;
        }

      } else if (stmt instanceof SetDefaultPolicy) {
        curP.debug("SetDefaultPolicy");
        curP = curP.setDefaultPolicy((SetDefaultPolicy) stmt);

      } else if (stmt instanceof SetMetric) {
        curP.debug("SetMetric");
        // The output protocol determines what a policy "set metric" writes.
        String field = _proto.isBgp() ? "MED" : "OSPF-COST";
        ArithExpr original = (ArithExpr) routeAttribute(curP.getData(), field);
        ArithExpr updated = applyLongExprModification(original, ((SetMetric) stmt).getMetric());
        ArithExpr value =
            createArithVariableWith(
                curP, field, _enc.mkIf(curResult.getReturnAssignedValue(), original, updated));
        updateSingleValue(curP, field, value);
        curResult = curResult.addChangedVariable(field, value);

      } else if (stmt instanceof SetOspfMetricType) {
        curP.debug("SetOspfMetricType");
        SetOspfMetricType somt = (SetOspfMetricType) stmt;
        OspfMetricType mt = somt.getMetricType();
        SymbolicOspfType t;
        if (mt == OspfMetricType.E1) {
          t = new SymbolicOspfType(_enc, OspfType.E1);
        } else {
          t = new SymbolicOspfType(_enc, OspfType.E2);
        }
        BitVecExpr newValue = t.getBitVec();
        newValue =
            _enc.mkIf(
                curResult.getReturnAssignedValue(),
                curP.getData().getOspfType().getBitVec(),
                newValue);
        BitVecExpr x = createBitVecVariableWith(curP, "OSPF-TYPE", newValue);
        curP.getData().getOspfType().setBitVec(x);
        curResult = curResult.addChangedVariable("OSPF-TYPE", x);

      } else if (stmt instanceof SetLocalPreference) {
        curP.debug("SetLocalPreference");
        SetLocalPreference slp = (SetLocalPreference) stmt;
        LongExpr ie = slp.getLocalPreference();
        if (!slp.getEnableSmtVariable()) {
          ArithExpr newValue = applyLongExprModification(curP.getData().getLocalPref(), ie);
          newValue = _enc.mkIf(curResult.getReturnAssignedValue(), curP.getData().getLocalPref(), newValue);
          ArithExpr x = createArithVariableWith(curP, "LOCAL-PREF", newValue);
          curP.getData().setLocalPref(x);
          curResult = curResult.addChangedVariable("LOCAL-PREF", x);
        } else {
          // TODO: symbolic encoding for the configuration and the line enable
          ArithExpr newValue = applyLongExprModification(curP.getData().getLocalPref(), ie);
          newValue = _enc.mkIf(curResult.getReturnAssignedValue(), curP.getData().getLocalPref(), newValue);
          ArithExpr x = createArithVariableWith(curP, "LOCAL-PREF", newValue);
          curP.getData().setLocalPref(x);
          curResult = curResult.addChangedVariable("LOCAL-PREF", x);
        }

      } else if (stmt instanceof AddCommunity) {
        // curP.debug("AddCommunity");
        // AddCommunity ac = (AddCommunity) stmt;
        // Set<CommunityVar> comms = collectCommunityVars(_conf, ac.getExpr());
        //
        // BoolExpr lineEnable = ac.getConfigLineEnable();
        //
        // if (!ac.getEnableSmtVariable()) {
        //   for (CommunityVar cvar : comms) {
        //     BoolExpr newValue =
        //         _enc.mkIf(
        //             curResult.getReturnAssignedValue(),
        //             curP.getData().getCommunities().get(cvar),
        //             _enc.mkTrue());
        //     BoolExpr x = createBoolVariableWith(curP, cvar.getRegex(), newValue);
        //     curP.getData().getCommunities().put(cvar, x);
        //     curResult = curResult.addChangedVariable(cvar.getRegex(), x);
        //   }
        // } else {
        //   for (CommunityVar cvar : comms) {
        //     BoolExpr community = cvar.getLiteralValue().getConfigVarCommunity();
        //     BoolExpr community_origin = curP.getData().getCommunities().get(cvar);
        //     BoolExpr communityEqual = _enc.mkEq(community, community_origin);
        //     BoolExpr newValue =
        //         _enc.mkIf(
        //             // curResult.getReturnAssignedValue(),
        //             // communityEqual,
        //             // _enc.mkTrue());
        //             curResult.getReturnAssignedValue(),
        //             curP.getData().getCommunities().get(cvar),
        //             community);
        //     BoolExpr newX = createBoolVariableWith(curP, cvar.getRegex(), newValue);
        //     BoolExpr oldX = curP.getData().getCommunities().get(cvar);
        //     // BoolExpr x = newX;
        //     // curP.getData().getCommunities().put(cvar, x);
        //     // curResult = curResult.addChangedVariable(cvar.getRegex(), x);
        //     // NOTE: symbolic encoding for the line enable
        //     BoolExpr x = _enc.mkIf(lineEnable, newX, oldX);
        //     curP.getData().getCommunities().put(cvar, x);
        //     curResult = curResult.addChangedVariable(cvar.getRegex(), x);
        //   }
        // }

        curP.debug("AddCommunity");
        AddCommunity ac = (AddCommunity) stmt;
        Set<CommunityVar> comms = collectCommunityVars(_conf, ac.getExpr());

        BitVecExpr x = configCommunities(
            curP, curResult, ac.getEnableSmtVariable(), null, // ac.getConfigLineEnable(),
            comms, ac.getConfigVarPrefix(), ac.getClass().getName());
        curP.getData().setCommunitiesBitVec(x);
        curResult = curResult.addChangedVariable("COMMUNITIES", x);

      } else if (stmt instanceof SetCommunity) {
        // curP.debug("SetCommunity");
        // SetCommunity sc = (SetCommunity) stmt;
        // Set<CommunityVar> comms = collectCommunityVars(_conf, sc.getExpr());
        //
        // BoolExpr lineEnable = sc.getConfigLineEnable();
        //
        // if (!sc.getEnableSmtVariable()) {
        //   for (CommunityVar cvar : comms) {
        //     BoolExpr newValue =
        //         _enc.mkIf(
        //             curResult.getReturnAssignedValue(),
        //             curP.getData().getCommunities().get(cvar),
        //             _enc.mkTrue());
        //
        //     BoolExpr x = createBoolVariableWith(curP, cvar.getRegex(), newValue);
        //     curP.getData().getCommunities().put(cvar, x);
        //     curResult = curResult.addChangedVariable(cvar.getRegex(), x);
        //   }
        // } else {
        //   for (CommunityVar cvar : comms) {
        //     BoolExpr community = cvar.getLiteralValue().getConfigVarCommunity();
        //     BoolExpr community_origin = curP.getData().getCommunities().get(cvar);
        //     BoolExpr communityEqual = _enc.mkEq(community, community_origin);
        //     BoolExpr newValue =
        //         _enc.mkIf(
        //             // curResult.getReturnAssignedValue(),
        //             // communityEqual,
        //             // _enc.mkTrue());
        //             curResult.getReturnAssignedValue(),
        //             curP.getData().getCommunities().get(cvar),
        //             community);
        //     BoolExpr newX = createBoolVariableWith(curP, cvar.getRegex(), newValue);
        //     BoolExpr oldX = curP.getData().getCommunities().get(cvar);
        //     // BoolExpr x = newX;
        //     // curP.getData().getCommunities().put(cvar, x);
        //     // curResult = curResult.addChangedVariable(cvar.getRegex(), x);
        //     // NOTE: symbolic encoding for the enable line
        //     BoolExpr x = _enc.mkIf(lineEnable, newX, oldX);
        //     curP.getData().getCommunities().put(cvar, x);
        //     curResult = curResult.addChangedVariable(cvar.getRegex(), x);
        //   }
        // }
        //
        // // BUGFIX: set community to false for other community variables
        // for (CommunityVar cvar_other : curP.getData().getCommunities().keySet()) {
        //   // Skip those communities that are set by this statement
        //   if (comms.contains(cvar_other)) {
        //     continue;
        //   }
        //   // Skip regex community variables
        //   if (cvar_other.getType() == Type.REGEX) {
        //     continue;
        //   }
        //
        //   // Set other community variables to false
        //   BoolExpr newValue_other =
        //       _enc.mkIf(
        //           curResult.getReturnAssignedValue(),
        //           curP.getData().getCommunities().get(cvar_other),
        //           _enc.mkFalse());
        //   BoolExpr newX_other = createBoolVariableWith(curP, cvar_other.getRegex(), newValue_other);
        //   BoolExpr oldX_other = curP.getData().getCommunities().get(cvar_other);
        //   // BoolExpr x_other = newX_other;
        //   // curP.getData().getCommunities().put(cvar_other, x_other);
        //   // curResult = curResult.addChangedVariable(cvar_other.getRegex(), x_other);
        //   // NOTE: symbolic encoding for the enable line
        //   BoolExpr x_other = _enc.mkIf(lineEnable, newX_other, oldX_other);
        //   curP.getData().getCommunities().put(cvar_other, x_other);
        //   curResult = curResult.addChangedVariable(cvar_other.getRegex(), x_other);
        // }

        curP.debug("SetCommunity");
        SetCommunity sc = (SetCommunity) stmt;
        Set<CommunityVar> comms = collectCommunityVars(_conf, sc.getExpr());

        BitVecExpr x = configCommunities(
            curP, curResult, sc.getEnableSmtVariable(), null, // sc.getConfigLineEnable(),
            comms, sc.getConfigVarPrefix(), sc.getClass().getName());
        curP.getData().setCommunitiesBitVec(x);
        curResult = curResult.addChangedVariable("COMMUNITIES", x);

      } else if (stmt instanceof DeleteCommunity) {
        // curP.debug("DeleteCommunity");
        // DeleteCommunity dc = (DeleteCommunity) stmt;
        // Set<CommunityVar> comms = collectCommunityVars(_conf, dc.getExpr());
        // Set<CommunityVar> toDelete = new HashSet<>();
        //
        // // Find communities to delete
        // for (CommunityVar cvar : comms) {
        //   if (cvar.getType() == Type.REGEX) {
        //     toDelete.addAll(_enc.getCommunityDependencies().get(cvar));
        //   } else {
        //     toDelete.add(cvar);
        //   }
        // }
        //
        // BoolExpr lineEnable = dc.getConfigLineEnable();
        //
        // if (!dc.getEnableSmtVariable()) {
        //   for (CommunityVar cvar : toDelete) {
        //     BoolExpr newValue =
        //         _enc.mkIf(
        //             curResult.getReturnAssignedValue(),
        //             curP.getData().getCommunities().get(cvar),
        //             _enc.mkFalse());
        //     BoolExpr x = createBoolVariableWith(curP, cvar.getRegex(), newValue);
        //     curP.getData().getCommunities().put(cvar, x);
        //     curResult = curResult.addChangedVariable(cvar.getRegex(), x);
        //   }
        // } else {
        //   for (CommunityVar cvar : toDelete) {
        //     BoolExpr community = cvar.getLiteralValue().getConfigVarCommunity();
        //     BoolExpr community_origin = curP.getData().getCommunities().get(cvar);
        //     BoolExpr communityEqual = _enc.mkEq(community, community_origin);
        //     BoolExpr newValue =
        //         _enc.mkIf(
        //             // curResult.getReturnAssignedValue(),
        //             // communityEqual,
        //             // _enc.mkFalse());
        //             curResult.getReturnAssignedValue(),
        //             curP.getData().getCommunities().get(cvar),
        //             _enc.mkNot(community));
        //     BoolExpr newX = createBoolVariableWith(curP, cvar.getRegex(), newValue);
        //     BoolExpr oldX = curP.getData().getCommunities().get(cvar);
        //     // BoolExpr x = newX;
        //     // curP.getData().getCommunities().put(cvar, x);
        //     // curResult = curResult.addChangedVariable(cvar.getRegex(), x);
        //     // NOTE: symbolic encoding for the enable line
        //     BoolExpr x = _enc.mkIf(lineEnable, newX, oldX);
        //     curP.getData().getCommunities().put(cvar, x);
        //     curResult = curResult.addChangedVariable(cvar.getRegex(), x);
        //   }
        // }

        curP.debug("DeleteCommunity");
        DeleteCommunity dc = (DeleteCommunity) stmt;
        Set<CommunityVar> comms = collectCommunityVars(_conf, dc.getExpr());
        Set<CommunityVar> toDelete = new HashSet<>();

        for (CommunityVar cvar : comms) {
          if (cvar.getType() == Type.REGEX) {
            List<CommunityVar> deps = _enc.getCommunityDependencies().get(cvar);
            if (deps != null) {
              toDelete.addAll(deps);
            }
          } else {
            toDelete.add(cvar);
          }
        }

        BitVecExpr x = configCommunities(
            curP, curResult, dc.getEnableSmtVariable(), null, // dc.getConfigLineEnable(),
            toDelete, dc.getConfigVarPrefix(), dc.getClass().getName());
        curP.getData().setCommunitiesBitVec(x);
        curResult = curResult.addChangedVariable("COMMUNITIES", x);

      } else if (stmt instanceof PrependAsPath) {
        if (_proto.isBgp()) {
          curResult = prependAsPath(curP, curResult, (PrependAsPath) stmt);
        }

      } else if (stmt instanceof SetOrigin) {
        curP.debug("SetOrigin");
        curP.debug("Warning: use of unimplemented feature SetOrigin");

      } else if (stmt instanceof SetNextHop) {
        curP.debug("SetNextHop");
        if (_proto.isBgp() && curP.getData().getBgpState() != null) {
          NextHopExpr expr = ((SetNextHop) stmt).getExpr();
          BgpActivePeerConfig neighbor = getBgpNeighbor();
          BitVecExpr old = curP.getData().getBgpState().getNextHop();
          BitVecExpr value;
          if (expr instanceof SelfNextHop) {
            value = _enc.getCtx().mkBV(neighbor.getLocalIp().asLong(), 32);
          } else if (expr instanceof BgpPeerAddressNextHop) {
            value = _enc.getCtx().mkBV(neighbor.getPeerAddress().asLong(), 32);
          } else if (expr instanceof IpNextHop) {
            List<Ip> ips = ((IpNextHop) expr).getIps();
            if (ips.size() != 1) {
              throw new BatfishException("SMT BGP requires a single policy NEXT_HOP IP");
            }
            value = _enc.getCtx().mkBV(ips.get(0).asLong(), 32);
          } else if (expr instanceof UnchangedNextHop) {
            BitVecExpr original = _other.getBgpState().getNextHop();
            value =
                _graphEdge.isAbstract() || _other.isEnv()
                    ? old
                    : _enc.mkIf(_enc.mkEq(original, _enc.getCtx().mkBV(0, 32)), old, original);
          } else {
            throw new BatfishException("Unsupported SMT BGP next-hop expression: " + expr);
          }
          value = _enc.mkIf(curResult.getReturnAssignedValue(), old, value);
          BitVecExpr next = createBitVecVariableWith(curP, "NEXT-HOP", value);
          curP.getData().getBgpState().setNextHop(next);
          curResult = curResult.addChangedVariable("NEXT-HOP", next);
        }

      } else if (stmt instanceof SetCommunities) {
        curP.debug("SetCommunities");
        curP.debug("Warning: use of unimplemented feature SetCommunities");

      } else {

        String s = (_isExport ? "export" : "import");
        String msg =
            String.format(
                "Unimplemented feature %s for %s transfer function on interface %s",
                stmt.toString(), s, _graphEdge.toString());

        throw new BatfishException(msg);
      }
    }

    // If this is the outermost call, then we relate the variables
    if (curP.getInitialCall()) {
      curP.debug("InitialCall finalizing");

      // Apply the default action
      if (!doesReturn) {
        curP.debug("Applying default action: " + curP.getDefaultAccept());
        if (curP.getDefaultAccept()) {
          curResult = returnValue(curP, curResult, true);
        } else {
          curResult = returnValue(curP, curResult, false);
        }
      }
      BoolExpr related = relateVariables(curP, curResult);
      BoolExpr retValue =
          _enc.mkIf(curResult.getReturnValue(), related, _enc.mkNot(_current.getPermitted()));
      curResult = curResult.setReturnValue(retValue);
    }
    return curResult;
  }

  /** Bounded structural heuristic; an SSA equality preserves semantics when not inlined. */
  static boolean canInline(Expr expression) {
    java.util.ArrayDeque<Expr> pending = new java.util.ArrayDeque<>();
    pending.push(expression);
    int remaining = INLINE_NODE_BUDGET;
    while (!pending.isEmpty()) {
      Expr current = pending.pop();
      if (--remaining < 0 || current.getNumArgs() + pending.size() > remaining) {
        return false;
      }
      for (Expr argument : current.getArgs()) {
        pending.push(argument);
      }
    }
    return true;
  }

  /*
   * A collection of functions to create new SSA variables on-the-fly,
   * while also simultaneously setting their value based on an old value.
   */
  private ArithExpr createArithVariableWith(
      TransferParam<SymbolicRouteBV> p, String name, ArithExpr e) {
    ArithExpr eSimple = (ArithExpr) e.simplify();
    if (canInline(eSimple)) {
      p.debug(name + "=", eSimple);
      return eSimple;
    }
    String s = "SSA_" + name + generateId();
    ArithExpr x = _enc.getCtx().mkIntConst(s);
    // _enc.getAllVariables().add(x);
    BoolExpr eq = _enc.mkEq(x, eSimple);
    _enc.add(eq);
    p.debug(eq::toString);
    return x;
  }

  private BoolExpr createBoolVariableWith(TransferParam<SymbolicRouteBV> p, String name, BoolExpr e) {
    BoolExpr simpleE = (BoolExpr) e.simplify();
    if (canInline(simpleE)) {
      p.debug(name + "=", simpleE);
      return simpleE;
    }
    String s = "SSA_" + name + generateId();
    BoolExpr x = _enc.getCtx().mkBoolConst(s);
    // _enc.getAllVariables().add(x);
    BoolExpr eq = _enc.mkEq(x, simpleE);
    _enc.add(eq);
    p.debug(eq::toString);
    return x;
  }

  private BitVecExpr createBitVecVariableWith(
      TransferParam<SymbolicRouteBV> p, String name, BitVecExpr value) {
    if (canInline(value)) {
      p.debug(name + "=", value);
      return value;
    }
    String s = "SSA_" + name + generateId();
    BitVecExpr x = _enc.getCtx().mkBVConst(s, value.getSortSize());
    BoolExpr eq = _enc.mkEq(x, value);
    _enc.add(eq);
    p.debug(eq::toString);
    return x;
  }

  /*
   * Create a new variable representing the new prefix length after
   * applying the effect of aggregation.
   */
  private void computeIntermediatePrefixLen(TransferParam<SymbolicRouteBV> param) {
    ArithExpr prefixLen = param.getData().getPrefixLength();
    if (_isExport && _proto.isBgp()) {
      _aggregates = aggregateRoutes();
      if (!_aggregates.isEmpty()) {
        for (Map.Entry<Prefix, Boolean> entry : _aggregates.entrySet()) {
          Prefix p = entry.getKey();
          Boolean isSuppressed = entry.getValue();
          // TODO: Configuration GeneratedRoute -> SMT symbolic variables
          ArithExpr len = _enc.mkInt(p.getPrefixLength());
          BoolExpr relevantPfx = _enc.isRelevantFor(p, _enc.getSymbolicPacket().getDstIp());
          BoolExpr relevantLen = _enc.mkGt(param.getData().getPrefixLength(), len);
          BoolExpr relevant = _enc.mkAnd(relevantPfx, relevantLen, _enc.mkBool(isSuppressed));
          prefixLen = _enc.mkIf(relevant, len, prefixLen);
        }
        ArithExpr i = createArithVariableWith(param, "PREFIX-LEN", prefixLen);
        param.getData().setPrefixLength(i);
      }
    }
  }

  /** Initialize the output view without mutating the source used by MatchProtocol. */
  private void initializeProtocolAttributes(SymbolicRouteBV output) {
    if (_proto.isBgp()) {
      // The AS path is empty for locally originated and redistributed non-BGP routes.
      ArithExpr length = getOrDefault(output.getAsPathLength(), _enc.mkInt(0));
      boolean isEbgp = isEbgpExport();
      output.setAsPathLength(isEbgp ? _enc.mkSum(length, _enc.mkInt(1)) : length);
      if (isEbgp || output.getLocalPref() == null) {
        output.setLocalPref(_enc.mkInt(_enc.defaultLocalPref()));
      }
      if (_isExport) {
        output.setMed(_other.getExportMed(isEbgp));
      }
    } else if (_proto.isOspf()) {
      // An explicit redistribution metric can override this initial cost in the policy.
      ArithExpr cost = getOrDefault(output.getOspfCost(), _enc.mkInt(0));
      int interfaceCost = _isExport ? 0 : _iface.getOspfCost();
      output.setOspfCost(interfaceCost == 0 ? cost : _enc.mkSum(cost, _enc.mkInt(interfaceCost)));
      output.setAdminDist(_enc.defaultAdminDistance(_conf, Protocol.OSPF, output));
    }
  }

  private BoolExpr sourceIsInternal() {
    return _other.getBgpInternal() == null ? _enc.mkFalse() : _other.getBgpInternal();
  }

  private void initializeBgpNextHop(TransferParam<SymbolicRouteBV> p) {
    SymbolicBgpState state = p.getData().getBgpState();
    if (!_proto.isBgp() || state == null) {
      return;
    }
    BgpActivePeerConfig neighbor = getBgpNeighbor();
    if (_isExport) {
      BitVecExpr local = _enc.getCtx().mkBV(neighbor.getLocalIp().asLong(), 32);
      // Batfish's post-export default: preserve an iBGP next hop, otherwise use local IP.
      BitVecExpr original = state.getNextHop();
      state.setNextHop(
          !_graphEdge.isAbstract()
              ? local
              : _enc.mkIf(_enc.mkEq(original, _enc.getCtx().mkBV(0, 32)), local, original));
    } else if (_other.isEnv()) {
      // External environment routes arrive from the configured eBGP neighbor.
      state.setNextHop(_enc.getCtx().mkBV(neighbor.getPeerAddress().asLong(), 32));
    }
  }

  private BoolExpr relateBgpState(TransferParam<SymbolicRouteBV> p) {
    SymbolicBgpState output = _current.getBgpState();
    SymbolicBgpState input = p.getData().getBgpState();
    if (!_proto.isBgp() || output == null || input == null) {
      return _enc.mkTrue();
    }
    BgpActivePeerConfig neighbor = getBgpNeighbor();
    BitVecExpr originator = input.getOriginator();
    BitVecExpr clusters = input.getClusters();
    BoolExpr fromClient = input.getReceivedFromClient();
    BitVecExpr empty = _enc.getCtx().mkBV(0, _enc.getEncoder().getClusterWidth());
    if (_isExport) {
      BitVecExpr localId =
          _enc.getCtx().mkBV(_conf.getDefaultVrf().getBgpProcess().getRouterId().asLong(), 32);
      BoolExpr reflecting = _graphEdge.isAbstract() ? sourceIsInternal() : _enc.mkFalse();
      originator = _enc.mkIf(reflecting, originator, localId);
      if (neighbor.getClusterId() != null) {
        clusters =
            _enc.getCtx()
                .mkBVOR(
                    clusters,
                    _enc.getEncoder().clusterMask(Collections.singleton(neighbor.getClusterId())));
      }
      clusters = _enc.mkIf(reflecting, clusters, empty);
    } else {
      fromClient =
          _enc.mkBool(
              _graphEdge.isAbstract()
                  && neighbor.getIpv4UnicastAddressFamily().getRouteReflectorClient());
      if (!_graphEdge.isAbstract()) {
        clusters = empty;
        originator = _enc.getCtx().mkBV(0, 32);
      }
    }
    return _enc.mkAnd(
        _enc.mkEq(output.getNextHop(), input.getNextHop()),
        _enc.mkEq(output.getOriginator(), originator),
        _enc.mkEq(output.getClusters(), clusters),
        _enc.mkEq(output.getReceivedFromClient(), fromClient));
  }

  public BoolExpr compute() {
    SymbolicRouteBV o = new SymbolicRouteBV(_other);
    TransferParam<SymbolicRouteBV> p = new TransferParam<>(o, Encoder.ENABLE_DEBUGGING);

    // compute aggregate route with suppress aggregate
    computeIntermediatePrefixLen(p);

    initializeBgpNextHop(p);
    initializeBgpCommunities(p);
    if (!_isExport && _proto.isBgp()) {
      p.getData()
          .setAdminDist(
              _enc.mkInt(
                  _conf
                      .getDefaultVrf()
                      .getBgpProcess()
                      .getAdminCost(
                          _graphEdge.isAbstract() ? RoutingProtocol.IBGP : RoutingProtocol.BGP)));
    }

    initializeProtocolAttributes(o);

    TransferResult<BoolExpr, BoolExpr> result = compute(_statements, p, initialResult());
    return result.getReturnValue();
  }
}
