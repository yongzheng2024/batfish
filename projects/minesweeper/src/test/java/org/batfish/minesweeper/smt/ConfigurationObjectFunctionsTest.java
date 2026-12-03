package org.batfish.minesweeper.smt;

import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertNotEquals;
import static org.junit.Assert.assertNotNull;
import static org.junit.Assert.assertSame;
import static org.junit.Assert.assertTrue;

import com.microsoft.z3.ArithExpr;
import com.microsoft.z3.BitVecExpr;
import com.microsoft.z3.BoolExpr;
import com.microsoft.z3.Context;
import com.microsoft.z3.Expr;
import com.microsoft.z3.IntExpr;
import com.microsoft.z3.Solver;
import com.microsoft.z3.Status;
import java.util.HashSet;
import java.util.Set;
import org.batfish.minesweeper.Protocol;
import org.junit.Test;

public final class ConfigurationObjectFunctionsTest {
  private static RouteInterface route(Context ctx, String name, int communityWidth) {
    SymbolicRouteBV route = new SymbolicRouteBV(name, Protocol.BGP);
    route.setPermitted(ctx.mkBoolConst(name + "_permitted"));
    route.setPrefixLength(ctx.mkIntConst(name + "_prefixLength"));
    route.setMetric(ctx.mkIntConst(name + "_metric"));
    route.setMed(ctx.mkIntConst(name + "_med"));
    route.setLocalPref(ctx.mkIntConst(name + "_localPref"));
    if (communityWidth > 0) {
      route.setCommunitiesBitVec(ctx.mkBVConst(name + "_communities", communityWidth));
    }
    return new RouteInterface(route, ctx.mkBVConst(name + "_destination", 32));
  }

  private static void check(Context ctx, Status expected, BoolExpr... clauses) {
    Solver solver = ctx.mkSolver();
    com.microsoft.z3.Params limits = ctx.mkParams();
    limits.add("timeout", 30000);
    limits.add("macro_finder", true);
    solver.setParameters(limits);
    solver.add(clauses);
    assertEquals(expected, solver.check());
  }

  private static Set<String> constants(Expr... expressions) {
    Set<String> result = new HashSet<>();
    for (Expr expression : expressions) {
      // The pinned Java enum predates the native library's uninterpreted-kind value.
      // Inspect scalar leaf expressions without depending on that unstable enum ordinal.
      if (expression.getNumArgs() == 0
          && (expression instanceof BoolExpr
              || expression instanceof ArithExpr
              || expression instanceof BitVecExpr)
          && !expression.isNumeral()
          && !expression.toString().equals("true")
          && !expression.toString().equals("false")) {
        result.add(expression.toString());
      }
      result.addAll(constants(expression.getArgs()));
    }
    return result;
  }

  @Test
  public void testNativeObjectCompiledOnceAndDefinedBeyondConnections() {
    try (Context ctx = new Context()) {
      ConfigurationObjectFunctions objects = new ConfigurationObjectFunctions(ctx);
      ConfigurationObjectFunctions.ObjectId id =
          new ConfigurationObjectFunctions.ObjectId(
              "r0", ConfigurationObjectFunctions.Kind.PREFIX_LIST, "MATCH");
      BoolExpr enabled = objects.request(id);
      java.util.concurrent.atomic.AtomicInteger compilations =
          new java.util.concurrent.atomic.AtomicInteger();
      java.util.function.Function<Expr[], Expr> body =
          parameters -> {
            compilations.incrementAndGet();
            return ctx.mkITE(ctx.mkTrue(), ctx.mkEq(parameters[1], ctx.mkInt(24)), ctx.mkFalse());
          };
      for (int i = 0; i < 2; i++) {
        objects.defineNative(
            id,
            new com.microsoft.z3.Sort[] {ctx.mkBitVecSort(32), ctx.getIntSort()},
            ctx.getBoolSort(),
            new String[] {"network", "length"},
            java.util.Collections.emptySet(),
            body);
      }
      assertEquals(1, compilations.get());
      // The registry retains the first compiler expression; it must not simplify the body.
      assertTrue(objects.getDefinitions().get(id).body.isITE());
      BoolExpr definition = objects.getDefinitions().get(id).constraint;
      BoolExpr notYetConnected = objects.prefixList("r0", "MATCH", ctx.mkBV(0, 32), ctx.mkInt(16));
      check(ctx, Status.UNSATISFIABLE, definition, ctx.mkNot(enabled), notYetConnected);
      check(ctx, Status.SATISFIABLE, definition, enabled, notYetConnected);
      assertEquals(1, objects.getDeclarations().size());
    }
  }

  @Test(expected = IllegalArgumentException.class)
  public void testNativeObjectCannotCaptureConnectionState() {
    try (Context ctx = new Context()) {
      ConfigurationObjectFunctions objects = new ConfigurationObjectFunctions(ctx);
      ConfigurationObjectFunctions.ObjectId id =
          new ConfigurationObjectFunctions.ObjectId(
              "r0", ConfigurationObjectFunctions.Kind.COMMUNITY_LIST, "MATCH");
      objects.defineNative(
          id,
          new com.microsoft.z3.Sort[] {ctx.mkBitVecSort(1)},
          ctx.getBoolSort(),
          new String[] {"communities"},
          java.util.Collections.emptySet(),
          parameters -> ctx.mkBoolConst("connection_up"));
    }
  }

  @Test
  public void testPrefixSharingDeviceIsolationAndLengthObservation() {
    try (Context ctx = new Context()) {
      ConfigurationObjectFunctions functions = new ConfigurationObjectFunctions(ctx);
      BitVecExpr prefix = ctx.mkBV(0xcb007100L, 32);
      BoolExpr first = functions.prefixList("r0", "PL_IN", prefix, ctx.mkInt(24));
      BoolExpr same = functions.prefixList("r0", "PL_IN", ctx.mkBV(0xcb0071ffL, 32), ctx.mkInt(24));
      BoolExpr otherLength = functions.prefixList("r0", "PL_IN", prefix, ctx.mkInt(25));
      BoolExpr otherDevice = functions.prefixList("r1", "PL_IN", prefix, ctx.mkInt(24));
      assertEquals("Function_r0_prefix_list_PL_IN", first.getFuncDecl().getName().toString());
      assertEquals(first.getFuncDecl(), same.getFuncDecl());
      assertEquals(2, functions.getDeclarations().size());
      check(ctx, Status.UNSATISFIABLE, first, ctx.mkNot(same));
      check(ctx, Status.SATISFIABLE, first, ctx.mkNot(otherLength), ctx.mkNot(otherDevice));
    }
  }

  @Test
  public void testCanonicalPrefixPreservesNativeRangeMatching() {
    try (Context ctx = new Context()) {
      ConfigurationObjectFunctions functions = new ConfigurationObjectFunctions(ctx);
      BitVecExpr query = ctx.mkBVConst("destination", 32);
      BitVecExpr rule = ctx.mkBVConst("rule_network", 32);
      IntExpr routeLength = ctx.mkIntConst("route_length");
      IntExpr ruleLength = ctx.mkIntConst("rule_length");
      // Native ge/le matching implies rule length <= route length <= 32.
      BoolExpr legal =
          ctx.mkAnd(
              ctx.mkGe(ruleLength, ctx.mkInt(0)),
              ctx.mkLe(ruleLength, routeLength),
              ctx.mkLe(routeLength, ctx.mkInt(32)));
      BoolExpr nativeMatch =
          ctx.mkEq(
              functions.canonicalPrefix(query, ruleLength),
              functions.canonicalPrefix(rule, ruleLength));
      BoolExpr moduleMatch =
          ctx.mkEq(
              functions.canonicalPrefix(functions.canonicalPrefix(query, routeLength), ruleLength),
              functions.canonicalPrefix(rule, ruleLength));
      check(ctx, Status.UNSATISFIABLE, legal, ctx.mkXor(nativeMatch, moduleMatch));
      check(
          ctx,
          Status.UNSATISFIABLE,
          ctx.mkNot(ctx.mkEq(functions.canonicalPrefix(query, ctx.mkInt(0)), ctx.mkBV(0, 32))));
      check(
          ctx,
          Status.UNSATISFIABLE,
          ctx.mkNot(ctx.mkEq(functions.canonicalPrefix(query, ctx.mkInt(32)), query)));
    }
  }

  @Test
  public void testCommunityUsesCurrentExpressionWithoutAnAlias() {
    try (Context ctx = new Context()) {
      ConfigurationObjectFunctions functions = new ConfigurationObjectFunctions(ctx);
      BitVecExpr incoming = ctx.mkBVConst("native_community", 2);
      BitVecExpr updated = ctx.mkBVOR(incoming, ctx.mkBV(1, 2));
      BoolExpr match = functions.communityList("r0", "MATCH", updated);
      assertEquals(updated, match.getArgs()[0]);
      assertEquals(constants(incoming), constants(match));
      BoolExpr equivalent = functions.communityList("r0", "MATCH", ctx.mkBV(1, 2));
      check(
          ctx,
          Status.UNSATISFIABLE,
          ctx.mkEq(incoming, ctx.mkBV(0, 2)),
          match,
          ctx.mkNot(equivalent));
      BoolExpr independent = functions.communityList("r1", "MATCH", updated);
      check(ctx, Status.SATISFIABLE, match, ctx.mkNot(independent));
    }
  }

  @Test(expected = IllegalArgumentException.class)
  public void testMissingCommunityDictionaryIsExplicitlyUnsupported() {
    try (Context ctx = new Context()) {
      new ConfigurationObjectFunctions(ctx).communityList("r0", "MATCH", null);
    }
  }

  @Test(expected = IllegalArgumentException.class)
  public void testOneObjectCannotChangeCommunityWidth() {
    try (Context ctx = new Context()) {
      ConfigurationObjectFunctions functions = new ConfigurationObjectFunctions(ctx);
      functions.communityList("r0", "MATCH", ctx.mkBV(0, 2));
      functions.communityList("r0", "MATCH", ctx.mkBV(0, 3));
    }
  }

  @Test
  public void testNamesPreserveIdentityWithoutDelimiterCollisions() {
    ConfigurationObjectFunctions.ObjectId a =
        new ConfigurationObjectFunctions.ObjectId(
            "r0_route_map", ConfigurationObjectFunctions.Kind.PREFIX_LIST, "MATCH");
    ConfigurationObjectFunctions.ObjectId b =
        new ConfigurationObjectFunctions.ObjectId(
            "r0", ConfigurationObjectFunctions.Kind.ROUTE_MAP, "prefix_list_MATCH");
    assertNotEquals(a, b);
    assertNotEquals(a.getFunctionName(), b.getFunctionName());
    assertEquals("r0_route_map", a.getDevice());
    assertEquals("MATCH", a.getName());
    assertSame(ConfigurationObjectFunctions.Kind.PREFIX_LIST, a.getKind());
    assertFalse(a.getFunctionName().contains("|"));
  }

  @Test
  public void testRouteResultBindsOnlyNativePolicyResultAndActiveCalls() {
    try (Context ctx = new Context()) {
      ConfigurationObjectFunctions functions = new ConfigurationObjectFunctions(ctx);
      RouteInterface input = route(ctx, "native_input", 2);
      RouteInterface nativeResult = route(ctx, "native_policy", 2);
      ConfigurationObjectFunctions.RouteMapApplication call =
          functions.routeMap("r0", "IMPORT", input);
      BoolExpr active = ctx.mkBoolConst("native_availability");
      BoolExpr binding = call.bindNativeResult(nativeResult, active);
      check(
          ctx,
          Status.UNSATISFIABLE,
          binding,
          active,
          nativeResult.getPermitted(),
          ctx.mkNot(ctx.mkEq(call.getMetric(), nativeResult.getMetric())));
      check(
          ctx,
          Status.UNSATISFIABLE,
          binding,
          active,
          ctx.mkNot(nativeResult.getPermitted()),
          call.getAccepted());
      check(
          ctx,
          Status.SATISFIABLE,
          binding,
          ctx.mkNot(active),
          ctx.mkNot(nativeResult.getPermitted()),
          call.getAccepted());
      assertEquals(6, call.getValue().getNumArgs());
      check(
          ctx,
          Status.UNSATISFIABLE,
          binding,
          active,
          nativeResult.getPermitted(),
          ctx.mkNot(ctx.mkEq(call.getCommunities(), nativeResult.getCommunities())));
      Set<String> original =
          constants(
              input.getDestinationIp(),
              input.getPrefixLength(),
              input.getMetric(),
              input.getMed(),
              input.getLocalPref(),
              input.getCommunities(),
              nativeResult.getPermitted(),
              nativeResult.getMetric(),
              nativeResult.getMed(),
              nativeResult.getLocalPref(),
              nativeResult.getCommunities(),
              active);
      assertEquals(original, constants(binding));
    }
  }

  @Test
  public void testRejectedResultsDoNotCompareNativePayloads() {
    try (Context ctx = new Context()) {
      ConfigurationObjectFunctions functions = new ConfigurationObjectFunctions(ctx);
      RouteInterface input = route(ctx, "native_input", 1);
      RouteInterface first = route(ctx, "native_first", 1);
      RouteInterface second = route(ctx, "native_second", 1);
      ConfigurationObjectFunctions.RouteMapApplication call =
          functions.routeMap("r0", "IMPORT", input);
      assertEquals(6, call.getValue().getNumArgs());
      assertNotNull(call.getCommunities());
      assertEquals("Result_route", call.getValue().getSort().toString());
      check(
          ctx,
          Status.SATISFIABLE,
          call.bindNativeResult(first, ctx.mkTrue()),
          call.bindNativeResult(second, ctx.mkTrue()),
          ctx.mkNot(first.getPermitted()),
          ctx.mkNot(second.getPermitted()),
          ctx.mkNot(ctx.mkEq(first.getMetric(), second.getMetric())));
      check(
          ctx,
          Status.UNSATISFIABLE,
          call.bindNativeResult(first, ctx.mkTrue()),
          call.bindNativeResult(second, ctx.mkTrue()),
          first.getPermitted(),
          ctx.mkNot(second.getPermitted()));
      ConfigurationObjectFunctions.RouteMapApplication other =
          functions.routeMap("r1", "IMPORT", input);
      check(ctx, Status.SATISFIABLE, call.getAccepted(), ctx.mkNot(other.getAccepted()));
    }
  }

  @Test(expected = IllegalArgumentException.class)
  public void testMissingCommunityFieldIsRejected() {
    try (Context ctx = new Context()) {
      new ConfigurationObjectFunctions(ctx).routeMap("r0", "IMPORT", route(ctx, "input", 0));
    }
  }

  @Test(expected = IllegalArgumentException.class)
  public void testDifferentCommunitySchemasCannotShareResultType() {
    try (Context ctx = new Context()) {
      ConfigurationObjectFunctions functions = new ConfigurationObjectFunctions(ctx);
      functions.routeMap("r0", "IMPORT", route(ctx, "first", 1));
      functions.routeMap("r1", "IMPORT", route(ctx, "second", 2));
    }
  }

  @Test(expected = IllegalArgumentException.class)
  public void testMissingPolicyFieldDoesNotBecomeAnUnconstrainedVariable() {
    try (Context ctx = new Context()) {
      SymbolicRouteBV incomplete = new SymbolicRouteBV("native_incomplete", Protocol.BGP);
      incomplete.setPermitted(ctx.mkTrue());
      incomplete.setPrefixLength(ctx.mkInt(24));
      incomplete.setMetric(ctx.mkInt(1));
      new ConfigurationObjectFunctions(ctx)
          .routeMap("r0", "IMPORT", new RouteInterface(incomplete, ctx.mkBV(0, 32)));
    }
  }

  @Test
  public void testDatatypeWorksWithExistingSolverTacticsAndSmtRoundTrip() {
    try (Context ctx = new Context()) {
      ConfigurationObjectFunctions functions = new ConfigurationObjectFunctions(ctx);
      RouteInterface input = route(ctx, "native_input", 2);
      ConfigurationObjectFunctions.RouteMapApplication call =
          functions.routeMap("r0", "IMPORT", input);
      Solver solver =
          ctx.mkSolver(
              ctx.then(
                  ctx.mkTactic("simplify"),
                  ctx.mkTactic("propagate-values"),
                  ctx.mkTactic("solve-eqs"),
                  ctx.mkTactic("bit-blast"),
                  ctx.mkTactic("smt")));
      com.microsoft.z3.Params limits = ctx.mkParams();
      limits.add("timeout", 10000);
      solver.setParameters(limits);
      solver.add(
          call.bindNativeResult(input, ctx.mkTrue()),
          input.getPermitted(),
          ctx.mkEq(input.getMetric(), ctx.mkInt(7)),
          ctx.mkGe(input.getPrefixLength(), ctx.mkInt(0)),
          ctx.mkLe(input.getPrefixLength(), ctx.mkInt(32)));
      assertEquals(Status.SATISFIABLE, solver.check());
      Solver exporter = ctx.mkSolver();
      exporter.add(solver.getAssertions());
      String exported = exporter.toString();
      assertTrue(exported.contains("Function_r0_route_map_IMPORT"));
      assertTrue(exported.contains("declare-datatypes"));
      try (Context reader = new Context()) {
        Solver roundTrip = reader.mkSolver();
        roundTrip.add(reader.parseSMTLIB2String(exported, null, null, null, null));
        assertEquals(Status.SATISFIABLE, roundTrip.check());
      }
      solver.add(ctx.mkNot(ctx.mkEq(call.getMetric(), ctx.mkInt(7))));
      assertEquals(Status.UNSATISFIABLE, solver.check());
    }
  }
}
