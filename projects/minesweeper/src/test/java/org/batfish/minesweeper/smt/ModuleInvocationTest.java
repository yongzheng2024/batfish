package org.batfish.minesweeper.smt;

import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertNull;
import static org.junit.Assert.assertSame;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableMap;
import com.microsoft.z3.BoolExpr;
import com.microsoft.z3.Context;
import com.microsoft.z3.Solver;
import com.microsoft.z3.Status;
import org.batfish.datamodel.Interface;
import org.batfish.minesweeper.GraphEdge;
import org.batfish.minesweeper.Protocol;
import org.junit.Test;

public final class ModuleInvocationTest {
  private static SymbolicRouteBV route(Context ctx, String name) {
    SymbolicRouteBV route = new SymbolicRouteBV(name, Protocol.BGP);
    route.setPermitted(ctx.mkBoolConst(name + "_permitted"));
    route.setPrefixLength(ctx.mkIntConst(name + "_prefixLength"));
    route.setMetric(ctx.mkIntConst(name + "_metric"));
    return route;
  }

  @Test
  public void testViewBorrowsExpressionsAndPreservesAbsentFields() {
    try (Context ctx = new Context()) {
      SymbolicRouteBV record = route(ctx, "input");
      RouteInterface view = new RouteInterface(record, ctx.mkBVConst("dst-ip", 32));
      assertSame(record.getPermitted(), view.getPermitted());
      assertSame(record.getPrefixLength(), view.getPrefixLength());
      assertSame(record.getMetric(), view.getMetric());
      assertNull(view.getLocalPref());
      assertNull(view.getMed());
      assertNull(view.getCommunities());
      assertNull(view.getAdminDist());
      // A later imperative SSA update must not change the captured boundary expressions.
      record.setMetric(ctx.mkInt(9));
      record.setPermitted(ctx.mkFalse());
      assertEquals(ctx.mkIntConst("input_metric"), view.getMetric());
      assertEquals(ctx.mkBoolConst("input_permitted"), view.getPermitted());
    }
  }

  @Test
  public void testGuardPreservesAcceptRejectAndInactiveSemantics() {
    try (Context ctx = new Context()) {
      SymbolicRouteBV input = route(ctx, "input");
      SymbolicRouteBV output = route(ctx, "output");
      BoolExpr operational = ctx.mkBoolConst("operational");
      BoolExpr invoked = ctx.mkAnd(operational, input.getPermitted());
      BoolExpr accept = ctx.mkBoolConst("policy_accept");
      BoolExpr transfer =
          ctx.mkAnd(
              ctx.mkEq(output.getPermitted(), accept),
              ctx.mkImplies(accept, ctx.mkEq(output.getMetric(), input.getMetric())));
      SymbolicRouteBV result = new SymbolicRouteBV(input);
      result.setPermitted(accept);
      ModuleInvocation call =
          new ModuleInvocation(
              new GraphEdge(
                  Interface.builder().setName("eth0").build(), null, "r0", null, false, false),
              ModuleInvocation.Direction.IMPORT,
              "IMPORT",
              new RouteInterface(input, ctx.mkBVConst("dst-ip", 32)),
              new RouteInterface(output, ctx.mkBVConst("dst-ip", 32)),
              invoked,
              new TransferEncoding(
                  new RouteInterface(input, ctx.mkBVConst("dst-ip", 32)),
                  new RouteInterface(result, ctx.mkBVConst("dst-ip", 32)),
                  ImmutableList.of(),
                  ImmutableMap.of(),
                  ctx.mkTrue(),
                  transfer));
      BoolExpr guarded = call.guard(ctx);
      Solver solver = ctx.mkSolver();
      solver.add(
          ctx.mkXor(
              guarded,
              ctx.mkAnd(
                  ctx.mkImplies(invoked, transfer),
                  ctx.mkImplies(ctx.mkNot(invoked), ctx.mkNot(output.getPermitted())))));
      assertEquals(Status.UNSATISFIABLE, solver.check());

      // Covers all guard/accept combinations, not only the active accepting case.
      for (boolean active : new boolean[] {false, true}) {
        for (boolean accepted : new boolean[] {false, true}) {
          solver = ctx.mkSolver();
          solver.add(
              guarded,
              ctx.mkEq(invoked, ctx.mkBool(active)),
              ctx.mkEq(accept, ctx.mkBool(accepted)));
          assertEquals(Status.SATISFIABLE, solver.check());
          solver.push();
          solver.add(ctx.mkNot(ctx.mkEq(output.getPermitted(), ctx.mkBool(active && accepted))));
          assertEquals(Status.UNSATISFIABLE, solver.check());
          solver.pop();
          if (!active || !accepted) {
            // Rejection does not accidentally equate the input and output payloads.
            solver.add(ctx.mkNot(ctx.mkEq(output.getMetric(), input.getMetric())));
            assertEquals(Status.SATISFIABLE, solver.check());
          }
        }
      }
    }
  }
}
