package org.batfish.minesweeper.smt;

import static org.junit.Assert.assertEquals;

import com.microsoft.z3.BoolExpr;
import com.microsoft.z3.Context;
import com.microsoft.z3.FuncDecl;
import com.microsoft.z3.IntExpr;
import com.microsoft.z3.Solver;
import com.microsoft.z3.Status;
import java.io.PrintWriter;
import java.io.StringWriter;
import org.junit.Test;

public class SmtEncodingWriterTest {
  @Test
  public void streamedAssertionsRoundTripWithoutLosingDeclarationsOrSemantics() {
    try (Context ctx = new Context()) {
      IntExpr value = ctx.mkIntConst("name with spaces");
      BoolExpr ssa = ctx.mkBoolConst("SSA_UNREGISTERED");
      FuncDecl predicate = ctx.mkFuncDecl("predicate", ctx.getIntSort(), ctx.getBoolSort());
      BoolExpr[] original = {
        ctx.mkEq(ssa, ctx.mkGt(value, ctx.mkInt(10))),
        ctx.mkOr(ssa, (BoolExpr) predicate.apply(value)),
        ctx.mkEq(ctx.mkBVConst("bits", 32), ctx.mkBV(123, 32)),
        ctx.mkTrue()
      };
      StringWriter output = new StringWriter();
      SmtEncodingWriter.write(ctx, original, new PrintWriter(output));
      BoolExpr[] roundTrip = ctx.parseSMTLIB2String(output.toString(), null, null, null, null);
      Solver solver = ctx.mkSolver();
      solver.add(ctx.mkXor(ctx.mkAnd(original), ctx.mkAnd(roundTrip)));
      assertEquals(Status.UNSATISFIABLE, solver.check());
      solver.reset();
      solver.add(roundTrip);
      assertEquals(Status.SATISFIABLE, solver.check());
    }
  }
}
