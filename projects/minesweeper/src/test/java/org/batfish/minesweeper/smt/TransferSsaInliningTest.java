package org.batfish.minesweeper.smt;

import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertTrue;

import com.microsoft.z3.ArithExpr;
import com.microsoft.z3.Context;
import org.batfish.minesweeper.TransferParam;
import org.junit.Test;

public class TransferSsaInliningTest {
  @Test(timeout = 5000)
  public void sharedExpressionDoesNotRequireRenderingAnExpandedTree() {
    try (Context ctx = new Context()) {
      ArithExpr expression = ctx.mkIntConst("route_metric");
      assertTrue(TransferSSA.canInline(expression));
      for (int i = 0; i < 100; i++) {
        expression = ctx.mkAdd(expression, expression);
      }
      assertFalse(TransferSSA.canInline(expression));
    }
  }

  @Test
  public void disabledDebugDoesNotEvaluateOrRenderMessages() {
    TransferParam<SymbolicRouteBV> param = new TransferParam<>(null, false);
    param.debug(
        () -> {
          throw new AssertionError("message evaluated while debug is disabled");
        });
    param.debug(
        "expression: ",
        new Object() {
          @Override
          public String toString() {
            throw new AssertionError("expression rendered while debug is disabled");
          }
        });
  }
}
