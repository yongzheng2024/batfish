package org.batfish.minesweeper.smt;

import com.microsoft.z3.BoolExpr;
import com.microsoft.z3.Context;
import com.microsoft.z3.Expr;
import com.microsoft.z3.FuncDecl;
import java.io.PrintWriter;
import java.util.ArrayDeque;
import java.util.Arrays;
import java.util.HashSet;
import java.util.Map;
import java.util.Set;
import java.util.TreeMap;

/** Streams the encoder's quantifier-free, built-in-sort assertions without a whole-solver dump. */
final class SmtEncodingWriter {
  private SmtEncodingWriter() {}

  static void write(Context context, BoolExpr[] assertions, PrintWriter writer) {
    Set<Integer> visited = new HashSet<>();
    Set<Integer> declarationsSeen = new HashSet<>();
    Map<String, FuncDecl> declarations = new TreeMap<>();
    ArrayDeque<Expr> pending = new ArrayDeque<>(Arrays.asList(assertions));
    while (!pending.isEmpty()) {
      Expr expression = pending.pop();
      if (!visited.add(expression.getId()) || expression.isNumeral()) {
        continue;
      }
      if (!expression.isApp()) {
        throw new IllegalArgumentException("SMT export requires quantifier-free expressions");
      }
      FuncDecl declaration = expression.getFuncDecl();
      if (declarationsSeen.add(declaration.getId())) {
        // Compare with an uninterpreted declaration instead of relying on Java/native enum
        // numbers, which differ for uninterpreted symbols in the bundled Z3 binding/runtime.
        FuncDecl uninterpreted =
            context.mkFuncDecl(
                declaration.getName(), declaration.getDomain(), declaration.getRange());
        if (declaration.equals(uninterpreted)) {
          declarations.put(declaration.toString(), declaration);
        }
      }
      for (Expr child : expression.getArgs()) {
        pending.push(child);
      }
    }
    declarations.keySet().forEach(writer::println);
    for (BoolExpr assertion : assertions) {
      writer.print("(assert ");
      writer.print(assertion);
      writer.println(")");
    }
  }
}
