package org.batfish.minesweeper.smt;

import static org.batfish.minesweeper.smt.ProgrammableTransferTest.check;
import static org.batfish.minesweeper.smt.ProgrammableTransferTest.environment;
import static org.batfish.minesweeper.smt.ProgrammableTransferTest.guarantee;
import static org.batfish.minesweeper.smt.ProgrammableTransferTest.project;
import static org.batfish.minesweeper.smt.ProgrammableTransferTest.save;
import static org.batfish.minesweeper.smt.ProgrammableTransferTest.saveSeed;
import static org.batfish.minesweeper.smt.ProgrammableTransferTest.simplify;
import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertNull;
import static org.junit.Assert.fail;

import com.google.common.collect.ImmutableSet;
import com.microsoft.z3.BoolExpr;
import com.microsoft.z3.Context;
import com.microsoft.z3.Expr;
import com.microsoft.z3.Solver;
import com.microsoft.z3.Status;
import java.io.IOException;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Paths;
import java.util.Arrays;
import java.util.HashSet;
import java.util.List;
import java.util.Set;
import java.util.stream.Collectors;
import org.batfish.datamodel.Ip;
import org.batfish.datamodel.IpWildcard;
import org.batfish.minesweeper.Graph;
import org.batfish.minesweeper.question.HeaderQuestion;
import org.junit.Rule;
import org.junit.Test;
import org.junit.rules.TemporaryFolder;

/** Export fixture checked against the hand-authored SMT relation before compiler integration. */
public final class ProgrammableExportTest {
  @Rule public TemporaryFolder temp = new TemporaryFolder();

  private Encoder encode(Graph graph) throws IOException {
    return encode(graph, false, false);
  }

  private Encoder encode(Graph graph, boolean open, boolean overflow) throws IOException {
    Files.createDirectories(Paths.get(System.getenv("SMT_DIRECTORY_PREFIX")));
    Encoder.createOutputDirectory();
    HeaderQuestion q = new HeaderQuestion();
    q.setFullEncoding(true);
    q.setModelOverflow(overflow);
    q.setDstIps(ImmutableSet.of(IpWildcard.parse("203.0.113.0/24")));
    Encoder e = new Encoder(graph, q, ImmutableSet.of());
    if (open) {
      e.getMainSlice().openExport("r1", "to-r0");
    }
    e.computeEncoding();
    return e;
  }

  @Test
  public void testNativeExportBaseline() throws IOException {
    Encoder e = encode(FullEncodingTest.graph(temp, false, true));
    try {
      Context c = e.getCtx();
      check(c, Status.SATISFIABLE, c.mkAnd(e.getSolver().getAssertions()), environment(e));
      check(
          c,
          Status.UNSATISFIABLE,
          c.mkAnd(e.getSolver().getAssertions()),
          environment(e),
          guarantee(e));
      saveSeed(
          "export_original_encoding.smt2",
          c,
          e.getSolver().getAssertions(),
          environment(e),
          guarantee(e));
    } finally {
      e._smtWriter.close();
      e.getCtx().close();
    }
  }

  private static ModuleInvocation selected(Encoder e) {
    List<ModuleInvocation> calls =
        e.getMainSlice().getModuleInvocations().stream()
            .filter(call -> call.getProgrammable() != null)
            .collect(Collectors.toList());
    assertEquals(1, calls.size());
    assertEquals(ModuleInvocation.Direction.EXPORT, calls.get(0).getDirection());
    return calls.get(0);
  }

  @Test
  public void testDefaultExportAndProtocolBoundary() throws IOException {
    Encoder e = encode(FullEncodingTest.graph(temp), true, false);
    try {
      Context c = e.getCtx();
      ModuleInvocation call = selected(e);
      assertNull(call.getPolicyName());
      ProgrammableTransfer p = call.getProgrammable();
      RouteInterface in = p.getSymbolicEncoding().getPolicyInput();
      RouteInterface raw = call.getInput();
      RouteInterface out = call.getOutput();
      // Native export defaults belong before the open policy, not after its output.
      assertEquals(c.mkInt(0), in.getMed());
      assertEquals(c.mkInt(100), in.getLocalPref());
      check(
          c,
          Status.UNSATISFIABLE,
          c.mkNot(c.mkEq(in.getMetric(), c.mkAdd(raw.getMetric(), c.mkInt(1)))));
      BoolExpr local =
          c.mkAnd(call.guard(c), c.mkAnd(call.getSideConstraints(c).toArray(new BoolExpr[0])));
      BoolExpr active = c.mkAnd(local, p.getEnabled(), out.getPermitted());
      check(
          c, Status.UNSATISFIABLE, active, c.mkNot(c.mkEq(out.getAdminDist(), raw.getAdminDist())));
      check(c, Status.UNSATISFIABLE, active, c.mkLe(out.getMetric(), raw.getMetric()));
      // No hardcoded receiver AD on export; no second mandatory AS-path increment.
      check(
          c,
          Status.SATISFIABLE,
          active,
          c.mkEq(raw.getAdminDist(), c.mkInt(99)),
          c.mkEq(out.getAdminDist(), c.mkInt(99)),
          c.mkEq(raw.getMetric(), c.mkInt(2)),
          c.mkEq(out.getMetric(), c.mkInt(3)),
          c.mkEq(out.getMed(), c.mkInt(7)),
          c.mkEq(out.getLocalPref(), c.mkInt(200)));
      check(c, Status.SATISFIABLE, local, p.getEnabled(), c.mkNot(call.getInvoked()));
      check(
          c,
          Status.UNSATISFIABLE,
          local,
          p.getEnabled(),
          c.mkNot(call.getInvoked()),
          out.getPermitted());
      BoolExpr network = c.mkAnd(e.getSolver().getAssertions());
      check(c, Status.SATISFIABLE, network, environment(e), c.mkNot(p.getEnabled()), guarantee(e));
      check(
          c,
          Status.SATISFIABLE,
          network,
          environment(e),
          p.getEnabled(),
          c.mkNot(out.getPermitted()));
      check(
          c,
          Status.UNSATISFIABLE,
          network,
          p.getEnabled(),
          c.mkNot(out.getPermitted()),
          c.mkNot(c.mkEq(out.getMetric(), c.mkInt(0))));
      // Initial verification explicitly uses the native default export, without pinning repair.
      int count = e.getSolver().getAssertions().length;
      e.verify();
      String text =
          new String(
              Files.readAllBytes(Paths.get(e.getDirectoryName(), "smt_encoding.smt2")),
              StandardCharsets.UTF_8);
      BoolExpr exported = c.mkAnd(c.parseSMTLIB2String(text, null, null, null, null));
      check(c, Status.UNSATISFIABLE, exported, p.getEnabled());
      check(c, Status.SATISFIABLE, exported, environment(e), guarantee(e));
      assertEquals(count, e.getSolver().getAssertions().length);
      try {
        e.getMainSlice().openImport("r0", "to-r1");
        fail("late selection");
      } catch (IllegalStateException expected) {
      }
    } finally {
      e._smtWriter.close();
      e.getCtx().close();
    }
  }

  @Test
  public void testExportOverflowAndSelection() throws IOException {
    Encoder e = encode(FullEncodingTest.graph(temp, false, true), true, true);
    try {
      Context c = e.getCtx();
      ModuleInvocation call = selected(e);
      RouteInterface out = call.getOutput();
      BoolExpr base =
          c.mkAnd(
              c.mkAnd(e.getSolver().getAssertions()),
              environment(e),
              call.getProgrammable().getEnabled(),
              out.getPermitted(),
              c.mkEq(out.getMed(), c.mkInt(0)),
              c.mkEq(out.getLocalPref(), c.mkInt(100)));
      check(c, Status.SATISFIABLE, base, c.mkEq(out.getMetric(), c.mkInt(255)));
      check(c, Status.UNSATISFIABLE, base, c.mkEq(out.getMetric(), c.mkInt(256)));
    } finally {
      e._smtWriter.close();
      e.getCtx().close();
    }
    HeaderQuestion q = new HeaderQuestion();
    q.setFullEncoding(true);
    q.setDstIps(ImmutableSet.of(IpWildcard.parse("203.0.113.0/24")));
    Encoder.createOutputDirectory();
    e = new Encoder(FullEncodingTest.graph(temp), q, ImmutableSet.of());
    try {
      try {
        e.getMainSlice().openExport("missing", "to-r0");
        fail("missing router");
      } catch (IllegalArgumentException expected) {
      }
      e.getMainSlice().openImport("r0", "to-r1");
      try {
        e.getMainSlice().openExport("r1", "to-r0");
        fail("two selected calls");
      } catch (IllegalStateException expected) {
      }
    } finally {
      e._smtWriter.close();
      e.getCtx().close();
    }
    q = new HeaderQuestion();
    q.setFullEncoding(false);
    q.setDstIps(ImmutableSet.of(IpWildcard.parse("203.0.113.0/24")));
    Encoder.createOutputDirectory();
    e = new Encoder(FullEncodingTest.graph(temp), q, ImmutableSet.of());
    try {
      try {
        e.getMainSlice().openExport("r1", "to-r0");
        fail("requires full encoding");
      } catch (IllegalArgumentException expected) {
      }
    } finally {
      e._smtWriter.close();
      e.getCtx().close();
    }
  }

  @Test
  public void testExportRepairAndFunctionalSubspec() throws IOException {
    Encoder nativeEncoder = encode(FullEncodingTest.graph(temp, false, true));
    Encoder e = encode(FullEncodingTest.graph(temp, false, true), true, false);
    try {
      Context c = e.getCtx();
      ModuleInvocation call = selected(e);
      ProgrammableTransfer p = call.getProgrammable();
      assertEquals("FAULTY_EXPORT", call.getPolicyName());
      BoolExpr[] old =
          Arrays.stream(nativeEncoder.getSolver().getAssertions())
              .map(x -> (BoolExpr) x.translate(c))
              .toArray(BoolExpr[]::new);
      BoolExpr network = c.mkAnd(e.getSolver().getAssertions());
      BoolExpr closed =
          (BoolExpr)
              network.substitute(
                  new Expr[] {p.getEnabled(), call.getInvoked()},
                  new Expr[] {c.mkFalse(), call.getInvocationCondition()});
      check(c, Status.UNSATISFIABLE, c.mkXor(c.mkAnd(old), closed));
      BoolExpr env = environment(e);
      BoolExpr goal = guarantee(e);
      check(c, Status.SATISFIABLE, network, env, c.mkNot(p.getEnabled()));
      check(c, Status.UNSATISFIABLE, network, env, c.mkNot(p.getEnabled()), goal);
      check(c, Status.SATISFIABLE, network, env, p.getEnabled(), goal);
      // Query-local modes on the same solver must not leave contradictory enable assertions.
      Solver solver = e.getSolver();
      solver.push();
      try {
        solver.add(env, goal);
        solver.push();
        solver.add(c.mkNot(p.getEnabled()));
        assertEquals(Status.UNSATISFIABLE, solver.check());
        solver.pop();
        solver.push();
        solver.add(p.getEnabled());
        assertEquals(Status.SATISFIABLE, solver.check());
        solver.pop();
      } finally {
        solver.pop();
      }
      saveSeed("export_original_encoding.smt2", c, old, env, goal);
      saveSeed("export_modified_encoding.smt2", c, e.getSolver().getAssertions(), env, goal);
      saveSeed(
          "export_native_mode.smt2",
          c,
          e.getSolver().getAssertions(),
          env,
          goal,
          c.mkNot(p.getEnabled()));
      saveSeed(
          "export_symbolic_mode.smt2", c, e.getSolver().getAssertions(), env, goal, p.getEnabled());
      RouteInterface in = p.getSymbolicEncoding().getPolicyInput();
      RouteInterface out = call.getOutput();
      String name = out.getRecordName() + "_programmable_in_";
      Expr prefix = c.mkBVConst(name + "prefix", 32);
      Expr metric = c.mkIntConst(name + "metric");
      Expr med = c.mkIntConst(name + "med");
      Expr lp = c.mkIntConst(name + "localPref");
      Expr prefixExpr =
          c.mkBVAND(
              in.getDestinationIp(),
              c.mkBVSHL(
                  c.mkBV(-1, 32),
                  c.mkBVSub(
                      c.mkBV(32, 32),
                      c.mkInt2BV(32, (com.microsoft.z3.IntExpr) in.getPrefixLength()))));
      BoolExpr[] defs = {
        c.mkEq(prefix, prefixExpr),
        c.mkEq(metric, in.getMetric()),
        c.mkEq(med, in.getMed()),
        c.mkEq(lp, in.getLocalPref())
      };
      Set<Expr> keep =
          new HashSet<>(
              Arrays.asList(
                  prefix,
                  in.getPermitted(),
                  in.getPrefixLength(),
                  metric,
                  med,
                  lp,
                  call.getInvoked(),
                  out.getPermitted(),
                  out.getMetric(),
                  out.getMed(),
                  out.getLocalPref(),
                  out.getPrefixLength(),
                  out.getAdminDist()));
      BoolExpr base = c.mkAnd(network, env, p.getEnabled(), c.mkAnd(defs));
      // Only propagate solver-proved constants and retain their equalities before elimination.
      // This is equivalent preprocessing, not an additional assumption about inputs or the goal.
      BoolExpr reducedBase = simplify(c, base);
      check(c, Status.UNSATISFIABLE, c.mkXor(base, reducedBase));
      BoolExpr raw =
          c.mkAnd(
              project(c, reducedBase, keep),
              c.mkNot(project(c, c.mkAnd(reducedBase, c.mkNot(goal)), keep)));
      BoolExpr compact = simplify(c, raw);
      saveSeed(
          "export_functional_seed.smt2",
          c,
          e.getSolver().getAssertions(),
          env,
          goal,
          p.getEnabled(),
          c.mkAnd(defs));
      save("export_functional_subspec_raw.smt2", c, raw);
      save("export_functional_subspec.smt2", c, compact);
      check(c, Status.UNSATISFIABLE, c.mkXor(raw, compact));
      check(c, Status.SATISFIABLE, base, compact);
      check(c, Status.UNSATISFIABLE, base, compact, c.mkNot(goal));
      BoolExpr expected =
          c.mkAnd(
              c.mkEq(prefix, c.mkBV(Ip.parse("203.0.113.0").asLong(), 32)),
              in.getPermitted(),
              c.mkEq(in.getPrefixLength(), c.mkInt(24)),
              c.mkEq(metric, c.mkInt(3)),
              c.mkEq(med, c.mkInt(0)),
              c.mkEq(lp, c.mkInt(100)),
              call.getInvoked(),
              out.getPermitted(),
              c.mkEq(out.getMetric(), c.mkInt(3)),
              c.mkEq(out.getMed(), c.mkInt(0)),
              c.mkEq(out.getLocalPref(), c.mkInt(100)),
              c.mkEq(out.getPrefixLength(), c.mkInt(24)),
              c.mkEq(out.getAdminDist(), c.mkInt(20)));
      check(c, Status.UNSATISFIABLE, c.mkXor(compact, expected));
    } finally {
      nativeEncoder._smtWriter.close();
      nativeEncoder.getCtx().close();
      e._smtWriter.close();
      e.getCtx().close();
    }
  }
}
