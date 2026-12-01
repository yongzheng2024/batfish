package org.batfish.minesweeper.smt;

import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertNull;
import static org.junit.Assert.assertTrue;
import static org.junit.Assert.fail;

import com.google.common.collect.ImmutableSet;
import com.microsoft.z3.ApplyResult;
import com.microsoft.z3.BoolExpr;
import com.microsoft.z3.Context;
import com.microsoft.z3.Expr;
import com.microsoft.z3.Goal;
import com.microsoft.z3.Model;
import com.microsoft.z3.Params;
import com.microsoft.z3.Solver;
import com.microsoft.z3.Status;
import java.io.IOException;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Paths;
import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collections;
import java.util.Deque;
import java.util.HashSet;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Objects;
import java.util.Set;
import org.batfish.datamodel.Ip;
import org.batfish.datamodel.IpWildcard;
import org.batfish.minesweeper.Graph;
import org.batfish.minesweeper.GraphEdge;
import org.batfish.minesweeper.question.HeaderQuestion;
import org.junit.Rule;
import org.junit.Test;
import org.junit.rules.TemporaryFolder;

/**
 * Three-router eBGP demo: restore both ECMP next hops after one import policy rejects the route.
 */
public final class ProgrammableTransferTest {
  @Rule public TemporaryFolder temp = new TemporaryFolder();

  private Encoder encode(Graph graph, boolean open) throws IOException {
    return encode(graph, open, false);
  }

  private Encoder encode(Graph graph, boolean open, boolean overflow) throws IOException {
    return encode(graph, open, overflow, false);
  }

  private Encoder encode(Graph graph, boolean open, boolean overflow, boolean fullRepair)
      throws IOException {
    Files.createDirectories(
        Paths.get(Objects.requireNonNull(System.getenv("SMT_DIRECTORY_PREFIX"))));
    Encoder.createOutputDirectory();
    HeaderQuestion q = new HeaderQuestion();
    q.setFullEncoding(!fullRepair);
    q.setFullRepair(fullRepair);
    q.setModelOverflow(overflow);
    q.setDstIps(ImmutableSet.of(IpWildcard.parse("203.0.113.0/24")));
    Encoder encoder = new Encoder(graph, q, ImmutableSet.of());
    if (open) {
      encoder.getMainSlice().openImport("r0", "to-r1");
    }
    encoder.computeEncoding();
    return encoder;
  }

  private static ModuleInvocation selected(Encoder e) {
    List<ModuleInvocation> selected = new ArrayList<>();
    for (ModuleInvocation call : e.getMainSlice().getModuleInvocations()) {
      if (call.getProgrammable() != null) {
        selected.add(call);
      }
    }
    assertEquals(1, selected.size());
    return selected.get(0);
  }

  static BoolExpr environment(Encoder e) {
    Context c = e.getCtx();
    List<BoolExpr> assumptions = new ArrayList<>();
    for (SymbolicRouteBV route : e.getMainSlice().getLogicalGraph().getEnvironmentVars().values()) {
      assumptions.add(route.getPermitted());
      assumptions.add(c.mkEq(route.getPrefixLength(), c.mkInt(24)));
      assumptions.add(c.mkEq(route.getMetric(), c.mkInt(2)));
      assumptions.add(c.mkEq(route.getMed(), c.mkInt(0)));
    }
    return c.mkAnd(assumptions.toArray(new BoolExpr[0]));
  }

  static BoolExpr guarantee(Encoder e) {
    Context c = e.getCtx();
    EncoderSlice slice = e.getMainSlice();
    SymbolicRouteBV best = slice.getSymbolicDecisions().getBestNeighbor().get("r0");
    List<BoolExpr> goals = new ArrayList<>();
    Collections.addAll(
        goals,
        best.getPermitted(),
        c.mkEq(best.getPrefixLength(), c.mkInt(24)),
        c.mkEq(best.getMetric(), c.mkInt(3)),
        c.mkEq(best.getMed(), c.mkInt(0)),
        c.mkEq(best.getLocalPref(), c.mkInt(100)),
        c.mkEq(best.getAdminDist(), c.mkInt(20)));
    for (GraphEdge edge : slice.getGraph().getEdgeMap().get("r0")) {
      goals.add(slice.getSymbolicDecisions().getControlForwarding().get("r0", edge));
    }
    return c.mkAnd(goals.toArray(new BoolExpr[0]));
  }

  static void save(String filename, Context ctx, BoolExpr formula) throws IOException {
    saveSeed(filename, ctx, new BoolExpr[] {formula});
  }

  static void saveSeed(String filename, Context ctx, BoolExpr[] network, BoolExpr... extra)
      throws IOException {
    String root = System.getenv("TEST_UNDECLARED_OUTPUTS_DIR");
    if (root == null) {
      return;
    }
    Solver s = ctx.mkSolver();
    s.add(network);
    s.add(extra);
    Files.write(
        Paths.get(root, filename), (s + "\n(check-sat)\n").getBytes(StandardCharsets.UTF_8));
  }

  static void check(Context ctx, Status expected, BoolExpr... constraints) {
    Solver s = ctx.mkSolver();
    Params params = ctx.mkParams();
    params.add("timeout", 30000);
    s.setParameters(params);
    s.add(constraints);
    assertEquals(expected, s.check());
  }

  @Test
  public void testFullRepairIncludesEverySupportedCallWithIndependentSwitches() throws IOException {
    Encoder nativeEncoder = encode(FullEncodingTest.graph(temp, true), false);
    Encoder opened = encode(FullEncodingTest.graph(temp, true), false, false, true);
    try {
      Context c = opened.getCtx();
      assertTrue(opened.getMainSlice().getFullRepair());
      assertTrue(opened.getMainSlice().getOptimizations().getFullEncoding());
      List<ModuleInvocation> calls = opened.getMainSlice().getModuleInvocations();
      assertEquals(nativeEncoder.getMainSlice().getModuleInvocations().size(), calls.size());
      assertTrue(calls.size() > 1);
      List<Expr> from = new ArrayList<>();
      List<Expr> to = new ArrayList<>();
      List<BoolExpr> flags = new ArrayList<>();
      List<BoolExpr> repairModes = new ArrayList<>();
      Set<Expr> distinctFlags = new HashSet<>();
      for (ModuleInvocation call : calls) {
        assertTrue(call.getProgrammable() != null);
        BoolExpr flag = call.getProgrammable().getEnabled();
        flags.add(flag);
        assertTrue(distinctFlags.add(flag));
        from.add(flag);
        to.add(c.mkFalse());
        from.add(call.getInvoked());
        to.add(call.getInvocationCondition());
        // Repair only the faulty import, keeping every other included block native.
        boolean target =
            call.getDirection() == ModuleInvocation.Direction.IMPORT
                && call.getEdge().getRouter().equals("r0")
                && call.getEdge().getStart().getName().equals("to-r1");
        repairModes.add(target ? flag : c.mkNot(flag));
      }
      BoolExpr network = c.mkAnd(opened.getSolver().getAssertions());
      BoolExpr old =
          c.mkAnd(
              Arrays.stream(nativeEncoder.getSolver().getAssertions())
                  .map(x -> (BoolExpr) x.translate(c))
                  .toArray(BoolExpr[]::new));
      BoolExpr closed =
          (BoolExpr) network.substitute(from.toArray(new Expr[0]), to.toArray(new Expr[0]));
      check(c, Status.UNSATISFIABLE, c.mkXor(old, closed));
      check(
          c,
          Status.SATISFIABLE,
          network,
          environment(opened),
          guarantee(opened),
          c.mkAnd(repairModes.toArray(new BoolExpr[0])));
      // A future block need not be a route-map invocation to receive verification defaults.
      BoolExpr otherBlock = c.mkBoolConst("other_block_programmable_enabled");
      opened.registerProgrammableEnable(otherBlock);
      flags.add(otherBlock);
      int before = opened.getSolver().getAssertions().length;
      opened.verify();
      String text =
          new String(
              Files.readAllBytes(Paths.get(opened.getDirectoryName(), "smt_encoding.smt2")),
              StandardCharsets.UTF_8);
      BoolExpr verification = c.mkAnd(c.parseSMTLIB2String(text, null, null, null, null));
      check(c, Status.SATISFIABLE, verification, environment(opened));
      check(c, Status.UNSATISFIABLE, verification, c.mkOr(flags.toArray(new BoolExpr[0])));
      check(c, Status.UNSATISFIABLE, verification, environment(opened), guarantee(opened));
      assertEquals(before, opened.getSolver().getAssertions().length);
    } finally {
      nativeEncoder._smtWriter.close();
      nativeEncoder.getCtx().close();
      opened._smtWriter.close();
      opened.getCtx().close();
    }
  }

  @Test
  public void testSelectionValidation() throws IOException {
    Files.createDirectories(
        Paths.get(Objects.requireNonNull(System.getenv("SMT_DIRECTORY_PREFIX"))));
    for (boolean full : new boolean[] {false, true}) {
      HeaderQuestion q = new HeaderQuestion();
      q.setFullEncoding(full);
      q.setDstIps(ImmutableSet.of(IpWildcard.parse("203.0.113.0/24")));
      Encoder.createOutputDirectory();
      Encoder e = new Encoder(FullEncodingTest.graph(temp), q, ImmutableSet.of());
      try {
        EncoderSlice slice = e.getMainSlice();
        if (!full) {
          // Mutating the question cannot restore fields already elided during construction.
          q.setFullEncoding(true);
          expectSelectionFailure(() -> slice.openImport("r0", "to-r1"));
        } else {
          expectSelectionFailure(() -> slice.openImport("missing", "to-r1"));
          expectSelectionFailure(() -> slice.openImport("r0", "missing"));
          slice.openImport("r0", "to-r1");
          expectSelectionFailure(() -> slice.openImport("r0", "to-r2"));
          e.computeEncoding();
          expectSelectionFailure(() -> slice.openImport("r0", "to-r1"));
        }
      } finally {
        e._smtWriter.close();
        e.getCtx().close();
      }
    }
  }

  private static void expectSelectionFailure(Runnable action) {
    try {
      action.run();
      fail("Expected an invalid programmable selection to fail");
    } catch (IllegalArgumentException | IllegalStateException expected) {
    }
  }

  @Test
  public void testRelationalTransferMatchesManualFormula() throws IOException {
    Encoder opened = encode(FullEncodingTest.graph(temp, true), true);
    try {
      Context c = opened.getCtx();
      ModuleInvocation call = selected(opened);
      ProgrammableTransfer p = call.getProgrammable();
      RouteInterface out = call.getOutput();
      RouteInterface in = call.getInput();
      // Independently reconstruct the hand-reviewed local formula, without network or guarantee.
      BoolExpr nativeCall =
          (BoolExpr)
              c.mkITE(
                  call.getInvocationCondition(),
                  call.getEncoding().getRelation(),
                  c.mkNot(out.getPermitted()));
      BoolExpr expected =
          c.mkAnd(
              c.mkEq(call.getInvoked(), call.getInvocationCondition()),
              c.mkImplies(c.mkNot(p.getEnabled()), nativeCall),
              c.mkImplies(
                  c.mkAnd(p.getEnabled(), c.mkNot(call.getInvoked())), c.mkNot(out.getPermitted())),
              c.mkImplies(
                  c.mkAnd(p.getEnabled(), out.getPermitted()),
                  c.mkAnd(
                      c.mkEq(out.getPrefixLength(), in.getPrefixLength()),
                      c.mkEq(out.getAdminDist(), c.mkInt(20)),
                      c.mkGe(out.getMetric(), in.getMetric()))));
      BoolExpr actual =
          c.mkAnd(call.guard(c), c.mkAnd(call.getSideConstraints(c).toArray(new BoolExpr[0])));
      check(c, Status.UNSATISFIABLE, c.mkXor(expected, actual));
      RouteInterface exposed = p.getSymbolicEncoding().getPolicyResult();
      assertEquals(out.getPermitted(), exposed.getPermitted());
      assertEquals(out.getMetric(), exposed.getMetric());
      assertEquals(out.getMed(), exposed.getMed());
      assertEquals(out.getLocalPref(), exposed.getLocalPref());
      check(c, Status.SATISFIABLE, actual, p.getEnabled(), c.mkNot(call.getInvoked()));
      check(
          c,
          Status.UNSATISFIABLE,
          actual,
          p.getEnabled(),
          c.mkNot(call.getInvoked()),
          out.getPermitted());
      BoolExpr network = c.mkAnd(opened.getSolver().getAssertions());
      for (Expr field : new Expr[] {out.getMetric(), out.getMed(), out.getLocalPref()}) {
        long upper = field.equals(out.getMetric()) ? 65536L : 4294967296L;
        check(
            c,
            Status.UNSATISFIABLE,
            network,
            p.getEnabled(),
            c.mkLt((com.microsoft.z3.ArithExpr) field, c.mkInt(0)));
        check(
            c,
            Status.UNSATISFIABLE,
            network,
            p.getEnabled(),
            c.mkGe((com.microsoft.z3.ArithExpr) field, c.mkInt(upper)));
      }
      check(
          c,
          Status.SATISFIABLE,
          network,
          environment(opened),
          p.getEnabled(),
          c.mkNot(out.getPermitted()));
      check(
          c,
          Status.UNSATISFIABLE,
          network,
          p.getEnabled(),
          c.mkNot(out.getPermitted()),
          c.mkNot(c.mkEq(out.getMed(), c.mkInt(0))));
    } finally {
      opened._smtWriter.close();
      opened.getCtx().close();
    }
  }

  @Test
  public void testOverflowStillApplies() throws IOException {
    Encoder opened = encode(FullEncodingTest.graph(temp, true), true, true);
    try {
      Context c = opened.getCtx();
      ModuleInvocation call = selected(opened);
      RouteInterface out = call.getOutput();
      BoolExpr base =
          c.mkAnd(
              c.mkAnd(opened.getSolver().getAssertions()),
              environment(opened),
              call.getProgrammable().getEnabled(),
              out.getPermitted(),
              c.mkEq(out.getLocalPref(), c.mkInt(100)),
              c.mkEq(out.getMed(), c.mkInt(0)));
      check(c, Status.SATISFIABLE, base, c.mkEq(out.getMetric(), c.mkInt(255)));
      check(c, Status.UNSATISFIABLE, base, c.mkEq(out.getMetric(), c.mkInt(256)));
    } finally {
      opened._smtWriter.close();
      opened.getCtx().close();
    }
  }

  @Test
  public void testInitialVerificationClosesSwitchWithoutPinningRepair() throws IOException {
    Encoder opened = encode(FullEncodingTest.graph(temp, true), true);
    try {
      Context c = opened.getCtx();
      BoolExpr enabled = selected(opened).getProgrammable().getEnabled();
      Solver solver = opened.getSolver();
      int count = solver.getAssertions().length;
      // Encoder.verify currently exports the verification query; solve the exported SMT explicitly.
      opened.verify();
      String exported =
          new String(
              Files.readAllBytes(Paths.get(opened.getDirectoryName(), "smt_encoding.smt2")),
              StandardCharsets.UTF_8);
      BoolExpr verification = c.mkAnd(c.parseSMTLIB2String(exported, null, null, null, null));
      check(c, Status.SATISFIABLE, verification, environment(opened));
      check(c, Status.UNSATISFIABLE, verification, enabled);
      check(c, Status.UNSATISFIABLE, verification, environment(opened), guarantee(opened));
      assertEquals(count, solver.getAssertions().length);
      // Switch query-local constraints on the same solver; never append true to a pinned false.
      solver.push();
      try {
        solver.add(environment(opened), guarantee(opened));
        solver.push();
        try {
          solver.add(c.mkNot(enabled));
          assertEquals(Status.UNSATISFIABLE, solver.check());
        } finally {
          solver.pop();
        }
        solver.push();
        try {
          solver.add(enabled);
          assertEquals(Status.SATISFIABLE, solver.check());
        } finally {
          solver.pop();
        }
      } finally {
        solver.pop();
      }
      assertEquals(count, solver.getAssertions().length);
    } finally {
      opened._smtWriter.close();
      opened.getCtx().close();
    }
  }

  @Test
  public void testSwitchAndFunctionalSubspec() throws IOException {
    Encoder nativeEncoder = encode(FullEncodingTest.graph(temp, true), false);
    // Config AST nodes store context-owned parameters; use independent graphs/contexts.
    Encoder opened = encode(FullEncodingTest.graph(temp, true), true);
    try {
      Context c = opened.getCtx();
      ModuleInvocation call = selected(opened);
      ProgrammableTransfer p = call.getProgrammable();
      BoolExpr network = c.mkAnd(opened.getSolver().getAssertions());
      BoolExpr[] oldAssertions =
          Arrays.stream(nativeEncoder.getSolver().getAssertions())
              .map(expr -> (BoolExpr) expr.translate(c))
              .toArray(BoolExpr[]::new);
      BoolExpr old = c.mkAnd(oldAssertions);
      // The new invocation coordinate is a definition, not an extra independent choice.
      BoolExpr closed =
          (BoolExpr)
              network
                  .substitute(
                      new Expr[] {p.getEnabled(), call.getInvoked()},
                      new Expr[] {c.mkFalse(), call.getInvocationCondition()})
                  .simplify();
      check(c, Status.UNSATISFIABLE, c.mkXor(old, closed));
      BoolExpr assumptions = environment(opened);
      BoolExpr goal = guarantee(opened);
      check(c, Status.SATISFIABLE, network, assumptions, c.mkNot(p.getEnabled()));
      check(c, Status.UNSATISFIABLE, network, assumptions, c.mkNot(p.getEnabled()), goal);
      check(c, Status.SATISFIABLE, network, assumptions, p.getEnabled(), goal);
      saveSeed("original_encoding.smt2", c, oldAssertions, assumptions, goal);
      saveSeed("modified_encoding.smt2", c, opened.getSolver().getAssertions(), assumptions, goal);
      saveSeed(
          "native_mode.smt2",
          c,
          opened.getSolver().getAssertions(),
          assumptions,
          goal,
          c.mkNot(p.getEnabled()));
      saveSeed(
          "symbolic_mode.smt2",
          c,
          opened.getSolver().getAssertions(),
          assumptions,
          goal,
          p.getEnabled());
      RouteInterface input = p.getSymbolicEncoding().getPolicyInput();
      RouteInterface output = call.getOutput();
      assertNull(input.getCommunities());
      // Only scalar constants are used. In particular, no positive-arity policy functions remain.
      Set<Expr> networkConstants = constants(network);
      Set<Expr> oldConstants = constants(old);
      networkConstants.removeAll(oldConstants);
      assertEquals(
          new HashSet<>(Arrays.asList(p.getEnabled(), call.getInvoked())), networkConstants);

      Expr[] outputs = {
        output.getPermitted(), output.getMetric(), output.getMed(), output.getLocalPref()
      };
      Set<Expr> keepOutputs = new HashSet<>(Arrays.asList(outputs));
      BoolExpr base = c.mkAnd(network, assumptions, p.getEnabled());
      BoolExpr outputRaw =
          c.mkAnd(
              project(c, base, keepOutputs),
              c.mkNot(project(c, c.mkAnd(base, c.mkNot(goal)), keepOutputs)));
      BoolExpr outputContract = simplify(c, outputRaw);
      save("output_only_subspec_raw.smt2", c, outputRaw);
      save("output_only_subspec.smt2", c, outputContract);
      check(c, Status.UNSATISFIABLE, c.mkXor(outputRaw, outputContract));
      BoolExpr expectedOutput =
          c.mkAnd(
              output.getPermitted(),
              c.mkEq(output.getMetric(), c.mkInt(3)),
              c.mkEq(output.getMed(), c.mkInt(0)),
              c.mkEq(output.getLocalPref(), c.mkInt(100)));
      check(c, Status.UNSATISFIABLE, c.mkXor(outputContract, expectedOutput));

      // The prefix coordinate is only needed by the projected interface, not by the core transfer.
      Expr inPrefix = c.mkBVConst(output.getRecordName() + "_programmable_in_prefix", 32);
      Expr prefixExpr =
          c.mkBVAND(
              opened.getMainSlice().getSymbolicPacket().getDstIp(),
              c.mkBVSHL(
                  c.mkBV(-1, 32),
                  c.mkBVSub(
                      c.mkBV(32, 32),
                      c.mkInt2BV(32, (com.microsoft.z3.IntExpr) input.getPrefixLength()))));
      BoolExpr prefixDefinition = c.mkEq(inPrefix, prefixExpr);
      BoolExpr ioBase = c.mkAnd(base, prefixDefinition);
      Set<Expr> keep = new HashSet<>(keepOutputs);
      Collections.addAll(
          keep,
          inPrefix,
          input.getPermitted(),
          input.getPrefixLength(),
          input.getMetric(),
          input.getMed(),
          input.getLocalPref(),
          call.getInvoked(),
          output.getPrefixLength(),
          output.getAdminDist());
      BoolExpr raw =
          c.mkAnd(
              project(c, ioBase, keep), c.mkNot(project(c, c.mkAnd(ioBase, c.mkNot(goal)), keep)));
      BoolExpr contract = simplify(c, raw);
      saveSeed(
          "functional_seed.smt2",
          c,
          opened.getSolver().getAssertions(),
          assumptions,
          goal,
          p.getEnabled(),
          prefixDefinition);
      save("functional_subspec_raw.smt2", c, raw);
      save("functional_subspec.smt2", c, contract);
      check(c, Status.UNSATISFIABLE, c.mkXor(raw, contract));
      check(c, Status.SATISFIABLE, ioBase, contract);
      check(c, Status.UNSATISFIABLE, ioBase, contract, c.mkNot(goal));
      check(c, Status.UNSATISFIABLE, c.mkXor(project(c, contract, keepOutputs), outputContract));
      BoolExpr expected =
          c.mkAnd(
              expectedOutput,
              input.getPermitted(),
              call.getInvoked(),
              c.mkEq(inPrefix, c.mkBV(Ip.parse("203.0.113.0").asLong(), 32)),
              c.mkEq(input.getPrefixLength(), c.mkInt(24)),
              c.mkEq(input.getMetric(), c.mkInt(3)),
              c.mkEq(input.getMed(), c.mkInt(0)),
              c.mkEq(input.getLocalPref(), c.mkInt(100)),
              c.mkEq(output.getPrefixLength(), c.mkInt(24)),
              c.mkEq(output.getAdminDist(), c.mkInt(20)));
      check(c, Status.UNSATISFIABLE, c.mkXor(contract, expected));
      String artifactRoot = System.getenv("TEST_UNDECLARED_OUTPUTS_DIR");
      if (artifactRoot != null) {
        Files.write(
            Paths.get(artifactRoot, "specification.txt"),
            String.join(
                    "\n",
                    "Three modeled routers: r1 (AS65001) -- r0 (AS65000) -- r2 (AS65002).",
                    "Both external inputs: 203.0.113.0/24, permitted, path length 2, MED 0.",
                    "Fault: r0's import from r1 sets local preference 900 and rejects.",
                    "Guarantee: both ECMP next hops, length 3, MED 0, LP 100, AD 20.",
                    "Open only r0:to-r1 IMPORT. Other calls remain native.",
                    "Reuse native IMPORT attributes, domains, zero defaults and protocol handling.",
                    "Only enabled and equality-defined invoked variables are new in the core"
                        + " encoding.",
                    "No policy functions or duplicate output attributes/domains are introduced.",
                    "The prepend-only capability forbids shortening the input path.",
                    "original/native mode with guarantee: UNSAT. Open mode: SAT.",
                    "functional_subspec retains input, invocation and output coordinates.",
                    "output_only_subspec retains the earlier fixed-input output slice.",
                    "Raw/compact XOR and whole-network counterexample checks are UNSAT.",
                    "Single-call relational abstraction; no shared-function or multi-prefix"
                        + " synthesis claim.",
                    "")
                .getBytes(StandardCharsets.UTF_8));
      }
    } finally {
      nativeEncoder._smtWriter.close();
      nativeEncoder.getCtx().close();
      opened._smtWriter.close();
      opened.getCtx().close();
    }
  }

  private static Set<Expr> constants(Expr formula) {
    Set<Expr> visited = new HashSet<>();
    Set<Expr> constants = new LinkedHashSet<>();
    Deque<Expr> todo = new ArrayDeque<>();
    todo.push(formula);
    while (!todo.isEmpty()) {
      Expr e = todo.pop();
      if (!visited.add(e)) {
        continue;
      }
      assertFalse("Unexpected quantifier after projection", e.isQuantifier());
      // The repository's older Java enum cannot decode the installed Z3's UF declaration kind.
      // This demo uses only Int/BV/Bool constants and the known programmable functions.
      assertFalse(
          "Unreplaced programmable function: " + e,
          e.getNumArgs() > 0 && e.getFuncDecl().getName().toString().contains("_programmable_"));
      if (e.isConst()
          && !e.isNumeral()
          && !e.toString().equals("true")
          && !e.toString().equals("false")) {
        constants.add(e);
      }
      Collections.addAll(todo, e.getArgs());
    }
    return constants;
  }

  static BoolExpr project(Context c, BoolExpr body, Set<Expr> keep) {
    Set<Expr> hidden = constants(body);
    hidden.removeAll(keep);
    Goal g = c.mkGoal(false, false, false);
    g.add(c.mkExists(hidden.toArray(new Expr[0]), body, 1, null, null, null, null));
    ApplyResult r =
        c.tryFor(c.andThen(c.mkTactic("simplify"), c.mkTactic("qe"), c.mkTactic("simplify")), 30000)
            .apply(g);
    BoolExpr projected =
        c.mkOr(Arrays.stream(r.getSubgoals()).map(Goal::AsBoolExpr).toArray(BoolExpr[]::new));
    assertTrue(keep.containsAll(constants(projected)));
    return projected;
  }

  static BoolExpr simplify(Context c, BoolExpr body) {
    Goal g = c.mkGoal(false, false, false);
    g.add(body);
    ApplyResult r = c.andThen(c.mkTactic("simplify"), c.mkTactic("ctx-solver-simplify")).apply(g);
    BoolExpr simplified =
        c.mkOr(Arrays.stream(r.getSubgoals()).map(Goal::AsBoolExpr).toArray(BoolExpr[]::new));
    Solver s = c.mkSolver();
    s.add(simplified);
    assertEquals(Status.SATISFIABLE, s.check());
    Model model = s.getModel();
    List<Expr> variables = new ArrayList<>();
    List<Expr> values = new ArrayList<>();
    List<BoolExpr> fixed = new ArrayList<>();
    for (Expr variable : constants(simplified)) {
      Expr value = model.evaluate(variable, true);
      BoolExpr equality = c.mkEq(variable, value);
      s.push();
      s.add(c.mkNot(equality));
      if (s.check() == Status.UNSATISFIABLE) {
        variables.add(variable);
        values.add(value);
        fixed.add(equality);
      }
      s.pop();
    }
    // Each equality was proved, not merely read from one model. Keep it after substitution.
    fixed.add(
        (BoolExpr)
            simplified
                .substitute(variables.toArray(new Expr[0]), values.toArray(new Expr[0]))
                .simplify());
    return (BoolExpr) c.mkAnd(fixed.toArray(new BoolExpr[0])).simplify();
  }
}
