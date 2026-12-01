package org.batfish.minesweeper.smt;

import static org.batfish.minesweeper.smt.ProgrammableTransferTest.*;
import static org.junit.Assert.*;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableSet;
import com.microsoft.z3.*;
import java.io.IOException;
import java.util.*;
import java.util.function.Consumer;
import org.batfish.datamodel.*;
import org.batfish.datamodel.bgp.Ipv4UnicastAddressFamily;
import org.batfish.datamodel.routing_policy.RoutingPolicy;
import org.batfish.datamodel.routing_policy.expr.*;
import org.batfish.datamodel.routing_policy.statement.*;
import org.batfish.minesweeper.Graph;
import org.batfish.minesweeper.question.HeaderQuestion;
import org.junit.Rule;
import org.junit.Test;
import org.junit.rules.TemporaryFolder;

/** Bounded reference repair: two parents, existing P/Q, and one shared fresh slot. */
public final class ProgrammablePrefixReferenceTest {
  @Rule public TemporaryFolder temp = new TemporaryFolder();

  private Graph graph(boolean sharedPolicy) throws IOException {
    return graph(sharedPolicy, false);
  }

  private Graph graph(boolean sharedPolicy, boolean realized) throws IOException {
    return FullEncodingTest.graph(
        temp,
        false,
        false,
        nodes -> {
          Configuration r0 = nodes.get(0);
          for (String name : new String[] {"P", "Q"}) {
            r0.getRouteFilterLists()
                .put(
                    name,
                    new RouteFilterList(
                        name,
                        ImmutableList.of(
                            new RouteFilterLine(
                                LineAction.PERMIT,
                                IpWildcard.parse(
                                    name.equals("P") ? "198.51.100.0/24" : "203.0.113.0/24"),
                                new SubRange(24, 24)))));
          }
          if (realized) {
            r0.getRouteFilterLists()
                .put(
                    "NEW",
                    new RouteFilterList(
                        "NEW",
                        ImmutableList.of(
                            new RouteFilterLine(
                                LineAction.PERMIT,
                                IpWildcard.parse("198.51.100.0/24"),
                                new SubRange(24, 24)),
                            new RouteFilterLine(
                                LineAction.PERMIT,
                                IpWildcard.parse("203.0.113.0/24"),
                                new SubRange(24, 24)))));
          }
          for (int i = 1; i <= 2; i++) {
            String policy = sharedPolicy ? "IMPORT_SHARED" : "IMPORT_" + i;
            if (!r0.getRoutingPolicies().containsKey(policy)) {
              boolean inverted = !sharedPolicy && i == 2;
              RoutingPolicy.builder()
                  .setOwner(r0)
                  .setName(policy)
                  .setStatements(
                      ImmutableList.of(
                          new If(
                              new MatchPrefixSet(
                                  DestinationNetwork.instance(),
                                  new NamedPrefixSet(realized && i == 1 ? "NEW" : "P")),
                              ImmutableList.of(
                                  (inverted ? Statements.ExitReject : Statements.ExitAccept)
                                      .toStaticStatement()),
                              ImmutableList.of(
                                  (inverted ? Statements.ExitAccept : Statements.ExitReject)
                                      .toStaticStatement()))))
                  .build();
            }
            BgpActivePeerConfig.builder()
                .setBgpProcess(r0.getDefaultVrf().getBgpProcess())
                .setLocalAs(65000L)
                .setRemoteAs(65000L + i)
                .setLocalIp(Ip.parse("10.0." + i + ".1"))
                .setPeerAddress(Ip.parse("10.0." + i + ".2"))
                .setIpv4UnicastAddressFamily(
                    Ipv4UnicastAddressFamily.builder().setImportPolicy(policy).build())
                .build();
          }
        });
  }

  private Encoder encode(
      boolean repair, boolean protectedPrefix, boolean sharedPolicy, Consumer<Encoder> prepare)
      throws IOException {
    return encode(repair, protectedPrefix, graph(sharedPolicy), prepare);
  }

  private Encoder encode(
      boolean repair, boolean protectedPrefix, Graph graph, Consumer<Encoder> prepare)
      throws IOException {
    java.nio.file.Files.createDirectories(
        java.nio.file.Paths.get(System.getenv("SMT_DIRECTORY_PREFIX")));
    Encoder.createOutputDirectory();
    HeaderQuestion q = new HeaderQuestion();
    q.setFullEncoding(true);
    q.setFullRepair(repair);
    q.setDstIps(
        ImmutableSet.of(IpWildcard.parse(protectedPrefix ? "198.51.100.0/24" : "203.0.113.0/24")));
    Encoder e = new Encoder(graph, q, ImmutableSet.of());
    prepare.accept(e);
    e.computeEncoding();
    return e;
  }

  private static BoolExpr target(Encoder e, boolean protectedPrefix) {
    if (!protectedPrefix) return guarantee(e);
    Context c = e.getCtx();
    BoolExpr second = c.mkBoolConst("0_CONTROL-FORWARDING_r0_to-r2");
    return (BoolExpr) guarantee(e).substitute(second, c.mkNot(second));
  }

  @Test
  public void testNativeReferenceFixtures() throws IOException {
    for (boolean protectedPrefix : new boolean[] {false, true}) {
      Encoder e = encode(false, protectedPrefix, false, ignored -> {});
      try {
        Context c = e.getCtx();
        BoolExpr base = c.mkAnd(e.getSolver().getAssertions());
        check(c, Status.SATISFIABLE, base, environment(e));
        check(
            c,
            protectedPrefix ? Status.SATISFIABLE : Status.UNSATISFIABLE,
            base,
            environment(e),
            target(e, protectedPrefix));
        saveSeed(
            (protectedPrefix ? "reference_protected_" : "reference_target_")
                + "original_encoding.smt2",
            c,
            e.getSolver().getAssertions(),
            environment(e),
            target(e, protectedPrefix));
      } finally {
        e._smtWriter.close();
        e.getCtx().close();
      }
    }
  }

  private static MatchPrefixSet source(Encoder e, String policy) {
    RoutingPolicy p =
        e.getMainSlice().getGraph().getConfigurations().get("r0").getRoutingPolicies().get(policy);
    return (MatchPrefixSet) ((If) p.getStatements().get(0)).getGuard();
  }

  private static void prepareReferences(Encoder e) {
    for (int i = 1; i <= 2; i++) {
      e.getMainSlice()
          .addPrefixListReference("r0", source(e, "IMPORT_" + i), ImmutableList.of("Q"), "NEW");
    }
  }

  private static BoolExpr closeBodies(Encoder e) {
    List<BoolExpr> flags = new ArrayList<>();
    Context c = e.getCtx();
    for (ModuleInvocation call : e.getMainSlice().getModuleInvocations())
      flags.add(c.mkNot(call.getProgrammable().getEnabled()));
    for (ProgrammablePrefixSet obj : e.getMainSlice().getProgrammablePrefixSets())
      flags.add(c.mkNot(obj.getEnabled()));
    return c.mkAnd(flags.toArray(new BoolExpr[0]));
  }

  @Test
  public void testReferenceRepairAndNativeRealization() throws IOException {
    for (boolean protectedPrefix : new boolean[] {false, true}) {
      Encoder nativeEncoder = encode(false, protectedPrefix, false, ignored -> {});
      Encoder e =
          encode(true, protectedPrefix, false, ProgrammablePrefixReferenceTest::prepareReferences);
      Encoder realized = encode(false, protectedPrefix, graph(false, true), ignored -> {});
      try {
        Context c = e.getCtx();
        EncoderSlice slice = e.getMainSlice();
        List<ProgrammableReference> refs = slice.getPrefixListReferences();
        assertEquals(2, refs.size());
        assertEquals(1, slice.getFreshPrefixSets().size());
        for (ProgrammableReference ref : refs) {
          assertEquals(1, ref.getCalls());
        }
        BoolExpr network = c.mkAnd(e.getSolver().getAssertions());
        BoolExpr base = c.mkAnd(network, environment(e), closeBodies(e));
        BoolExpr open = c.mkAnd(refs.get(0).getEnabled(), refs.get(1).getEnabled());
        BoolExpr qThenP =
            c.mkAnd(
                open,
                c.mkEq(refs.get(0).getChoice(), c.mkInt(1)),
                c.mkEq(refs.get(1).getChoice(), c.mkInt(0)));
        check(
            c,
            protectedPrefix ? Status.UNSATISFIABLE : Status.SATISFIABLE,
            base,
            qThenP,
            target(e, protectedPrefix));
        BoolExpr newThenP =
            c.mkAnd(
                open,
                c.mkEq(refs.get(0).getChoice(), c.mkInt(2)),
                c.mkEq(refs.get(1).getChoice(), c.mkInt(0)));
        List<BoolExpr> implementation = new ArrayList<>();
        BitVecExpr prefix = c.mkBVAND(c.mkBVConst("0_dst-ip", 32), c.mkBV(0xffffff00L, 32));
        for (ProgrammablePredicate.Evaluation call :
            slice.getFreshPrefixSets().get(0).getEvaluations()) {
          implementation.add(
              c.mkEq(
                  call.getMatches(),
                  c.mkAnd(
                      c.mkEq(call.getInput(), c.mkInt(24)),
                      c.mkOr(
                          c.mkEq(prefix, c.mkBV(0xcb007100L, 32)),
                          c.mkEq(prefix, c.mkBV(0xc6336400L, 32))))));
        }
        BoolExpr body = c.mkAnd(implementation.toArray(new BoolExpr[0]));
        check(c, Status.SATISFIABLE, base, newThenP, body);
        check(c, Status.UNSATISFIABLE, base, newThenP, body, c.mkNot(target(e, protectedPrefix)));
        if (!protectedPrefix) {
          check(
              c,
              Status.UNSATISFIABLE,
              base,
              open,
              c.mkEq(refs.get(0).getChoice(), c.mkInt(2)),
              c.mkEq(refs.get(1).getChoice(), c.mkInt(2)),
              target(e, false));
        }
        for (ProgrammableReference ref : refs) {
          check(c, Status.UNSATISFIABLE, network, c.mkEq(ref.getChoice(), c.mkInt(-1)));
          check(c, Status.UNSATISFIABLE, network, c.mkEq(ref.getChoice(), c.mkInt(3)));
          check(
              c,
              Status.UNSATISFIABLE,
              network,
              c.mkNot(ref.getEnabled()),
              c.mkNot(c.mkEq(ref.getChoice(), c.mkInt(0))));
        }
        // Closed-mode projection equivalence: all closed models imply native; a constant fresh
        // predicate supplies a witness for every native model. No environment/guarantee is fixed.
        List<Expr> from = new ArrayList<>(), to = new ArrayList<>();
        for (ModuleInvocation call : slice.getModuleInvocations()) {
          from.add(call.getProgrammable().getEnabled());
          to.add(c.mkFalse());
          from.add(call.getInvoked());
          to.add(call.getInvocationCondition());
        }
        for (ProgrammablePrefixSet obj : slice.getProgrammablePrefixSets()) {
          from.add(obj.getEnabled());
          to.add(c.mkFalse());
          for (ProgrammablePredicate.Evaluation eval : obj.getEvaluations()) {
            from.add(eval.getMatches());
            to.add(eval.getNativeMatch());
          }
        }
        BoolExpr[] referenceOnly =
            Arrays.stream(e.getSolver().getAssertions())
                .map(
                    f ->
                        (BoolExpr) f.substitute(from.toArray(new Expr[0]), to.toArray(new Expr[0])))
                .toArray(BoolExpr[]::new);
        saveSeed(
            "reference_"
                + (protectedPrefix ? "protected" : "target")
                + "_java_modified_encoding.smt2",
            c,
            referenceOnly,
            environment(e),
            target(e, protectedPrefix));
        for (ProgrammableReference ref : refs) {
          from.add(ref.getEnabled());
          to.add(c.mkFalse());
          from.add(ref.getChoice());
          to.add(c.mkInt(0));
        }
        BoolExpr closed =
            (BoolExpr) network.substitute(from.toArray(new Expr[0]), to.toArray(new Expr[0]));
        BoolExpr old =
            (BoolExpr)
                nativeEncoder
                    .getCtx()
                    .mkAnd(nativeEncoder.getSolver().getAssertions())
                    .translate(c);
        check(c, Status.UNSATISFIABLE, closed, c.mkNot(old));
        List<Expr> freshFrom = new ArrayList<>(), freshTo = new ArrayList<>();
        for (ProgrammablePredicate.Evaluation eval :
            slice.getFreshPrefixSets().get(0).getEvaluations()) {
          freshFrom.add(eval.getMatches());
          freshTo.add(c.mkFalse());
        }
        check(
            c,
            Status.UNSATISFIABLE,
            c.mkXor(
                old,
                (BoolExpr)
                    closed.substitute(
                        freshFrom.toArray(new Expr[0]), freshTo.toArray(new Expr[0]))));
        int before = e.getSolver().getAssertions().length;
        e.verify();
        assertEquals(before, e.getSolver().getAssertions().length);
        String exported =
            new String(
                java.nio.file.Files.readAllBytes(
                    java.nio.file.Paths.get(e.getDirectoryName(), "smt_encoding.smt2")),
                java.nio.charset.StandardCharsets.UTF_8);
        BoolExpr exportedFormula = c.mkAnd(c.parseSMTLIB2String(exported, null, null, null, null));
        for (ProgrammableReference ref : refs)
          check(c, Status.UNSATISFIABLE, exportedFormula, ref.getEnabled());
        Context rc = realized.getCtx();
        BoolExpr rb = rc.mkAnd(realized.getSolver().getAssertions());
        check(rc, Status.SATISFIABLE, rb, environment(realized));
        check(
            rc,
            Status.UNSATISFIABLE,
            rb,
            environment(realized),
            rc.mkNot(target(realized, protectedPrefix)));
        saveSeed(
            "reference_"
                + (protectedPrefix ? "protected" : "target")
                + "_realized_native_encoding.smt2",
            rc,
            realized.getSolver().getAssertions(),
            environment(realized),
            target(realized, protectedPrefix));
      } finally {
        nativeEncoder._smtWriter.close();
        nativeEncoder.getCtx().close();
        e._smtWriter.close();
        e.getCtx().close();
        realized._smtWriter.close();
        realized.getCtx().close();
      }
    }
  }

  @Test
  public void testOneSourceReferenceAcrossTwoTransfers() throws IOException {
    Encoder e =
        encode(
            true,
            false,
            true,
            encoder ->
                encoder
                    .getMainSlice()
                    .addPrefixListReference(
                        "r0", source(encoder, "IMPORT_SHARED"), ImmutableList.of("Q"), "NEW"));
    try {
      Context c = e.getCtx();
      EncoderSlice slice = e.getMainSlice();
      assertEquals(1, slice.getPrefixListReferences().size());
      ProgrammableReference ref = slice.getPrefixListReferences().get(0);
      assertEquals(2, ref.getCalls());
      assertEquals(1, slice.getFreshPrefixSets().size());
      BoolExpr base =
          c.mkAnd(
              c.mkAnd(e.getSolver().getAssertions()),
              environment(e),
              closeBodies(e),
              ref.getEnabled());
      check(c, Status.SATISFIABLE, base, c.mkEq(ref.getChoice(), c.mkInt(1)), target(e, false));
      // A source-level reference cannot secretly choose different objects for its two neighbors.
      check(c, Status.UNSATISFIABLE, base, target(e, true));
    } finally {
      e._smtWriter.close();
      e.getCtx().close();
    }
  }

  @Test
  public void testCandidateValidation() throws IOException {
    Encoder e =
        encode(
            true,
            false,
            false,
            encoder -> {
              EncoderSlice slice = encoder.getMainSlice();
              MatchPrefixSet src = source(encoder, "IMPORT_1");
              expectFailure(
                  IllegalArgumentException.class,
                  () -> slice.addPrefixListReference("r1", src, ImmutableList.of("Q"), "NEW"));
              expectFailure(
                  IllegalArgumentException.class,
                  () -> slice.addPrefixListReference("r0", src, ImmutableList.of("ABSENT"), "NEW"));
              expectFailure(
                  IllegalArgumentException.class,
                  () -> slice.addPrefixListReference("r0", src, ImmutableList.of("P"), "NEW"));
              expectFailure(
                  IllegalArgumentException.class,
                  () -> slice.addPrefixListReference("r0", src, ImmutableList.of("Q"), "P"));
              slice.addPrefixListReference("r0", src, ImmutableList.of("Q"), null);
              expectFailure(
                  IllegalArgumentException.class,
                  () -> slice.addPrefixListReference("r0", src, ImmutableList.of("Q"), "NEW"));
            });
    try {
      assertEquals(1, e.getMainSlice().getPrefixListReferences().size());
      assertTrue(e.getMainSlice().getFreshPrefixSets().isEmpty());
      expectFailure(
          IllegalStateException.class,
          () ->
              e.getMainSlice()
                  .addPrefixListReference(
                      "r0", source(e, "IMPORT_2"), ImmutableList.of("Q"), "NEW"));
    } finally {
      e._smtWriter.close();
      e.getCtx().close();
    }
  }

  private static void expectFailure(Class<? extends RuntimeException> expected, Runnable action) {
    try {
      action.run();
    } catch (RuntimeException exception) {
      assertTrue(exception.toString(), expected.isInstance(exception));
      return;
    }
    fail("Expected " + expected.getSimpleName());
  }
}
