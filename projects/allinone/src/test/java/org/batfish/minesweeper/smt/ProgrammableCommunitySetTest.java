package org.batfish.minesweeper.smt;

import static org.batfish.minesweeper.smt.ProgrammableTransferTest.check;
import static org.batfish.minesweeper.smt.ProgrammableTransferTest.environment;
import static org.batfish.minesweeper.smt.ProgrammableTransferTest.guarantee;
import static org.batfish.minesweeper.smt.ProgrammableTransferTest.saveSeed;
import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertSame;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableSet;
import com.microsoft.z3.BitVecExpr;
import com.microsoft.z3.BoolExpr;
import com.microsoft.z3.Context;
import com.microsoft.z3.Expr;
import com.microsoft.z3.Status;
import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.Paths;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;
import org.batfish.datamodel.BgpActivePeerConfig;
import org.batfish.datamodel.CommunityList;
import org.batfish.datamodel.CommunityListLine;
import org.batfish.datamodel.Configuration;
import org.batfish.datamodel.Ip;
import org.batfish.datamodel.IpWildcard;
import org.batfish.datamodel.LineAction;
import org.batfish.datamodel.bgp.Ipv4UnicastAddressFamily;
import org.batfish.datamodel.bgp.community.StandardCommunity;
import org.batfish.datamodel.routing_policy.RoutingPolicy;
import org.batfish.datamodel.routing_policy.expr.CallExpr;
import org.batfish.datamodel.routing_policy.expr.LiteralCommunity;
import org.batfish.datamodel.routing_policy.expr.LiteralCommunitySet;
import org.batfish.datamodel.routing_policy.expr.LiteralLong;
import org.batfish.datamodel.routing_policy.expr.MatchCommunitySet;
import org.batfish.datamodel.routing_policy.expr.NamedCommunitySet;
import org.batfish.datamodel.routing_policy.statement.If;
import org.batfish.datamodel.routing_policy.statement.SetCommunity;
import org.batfish.datamodel.routing_policy.statement.SetLocalPreference;
import org.batfish.datamodel.routing_policy.statement.Statement;
import org.batfish.datamodel.routing_policy.statement.Statements;
import org.batfish.minesweeper.CommunityVar;
import org.batfish.minesweeper.Graph;
import org.batfish.minesweeper.question.HeaderQuestion;
import org.junit.Rule;
import org.junit.Test;
import org.junit.rules.TemporaryFolder;

/** Named community-list predicates over the native finite community universe. */
public final class ProgrammableCommunitySetTest {
  @Rule public TemporaryFolder temp = new TemporaryFolder();

  private static CommunityList list(String name, int value) {
    return new CommunityList(
        name,
        ImmutableList.of(
            new CommunityListLine(
                LineAction.PERMIT, new LiteralCommunity(StandardCommunity.of(65000, value)))),
        false);
  }

  private Graph graph(boolean opposite, boolean export, boolean rewrite) throws IOException {
    return FullEncodingTest.graph(
        temp,
        false,
        false,
        nodes -> {
          Configuration r0 = nodes.get(export ? 1 : 0);
          r0.getCommunityLists().put("C", list("C", 100));
          // The desired community is already represented; this experiment does not expand the
          // universe.
          r0.getCommunityLists().put("KNOWN", list("KNOWN", 200));
          for (int i = 1; i <= 2; i++) {
            if (export && i == 2) {
              continue;
            }
            boolean inverted = opposite && i == 2;
            String policyName = (export ? "EXPORT_" : "IMPORT_") + i;
            List<Statement> statements = new ArrayList<>();
            if (rewrite && i == 1) {
              statements.add(
                  new SetCommunity(
                      new LiteralCommunitySet(ImmutableSet.of(StandardCommunity.of(65000, 100)))));
            }
            statements.add(
                new If(
                    new MatchCommunitySet(new NamedCommunitySet("C")),
                    ImmutableList.of(
                        (inverted ? Statements.ExitReject : Statements.ExitAccept)
                            .toStaticStatement()),
                    ImmutableList.of(
                        (inverted ? Statements.ExitAccept : Statements.ExitReject)
                            .toStaticStatement())));
            RoutingPolicy.builder()
                .setOwner(r0)
                .setName(policyName)
                .setStatements(statements)
                .build();
            BgpActivePeerConfig.builder()
                .setBgpProcess(r0.getDefaultVrf().getBgpProcess())
                .setLocalAs(export ? 65001L : 65000L)
                .setRemoteAs(export ? 65000L : 65000L + i)
                .setLocalIp(Ip.parse("10.0." + i + (export ? ".2" : ".1")))
                .setPeerAddress(Ip.parse("10.0." + i + (export ? ".1" : ".2")))
                .setIpv4UnicastAddressFamily(
                    (export
                            ? Ipv4UnicastAddressFamily.builder().setExportPolicy(policyName)
                            : Ipv4UnicastAddressFamily.builder().setImportPolicy(policyName))
                        .build())
                .build();
          }
        });
  }

  private Encoder encode(boolean opposite, boolean repair) throws IOException {
    return encode(opposite, repair, false, false);
  }

  private Encoder encode(boolean opposite, boolean repair, boolean export, boolean rewrite)
      throws IOException {
    return encode(graph(opposite, export, rewrite), repair);
  }

  private Encoder encode(Graph graph, boolean repair) throws IOException {
    Files.createDirectories(Paths.get(System.getenv("SMT_DIRECTORY_PREFIX")));
    Encoder.createOutputDirectory();
    HeaderQuestion q = new HeaderQuestion();
    q.setFullEncoding(true);
    q.setFullRepair(repair);
    q.setDstIps(ImmutableSet.of(IpWildcard.parse("203.0.113.0/24")));
    Encoder e = new Encoder(graph, q, ImmutableSet.of());
    e.computeEncoding();
    return e;
  }

  private static BitVecExpr community(Encoder e, int value) {
    return SymbolicRouteBV.communitiesMask(
        e.getCtx(),
        e.getMainSlice().getGraph().getAllCommunitiesIndex(),
        ImmutableSet.of(CommunityVar.from(StandardCommunity.of(65000, value))));
  }

  private static BoolExpr assumptions(Encoder e) {
    List<BoolExpr> constraints = new ArrayList<>();
    constraints.add(environment(e));
    for (SymbolicRouteBV route : e.getMainSlice().getLogicalGraph().getEnvironmentVars().values()) {
      constraints.add(e.getCtx().mkEq(route.getCommunitiesBitVec(), community(e, 200)));
    }
    return e.getCtx().mkAnd(constraints.toArray(new BoolExpr[0]));
  }

  @Test
  public void testNativeFixtures() throws IOException {
    for (boolean opposite : new boolean[] {false, true}) {
      Encoder e = encode(opposite, false);
      try {
        Context c = e.getCtx();
        BoolExpr base = c.mkAnd(c.mkAnd(e.getSolver().getAssertions()), assumptions(e));
        check(c, Status.SATISFIABLE, base);
        check(c, Status.UNSATISFIABLE, base, guarantee(e));
        saveSeed(
            (opposite ? "conflict_" : "shared_") + "community_original_encoding.smt2",
            c,
            e.getSolver().getAssertions(),
            assumptions(e),
            guarantee(e));
      } finally {
        e._smtWriter.close();
        e.getCtx().close();
      }
    }
  }

  @Test
  public void testSharedPredicateAndConflict() throws IOException {
    for (boolean opposite : new boolean[] {false, true}) {
      Encoder nativeEncoder = encode(opposite, false);
      Encoder opened = encode(opposite, true);
      try {
        Context c = opened.getCtx();
        List<ProgrammableCommunitySet> objects =
            opened.getMainSlice().getProgrammableCommunitySets();
        assertEquals(1, objects.size());
        ProgrammableCommunitySet object = objects.get(0);
        assertEquals(2, object.getEvaluations().size());
        List<Expr> from = new ArrayList<>(), to = new ArrayList<>();
        List<BoolExpr> modes = new ArrayList<>();
        for (ModuleInvocation call : opened.getMainSlice().getModuleInvocations()) {
          from.add(call.getProgrammable().getEnabled());
          to.add(c.mkFalse());
          from.add(call.getInvoked());
          to.add(call.getInvocationCondition());
          modes.add(c.mkNot(call.getProgrammable().getEnabled()));
        }
        BoolExpr[] predicateOnly =
            Arrays.stream(opened.getSolver().getAssertions())
                .map(
                    x ->
                        (BoolExpr) x.substitute(from.toArray(new Expr[0]), to.toArray(new Expr[0])))
                .toArray(BoolExpr[]::new);
        from.add(object.getEnabled());
        to.add(c.mkFalse());
        for (ProgrammablePredicate.Evaluation evaluation : object.getEvaluations()) {
          from.add(evaluation.getMatches());
          to.add(evaluation.getNativeMatch());
        }
        BoolExpr network = c.mkAnd(opened.getSolver().getAssertions());
        BoolExpr nativeNetwork =
            c.mkAnd(
                Arrays.stream(nativeEncoder.getSolver().getAssertions())
                    .map(x -> (BoolExpr) x.translate(c))
                    .toArray(BoolExpr[]::new));
        check(
            c,
            Status.UNSATISFIABLE,
            c.mkXor(
                nativeNetwork,
                (BoolExpr) network.substitute(from.toArray(new Expr[0]), to.toArray(new Expr[0]))));
        BoolExpr base =
            c.mkAnd(network, assumptions(opened), c.mkAnd(modes.toArray(new BoolExpr[0])));
        check(c, Status.SATISFIABLE, base, c.mkNot(object.getEnabled()));
        check(c, Status.UNSATISFIABLE, base, c.mkNot(object.getEnabled()), guarantee(opened));
        check(
            c,
            opposite ? Status.UNSATISFIABLE : Status.SATISFIABLE,
            base,
            object.getEnabled(),
            guarantee(opened));
        for (ModuleInvocation call : opened.getMainSlice().getModuleInvocations()) {
          if (call.getEdge().getRouter().equals("r0")
              && call.getDirection() == ModuleInvocation.Direction.IMPORT) {
            check(
                c,
                Status.UNSATISFIABLE,
                base,
                object.getEnabled(),
                call.getOutput().getPermitted(),
                c.mkNot(
                    c.mkEq(
                        call.getOutput().getCommunities(),
                        call.getEncoding().getPolicyInput().getCommunities())));
          }
        }
        String tag = opposite ? "conflict_" : "shared_";
        saveSeed(
            tag + "community_java_modified_encoding.smt2",
            c,
            predicateOnly,
            assumptions(opened),
            guarantee(opened));
        saveSeed(
            tag + "community_java_full_repair.smt2",
            c,
            opened.getSolver().getAssertions(),
            assumptions(opened),
            guarantee(opened));
        int before = opened.getSolver().getAssertions().length;
        opened.verify();
        String exported =
            new String(
                Files.readAllBytes(Paths.get(opened.getDirectoryName(), "smt_encoding.smt2")),
                java.nio.charset.StandardCharsets.UTF_8);
        BoolExpr verification = c.mkAnd(c.parseSMTLIB2String(exported, null, null, null, null));
        check(c, Status.SATISFIABLE, verification, assumptions(opened));
        check(c, Status.UNSATISFIABLE, verification, object.getEnabled());
        assertEquals(before, opened.getSolver().getAssertions().length);
      } finally {
        nativeEncoder._smtWriter.close();
        nativeEncoder.getCtx().close();
        opened._smtWriter.close();
        opened.getCtx().close();
      }
    }
  }

  @Test
  public void testWholeSetInputAndEmptySet() throws IOException {
    Encoder e = encode(false, true);
    try {
      Context c = e.getCtx();
      ProgrammableCommunitySet object = new ProgrammableCommunitySet(e, "test_C");
      BitVecExpr a = c.mkBVConst("input_a", 3), b = c.mkBVConst("input_b", 3);
      ProgrammablePredicate.Evaluation x = object.evaluate(e, "test_C_first_call", a, c.mkFalse());
      assertSame(x, object.evaluate(e, "test_C_first_call", a, c.mkFalse()));
      ProgrammablePredicate.Evaluation y = object.evaluate(e, "test_C_second_call", b, c.mkFalse());
      BoolExpr relation = c.mkAnd(object.consistencyConstraints(c).toArray(new BoolExpr[0]));
      check(
          c,
          Status.UNSATISFIABLE,
          relation,
          object.getEnabled(),
          c.mkEq(a, b),
          x.getMatches(),
          c.mkNot(y.getMatches()));
      check(
          c,
          Status.UNSATISFIABLE,
          relation,
          object.getEnabled(),
          c.mkEq(a, c.mkBV(0, 3)),
          x.getMatches());
      check(
          c,
          Status.SATISFIABLE,
          relation,
          object.getEnabled(),
          c.mkEq(a, c.mkBV(0, 3)),
          c.mkNot(x.getMatches()));
      // Two different nonempty sets may legitimately receive different results.
      check(
          c,
          Status.SATISFIABLE,
          relation,
          object.getEnabled(),
          c.mkEq(a, c.mkBV(1, 3)),
          c.mkEq(b, c.mkBV(2, 3)),
          x.getMatches(),
          c.mkNot(y.getMatches()));
      check(
          c,
          Status.UNSATISFIABLE,
          object.nativeBinding(c, x),
          c.mkNot(object.getEnabled()),
          x.getMatches());
      org.junit.Assert.assertNotSame(
          e.getMainSlice().getProgrammableCommunitySet("r0", "C"),
          e.getMainSlice().getProgrammableCommunitySet("r1", "C"));
    } finally {
      e._smtWriter.close();
      e.getCtx().close();
    }
  }

  @Test
  public void testCurrentCommunityValueAndExportBoundary() throws IOException {
    for (boolean export : new boolean[] {false, true}) {
      Encoder e = encode(false, true, export, !export);
      try {
        Context c = e.getCtx();
        List<ProgrammableCommunitySet> objects = e.getMainSlice().getProgrammableCommunitySets();
        assertEquals(1, objects.size());
        ProgrammableCommunitySet object = objects.get(0);
        assertEquals(export ? 1 : 2, object.getEvaluations().size());
        List<BoolExpr> modes = new ArrayList<>();
        for (ModuleInvocation call : e.getMainSlice().getModuleInvocations()) {
          modes.add(c.mkNot(call.getProgrammable().getEnabled()));
        }
        BoolExpr base =
            c.mkAnd(
                c.mkAnd(e.getSolver().getAssertions()),
                assumptions(e),
                c.mkAnd(modes.toArray(new BoolExpr[0])));
        check(c, Status.UNSATISFIABLE, base, c.mkNot(object.getEnabled()), guarantee(e));
        check(c, Status.SATISFIABLE, base, object.getEnabled(), guarantee(e));
        if (!export) {
          // One policy rewrites communities before matching: its predicate sees 100, not wire 200.
          BoolExpr someInputIsRewritten =
              c.mkOr(
                  object.getEvaluations().stream()
                      .map(x -> c.mkEq(x.getInput(), community(e, 100)))
                      .toArray(BoolExpr[]::new));
          check(c, Status.UNSATISFIABLE, base, object.getEnabled(), c.mkNot(someInputIsRewritten));
        }
      } finally {
        e._smtWriter.close();
        e.getCtx().close();
      }
    }
  }

  @Test
  public void testRepeatedNestedCallsHaveSeparateOutputLocations() throws IOException {
    Graph graph =
        FullEncodingTest.graph(
            temp,
            false,
            false,
            nodes -> {
              Configuration r0 = nodes.get(0);
              r0.getCommunityLists().put("C", list("C", 100));
              r0.getCommunityLists().put("KNOWN", list("KNOWN", 200));
              RoutingPolicy.builder()
                  .setOwner(r0)
                  .setName("MATCH_C")
                  .setStatements(
                      ImmutableList.of(
                          new If(
                              new MatchCommunitySet(new NamedCommunitySet("C")),
                              ImmutableList.of(Statements.ReturnTrue.toStaticStatement()),
                              ImmutableList.of(Statements.ReturnFalse.toStaticStatement()))))
                  .build();
              RoutingPolicy.builder()
                  .setOwner(r0)
                  .setName("TWO_CALLS")
                  .setStatements(
                      ImmutableList.of(
                          new If(
                              new CallExpr("MATCH_C"),
                              ImmutableList.of(new SetLocalPreference(new LiteralLong(100))),
                              ImmutableList.of(new SetLocalPreference(new LiteralLong(100)))),
                          new SetCommunity(
                              new LiteralCommunitySet(
                                  ImmutableSet.of(StandardCommunity.of(65000, 100)))),
                          new If(
                              new CallExpr("MATCH_C"),
                              ImmutableList.of(Statements.ExitAccept.toStaticStatement()),
                              ImmutableList.of(Statements.ExitReject.toStaticStatement()))))
                  .build();
              BgpActivePeerConfig.builder()
                  .setBgpProcess(r0.getDefaultVrf().getBgpProcess())
                  .setLocalAs(65000L)
                  .setRemoteAs(65001L)
                  .setLocalIp(Ip.parse("10.0.1.1"))
                  .setPeerAddress(Ip.parse("10.0.1.2"))
                  .setIpv4UnicastAddressFamily(
                      Ipv4UnicastAddressFamily.builder().setImportPolicy("TWO_CALLS").build())
                  .build();
            });
    Encoder e = encode(graph, true);
    try {
      Context c = e.getCtx();
      ProgrammableCommunitySet object = e.getMainSlice().getProgrammableCommunitySets().get(0);
      List<ProgrammablePredicate.Evaluation> calls = object.getEvaluations();
      assertEquals(2, calls.size());
      org.junit.Assert.assertNotEquals(calls.get(0).getMatches(), calls.get(1).getMatches());
      for (ProgrammablePredicate.Evaluation call : calls) {
        String name = call.getMatches().getFuncDecl().getName().toString();
        org.junit.Assert.assertTrue(name.startsWith("0_r0_POLICY_IMPORT_to-r1_CommunityList_C_"));
        org.junit.Assert.assertTrue(name.endsWith("_programmable_matches"));
      }
      List<BoolExpr> constraints = new ArrayList<>();
      constraints.add(c.mkAnd(e.getSolver().getAssertions()));
      constraints.add(assumptions(e));
      constraints.add(object.getEnabled());
      constraints.add(guarantee(e));
      for (ModuleInvocation call : e.getMainSlice().getModuleInvocations()) {
        constraints.add(c.mkNot(call.getProgrammable().getEnabled()));
      }
      constraints.add(c.mkNot(calls.get(0).getMatches()));
      constraints.add(calls.get(1).getMatches());
      check(c, Status.SATISFIABLE, c.mkAnd(constraints.toArray(new BoolExpr[0])));
    } finally {
      e._smtWriter.close();
      e.getCtx().close();
    }
  }
}
