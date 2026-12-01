package org.batfish.minesweeper.smt;

import static org.batfish.minesweeper.smt.ProgrammableTransferTest.*;
import static org.junit.Assert.*;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableSet;
import com.microsoft.z3.BoolExpr;
import com.microsoft.z3.Context;
import com.microsoft.z3.Expr;
import com.microsoft.z3.Status;
import java.io.IOException;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;
import org.batfish.datamodel.*;
import org.batfish.datamodel.bgp.Ipv4UnicastAddressFamily;
import org.batfish.datamodel.routing_policy.RoutingPolicy;
import org.batfish.datamodel.routing_policy.expr.DestinationNetwork;
import org.batfish.datamodel.routing_policy.expr.MatchPrefixSet;
import org.batfish.datamodel.routing_policy.expr.NamedPrefixSet;
import org.batfish.datamodel.routing_policy.statement.If;
import org.batfish.datamodel.routing_policy.statement.Statements;
import org.batfish.minesweeper.Graph;
import org.batfish.minesweeper.question.HeaderQuestion;
import org.junit.Rule;
import org.junit.Test;
import org.junit.rules.TemporaryFolder;

/** Three-router shared predicate fixture; configurations are vendor-independent ASTs. */
public final class ProgrammablePrefixSetTest {
  @Rule public TemporaryFolder temp = new TemporaryFolder();

  private Graph graph(boolean opposite) throws IOException {
    return FullEncodingTest.graph(
        temp,
        false,
        false,
        nodes -> {
          Configuration r0 = nodes.get(0);
          r0.getRouteFilterLists()
              .put(
                  "P",
                  new RouteFilterList(
                      "P",
                      ImmutableList.of(
                          new RouteFilterLine(
                              LineAction.PERMIT,
                              IpWildcard.parse("198.51.100.0/24"),
                              new SubRange(24, 24)))));
          for (int i = 1; i <= 2; i++) {
            boolean inverted = opposite && i == 2;
            RoutingPolicy.builder()
                .setOwner(r0)
                .setName("IMPORT_" + i)
                .setStatements(
                    ImmutableList.of(
                        new If(
                            new MatchPrefixSet(
                                DestinationNetwork.instance(), new NamedPrefixSet("P")),
                            ImmutableList.of(
                                (inverted ? Statements.ExitReject : Statements.ExitAccept)
                                    .toStaticStatement()),
                            ImmutableList.of(
                                (inverted ? Statements.ExitAccept : Statements.ExitReject)
                                    .toStaticStatement()))))
                .build();
            BgpActivePeerConfig.builder()
                .setBgpProcess(r0.getDefaultVrf().getBgpProcess())
                .setLocalAs(65000L)
                .setRemoteAs(65000L + i)
                .setLocalIp(Ip.parse("10.0." + i + ".1"))
                .setPeerAddress(Ip.parse("10.0." + i + ".2"))
                .setIpv4UnicastAddressFamily(
                    Ipv4UnicastAddressFamily.builder().setImportPolicy("IMPORT_" + i).build())
                .build();
          }
        });
  }

  private Encoder encode(boolean opposite, boolean repair) throws IOException {
    java.nio.file.Files.createDirectories(
        java.nio.file.Paths.get(System.getenv("SMT_DIRECTORY_PREFIX")));
    Encoder.createOutputDirectory();
    HeaderQuestion q = new HeaderQuestion();
    q.setFullEncoding(true);
    q.setFullRepair(repair);
    q.setDstIps(ImmutableSet.of(IpWildcard.parse("203.0.113.0/24")));
    Encoder e = new Encoder(graph(opposite), q, ImmutableSet.of());
    e.computeEncoding();
    return e;
  }

  @Test
  public void testNativeFixtures() throws IOException {
    for (boolean opposite : new boolean[] {false, true}) {
      Encoder e = encode(opposite, false);
      try {
        Context c = e.getCtx();
        String tag = opposite ? "conflict_" : "shared_";
        check(c, Status.SATISFIABLE, c.mkAnd(e.getSolver().getAssertions()), environment(e));
        check(
            c,
            Status.UNSATISFIABLE,
            c.mkAnd(e.getSolver().getAssertions()),
            environment(e),
            guarantee(e));
        saveSeed(
            tag + "original_encoding.smt2",
            c,
            e.getSolver().getAssertions(),
            environment(e),
            guarantee(e));
      } finally {
        e._smtWriter.close();
        e.getCtx().close();
      }
    }
  }

  @Test
  public void testSharedObjectRepairAndConflict() throws IOException {
    for (boolean opposite : new boolean[] {false, true}) {
      Encoder nativeEncoder = encode(opposite, false);
      Encoder opened = encode(opposite, true);
      try {
        Context c = opened.getCtx();
        List<ProgrammablePrefixSet> objects = opened.getMainSlice().getProgrammablePrefixSets();
        assertEquals(1, objects.size());
        ProgrammablePrefixSet object = objects.get(0);
        assertEquals(2, object.getEvaluations().size());
        List<Expr> from = new ArrayList<>(), to = new ArrayList<>();
        List<BoolExpr> modes = new ArrayList<>();
        for (ModuleInvocation call : opened.getMainSlice().getModuleInvocations()) {
          assertNotNull(call.getProgrammable());
          from.add(call.getProgrammable().getEnabled());
          to.add(c.mkFalse());
          from.add(call.getInvoked());
          to.add(call.getInvocationCondition());
          modes.add(c.mkNot(call.getProgrammable().getEnabled()));
        }
        BoolExpr network = c.mkAnd(opened.getSolver().getAssertions());
        // Save the network with outer route-map switches closed, retaining the inner object switch.
        BoolExpr[] predicateOnly =
            Arrays.stream(opened.getSolver().getAssertions())
                .map(
                    x ->
                        (BoolExpr) x.substitute(from.toArray(new Expr[0]), to.toArray(new Expr[0])))
                .toArray(BoolExpr[]::new);
        from.add(object.getEnabled());
        to.add(c.mkFalse());
        for (ProgrammablePrefixSet.Evaluation evaluation : object.getEvaluations()) {
          from.add(evaluation.getMatches());
          to.add(evaluation.getNativeMatch());
        }
        BoolExpr old =
            c.mkAnd(
                Arrays.stream(nativeEncoder.getSolver().getAssertions())
                    .map(x -> (BoolExpr) x.translate(c))
                    .toArray(BoolExpr[]::new));
        check(
            c,
            Status.UNSATISFIABLE,
            c.mkXor(
                old,
                (BoolExpr) network.substitute(from.toArray(new Expr[0]), to.toArray(new Expr[0]))));
        BoolExpr base =
            c.mkAnd(network, environment(opened), c.mkAnd(modes.toArray(new BoolExpr[0])));
        check(c, Status.SATISFIABLE, base, c.mkNot(object.getEnabled()));
        check(c, Status.UNSATISFIABLE, base, c.mkNot(object.getEnabled()), guarantee(opened));
        check(
            c,
            opposite ? Status.UNSATISFIABLE : Status.SATISFIABLE,
            base,
            object.getEnabled(),
            guarantee(opened));
        if (opposite) {
          // Enlarging the boundary to the first whole policy removes its native use of P.
          // The second policy still uses the shared predicate and remains constrained.
          List<BoolExpr> widerModes = new ArrayList<>();
          for (ModuleInvocation call : opened.getMainSlice().getModuleInvocations()) {
            BoolExpr flag = call.getProgrammable().getEnabled();
            boolean firstImport =
                call.getEdge().getRouter().equals("r0")
                    && call.getEdge().getStart().getName().equals("to-r1")
                    && call.getDirection() == ModuleInvocation.Direction.IMPORT;
            widerModes.add(firstImport ? flag : c.mkNot(flag));
          }
          check(
              c,
              Status.SATISFIABLE,
              network,
              environment(opened),
              object.getEnabled(),
              c.mkAnd(widerModes.toArray(new BoolExpr[0])),
              guarantee(opened));
        }
        // Opening only the predicate cannot freely edit the route's local preference.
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
                        call.getOutput().getLocalPref(),
                        call.getEncoding().getPolicyInput().getLocalPref())));
          }
        }
        String tag = opposite ? "conflict_" : "shared_";
        saveSeed(
            tag + "java_modified_encoding.smt2",
            c,
            predicateOnly,
            environment(opened),
            guarantee(opened));
        saveSeed(
            tag + "java_full_repair.smt2",
            c,
            opened.getSolver().getAssertions(),
            environment(opened),
            guarantee(opened));
        opened.verify();
        String exported =
            new String(
                java.nio.file.Files.readAllBytes(
                    java.nio.file.Paths.get(opened.getDirectoryName(), "smt_encoding.smt2")),
                java.nio.charset.StandardCharsets.UTF_8);
        BoolExpr verification = c.mkAnd(c.parseSMTLIB2String(exported, null, null, null, null));
        check(c, Status.SATISFIABLE, verification, environment(opened));
        check(c, Status.UNSATISFIABLE, verification, object.getEnabled());
      } finally {
        nativeEncoder._smtWriter.close();
        nativeEncoder.getCtx().close();
        opened._smtWriter.close();
        opened.getCtx().close();
      }
    }
  }

  @Test
  public void testPredicateInputIdentityAndObjectIsolation() throws IOException {
    Encoder e = encode(false, true);
    try {
      Context c = e.getCtx();
      ProgrammablePrefixSet p = new ProgrammablePrefixSet(e, "test_P");
      ProgrammablePrefixSet q = new ProgrammablePrefixSet(e, "test_Q");
      com.microsoft.z3.ArithExpr a = c.mkIntConst("length_a"), b = c.mkIntConst("length_b");
      ProgrammablePrefixSet.Evaluation x = p.evaluate(e, "test_P_first_call", a, c.mkFalse());
      assertSame(x, p.evaluate(e, "test_P_first_call", a, c.mkFalse()));
      ProgrammablePrefixSet.Evaluation y = p.evaluate(e, "test_P_second_call", b, c.mkFalse());
      BoolExpr constraints = c.mkAnd(p.consistencyConstraints(c).toArray(new BoolExpr[0]));
      check(
          c,
          Status.UNSATISFIABLE,
          constraints,
          p.getEnabled(),
          c.mkEq(a, b),
          x.getMatches(),
          c.mkNot(y.getMatches()));
      check(
          c,
          Status.SATISFIABLE,
          constraints,
          p.getEnabled(),
          c.mkNot(c.mkEq(a, b)),
          x.getMatches(),
          c.mkNot(y.getMatches()));
      check(
          c,
          Status.SATISFIABLE,
          constraints,
          p.getEnabled(),
          q.getEnabled(),
          c.mkEq(a, b),
          x.getMatches(),
          c.mkNot(q.evaluate(e, "test_Q_first_call", a, c.mkFalse()).getMatches()));
      check(
          c, Status.UNSATISFIABLE, p.nativeBinding(c, x), c.mkNot(p.getEnabled()), x.getMatches());
      assertNotSame(
          e.getMainSlice().getProgrammablePrefixSet("r0", "P"),
          e.getMainSlice().getProgrammablePrefixSet("r1", "P"));
    } finally {
      e._smtWriter.close();
      e.getCtx().close();
    }
  }
}
