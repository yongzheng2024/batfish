package org.batfish.minesweeper.smt;

import static org.batfish.minesweeper.smt.ProgrammableTransferTest.*;
import static org.junit.Assert.*;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableSet;
import com.microsoft.z3.*;
import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.Paths;
import java.util.*;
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

/** Default means the actual null policy, not a vendor-generated named wrapper. */
public final class DefaultRoutingPolicyReferenceTest {
  @Rule public TemporaryFolder temp = new TemporaryFolder();
  private static final String WRAPPER = "~GENERATED_BGP_EXPORT~";

  private Graph graph(boolean export, String initial) throws IOException {
    return FullEncodingTest.graph(
        temp,
        false,
        false,
        nodes -> {
          Configuration owner = nodes.get(export ? 1 : 0);
          for (String name : new String[] {"Q", WRAPPER}) {
            RoutingPolicy.builder()
                .setOwner(owner)
                .setName(name)
                .setStatements(
                    ImmutableList.of(
                        new If(
                            new MatchPrefixSet(
                                DestinationNetwork.instance(),
                                new ExplicitPrefixSet(
                                    new PrefixSpace(
                                        PrefixRange.fromPrefix(Prefix.parse("198.51.100.0/24"))))),
                            ImmutableList.of(Statements.ExitAccept.toStaticStatement()),
                            ImmutableList.of(Statements.ExitReject.toStaticStatement()))))
                .build();
          }
          Ipv4UnicastAddressFamily.Builder family = Ipv4UnicastAddressFamily.builder();
          if (export) family.setExportPolicy(initial);
          else family.setImportPolicy(initial);
          BgpActivePeerConfig.builder()
              .setBgpProcess(owner.getDefaultVrf().getBgpProcess())
              .setLocalAs(export ? 65001L : 65000L)
              .setRemoteAs(export ? 65000L : 65001L)
              .setLocalIp(Ip.parse(export ? "10.0.1.2" : "10.0.1.1"))
              .setPeerAddress(Ip.parse(export ? "10.0.1.1" : "10.0.1.2"))
              .setIpv4UnicastAddressFamily(family.build())
              .build();
        });
  }

  private Encoder encode(boolean export, String initial, boolean repair) throws IOException {
    Files.createDirectories(Paths.get(System.getenv("SMT_DIRECTORY_PREFIX")));
    Encoder.createOutputDirectory();
    HeaderQuestion q = new HeaderQuestion();
    q.setFullEncoding(!repair);
    q.setFullRepair(repair);
    q.setDstIps(
        ImmutableSet.of(IpWildcard.parse("203.0.113.0/24"), IpWildcard.parse("198.51.100.0/24")));
    Encoder e = new Encoder(graph(export, initial), q, ImmutableSet.of());
    if (repair)
      e.getMainSlice()
          .addRoutingPolicyReference(
              export ? "r1" : "r0",
              export ? "to-r0" : "to-r1",
              export ? ModuleInvocation.Direction.EXPORT : ModuleInvocation.Direction.IMPORT,
              ImmutableList.of("Q"),
              "NEW");
    e.computeEncoding();
    return e;
  }

  private static ModuleInvocation selected(Encoder e, boolean export) {
    return e.getMainSlice().getModuleInvocations().stream()
        .filter(
            call ->
                call.getEdge().getRouter().equals(export ? "r1" : "r0")
                    && call.getEdge().getStart().getName().equals(export ? "to-r0" : "to-r1")
                    && call.getDirection()
                        == (export
                            ? ModuleInvocation.Direction.EXPORT
                            : ModuleInvocation.Direction.IMPORT))
        .findFirst()
        .get();
  }

  private static BoolExpr mode(Encoder e, boolean export, boolean enabled, int choice) {
    Context c = e.getCtx();
    List<BoolExpr> parts = new ArrayList<>();
    parts.add(c.mkAnd(e.getSolver().getAssertions()));
    ModuleInvocation target = selected(e, export);
    for (ModuleInvocation call : e.getMainSlice().getModuleInvocations()) {
      if (call != target) parts.add(c.mkNot(call.getProgrammable().getEnabled()));
    }
    for (ProgrammablePrefixSet object : e.getMainSlice().getProgrammablePrefixSets())
      parts.add(c.mkNot(object.getEnabled()));
    for (ProgrammableCommunitySet object : e.getMainSlice().getProgrammableCommunitySets())
      parts.add(c.mkNot(object.getEnabled()));
    ProgrammableReference ref = e.getMainSlice().getRoutingPolicyReferences().get(0);
    parts.add(c.mkEq(ref.getEnabled(), c.mkBool(enabled)));
    parts.add(c.mkEq(ref.getChoice(), c.mkInt(choice)));
    return c.mkAnd(parts.toArray(new BoolExpr[0]));
  }

  private static BoolExpr isTarget(Encoder e) {
    Context c = e.getCtx();
    return c.mkEq(
        c.mkBVAND(e.getMainSlice().getSymbolicPacket().getDstIp(), c.mkBV(0xffffff00L, 32)),
        c.mkBV(0xcb007100L, 32));
  }

  private static BoolExpr goal(Encoder e) {
    Context c = e.getCtx();
    BoolExpr first = c.mkBoolConst("0_CONTROL-FORWARDING_r0_to-r1");
    return (BoolExpr)
        c.mkITE(isTarget(e), guarantee(e).substitute(first, c.mkNot(first)), guarantee(e));
  }

  private static Set<Expr> variables(Expr formula) {
    Set<Expr> seen = new HashSet<>(), result = new HashSet<>();
    Deque<Expr> pending = new ArrayDeque<>();
    pending.add(formula);
    while (!pending.isEmpty()) {
      Expr term = pending.remove();
      if (!seen.add(term)) continue;
      if (term.isConst()
          && !term.isNumeral()
          && !term.toString().equals("true")
          && !term.toString().equals("false")) result.add(term);
      Collections.addAll(pending, term.getArgs());
    }
    return result;
  }

  private void testDefault(boolean export) throws IOException {
    Encoder e = encode(export, null, true),
        nativeEncoder = encode(export, null, false),
        repaired = encode(export, "Q", false);
    try {
      Context c = e.getCtx();
      ModuleInvocation call = selected(e, export);
      assertNull(call.getPolicyName());
      assertEquals(
          EncoderSlice.DEFAULT_ROUTING_POLICY,
          e.getMainSlice().getRoutingPolicyReferences().get(0).getCandidates().get(0));
      BoolExpr original =
          (BoolExpr)
              nativeEncoder.getCtx().mkAnd(nativeEncoder.getSolver().getAssertions()).translate(c);
      for (boolean enabled : new boolean[] {false, true}) {
        BoolExpr projected = project(c, mode(e, export, enabled, 0), variables(original));
        check(c, Status.UNSATISFIABLE, c.mkXor(original, projected));
      }
      // Default accepts both: protected ECMP holds, target one-exit requirement fails.
      check(
          c,
          Status.SATISFIABLE,
          mode(e, export, false, 0),
          environment(e),
          c.mkNot(isTarget(e)),
          goal(e));
      check(
          c, Status.UNSATISFIABLE, mode(e, export, false, 0), environment(e), isTarget(e), goal(e));
      BoolExpr qMode = mode(e, export, true, 1);
      check(c, Status.SATISFIABLE, qMode, environment(e), goal(e));
      check(c, Status.UNSATISFIABLE, qMode, environment(e), c.mkNot(goal(e)));
      BoolExpr metadataAccept = call.getEncoding().getPolicyResult().getPermitted();
      check(
          c,
          Status.UNSATISFIABLE,
          qMode,
          environment(e),
          call.getInvoked(),
          isTarget(e),
          metadataAccept);
      check(
          c,
          Status.UNSATISFIABLE,
          qMode,
          environment(e),
          call.getInvoked(),
          c.mkNot(isTarget(e)),
          c.mkNot(metadataAccept));
      RouteInterface in = call.getEncoding().getPolicyInput(), out = call.getOutput();
      BoolExpr candidate =
          c.mkAnd(
              c.mkEq(out.getPermitted(), c.mkAnd(call.getInvoked(), c.mkNot(isTarget(e)))),
              c.mkImplies(
                  out.getPermitted(),
                  c.mkAnd(
                      c.mkEq(out.getMetric(), in.getMetric()),
                      c.mkEq(out.getMed(), in.getMed()),
                      c.mkEq(out.getLocalPref(), in.getLocalPref()))));
      BoolExpr newMode = mode(e, export, true, 2);
      for (BoolExpr region : new BoolExpr[] {isTarget(e), c.mkNot(isTarget(e))}) {
        check(c, Status.SATISFIABLE, qMode, environment(e), region, goal(e));
        check(c, Status.SATISFIABLE, newMode, environment(e), candidate, region, goal(e));
      }
      check(c, Status.UNSATISFIABLE, newMode, environment(e), candidate, c.mkNot(goal(e)));
      // A candidate rejecting everything satisfies target locally but breaks protection.
      check(
          c,
          Status.SATISFIABLE,
          newMode,
          environment(e),
          c.mkNot(isTarget(e)),
          c.mkNot(out.getPermitted()),
          c.mkNot(goal(e)));
      check(c, Status.SATISFIABLE, newMode, c.mkNot(call.getInvoked()));
      check(c, Status.UNSATISFIABLE, newMode, c.mkNot(call.getInvoked()), out.getPermitted());
      Context rc = repaired.getCtx();
      check(
          rc,
          Status.SATISFIABLE,
          rc.mkAnd(repaired.getSolver().getAssertions()),
          environment(repaired),
          goal(repaired));
      check(
          rc,
          Status.UNSATISFIABLE,
          rc.mkAnd(repaired.getSolver().getAssertions()),
          environment(repaired),
          rc.mkNot(goal(repaired)));
      String tag = "default_policy_" + (export ? "export" : "import");
      save(tag + "_original_encoding.smt2", c, original);
      save(tag + "_modified_encoding.smt2", c, c.mkAnd(e.getSolver().getAssertions()));
      save(tag + "_functional_seed.smt2", c, c.mkAnd(newMode, environment(e), goal(e)));
      save(
          tag + "_candidate_no_bad.smt2",
          c,
          c.mkAnd(newMode, environment(e), candidate, c.mkNot(goal(e))));
    } finally {
      for (Encoder encoder : new Encoder[] {e, nativeEncoder, repaired}) {
        encoder._smtWriter.close();
        encoder.getCtx().close();
      }
    }
  }

  @Test
  public void testDefaultImportReference() throws IOException {
    testDefault(false);
  }

  @Test
  public void testDefaultExportReference() throws IOException {
    testDefault(true);
  }

  @Test
  public void testReservedDefaultLabelCannotNameAnObjectOrAlternative() throws IOException {
    Files.createDirectories(Paths.get(System.getenv("SMT_DIRECTORY_PREFIX")));
    for (int kind = 0; kind < 3; kind++) {
      final boolean collision = kind == 0;
      Graph graph =
          FullEncodingTest.graph(
              temp,
              false,
              false,
              nodes -> {
                if (collision)
                  RoutingPolicy.builder()
                      .setOwner(nodes.get(0))
                      .setName(EncoderSlice.DEFAULT_ROUTING_POLICY)
                      .setStatements(ImmutableList.of(Statements.ExitAccept.toStaticStatement()))
                      .build();
              });
      HeaderQuestion question = new HeaderQuestion();
      question.setFullRepair(true);
      question.setDstIps(ImmutableSet.of(IpWildcard.parse("203.0.113.0/24")));
      Encoder.createOutputDirectory();
      Encoder e = new Encoder(graph, question, ImmutableSet.of());
      try {
        e.getMainSlice()
            .addRoutingPolicyReference(
                "r0",
                "to-r1",
                ModuleInvocation.Direction.IMPORT,
                kind == 1
                    ? ImmutableList.of(EncoderSlice.DEFAULT_ROUTING_POLICY)
                    : ImmutableList.of(),
                kind == 2 ? EncoderSlice.DEFAULT_ROUTING_POLICY : "NEW");
        fail("The default reference label must not alias a configuration object");
      } catch (IllegalArgumentException expected) {
        assertTrue(expected.getMessage().contains("Reserved routing-policy"));
      } finally {
        e._smtWriter.close();
        e.getCtx().close();
      }
    }
  }

  @Test
  public void testNamedGeneratedWrapperIsNotDefault() throws IOException {
    Encoder e = encode(true, WRAPPER, true);
    try {
      assertEquals(WRAPPER, selected(e, true).getPolicyName());
      assertEquals(
          WRAPPER, e.getMainSlice().getRoutingPolicyReferences().get(0).getCandidates().get(0));
      Context c = e.getCtx();
      check(c, Status.SATISFIABLE, mode(e, true, false, 0), environment(e), goal(e));
      check(c, Status.UNSATISFIABLE, mode(e, true, false, 0), environment(e), c.mkNot(goal(e)));
    } finally {
      e._smtWriter.close();
      e.getCtx().close();
    }
  }
}
