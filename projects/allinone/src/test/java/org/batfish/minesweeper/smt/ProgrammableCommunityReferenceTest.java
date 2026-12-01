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
import org.batfish.datamodel.bgp.community.StandardCommunity;
import org.batfish.datamodel.routing_policy.RoutingPolicy;
import org.batfish.datamodel.routing_policy.expr.*;
import org.batfish.datamodel.routing_policy.statement.*;
import org.batfish.minesweeper.CommunityVar;
import org.batfish.minesweeper.Graph;
import org.batfish.minesweeper.question.HeaderQuestion;
import org.junit.Rule;
import org.junit.Test;
import org.junit.rules.TemporaryFolder;

/** Community reference choices cannot distinguish prefixes carrying identical community sets. */
public final class ProgrammableCommunityReferenceTest {
  @Rule public TemporaryFolder temp = new TemporaryFolder();

  private static CommunityList list(String name, int... values) {
    List<CommunityListLine> lines = new ArrayList<>();
    for (int v : values)
      lines.add(
          new CommunityListLine(
              LineAction.PERMIT, new LiteralCommunity(StandardCommunity.of(65000, v))));
    return new CommunityList(name, lines, false);
  }

  private Graph graph(boolean sharedPolicy, boolean rewrite, boolean realized) throws IOException {
    return FullEncodingTest.graph(
        temp,
        false,
        false,
        nodes -> {
          Configuration r0 = nodes.get(0);
          r0.getCommunityLists().put("C", list("C", 100));
          r0.getCommunityLists().put("D", list("D", 200));
          if (realized) r0.getCommunityLists().put("NEW", list("NEW", 100, 200));
          for (int i = 1; i <= 2; i++) {
            String policy = sharedPolicy ? "IMPORT_SHARED" : "IMPORT_" + i;
            if (!r0.getRoutingPolicies().containsKey(policy)) {
              boolean inverted = !sharedPolicy && i == 2;
              List<Statement> statements = new ArrayList<>();
              if (rewrite && i == 1)
                statements.add(
                    new SetCommunity(
                        new LiteralCommunitySet(
                            ImmutableSet.of(StandardCommunity.of(65000, 100)))));
              statements.add(
                  new If(
                      new MatchCommunitySet(
                          new NamedCommunitySet(realized && i == 1 ? "NEW" : "C")),
                      ImmutableList.of(
                          (inverted ? Statements.ExitReject : Statements.ExitAccept)
                              .toStaticStatement()),
                      ImmutableList.of(
                          (inverted ? Statements.ExitAccept : Statements.ExitReject)
                              .toStaticStatement())));
              RoutingPolicy.builder()
                  .setOwner(r0)
                  .setName(policy)
                  .setStatements(statements)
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
      boolean repair,
      String tag,
      boolean sharedPolicy,
      boolean rewrite,
      boolean realized,
      Consumer<Encoder> prepare)
      throws IOException {
    return encode(repair, tag, graph(sharedPolicy, rewrite, realized), prepare);
  }

  private Encoder encode(boolean repair, String tag, Graph graph, Consumer<Encoder> prepare)
      throws IOException {
    java.nio.file.Files.createDirectories(
        java.nio.file.Paths.get(System.getenv("SMT_DIRECTORY_PREFIX")));
    Encoder.createOutputDirectory();
    HeaderQuestion q = new HeaderQuestion();
    q.setFullEncoding(true);
    q.setFullRepair(repair);
    q.setDstIps(
        ImmutableSet.of(
            IpWildcard.parse(tag.equals("target") ? "203.0.113.0/24" : "198.51.100.0/24")));
    Encoder e = new Encoder(graph, q, ImmutableSet.of());
    prepare.accept(e);
    e.computeEncoding();
    return e;
  }

  private static BitVecExpr community(Encoder e, int value) {
    return SymbolicRouteBV.communitiesMask(
        e.getCtx(),
        e.getMainSlice().getGraph().getAllCommunitiesIndex(),
        ImmutableSet.of(CommunityVar.from(StandardCommunity.of(65000, value))));
  }

  private static BoolExpr assumptions(Encoder e, String tag) {
    List<BoolExpr> cs = new ArrayList<>();
    cs.add(environment(e));
    for (SymbolicRouteBV route : e.getMainSlice().getLogicalGraph().getEnvironmentVars().values())
      cs.add(
          e.getCtx()
              .mkEq(
                  route.getCommunitiesBitVec(), community(e, tag.equals("protected") ? 100 : 200)));
    return e.getCtx().mkAnd(cs.toArray(new BoolExpr[0]));
  }

  private static BoolExpr target(Encoder e, String tag) {
    if (tag.equals("target")) return guarantee(e);
    Context c = e.getCtx();
    BoolExpr excluded =
        c.mkBoolConst("0_CONTROL-FORWARDING_r0_to-r" + (tag.equals("protected") ? "2" : "1"));
    return (BoolExpr) guarantee(e).substitute(excluded, c.mkNot(excluded));
  }

  @Test
  public void testNativeFixtures() throws IOException {
    for (String tag : new String[] {"target", "protected", "same_community"}) {
      Encoder e = encode(false, tag, false, false, false, ignored -> {});
      try {
        Context c = e.getCtx();
        BoolExpr base = c.mkAnd(e.getSolver().getAssertions());
        check(c, Status.SATISFIABLE, base, assumptions(e, tag));
        check(
            c,
            tag.equals("target") ? Status.UNSATISFIABLE : Status.SATISFIABLE,
            base,
            assumptions(e, tag),
            target(e, tag));
        saveSeed(
            "community_reference_" + tag + "_original_encoding.smt2",
            c,
            e.getSolver().getAssertions(),
            assumptions(e, tag),
            target(e, tag));
        String dir = System.getenv("TEST_UNDECLARED_OUTPUTS_DIR");
        if (dir != null)
          java.nio.file.Files.write(
              java.nio.file.Paths.get(dir, "community_reference_masks.txt"),
              (community(e, 100) + "\n" + community(e, 200) + "\n")
                  .getBytes(java.nio.charset.StandardCharsets.UTF_8));
      } finally {
        e._smtWriter.close();
        e.getCtx().close();
      }
    }
  }

  private static MatchCommunitySet source(Encoder e, String policy) {
    return source(e, "r0", policy);
  }

  private static MatchCommunitySet source(Encoder e, String router, String policy) {
    for (Statement statement :
        e.getMainSlice()
            .getGraph()
            .getConfigurations()
            .get(router)
            .getRoutingPolicies()
            .get(policy)
            .getStatements()) {
      if (statement instanceof If) return (MatchCommunitySet) ((If) statement).getGuard();
    }
    throw new IllegalArgumentException("Missing community reference");
  }

  private static void prepare(Encoder e) {
    for (int i = 1; i <= 2; i++)
      e.getMainSlice()
          .addCommunityListReference("r0", source(e, "IMPORT_" + i), ImmutableList.of("D"), "NEW");
  }

  private static BoolExpr closeBodies(Encoder e) {
    List<BoolExpr> cs = new ArrayList<>();
    Context c = e.getCtx();
    for (ModuleInvocation call : e.getMainSlice().getModuleInvocations())
      cs.add(c.mkNot(call.getProgrammable().getEnabled()));
    for (ProgrammableCommunitySet object : e.getMainSlice().getProgrammableCommunitySets())
      cs.add(c.mkNot(object.getEnabled()));
    return c.mkAnd(cs.toArray(new BoolExpr[0]));
  }

  @Test
  public void testReferenceRepairAndNativeRealization() throws IOException {
    for (String tag : new String[] {"target", "protected", "same_community"}) {
      Encoder nativeEncoder = encode(false, tag, false, false, false, ignored -> {});
      Encoder e =
          encode(true, tag, false, false, false, ProgrammableCommunityReferenceTest::prepare);
      Encoder realized = encode(false, tag, false, false, true, ignored -> {});
      try {
        Context c = e.getCtx();
        EncoderSlice slice = e.getMainSlice();
        assertEquals(
            nativeEncoder.getMainSlice().getGraph().getAllCommunitiesIndex(),
            slice.getGraph().getAllCommunitiesIndex());
        // Native re-compilation may introduce another regex OTHER class. Compare literal
        // identities, not bit positions; assumptions(realized, ...) uses its OWN dictionary.
        Set<CommunityVar> originalExact = new HashSet<>(), realizedExact = new HashSet<>();
        for (CommunityVar cv : slice.getGraph().getAllCommunitiesIndex().keySet()) {
          if (cv.getType() == CommunityVar.Type.EXACT) originalExact.add(cv);
        }
        for (CommunityVar cv :
            realized.getMainSlice().getGraph().getAllCommunitiesIndex().keySet()) {
          if (cv.getType() == CommunityVar.Type.EXACT) realizedExact.add(cv);
        }
        assertEquals(originalExact, realizedExact);
        String outputDir = System.getenv("TEST_UNDECLARED_OUTPUTS_DIR");
        if (outputDir != null) {
          java.nio.file.Files.write(
              java.nio.file.Paths.get(outputDir, "community_reference_universes.txt"),
              ("Original / programmable: "
                      + slice.getGraph().getAllCommunitiesIndex()
                      + "\nConcrete native: "
                      + realized.getMainSlice().getGraph().getAllCommunitiesIndex()
                      + "\n")
                  .getBytes(java.nio.charset.StandardCharsets.UTF_8));
        }
        List<ProgrammableReference> refs = slice.getCommunityListReferences();
        assertEquals(2, refs.size());
        assertEquals(1, slice.getFreshCommunitySets().size());
        for (ProgrammableReference ref : refs) assertEquals(1, ref.getCalls());
        BoolExpr network = c.mkAnd(e.getSolver().getAssertions());
        BoolExpr base = c.mkAnd(network, assumptions(e, tag), closeBodies(e));
        BoolExpr opened = c.mkAnd(refs.get(0).getEnabled(), refs.get(1).getEnabled());
        BoolExpr dThenC =
            c.mkAnd(
                opened,
                c.mkEq(refs.get(0).getChoice(), c.mkInt(1)),
                c.mkEq(refs.get(1).getChoice(), c.mkInt(0)));
        check(
            c,
            tag.equals("target") ? Status.SATISFIABLE : Status.UNSATISFIABLE,
            base,
            dThenC,
            target(e, tag));
        BoolExpr newThenC =
            c.mkAnd(
                opened,
                c.mkEq(refs.get(0).getChoice(), c.mkInt(2)),
                c.mkEq(refs.get(1).getChoice(), c.mkInt(0)));
        List<BoolExpr> realizedBody = new ArrayList<>();
        ProgrammableCommunitySet fresh = slice.getFreshCommunitySets().get(0);
        for (ProgrammablePredicate.Evaluation call : fresh.getEvaluations()) {
          BitVecExpr in = (BitVecExpr) call.getInput();
          realizedBody.add(
              c.mkEq(
                  call.getMatches(),
                  c.mkNot(
                      c.mkEq(
                          c.mkBVAND(in, c.mkBVOR(community(e, 100), community(e, 200))),
                          c.mkBV(0, in.getSortSize())))));
          check(
              c,
              Status.UNSATISFIABLE,
              c.mkAnd(fresh.consistencyConstraints(c).toArray(new BoolExpr[0])),
              c.mkEq(in, c.mkBV(0, in.getSortSize())),
              call.getMatches());
        }
        BoolExpr body = c.mkAnd(realizedBody.toArray(new BoolExpr[0]));
        check(c, Status.SATISFIABLE, base, newThenC, body);
        check(
            c,
            tag.equals("same_community") ? Status.SATISFIABLE : Status.UNSATISFIABLE,
            base,
            newThenC,
            body,
            c.mkNot(target(e, tag)));
        if (tag.equals("target"))
          check(
              c,
              Status.UNSATISFIABLE,
              base,
              opened,
              c.mkEq(refs.get(0).getChoice(), c.mkInt(2)),
              c.mkEq(refs.get(1).getChoice(), c.mkInt(2)),
              target(e, tag));
        List<Expr> from = new ArrayList<>(), to = new ArrayList<>();
        for (ModuleInvocation call : slice.getModuleInvocations()) {
          from.add(call.getProgrammable().getEnabled());
          to.add(c.mkFalse());
          from.add(call.getInvoked());
          to.add(call.getInvocationCondition());
        }
        for (ProgrammableCommunitySet object : slice.getProgrammableCommunitySets()) {
          from.add(object.getEnabled());
          to.add(c.mkFalse());
          for (ProgrammablePredicate.Evaluation call : object.getEvaluations()) {
            from.add(call.getMatches());
            to.add(call.getNativeMatch());
          }
        }
        BoolExpr[] referenceOnly =
            Arrays.stream(e.getSolver().getAssertions())
                .map(
                    f ->
                        (BoolExpr) f.substitute(from.toArray(new Expr[0]), to.toArray(new Expr[0])))
                .toArray(BoolExpr[]::new);
        saveSeed(
            "community_reference_" + tag + "_java_modified_encoding.smt2",
            c,
            referenceOnly,
            assumptions(e, tag),
            target(e, tag));
        for (ProgrammableReference ref : refs) {
          from.add(ref.getEnabled());
          to.add(c.mkFalse());
          from.add(ref.getChoice());
          to.add(c.mkInt(0));
          check(c, Status.UNSATISFIABLE, network, c.mkEq(ref.getChoice(), c.mkInt(3)));
          check(
              c,
              Status.UNSATISFIABLE,
              network,
              c.mkNot(ref.getEnabled()),
              c.mkNot(c.mkEq(ref.getChoice(), c.mkInt(0))));
        }
        BoolExpr old =
            (BoolExpr)
                nativeEncoder
                    .getCtx()
                    .mkAnd(nativeEncoder.getSolver().getAssertions())
                    .translate(c);
        BoolExpr closed =
            (BoolExpr) network.substitute(from.toArray(new Expr[0]), to.toArray(new Expr[0]));
        check(c, Status.UNSATISFIABLE, closed, c.mkNot(old));
        List<Expr> ff = new ArrayList<>(), ft = new ArrayList<>();
        for (ProgrammablePredicate.Evaluation call : fresh.getEvaluations()) {
          ff.add(call.getMatches());
          ft.add(c.mkFalse());
        }
        check(
            c,
            Status.UNSATISFIABLE,
            c.mkXor(
                old,
                (BoolExpr) closed.substitute(ff.toArray(new Expr[0]), ft.toArray(new Expr[0]))));
        int count = e.getSolver().getAssertions().length;
        e.verify();
        assertEquals(count, e.getSolver().getAssertions().length);
        String text =
            new String(
                java.nio.file.Files.readAllBytes(
                    java.nio.file.Paths.get(e.getDirectoryName(), "smt_encoding.smt2")),
                java.nio.charset.StandardCharsets.UTF_8);
        BoolExpr verification = c.mkAnd(c.parseSMTLIB2String(text, null, null, null, null));
        for (ProgrammableReference ref : refs)
          check(c, Status.UNSATISFIABLE, verification, ref.getEnabled());
        Context rc = realized.getCtx();
        BoolExpr rb = rc.mkAnd(realized.getSolver().getAssertions());
        check(rc, Status.SATISFIABLE, rb, assumptions(realized, tag));
        check(
            rc,
            tag.equals("same_community") ? Status.SATISFIABLE : Status.UNSATISFIABLE,
            rb,
            assumptions(realized, tag),
            rc.mkNot(target(realized, tag)));
        saveSeed(
            "community_reference_" + tag + "_realized_native_encoding.smt2",
            rc,
            realized.getSolver().getAssertions(),
            assumptions(realized, tag),
            target(realized, tag));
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
  public void testSourceSharingAndCurrentCommunities() throws IOException {
    Encoder shared =
        encode(
            true,
            "target",
            true,
            false,
            false,
            e ->
                e.getMainSlice()
                    .addCommunityListReference(
                        "r0", source(e, "IMPORT_SHARED"), ImmutableList.of("D"), "NEW"));
    try {
      Context c = shared.getCtx();
      List<ProgrammableReference> refs = shared.getMainSlice().getCommunityListReferences();
      assertEquals(1, refs.size());
      assertEquals(2, refs.get(0).getCalls());
      BoolExpr base =
          c.mkAnd(
              c.mkAnd(shared.getSolver().getAssertions()),
              assumptions(shared, "target"),
              closeBodies(shared),
              refs.get(0).getEnabled());
      check(
          c,
          Status.SATISFIABLE,
          base,
          c.mkEq(refs.get(0).getChoice(), c.mkInt(1)),
          target(shared, "target"));
      check(c, Status.UNSATISFIABLE, base, target(shared, "protected"));
    } finally {
      shared._smtWriter.close();
      shared.getCtx().close();
    }
    Encoder rewritten =
        encode(true, "target", false, true, false, ProgrammableCommunityReferenceTest::prepare);
    try {
      Context c = rewritten.getCtx();
      EncoderSlice slice = rewritten.getMainSlice();
      List<ProgrammableReference> refs = slice.getCommunityListReferences();
      BoolExpr base =
          c.mkAnd(
              c.mkAnd(rewritten.getSolver().getAssertions()),
              assumptions(rewritten, "target"),
              closeBodies(rewritten),
              refs.get(0).getEnabled(),
              refs.get(1).getEnabled(),
              c.mkEq(refs.get(1).getChoice(), c.mkInt(0)));
      check(
          c,
          Status.SATISFIABLE,
          base,
          c.mkEq(refs.get(0).getChoice(), c.mkInt(0)),
          target(rewritten, "target"));
      check(
          c,
          Status.UNSATISFIABLE,
          base,
          c.mkEq(refs.get(0).getChoice(), c.mkInt(1)),
          target(rewritten, "target"));
      boolean found = false;
      for (ProgrammablePredicate.Evaluation call :
          slice.getFreshCommunitySets().get(0).getEvaluations()) {
        if (call.getMatches().toString().contains("to-r1_")) {
          found = true;
          check(
              c,
              Status.UNSATISFIABLE,
              base,
              c.mkNot(c.mkEq(call.getInput(), community(rewritten, 100))));
        }
      }
      assertTrue(found);
    } finally {
      rewritten._smtWriter.close();
      rewritten.getCtx().close();
    }
  }

  @Test
  public void testExportReference() throws IOException {
    Graph graph =
        FullEncodingTest.graph(
            temp,
            false,
            false,
            nodes -> {
              Configuration r1 = nodes.get(1);
              r1.getCommunityLists().put("C", list("C", 100));
              r1.getCommunityLists().put("D", list("D", 200));
              RoutingPolicy.builder()
                  .setOwner(r1)
                  .setName("EXPORT_1")
                  .setStatements(
                      ImmutableList.of(
                          new If(
                              new MatchCommunitySet(new NamedCommunitySet("C")),
                              ImmutableList.of(Statements.ExitAccept.toStaticStatement()),
                              ImmutableList.of(Statements.ExitReject.toStaticStatement()))))
                  .build();
              BgpActivePeerConfig.builder()
                  .setBgpProcess(r1.getDefaultVrf().getBgpProcess())
                  .setLocalAs(65001L)
                  .setRemoteAs(65000L)
                  .setLocalIp(Ip.parse("10.0.1.2"))
                  .setPeerAddress(Ip.parse("10.0.1.1"))
                  .setIpv4UnicastAddressFamily(
                      Ipv4UnicastAddressFamily.builder().setExportPolicy("EXPORT_1").build())
                  .build();
            });
    Encoder e =
        encode(
            true,
            "target",
            graph,
            encoder ->
                encoder
                    .getMainSlice()
                    .addCommunityListReference(
                        "r1", source(encoder, "r1", "EXPORT_1"), ImmutableList.of("D"), "NEW"));
    try {
      Context c = e.getCtx();
      ProgrammableReference ref = e.getMainSlice().getCommunityListReferences().get(0);
      BoolExpr base =
          c.mkAnd(c.mkAnd(e.getSolver().getAssertions()), assumptions(e, "target"), closeBodies(e));
      check(c, Status.SATISFIABLE, base, c.mkNot(ref.getEnabled()));
      check(c, Status.UNSATISFIABLE, base, c.mkNot(ref.getEnabled()), guarantee(e));
      BoolExpr choice = c.mkAnd(ref.getEnabled(), c.mkEq(ref.getChoice(), c.mkInt(1)));
      check(c, Status.SATISFIABLE, base, choice);
      check(c, Status.UNSATISFIABLE, base, choice, c.mkNot(guarantee(e)));
    } finally {
      e._smtWriter.close();
      e.getCtx().close();
    }
  }
}
