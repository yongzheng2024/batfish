package org.batfish.minesweeper.smt;

import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertNotNull;
import static org.junit.Assert.assertNotSame;
import static org.junit.Assert.assertNull;
import static org.junit.Assert.assertSame;
import static org.junit.Assert.assertTrue;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableSet;
import com.google.common.collect.ImmutableSortedMap;
import com.microsoft.z3.ArithExpr;
import com.microsoft.z3.BoolExpr;
import com.microsoft.z3.Context;
import com.microsoft.z3.Expr;
import com.microsoft.z3.Solver;
import com.microsoft.z3.Status;
import java.io.IOException;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Paths;
import java.util.ArrayList;
import java.util.List;
import java.util.Map;
import org.batfish.datamodel.BgpActivePeerConfig;
import org.batfish.datamodel.BgpProcess;
import org.batfish.datamodel.ConcreteInterfaceAddress;
import org.batfish.datamodel.Configuration;
import org.batfish.datamodel.ConfigurationFormat;
import org.batfish.datamodel.GeneratedRoute;
import org.batfish.datamodel.Interface;
import org.batfish.datamodel.Ip;
import org.batfish.datamodel.IpWildcard;
import org.batfish.datamodel.NetworkFactory;
import org.batfish.datamodel.Prefix;
import org.batfish.datamodel.Vrf;
import org.batfish.datamodel.bgp.Ipv4UnicastAddressFamily;
import org.batfish.datamodel.routing_policy.RoutingPolicy;
import org.batfish.datamodel.routing_policy.expr.CallExpr;
import org.batfish.datamodel.routing_policy.expr.IncrementLocalPreference;
import org.batfish.datamodel.routing_policy.statement.If;
import org.batfish.datamodel.routing_policy.statement.SetLocalPreference;
import org.batfish.datamodel.routing_policy.statement.Statements;
import org.batfish.main.Batfish;
import org.batfish.main.BatfishTestUtils;
import org.batfish.minesweeper.Graph;
import org.batfish.minesweeper.GraphEdge;
import org.batfish.minesweeper.Protocol;
import org.batfish.minesweeper.question.HeaderQuestion;
import org.junit.Before;
import org.junit.Rule;
import org.junit.Test;
import org.junit.rules.TemporaryFolder;

/** Native eBGP behavior with state-retention enabled; no programmable policy is installed. */
public final class FullEncodingTest {
  @Rule public TemporaryFolder _temp = new TemporaryFolder();

  @Before
  public void prepareOutput() throws IOException {
    // Same output convention as the existing SMT integration tests.
    String root = System.getenv("SMT_DIRECTORY_PREFIX");
    assertNotNull("Set SMT_DIRECTORY_PREFIX to a writable test-output directory", root);
    Files.createDirectories(Paths.get(root));
  }

  private static HeaderQuestion question(boolean fullEncoding) {
    HeaderQuestion q = new HeaderQuestion();
    q.setDstIps(ImmutableSet.of(IpWildcard.parse("203.0.113.0/24")));
    q.setFullEncoding(fullEncoding);
    return q;
  }

  private static void peer(
      Configuration c, String name, String local, String remote, long localAs, long remoteAs) {
    Vrf vrf = c.getDefaultVrf();
    Interface.builder()
        .setName(name)
        .setOwner(c)
        .setVrf(vrf)
        .setAddress(ConcreteInterfaceAddress.parse(local + "/30"))
        .build();
    BgpActivePeerConfig.builder()
        .setBgpProcess(vrf.getBgpProcess())
        .setLocalAs(localAs)
        .setRemoteAs(remoteAs)
        .setLocalIp(Ip.parse(local))
        .setPeerAddress(Ip.parse(remote))
        .setIpv4UnicastAddressFamily(Ipv4UnicastAddressFamily.builder().build())
        .build();
  }

  private Graph graph() throws IOException {
    return graph(_temp);
  }

  static Graph graph(TemporaryFolder temp) throws IOException {
    return graph(temp, false);
  }

  static Graph graph(TemporaryFolder temp, boolean faultyImport) throws IOException {
    return graph(temp, faultyImport, false);
  }

  static Graph graph(TemporaryFolder temp, boolean faultyImport, boolean faultyExport)
      throws IOException {
    return graph(temp, faultyImport, faultyExport, nodes -> {});
  }

  static Graph graph(
      TemporaryFolder temp,
      boolean faultyImport,
      boolean faultyExport,
      java.util.function.Consumer<List<Configuration>> configure)
      throws IOException {
    NetworkFactory nf = new NetworkFactory();
    List<Configuration> nodes = new ArrayList<>();
    for (int i = 0; i < 3; i++) {
      Configuration c =
          nf.configurationBuilder()
              .setHostname("r" + i)
              .setConfigurationFormat(ConfigurationFormat.CISCO_IOS)
              .build();
      Vrf vrf = nf.vrfBuilder().setOwner(c).setName(Configuration.DEFAULT_VRF_NAME).build();
      BgpProcess bgp =
          nf.bgpProcessBuilder()
              .setVrf(vrf)
              .setRouterId(Ip.parse("192.0.2." + (i + 1)))
              .setAdminCostsToVendorDefaults(ConfigurationFormat.CISCO_IOS)
              .build();
      bgp.setMultipathEbgp(true);
      nodes.add(c);
    }
    // r0 has two internal peers. Each supplies an independent external announcement.
    for (int i = 1; i < 3; i++) {
      peer(nodes.get(0), "to-r" + i, "10.0." + i + ".1", "10.0." + i + ".2", 65000, 65000 + i);
      peer(nodes.get(i), "to-r0", "10.0." + i + ".2", "10.0." + i + ".1", 65000 + i, 65000);
      peer(nodes.get(i), "external", "10.1." + i + ".1", "10.1." + i + ".2", 65000 + i, 65100 + i);
    }
    if (faultyImport) {
      Configuration r0 = nodes.get(0);
      RoutingPolicy.builder()
          .setOwner(r0)
          .setName("FAULTY_IMPORT")
          .setStatements(
              ImmutableList.of(
                  new SetLocalPreference(
                      new org.batfish.datamodel.routing_policy.expr.LiteralLong(900)),
                  Statements.ExitReject.toStaticStatement()))
          .build();
      BgpActivePeerConfig.builder()
          .setBgpProcess(r0.getDefaultVrf().getBgpProcess())
          .setLocalAs(65000L)
          .setRemoteAs(65001L)
          .setLocalIp(Ip.parse("10.0.1.1"))
          .setPeerAddress(Ip.parse("10.0.1.2"))
          .setIpv4UnicastAddressFamily(
              Ipv4UnicastAddressFamily.builder().setImportPolicy("FAULTY_IMPORT").build())
          .build();
    }
    if (faultyExport) {
      Configuration r1 = nodes.get(1);
      RoutingPolicy.builder()
          .setOwner(r1)
          .setName("FAULTY_EXPORT")
          .setStatements(
              ImmutableList.of(
                  new org.batfish.datamodel.routing_policy.statement.SetMetric(
                      new org.batfish.datamodel.routing_policy.expr.LiteralLong(900)),
                  Statements.ExitReject.toStaticStatement()))
          .build();
      BgpActivePeerConfig.builder()
          .setBgpProcess(r1.getDefaultVrf().getBgpProcess())
          .setLocalAs(65001L)
          .setRemoteAs(65000L)
          .setLocalIp(Ip.parse("10.0.1.2"))
          .setPeerAddress(Ip.parse("10.0.1.1"))
          .setIpv4UnicastAddressFamily(
              Ipv4UnicastAddressFamily.builder().setExportPolicy("FAULTY_EXPORT").build())
          .build();
    }
    configure.accept(nodes);
    Batfish batfish =
        BatfishTestUtils.getBatfish(
            ImmutableSortedMap.of("r0", nodes.get(0), "r1", nodes.get(1), "r2", nodes.get(2)),
            temp);
    return new Graph(batfish, batfish.getSnapshot());
  }

  private static void saveReviewArtifact(String name, String contents) throws IOException {
    String output = System.getenv("TEST_UNDECLARED_OUTPUTS_DIR");
    if (output != null) {
      Files.write(Paths.get(output, name), contents.getBytes(StandardCharsets.UTF_8));
    }
  }

  private static Encoder encode(Graph graph, boolean fullEncoding) throws IOException {
    Encoder.createOutputDirectory();
    Encoder e = new Encoder(graph, question(fullEncoding), ImmutableSet.of());
    e.computeEncoding();
    // Keep unsimplified assertions available for SMT-level review outside the source tree.
    e._smtWriter.println(e.getSolver());
    e._smtWriter.println("(check-sat)");
    e._smtWriter.flush();
    saveReviewArtifact(
        fullEncoding ? "full_encoding.smt2" : "native_encoding.smt2",
        e.getSolver() + "\n(check-sat)\n");
    return e;
  }

  private static void supplyRoutes(Encoder e) {
    Context c = e.getCtx();
    Map<LogicalEdge, SymbolicRouteBV> inputs =
        e.getMainSlice().getLogicalGraph().getEnvironmentVars();
    assertEquals(2, inputs.size());
    inputs.forEach(
        (edge, route) -> {
          e.getSolver().add(route.getPermitted());
          e.getSolver().add(c.mkEq(route.getPrefixLength(), c.mkInt(24)));
          e.getSolver()
              .add(
                  c.mkEq(
                      route.getMetric(), c.mkInt(edge.getEdge().getRouter().equals("r1") ? 2 : 5)));
          e.getSolver().add(c.mkEq(route.getMed(), c.mkInt(0)));
        });
  }

  @Test
  public void testRetainsRecordsWithoutOpeningNativeBehavior() throws IOException {
    for (boolean fullEncoding : new boolean[] {false, true}) {
      Encoder e = encode(graph(), fullEncoding);
      try {
        EncoderSlice slice = e.getMainSlice();
        Optimizations opts = slice.getOptimizations();
        SymbolicRouteBV overall = slice.getSymbolicDecisions().getBestNeighbor().get("r0");
        SymbolicRouteBV bgp = slice.getBestNeighborPerProtocol("r0", Protocol.BGP);
        assertEquals(fullEncoding, opts.getKeepLocalPref());
        assertEquals(fullEncoding, opts.getKeepAdminDist());
        assertTrue(opts.getKeepMed());
        assertEquals(!fullEncoding, opts.getSliceCanKeepSingleExportVar().get("r0", Protocol.BGP));
        if (fullEncoding) {
          assertNotNull(overall.getLocalPref());
          assertNotNull(bgp.getAdminDist());
          assertNotSame(overall, bgp);
          assertTrue(opts.getSliceCanCombineImportExportVars().get("r0", Protocol.BGP).isEmpty());
        } else {
          assertNull(overall.getLocalPref());
          assertSame(overall, bgp);
          assertFalse(opts.getSliceCanCombineImportExportVars().get("r0", Protocol.BGP).isEmpty());
        }
        supplyRoutes(e);
        Solver s = e.getSolver();
        Context c = e.getCtx();
        assertEquals(Status.SATISFIABLE, s.check());
        s.push();
        s.add(
            c.mkOr(
                c.mkNot(overall.getPermitted()), c.mkNot(c.mkEq(overall.getMetric(), c.mkInt(3)))));
        assertEquals(Status.UNSATISFIABLE, s.check());
        s.pop();
        if (fullEncoding) {
          s.push();
          s.add(
              c.mkOr(
                  c.mkNot(c.mkEq(overall.getLocalPref(), c.mkInt(100))),
                  c.mkNot(c.mkEq(overall.getAdminDist(), c.mkInt(20)))));
          assertEquals(Status.UNSATISFIABLE, s.check());
          s.pop();

          // Per-protocol best has no history field. Export must still add to the BGP
          // path length after best/overall record merging has been disabled.
          assertNull(bgp.getProtocolHistory());
          GraphEdge edge = slice.getGraph().getEdgeMap().get("r0").get(0);
          SymbolicRouteBV output =
              new SymbolicRouteBV(slice, "probe_BGP_EXPORT", "r0", Protocol.BGP, opts, null, false);
          BoolExpr transfer =
              new TransferSSA(
                      slice,
                      slice.getGraph().getConfigurations().get("r0"),
                      bgp,
                      output,
                      Protocol.BGP,
                      ImmutableList.of(Statements.ExitAccept.toStaticStatement()),
                      1,
                      edge,
                      true,
                      slice.getGraph().getAllCommunitiesIndex())
                  .compute(true);
          s.push();
          s.add(transfer);
          assertEquals(Status.SATISFIABLE, s.check());
          s.add(c.mkNot(c.mkEq(output.getMetric(), c.mkInt(4))));
          assertEquals(Status.UNSATISFIABLE, s.check());
          s.pop();
        }
      } finally {
        e._smtWriter.close();
        e.getCtx().close();
      }
    }
  }

  @Test
  public void testNativeTransferInterfaces() throws IOException {
    for (boolean fullEncoding : new boolean[] {false, true}) {
      Encoder e = encode(graph(), fullEncoding);
      try {
        EncoderSlice slice = e.getMainSlice();
        List<ModuleInvocation> calls = slice.getModuleInvocations();
        assertFalse(calls.isEmpty());
        if (fullEncoding) {
          // Each r0 peer has its own import and export boundary.
          assertEquals(
              4, calls.stream().filter(call -> call.getEdge().getRouter().equals("r0")).count());
        }
        for (ModuleInvocation call : calls) {
          RouteInterface input = call.getInput();
          RouteInterface output = call.getOutput();
          assertSame(slice.getSymbolicPacket().getDstIp(), input.getDestinationIp());
          assertSame(input.getDestinationIp(), output.getDestinationIp());
          assertTrue(output.getRecordName().contains(call.getDirection().name()));
          // The interface points at original encoding variables, not fresh aliases.
          assertSame(
              e.getAllVariables().get(output.getPermitted().toString()), output.getPermitted());
          assertSame(
              e.getAllVariables().get(output.getPrefixLength().toString()),
              output.getPrefixLength());
          assertEquals(fullEncoding, output.getAdminDist() != null);
          assertEquals(fullEncoding, output.getLocalPref() != null);
          TransferEncoding encoding = call.getEncoding();
          // Grouping must preserve both rejection paths and the conditional nature of bindings.
          Context ctx = e.getCtx();
          BoolExpr success =
              ctx.mkAnd(encoding.getPolicyResult().getPermitted(), encoding.getOutputValidity());
          BoolExpr bindings =
              ctx.mkAnd(encoding.getOutputBindings().values().toArray(new BoolExpr[0]));
          Solver equivalence = ctx.mkSolver();
          equivalence.add(
              ctx.mkXor(
                  call.guard(ctx),
                  ctx.mkAnd(
                      ctx.mkImplies(ctx.mkNot(call.getInvoked()), ctx.mkNot(output.getPermitted())),
                      ctx.mkImplies(ctx.mkAnd(call.getInvoked(), success), bindings),
                      ctx.mkImplies(
                          ctx.mkAnd(call.getInvoked(), ctx.mkNot(success)),
                          ctx.mkNot(output.getPermitted())))));
          assertEquals(Status.UNSATISFIABLE, equivalence.check());
          if (call.getDirection() == ModuleInvocation.Direction.IMPORT) {
            assertEquals(ctx.mkInt(20), encoding.getPolicyInput().getAdminDist());
          }
          if (call.getDirection() == ModuleInvocation.Direction.IMPORT) {
            e.getSolver().push();
            e.getSolver().add(e.getCtx().mkNot(call.getInvoked()), output.getPermitted());
            assertEquals(Status.UNSATISFIABLE, e.getSolver().check());
            e.getSolver().pop();
          }
        }
        supplyRoutes(e);
        assertEquals(Status.SATISFIABLE, e.getSolver().check());
      } finally {
        e._smtWriter.close();
        e.getCtx().close();
      }
    }
  }

  @Test
  public void testPolicyDefinitionsAreExplicitAndRequired() throws IOException {
    Encoder e = encode(graph(), true);
    try {
      EncoderSlice slice = e.getMainSlice();
      Context ctx = e.getCtx();
      GraphEdge edge = slice.getGraph().getEdgeMap().get("r0").get(0);
      SymbolicRouteBV input =
          new SymbolicRouteBV(
              slice, "probe_BGP_EXPORT", "r1", Protocol.BGP, slice.getOptimizations(), null, false);
      SymbolicRouteBV output =
          new SymbolicRouteBV(
              slice, "probe_BGP_IMPORT", "r0", Protocol.BGP, slice.getOptimizations(), null, false);
      // Exceed the native inlining threshold so a policy SSA definition is really emitted.
      ArithExpr[] terms = new ArithExpr[160];
      for (int i = 0; i < terms.length; i++) {
        terms[i] = ctx.mkIntConst("long_local_preference_component_" + i);
      }
      input.setLocalPref(ctx.mkAdd(terms));
      RoutingPolicy.builder()
          .setOwner(slice.getGraph().getConfigurations().get("r0"))
          .setName("CHILD")
          .setStatements(
              ImmutableList.of(
                  new SetLocalPreference(new IncrementLocalPreference(1)),
                  Statements.ReturnTrue.toStaticStatement()))
          .build();
      TransferSSA transfer =
          new TransferSSA(
              slice,
              slice.getGraph().getConfigurations().get("r0"),
              input,
              output,
              Protocol.BGP,
              ImmutableList.of(
                  new If(
                      new CallExpr("CHILD"),
                      ImmutableList.of(Statements.ExitAccept.toStaticStatement()),
                      ImmutableList.of(Statements.ExitReject.toStaticStatement()))),
              0,
              edge,
              false,
              slice.getGraph().getAllCommunitiesIndex());
      int assertionCount = e.getSolver().getAssertions().length;
      TransferEncoding encoding = transfer.computeEncoding(false);
      assertEquals(assertionCount, e.getSolver().getAssertions().length);
      assertFalse(encoding.getDefinitions().isEmpty());
      assertSame(input.getLocalPref(), encoding.getPolicyInput().getLocalPref());
      assertEquals(ctx.mkInt(20), encoding.getPolicyInput().getAdminDist());
      assertTrue(encoding.getPolicyResult().getPermitted().isTrue());
      BoolExpr wrong =
          ctx.mkNot(ctx.mkEq(output.getLocalPref(), ctx.mkAdd(input.getLocalPref(), ctx.mkInt(1))));
      Solver s = ctx.mkSolver();
      s.add(input.getPermitted(), encoding.getRelation(), wrong);
      // Omitting the owned SSA definition incorrectly permits arbitrary local preference.
      assertEquals(Status.SATISFIABLE, s.check());
      for (TransferEncoding.Definition definition : encoding.getDefinitions()) {
        assertEquals(TransferEncoding.Phase.POLICY, definition.getPhase());
        assertEquals("CHILD", definition.getPolicyScope());
        s.add(definition.getConstraint());
      }
      assertEquals(Status.UNSATISFIABLE, s.check());
      s = ctx.mkSolver();
      s.add(input.getPermitted(), encoding.getRelation());
      for (TransferEncoding.Definition definition : encoding.getDefinitions()) {
        s.add(definition.getConstraint());
      }
      assertEquals(Status.SATISFIABLE, s.check());
      // Native output binding keeps receiver-local AD initialized before the policy.
      s.add(ctx.mkNot(ctx.mkEq(output.getAdminDist(), ctx.mkInt(20))));
      assertEquals(Status.UNSATISFIABLE, s.check());

      // Opening the policy disables its real, non-inlined SSA definition, not just the main ITE.
      ProgrammableTransfer programmable = transfer.computeProgrammableImport();
      List<TransferEncoding.Definition> owned = programmable.getNativeEncoding().getDefinitions();
      assertFalse(owned.isEmpty());
      s = ctx.mkSolver();
      s.add(programmable.getRelation(ctx), input.getPermitted());
      for (BoolExpr constraint : programmable.getSideConstraints(ctx, ctx.mkTrue())) {
        s.add(constraint);
      }
      for (TransferEncoding.Definition definition : owned) {
        s.add(programmable.guardDefinition(ctx, definition));
      }
      s.add(ctx.mkNot(owned.get(0).getConstraint()));
      s.push();
      s.add(
          programmable.getEnabled(),
          programmable.getSymbolicEncoding().getPolicyResult().getPermitted());
      assertEquals(Status.SATISFIABLE, s.check());
      s.pop();
      s.add(ctx.mkNot(programmable.getEnabled()));
      assertEquals(Status.UNSATISFIABLE, s.check());
    } finally {
      e._smtWriter.close();
      e.getCtx().close();
    }
  }

  @Test
  public void testProtocolPreprocessingDefinitionsHaveSeparateOwnership() throws IOException {
    Encoder e = encode(graph(), true);
    try {
      EncoderSlice slice = e.getMainSlice();
      Context ctx = e.getCtx();
      Prefix aggregate = Prefix.parse("203.0.0.0/16");
      slice
          .getOptimizations()
          .getRelevantAggregates()
          .put(
              "r0",
              ImmutableList.of(
                  GeneratedRoute.builder().setNetwork(aggregate).setAdmin(200).build()));
      slice.getOptimizations().getSuppressedAggregates().put("r0", ImmutableSet.of(aggregate));
      SymbolicRouteBV input =
          new SymbolicRouteBV(
              slice,
              "aggregate_BGP_BEST",
              "r0",
              Protocol.BGP,
              slice.getOptimizations(),
              null,
              false);
      SymbolicRouteBV output =
          new SymbolicRouteBV(
              slice,
              "aggregate_BGP_EXPORT",
              "r0",
              Protocol.BGP,
              slice.getOptimizations(),
              null,
              false);
      ArithExpr[] terms = new ArithExpr[160];
      for (int i = 0; i < terms.length; i++) {
        terms[i] = ctx.mkIntConst("long_prefix_length_component_" + i);
      }
      input.setPrefixLength(ctx.mkAdd(terms));
      TransferSSA transfer =
          new TransferSSA(
              slice,
              slice.getGraph().getConfigurations().get("r0"),
              input,
              output,
              Protocol.BGP,
              ImmutableList.of(Statements.ExitAccept.toStaticStatement()),
              1,
              slice.getGraph().getEdgeMap().get("r0").get(0),
              true,
              slice.getGraph().getAllCommunitiesIndex());
      int assertionCount = e.getSolver().getAssertions().length;
      TransferEncoding encoding = transfer.computeEncoding(true);
      assertEquals(assertionCount, e.getSolver().getAssertions().length);
      assertFalse(encoding.getDefinitions().isEmpty());
      Solver s = ctx.mkSolver();
      for (TransferEncoding.Definition definition : encoding.getDefinitions()) {
        assertEquals(TransferEncoding.Phase.PROTOCOL_INPUT, definition.getPhase());
        s.add(definition.getConstraint());
      }
      s.add(
          encoding.getRelation(),
          input.getPermitted(),
          ctx.mkEq(input.getPrefixLength(), ctx.mkInt(24)),
          ctx.mkEq(
              slice.getSymbolicPacket().getDstIp(),
              ctx.mkBV(Ip.parse("203.0.113.1").asLong(), 32)));
      assertEquals(Status.SATISFIABLE, s.check());
      s.add(ctx.mkNot(ctx.mkEq(encoding.getPolicyInput().getPrefixLength(), ctx.mkInt(16))));
      assertEquals(Status.UNSATISFIABLE, s.check());
    } finally {
      e._smtWriter.close();
      e.getCtx().close();
    }
  }

  @Test
  public void testEbgpImportUsesLocalAdministrativeDistance() throws IOException {
    Encoder e = encode(graph(), true);
    try {
      EncoderSlice slice = e.getMainSlice();
      Context c = e.getCtx();
      GraphEdge edge = slice.getGraph().getEdgeMap().get("r0").get(0);
      SymbolicRouteBV input =
          new SymbolicRouteBV(
              slice, "peer_BGP_EXPORT", "r1", Protocol.BGP, slice.getOptimizations(), null, false);
      SymbolicRouteBV output =
          new SymbolicRouteBV(
              slice, "local_BGP_IMPORT", "r0", Protocol.BGP, slice.getOptimizations(), null, false);
      BoolExpr transfer =
          new TransferSSA(
                  slice,
                  slice.getGraph().getConfigurations().get("r0"),
                  input,
                  output,
                  Protocol.BGP,
                  ImmutableList.of(Statements.ExitAccept.toStaticStatement()),
                  0,
                  edge,
                  false,
                  slice.getGraph().getAllCommunitiesIndex())
              .compute();
      // A peer may originate a static route (AD 1) or learn it via iBGP (AD 200).
      // Neither administrative distance is an attribute advertised over eBGP.
      for (int peerAd : new int[] {1, 200}) {
        Solver s = c.mkSolver();
        s.add(transfer, input.getPermitted(), c.mkEq(input.getAdminDist(), c.mkInt(peerAd)));
        assertEquals(Status.SATISFIABLE, s.check());
        s.add(c.mkNot(c.mkEq(output.getAdminDist(), c.mkInt(20))));
        assertEquals(Status.UNSATISFIABLE, s.check());
      }
    } finally {
      e._smtWriter.close();
      e.getCtx().close();
    }
  }

  @Test
  public void testSymbolicEnvironmentForwardingAgreement() throws IOException {
    Graph graph = graph();
    Encoder old = encode(graph, false);
    Encoder retained = encode(graph, true);
    try {
      Context c = retained.getCtx();
      Solver s = retained.getSolver();
      // Separate namespaces: equal variable names must not make the comparison vacuous.
      Expr[] oldVars = old.getAllVariables().values().toArray(new Expr[0]);
      Expr[] translated = new Expr[oldVars.length];
      Expr[] renamed = new Expr[oldVars.length];
      for (int i = 0; i < oldVars.length; i++) {
        translated[i] = oldVars[i].translate(c);
        renamed[i] = c.mkConst("baseline::" + oldVars[i], translated[i].getSort());
      }
      java.util.function.Function<Expr, Expr> baseline =
          e -> e.translate(c).substitute(translated, renamed);
      for (BoolExpr assertion : old.getSolver().getAssertions()) {
        s.add((BoolExpr) baseline.apply(assertion));
      }
      EncoderSlice a = old.getMainSlice();
      EncoderSlice b = retained.getMainSlice();
      s.add(
          c.mkEq(
              baseline.apply(a.getSymbolicPacket().getDstIp()), b.getSymbolicPacket().getDstIp()));
      Map<LogicalEdge, SymbolicRouteBV> right = b.getLogicalGraph().getEnvironmentVars();
      for (Map.Entry<LogicalEdge, SymbolicRouteBV> entry :
          a.getLogicalGraph().getEnvironmentVars().entrySet()) {
        SymbolicRouteBV x = entry.getValue();
        SymbolicRouteBV y =
            right.entrySet().stream()
                .filter(e -> e.getKey().getEdge().equals(entry.getKey().getEdge()))
                .findFirst()
                .get()
                .getValue();
        s.add(
            c.mkEq(baseline.apply(x.getPermitted()), y.getPermitted()),
            c.mkEq(baseline.apply(x.getPrefixLength()), y.getPrefixLength()),
            c.mkEq(baseline.apply(x.getMetric()), y.getMetric()),
            c.mkEq(baseline.apply(x.getMed()), y.getMed()));
      }
      assertEquals(Status.SATISFIABLE, s.check());
      List<BoolExpr> differences = new ArrayList<>();
      for (String router : graph.getRouters()) {
        SymbolicRouteBV x = a.getSymbolicDecisions().getBestNeighbor().get(router);
        SymbolicRouteBV y = b.getSymbolicDecisions().getBestNeighbor().get(router);
        differences.add(c.mkNot(c.mkEq(baseline.apply(x.getPermitted()), y.getPermitted())));
        differences.add(
            c.mkAnd(
                (BoolExpr) baseline.apply(x.getPermitted()),
                c.mkOr(
                    c.mkNot(c.mkEq(baseline.apply(x.getPrefixLength()), y.getPrefixLength())),
                    c.mkNot(c.mkEq(baseline.apply(x.getMetric()), y.getMetric())),
                    c.mkNot(c.mkEq(baseline.apply(x.getMed()), y.getMed())))));
        for (GraphEdge edge : graph.getEdgeMap().get(router)) {
          differences.add(
              c.mkNot(
                  c.mkEq(
                      baseline.apply(
                          a.getSymbolicDecisions().getDataForwarding().get(router, edge)),
                      b.getSymbolicDecisions().getDataForwarding().get(router, edge))));
        }
      }
      s.add(c.mkOr(differences.toArray(new BoolExpr[0])));
      saveReviewArtifact("agreement_counterexample.smt2", s + "\n(check-sat)\n");
      assertEquals(Status.UNSATISFIABLE, s.check());
    } finally {
      retained._smtWriter.close();
      retained.getCtx().close();
      old._smtWriter.close();
      old.getCtx().close();
    }
  }
}
