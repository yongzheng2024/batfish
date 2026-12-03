package org.batfish.minesweeper.smt;

import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertNotNull;

import com.google.common.collect.ImmutableMap;
import com.google.common.collect.ImmutableSet;
import com.microsoft.z3.BoolExpr;
import com.microsoft.z3.Context;
import com.microsoft.z3.Solver;
import com.microsoft.z3.Status;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.Paths;
import java.util.List;
import java.util.stream.Collectors;
import org.batfish.datamodel.IpWildcard;
import org.batfish.main.Batfish;
import org.batfish.main.BatfishTestUtils;
import org.batfish.main.TestrigText;
import org.batfish.minesweeper.CommunityVar;
import org.batfish.minesweeper.Graph;
import org.batfish.minesweeper.question.HeaderQuestion;
import org.junit.Rule;
import org.junit.Test;
import org.junit.rules.TemporaryFolder;

/**
 * Parse small configurations, export formulas, and check the interface against native semantics.
 */
public final class ConfigurationObjectEncodingTest {
  @Rule public TemporaryFolder _temp = new TemporaryFolder();

  private static String config(String object) {
    String policy;
    switch (object) {
      case "prefix_list":
        policy =
            "ip prefix-list MATCH permit 203.0.113.0/24\n"
                + "route-map IMPORT permit 10\n match ip address prefix-list MATCH\n";
        break;
      case "community_list":
        policy =
            "ip community-list standard MATCH permit 65000:100\n"
                + "route-map IMPORT permit 10\n match community MATCH\n";
        break;
      case "route_map":
        policy = "route-map IMPORT permit 10\n set local-preference 150\n";
        break;
      default:
        throw new IllegalArgumentException(object);
    }
    return "version 15.2\nhostname r0\n!\ninterface GigabitEthernet0/1\n"
        + " ip address 10.0.1.1 255.255.255.252\n no shutdown\n!\n"
        + "router bgp 65000\n bgp router-id 10.255.0.1\n"
        + " neighbor 10.0.1.2 remote-as 65101\n neighbor 10.0.1.2 route-map IMPORT in\n!\n"
        + policy
        + "!\nend\n";
  }

  private static void save(String object, String name, String contents) throws Exception {
    String root = System.getenv("TEST_UNDECLARED_OUTPUTS_DIR");
    if (root != null) {
      Path directory = Paths.get(root, "object_interfaces", object);
      Files.createDirectories(directory);
      Files.write(directory.resolve(name), contents.getBytes(StandardCharsets.UTF_8));
    }
  }

  private static String smt(Context ctx, BoolExpr... constraints) {
    // Export original assertions, not model-converter internals of a solved tactic solver.
    Solver exporter = ctx.mkSolver();
    exporter.add(constraints);
    return exporter + "\n(check-sat)\n";
  }

  private void verify(String kind) throws Exception {
    String prefix = System.getenv("SMT_DIRECTORY_PREFIX");
    assertNotNull(prefix);
    Files.createDirectories(Paths.get(prefix));
    String source = config(kind);
    Batfish batfish =
        BatfishTestUtils.getBatfishFromTestrigText(
            TestrigText.builder()
                .setConfigurationBytes(
                    ImmutableMap.of("r0.cfg", source.getBytes(StandardCharsets.UTF_8)))
                .build(),
            _temp);
    Graph graph = new Graph(batfish, batfish.getSnapshot());
    HeaderQuestion question = new HeaderQuestion();
    question.setFullEncoding(true);
    question.setDstIps(ImmutableSet.of(IpWildcard.parse("203.0.113.0/24")));
    Encoder.createOutputDirectory();
    Encoder encoder = new Encoder(graph, question, ImmutableSet.of());
    try {
      encoder.computeEncoding();
      Context ctx = encoder.getCtx();
      List<ModuleInvocation> imports =
          encoder.getMainSlice().getModuleInvocations().stream()
              .filter(c -> c.getDirection() == ModuleInvocation.Direction.IMPORT)
              .collect(Collectors.toList());
      assertEquals(1, imports.size());
      ModuleInvocation call = imports.get(0);
      RouteInterface input = call.getEncoding().getPolicyInput();
      RouteInterface result = call.getEncoding().getPolicyResult();
      BoolExpr original = ctx.mkAnd(encoder.getSolver().getAssertions());
      int variables = encoder.getAllVariables().size();
      int assertions = encoder.getSolver().getAssertions().length;
      ConfigurationObjectFunctions functions = new ConfigurationObjectFunctions(ctx);
      BoolExpr binding;
      BoolExpr expected;
      if (kind.equals("route_map")) {
        ConfigurationObjectFunctions.RouteMapApplication application =
            functions.routeMap("r0", "IMPORT", input);
        binding = application.bindNativeResult(result, call.getInvoked());
        expected =
            ctx.mkAnd(
                application.getAccepted(), ctx.mkEq(application.getLocalPref(), ctx.mkInt(150)));
      } else {
        BoolExpr match =
            kind.equals("prefix_list")
                ? functions.prefixList(
                    "r0", "MATCH", input.getDestinationIp(), input.getPrefixLength())
                : functions.communityList("r0", "MATCH", input.getCommunities());
        // In these fixtures this is the only predicate in a single permit clause.
        binding = ctx.mkImplies(call.getInvoked(), ctx.mkEq(match, result.getPermitted()));
        expected = match;
      }
      assertEquals(variables, encoder.getAllVariables().size());
      assertEquals(assertions, encoder.getSolver().getAssertions().length);
      BoolExpr supplied =
          ctx.mkAnd(
              call.getInvoked(),
              ctx.mkEq(input.getPrefixLength(), ctx.mkInt(24)),
              ctx.mkEq(input.getMetric(), ctx.mkInt(1)),
              ctx.mkEq(input.getMed(), ctx.mkInt(0)));
      if (kind.equals("community_list")) {
        int bit =
            graph.getAllCommunitiesIndex().entrySet().stream()
                .filter(
                    entry ->
                        entry.getKey().getType() == CommunityVar.Type.EXACT
                            && entry.getKey().getLiteralValue().toString().equals("65000:100"))
                .findFirst()
                .get()
                .getValue();
        supplied =
            ctx.mkAnd(
                supplied,
                ctx.mkEq(
                    input.getCommunities(),
                    ctx.mkBV(1L << bit, input.getCommunities().getSortSize())));
      }
      BoolExpr closed = ctx.mkAnd(original, binding);
      Solver check = ctx.mkSolver();
      check.add(closed, supplied);
      assertEquals(Status.SATISFIABLE, check.check());
      check.push();
      check.add(ctx.mkNot(expected));
      assertEquals(Status.UNSATISFIABLE, check.check());
      check.pop();
      // With its native binding substituted, the new constraint is a tautology.
      // No native constraint, domain, or decision is removed by adding this interface.
      save(kind, "r0.cfg", source);
      save(kind, "original_encoding.smt2", smt(ctx, original));
      save(kind, "function_binding.smt2", smt(ctx, binding));
      save(kind, "closed_encoding.smt2", smt(ctx, closed, supplied));
      save(kind, "counterexample.smt2", smt(ctx, closed, supplied, ctx.mkNot(expected)));
      save(
          kind,
          "interface.txt",
          "Function: "
              + functions.getDeclarations().keySet().iterator().next().getFunctionName()
              + "\nInput record: "
              + input.getRecordName()
              + "\nPolicy result: "
              + result.getRecordName()
              + "\nAvailability expression: "
              + call.getInvoked()
              + "\nScalar variables added: 0\n"
              + "Closed query: SAT\nCounterexample query: UNSAT\n");
      String exported = smt(ctx, closed, supplied, ctx.mkNot(expected));
      try (Context reader = new Context()) {
        Solver reread = reader.mkSolver();
        reread.add(reader.parseSMTLIB2String(exported, null, null, null, null));
        assertEquals(Status.UNSATISFIABLE, reread.check());
      }
    } finally {
      encoder._smtWriter.close();
      encoder.getCtx().close();
    }
  }

  @Test
  public void testPrefixListEncoding() throws Exception {
    verify("prefix_list");
  }

  @Test
  public void testCommunityListEncoding() throws Exception {
    verify("community_list");
  }

  @Test
  public void testRouteMapEncoding() throws Exception {
    verify("route_map");
  }

  private void verifyProgrammablePredicate(String kind) throws Exception {
    String source = config(kind).replace("MATCH permit", "MATCH deny");
    String fixture = kind + "_programmable";
    ConfigurationObjectFunctions.Kind objectKind =
        kind.equals("prefix_list")
            ? ConfigurationObjectFunctions.Kind.PREFIX_LIST
            : ConfigurationObjectFunctions.Kind.COMMUNITY_LIST;
    for (boolean selected : new boolean[] {false, true}) {
      Batfish batfish =
          BatfishTestUtils.getBatfishFromTestrigText(
              TestrigText.builder()
                  .setConfigurationBytes(
                      ImmutableMap.of("r0.cfg", source.getBytes(StandardCharsets.UTF_8)))
                  .build(),
              _temp);
      Graph graph = new Graph(batfish, batfish.getSnapshot());
      HeaderQuestion question = new HeaderQuestion();
      question.setFullEncoding(true);
      question.setDstIps(ImmutableSet.of(IpWildcard.parse("203.0.113.0/24")));
      Files.createDirectories(Paths.get(System.getenv("SMT_DIRECTORY_PREFIX")));
      Encoder.createOutputDirectory();
      Encoder encoder = new Encoder(graph, question, ImmutableSet.of());
      try {
        BoolExpr enabled =
            selected
                ? encoder.registerProgrammableObject(
                    new ConfigurationObjectFunctions.ObjectId("r0", objectKind, "MATCH"))
                : null;
        encoder.computeEncoding();
        Context ctx = encoder.getCtx();
        BoolExpr base = ctx.mkAnd(encoder.getSolver().getAssertions());
        save(fixture, "r0.cfg", source);
        if (!selected) {
          save(fixture, "original_encoding.smt2", smt(ctx, base));
          continue;
        }
        List<ModuleInvocation> imports =
            encoder.getMainSlice().getModuleInvocations().stream()
                .filter(c -> c.getDirection() == ModuleInvocation.Direction.IMPORT)
                .collect(Collectors.toList());
        assertEquals(1, imports.size());
        ModuleInvocation call = imports.get(0);
        RouteInterface input = call.getEncoding().getPolicyInput();
        BoolExpr supplied =
            ctx.mkAnd(
                call.getInvoked(),
                ctx.mkEq(input.getPrefixLength(), ctx.mkInt(24)),
                ctx.mkEq(input.getMetric(), ctx.mkInt(1)),
                ctx.mkEq(input.getMed(), ctx.mkInt(0)));
        BoolExpr communities = ctx.mkTrue();
        if (kind.equals("community_list")) {
          int bit =
              graph.getAllCommunitiesIndex().entrySet().stream()
                  .filter(
                      e ->
                          e.getKey().getType() == CommunityVar.Type.EXACT
                              && e.getKey().getLiteralValue().toString().equals("65000:100"))
                  .findFirst()
                  .get()
                  .getValue();
          communities =
              ctx.mkEq(
                  input.getCommunities(),
                  ctx.mkBV(1L << bit, input.getCommunities().getSortSize()));
        }
        Solver check = ctx.mkSolver();
        check.add(base, supplied, communities);
        check.push();
        check.add(ctx.mkNot(enabled));
        assertEquals(Status.SATISFIABLE, check.check());
        check.add(call.getOutput().getPermitted());
        assertEquals(Status.UNSATISFIABLE, check.check());
        check.pop();
        check.push();
        check.add(enabled, call.getOutput().getPermitted());
        assertEquals(Status.SATISFIABLE, check.check());
        check.add(ctx.mkNot(ctx.mkEq(call.getOutput().getPrefixLength(), input.getPrefixLength())));
        assertEquals(Status.UNSATISFIABLE, check.check());
        check.pop();
        check.push();
        check.add(enabled, ctx.mkNot(call.getOutput().getPermitted()));
        assertEquals(Status.SATISFIABLE, check.check());
        check.pop();
        if (kind.equals("community_list")) {
          BoolExpr empty =
              ctx.mkAnd(
                  base,
                  supplied,
                  enabled,
                  call.getOutput().getPermitted(),
                  ctx.mkEq(
                      input.getCommunities(), ctx.mkBV(0, input.getCommunities().getSortSize())));
          Solver emptyCheck = ctx.mkSolver();
          emptyCheck.add(empty);
          assertEquals(Status.UNSATISFIABLE, emptyCheck.check());
          save(fixture, "empty_counterexample.smt2", smt(ctx, empty));
        }
        assertEquals(1, encoder.getObjectFunctions().getModes().size());
        assertEquals(1, encoder.getObjectFunctions().getDeclarations().size());
        save(fixture, "modified_encoding.smt2", smt(ctx, base));
        save(fixture, "closed_encoding.smt2", smt(ctx, base, ctx.mkNot(enabled)));
        save(
            fixture,
            "open_seed.smt2",
            smt(ctx, base, enabled, supplied, communities, call.getOutput().getPermitted()));
        save(
            fixture,
            "closed_counterexample.smt2",
            smt(
                ctx,
                base,
                ctx.mkNot(enabled),
                supplied,
                communities,
                call.getOutput().getPermitted()));
        save(
            fixture,
            "interface.json",
            org.batfish.common.util.BatfishObjectMapper.writePrettyStringRuntimeError(
                ImmutableMap.of(
                    "device",
                    "r0",
                    "kind",
                    kind,
                    "name",
                    "MATCH",
                    "enabled",
                    enabled.toString(),
                    "function",
                    encoder
                        .getObjectFunctions()
                        .getDeclarations()
                        .values()
                        .iterator()
                        .next()
                        .getName()
                        .toString())));
      } finally {
        encoder._smtWriter.close();
        encoder.getCtx().close();
      }
    }
  }

  @Test
  public void testProgrammablePrefixListEncoding() throws Exception {
    verifyProgrammablePredicate("prefix_list");
  }

  @Test
  public void testProgrammableCommunityListEncoding() throws Exception {
    verifyProgrammablePredicate("community_list");
  }
}
