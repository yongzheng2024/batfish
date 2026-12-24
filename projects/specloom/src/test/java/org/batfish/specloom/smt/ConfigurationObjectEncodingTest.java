package org.batfish.specloom.smt;

import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertNotNull;
import static org.junit.Assert.assertTrue;

import com.fasterxml.jackson.databind.JsonNode;
import com.google.common.collect.ImmutableMap;
import com.google.common.collect.ImmutableSet;
import com.microsoft.z3.BitVecExpr;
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
import org.batfish.common.util.BatfishObjectMapper;
import org.batfish.datamodel.IpWildcard;
import org.batfish.main.Batfish;
import org.batfish.main.BatfishTestUtils;
import org.batfish.main.TestrigText;
import org.batfish.specloom.CommunityVar;
import org.batfish.specloom.Graph;
import org.batfish.specloom.question.HeaderQuestion;
import org.junit.Rule;
import org.junit.Test;
import org.junit.rules.TemporaryFolder;

/**
 * Parse small configurations, export formulas, and check the interface against native semantics.
 */
public final class ConfigurationObjectEncodingTest {
  @Rule public TemporaryFolder _temp = new TemporaryFolder();

  static Solver objectSolver(Context ctx) {
    Solver solver = ctx.mkSolver();
    com.microsoft.z3.Params parameters = ctx.mkParams();
    parameters.add("macro_finder", true);
    parameters.add("timeout", 10000);
    solver.setParameters(parameters);
    return solver;
  }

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
      case "route_map_communities":
        policy =
            "route-map IMPORT permit 10\n set local-preference 150\n set community 65000:100\n";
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
    Solver exporter = objectSolver(ctx);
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
      Solver check = objectSolver(ctx);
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
        Solver reread = objectSolver(reader);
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
  public void testExpandedCommunityListMatchesOtherAndMatchingLiterals() throws Exception {
    // An isolated router may know only the regex. The whole network also has literal communities.
    for (boolean withLiterals : new boolean[] {false, true}) {
      String source =
          config("community_list")
              .replace("standard MATCH permit 65000:100", "expanded MATCH permit ^65000:");
      if (withLiterals) {
        source =
            source.replace(
                " match community MATCH",
                " match community MATCH\n set community 65000:100 65001:100");
      }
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
        encoder.enableProgrammableRepair();
        encoder.computeEncoding();
        Context ctx = encoder.getCtx();
        ConfigurationObjectFunctions.ObjectId id =
            new ConfigurationObjectFunctions.ObjectId(
                "r0", ConfigurationObjectFunctions.Kind.COMMUNITY_LIST, "MATCH");
        ConfigurationObjectFunctions.Definition definition =
            encoder.getObjectFunctions().getDefinitions().get(id);
        BitVecExpr input = (BitVecExpr) definition.parameters[0];
        ImmutableMap<CommunityVar, Integer> index = graph.getAllCommunitiesIndex();
        assertEquals(withLiterals ? 3 : 1, index.size());
        BoolExpr expected = ctx.mkFalse();
        for (CommunityVar community : index.keySet()) {
          if (community.getType() == CommunityVar.Type.OTHER
              || community.getRegex().equals("65000:100")) {
            expected =
                ctx.mkOr(expected, SymbolicRouteBV.communityBitSet(ctx, input, index, community));
          }
        }
        // No input community set may disagree with the union of the matching bits.
        Solver check = objectSolver(ctx);
        check.add(encoder.getSolver().getAssertions());
        assertEquals(Status.SATISFIABLE, check.check());
        check.add(ctx.mkNot(ctx.mkEq(definition.body, expected)));
        assertEquals(Status.UNSATISFIABLE, check.check());
      } finally {
        encoder._smtWriter.close();
        encoder.getCtx().close();
      }
    }
  }

  @Test
  public void testRouteMapEncoding() throws Exception {
    verify("route_map");
  }

  private void verifyProgrammablePredicate(String kind) throws Exception {
    verifyProgrammablePredicate(kind, false);
  }

  private void verifyProgrammablePredicate(String kind, boolean multiplePrefixes) throws Exception {
    boolean routeMap = kind.startsWith("route_map");
    String source =
        routeMap
            ? config(kind).replace("route-map IMPORT permit", "route-map IMPORT deny")
            : config(kind).replace("MATCH permit", "MATCH deny");
    if (multiplePrefixes) {
      if (kind.equals("prefix_list")) {
        source =
            source.replace(
                "ip prefix-list MATCH deny 203.0.113.0/24",
                "ip prefix-list MATCH deny 203.0.113.0/24\n"
                    + "ip prefix-list MATCH permit 198.51.100.0/24\n"
                    + "ip prefix-list MATCH permit 192.0.2.0/24");
      } else if (kind.equals("route_map")) {
        source =
            source.replace(
                "route-map IMPORT deny 10\n set local-preference 150",
                "ip prefix-list BLOCK permit 203.0.113.0/24\n"
                    + "route-map IMPORT deny 10\n"
                    + " match ip address prefix-list BLOCK\n"
                    + "route-map IMPORT permit 20\n"
                    + " set local-preference 100");
      } else {
        source =
            source
                .replace(
                    "route-map IMPORT permit 10",
                    "ip prefix-list REPAIR permit 203.0.113.0/24\n"
                        + "ip prefix-list PROTECTED permit 198.51.100.0/24\n"
                        + "ip prefix-list PROTECTED permit 192.0.2.0/24\n"
                        + "route-map IMPORT permit 10\n"
                        + " match ip address prefix-list REPAIR")
                .replace(
                    " match community MATCH\n",
                    " match community MATCH\n"
                        + "route-map IMPORT permit 20\n"
                        + " match ip address prefix-list PROTECTED\n");
      }
    }
    String objectName = routeMap ? "IMPORT" : "MATCH";
    String fixture = kind + (multiplePrefixes ? "_multi" : "_programmable");
    ConfigurationObjectFunctions.Kind objectKind =
        routeMap
            ? ConfigurationObjectFunctions.Kind.ROUTE_MAP
            : kind.equals("prefix_list")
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
      question.setDstIps(
          multiplePrefixes
              ? ImmutableSet.of(
                  IpWildcard.parse("203.0.113.0/24"),
                  IpWildcard.parse("198.51.100.0/24"),
                  IpWildcard.parse("192.0.2.0/24"))
              : ImmutableSet.of(IpWildcard.parse("203.0.113.0/24")));
      Files.createDirectories(Paths.get(System.getenv("SMT_DIRECTORY_PREFIX")));
      Encoder.createOutputDirectory();
      Encoder encoder = new Encoder(graph, question, ImmutableSet.of());
      try {
        BoolExpr enabled =
            selected
                ? encoder.registerProgrammableObject(
                    new ConfigurationObjectFunctions.ObjectId("r0", objectKind, objectName))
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
                ctx.mkEq(input.getMed(), ctx.mkInt(0)),
                ctx.mkEq(
                    ctx.mkBVAND(input.getDestinationIp(), ctx.mkBV(0xffffff00L, 32)),
                    ctx.mkBV(0xcb007100L, 32)));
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
        Solver check = objectSolver(ctx);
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
          Solver emptyCheck = objectSolver(ctx);
          emptyCheck.add(empty);
          assertEquals(Status.UNSATISFIABLE, emptyCheck.check());
          save(fixture, "empty_counterexample.smt2", smt(ctx, empty));
        }
        if (routeMap) {
          check.push();
          check.add(
              enabled,
              call.getOutput().getPermitted(),
              ctx.mkLt(call.getOutput().getMetric(), input.getMetric()));
          assertEquals(Status.UNSATISFIABLE, check.check());
          check.pop();
          check.push();
          check.add(
              enabled,
              call.getOutput().getPermitted(),
              ctx.mkEq(call.getOutput().getMetric(), ctx.mkInt(2)),
              ctx.mkEq(call.getOutput().getLocalPref(), ctx.mkInt(200)));
          assertEquals(Status.SATISFIABLE, check.check());
          check.pop();
          if (kind.equals("route_map_communities") || kind.equals("route_map")) {
            check.push();
            check.add(
                enabled,
                call.getOutput().getPermitted(),
                ctx.mkEq(input.getCommunities(), ctx.mkBV(0, input.getCommunities().getSortSize())),
                ctx.mkEq(
                    call.getOutput().getCommunities(),
                    ctx.mkBV(1, input.getCommunities().getSortSize())));
            assertEquals(Status.SATISFIABLE, check.check());
            check.pop();
          }
        }
        assertEquals(1, encoder.getObjectFunctions().getModes().size());
        assertEquals(
            encoder.getObjectFunctions().getDeclarations().size(),
            encoder.getObjectFunctions().getDefinitions().size());
        org.junit.Assert.assertTrue(encoder.getObjectFunctions().getDefinitions().size() >= 1);
        save(
            fixture,
            "semantic_interface.json",
            org.batfish.common.util.BatfishObjectMapper.writePrettyStringRuntimeError(
                ProgrammableRepair.manifest(encoder, graph)));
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
                    objectName,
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

  @Test
  public void testProgrammableRouteMapEncoding() throws Exception {
    verifyProgrammablePredicate("route_map");
  }

  @Test
  public void testProgrammableRouteMapCommunities() throws Exception {
    verifyProgrammablePredicate("route_map_communities");
  }

  private void verifyParentChild(String kind) throws Exception {
    String source = config(kind).replace("MATCH permit", "MATCH deny");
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
      encoder.enableProgrammableRepair();
      encoder.computeEncoding();
      ConfigurationObjectFunctions objects = encoder.getObjectFunctions();
      assertEquals(2, objects.getModes().size());
      assertEquals(objects.getDefinitions().keySet(), objects.getModes().keySet());
      for (BoolExpr mode : objects.getModes().values()) {
        assertEquals(mode, encoder.getAllVariables().get(mode.toString()));
      }
      BoolExpr parent =
          objects.getEnabled(
              new ConfigurationObjectFunctions.ObjectId(
                  "r0", ConfigurationObjectFunctions.Kind.ROUTE_MAP, "IMPORT"));
      BoolExpr child =
          objects.getEnabled(
              new ConfigurationObjectFunctions.ObjectId(
                  "r0",
                  kind.equals("prefix_list")
                      ? ConfigurationObjectFunctions.Kind.PREFIX_LIST
                      : ConfigurationObjectFunctions.Kind.COMMUNITY_LIST,
                  "MATCH"));
      assertNotNull(parent);
      assertNotNull(child);
      Context ctx = encoder.getCtx();
      ModuleInvocation call =
          encoder.getMainSlice().getModuleInvocations().stream()
              .filter(c -> c.getDirection() == ModuleInvocation.Direction.IMPORT)
              .findFirst()
              .get();
      RouteInterface input = call.getEncoding().getPolicyInput();
      BoolExpr base = ctx.mkAnd(encoder.getSolver().getAssertions());
      BoolExpr facts =
          ctx.mkAnd(
              call.getInvoked(),
              ctx.mkEq(input.getPrefixLength(), ctx.mkInt(24)),
              ctx.mkEq(input.getMetric(), ctx.mkInt(1)),
              ctx.mkEq(input.getMed(), ctx.mkInt(0)));
      if (kind.equals("community_list")) {
        facts =
            ctx.mkAnd(
                facts,
                ctx.mkEq(
                    input.getCommunities(), ctx.mkBV(1, input.getCommunities().getSortSize())));
      }
      for (boolean p : new boolean[] {false, true}) {
        for (boolean c : new boolean[] {false, true}) {
          BoolExpr query =
              ctx.mkAnd(
                  base,
                  facts,
                  p ? parent : ctx.mkNot(parent),
                  c ? child : ctx.mkNot(child),
                  call.getOutput().getPermitted());
          Solver check = objectSolver(ctx);
          check.add(query);
          assertEquals(p || c ? Status.SATISFIABLE : Status.UNSATISFIABLE, check.check());
          save(kind + "_composition", "mode_" + p + "_" + c + ".smt2", smt(ctx, query));
        }
      }
      // A bypassed predicate cannot determine the opened parent's acceptance.
      BoolExpr childCall =
          kind.equals("prefix_list")
              ? encoder
                  .getObjectFunctions()
                  .prefixList("r0", "MATCH", input.getDestinationIp(), input.getPrefixLength())
              : encoder.getObjectFunctions().communityList("r0", "MATCH", input.getCommunities());
      Solver bypass = objectSolver(ctx);
      bypass.add(base, facts, parent, child, ctx.mkNot(childCall), call.getOutput().getPermitted());
      assertEquals(Status.SATISFIABLE, bypass.check());
      // The network activation still owns route existence when the object is open.
      Solver unavailable = objectSolver(ctx);
      unavailable.add(base, parent, ctx.mkNot(call.getInvoked()), call.getOutput().getPermitted());
      assertEquals(Status.UNSATISFIABLE, unavailable.check());
      save(
          kind + "_composition",
          "unavailable.smt2",
          smt(ctx, ctx.mkAnd(unavailable.getAssertions())));
      if (kind.equals("community_list")) {
        Solver empty = objectSolver(ctx);
        empty.add(
            base,
            parent,
            child,
            call.getInvoked(),
            ctx.mkEq(input.getCommunities(), ctx.mkBV(0, input.getCommunities().getSortSize())),
            ctx.mkNot(childCall),
            call.getOutput().getPermitted());
        assertEquals(Status.SATISFIABLE, empty.check());
        // The child remains a well-defined object even when its parent bypasses it.
        empty.push();
        empty.add(childCall);
        assertEquals(Status.UNSATISFIABLE, empty.check());
        empty.pop();
        save(
            kind + "_composition",
            "empty_bypassed.smt2",
            smt(ctx, ctx.mkAnd(empty.getAssertions())));
      }
    } finally {
      encoder._smtWriter.close();
      encoder.getCtx().close();
    }
  }

  @Test
  public void testPrefixParentChildModes() throws Exception {
    verifyParentChild("prefix_list");
  }

  @Test
  public void testCommunityParentChildModes() throws Exception {
    verifyParentChild("community_list");
  }

  @Test
  public void testSymbolicRouteMapConnection() throws Exception {
    for (boolean overflow : new boolean[] {false, true}) {
      Batfish batfish =
          BatfishTestUtils.getBatfishFromTestrigText(
              TestrigText.builder()
                  .setConfigurationBytes(
                      ImmutableMap.of(
                          "r0.cfg", config("route_map").getBytes(StandardCharsets.UTF_8)))
                  .build(),
              _temp);
      HeaderQuestion question = new HeaderQuestion();
      question.setFullEncoding(true);
      question.setModelOverflow(overflow);
      question.setDstIps(ImmutableSet.of(IpWildcard.parse("0.0.0.0/0")));
      Files.createDirectories(Paths.get(System.getenv("SMT_DIRECTORY_PREFIX")));
      Encoder.createOutputDirectory();
      Graph graph = new Graph(batfish, batfish.getSnapshot());
      Encoder encoder = new Encoder(graph, question, ImmutableSet.of());
      try {
        ConfigurationObjectFunctions.ObjectId id =
            new ConfigurationObjectFunctions.ObjectId(
                "r0", ConfigurationObjectFunctions.Kind.ROUTE_MAP, "IMPORT");
        BoolExpr enabled = encoder.registerProgrammableObject(id);
        encoder.computeEncoding();
        Context ctx = encoder.getCtx();
        ModuleInvocation call =
            encoder.getMainSlice().getModuleInvocations().stream()
                .filter(c -> c.getDirection() == ModuleInvocation.Direction.IMPORT)
                .findFirst()
                .get();
        RouteInterface input = call.getEncoding().getPolicyInput();
        RouteInterface output = call.getOutput();
        ConfigurationObjectFunctions.RouteMapApplication application =
            encoder.getObjectFunctions().routeMap("r0", "IMPORT", input);
        BoolExpr valid =
            overflow ? ctx.mkLe(application.getMetric(), ctx.mkInt(255)) : ctx.mkTrue();
        // Independent selector-based contract: accepted, valid results supply the existing
        // native fields; unavailable routes cannot be accepted. No network assertions, fixed
        // prefix, metric, mode, or failure values restrict this equivalence query.
        BoolExpr acceptedFields =
            ctx.mkAnd(
                ctx.mkEq(output.getPrefixLength(), input.getPrefixLength()),
                ctx.mkEq(output.getAdminDist(), input.getAdminDist()),
                ctx.mkEq(output.getMetric(), application.getMetric()),
                ctx.mkEq(output.getMed(), application.getMed()),
                ctx.mkEq(output.getLocalPref(), application.getLocalPref()),
                ctx.mkEq(output.getCommunities(), application.getCommunities()));
        BoolExpr expected =
            ctx.mkAnd(
                ctx.mkImplies(
                    call.getInvoked(),
                    ctx.mkAnd(
                        ctx.mkEq(
                            output.getPermitted(), ctx.mkAnd(application.getAccepted(), valid)),
                        ctx.mkImplies(output.getPermitted(), acceptedFields),
                        ctx.mkImplies(
                            enabled,
                            ctx.mkAnd(
                                ctx.mkImplies(application.getAccepted(), valid),
                                ctx.mkImplies(
                                    output.getPermitted(),
                                    ctx.mkGe(output.getMetric(), input.getMetric())))))),
                ctx.mkImplies(ctx.mkNot(call.getInvoked()), ctx.mkNot(output.getPermitted())));
        BoolExpr difference = ctx.mkXor(call.guard(ctx), expected);
        Solver check = objectSolver(ctx);
        check.add(difference);
        assertEquals(Status.UNSATISFIABLE, check.check());
        java.util.Set<com.microsoft.z3.Expr> applications = new java.util.LinkedHashSet<>();
        findApplications(
            call.guard(ctx),
            encoder.getObjectFunctions().getActiveDeclarations().get(id),
            new java.util.HashSet<>(),
            applications);
        // The connection must borrow the actual expression, not normalize or specialize it.
        assertEquals(ImmutableSet.of(application.getValue()), applications);
        String fixture = "route_map_symbolic_connection_" + overflow;
        save(fixture, "connection.smt2", smt(ctx, call.guard(ctx)));
        save(fixture, "equivalence.smt2", smt(ctx, difference));
      } finally {
        encoder._smtWriter.close();
        encoder.getCtx().close();
      }
    }
  }

  @Test
  public void testSharedImportExportBoundary() throws Exception {
    String source =
        config("route_map")
            .replace(
                "router bgp 65000",
                "interface GigabitEthernet0/2\n"
                    + " ip address 10.0.2.1 255.255.255.252\n"
                    + " no shutdown\n"
                    + "!\n"
                    + "router bgp 65000")
            .replace(
                " neighbor 10.0.1.2 route-map IMPORT in",
                " neighbor 10.0.1.2 route-map IMPORT in\n"
                    + " neighbor 10.0.2.2 remote-as 65102\n"
                    + " neighbor 10.0.2.2 route-map IMPORT out");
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
      Encoder.createOutputDirectory();
      Encoder encoder = new Encoder(graph, question, ImmutableSet.of());
      try {
        if (selected) {
          encoder.enableProgrammableRepair();
        }
        encoder.computeEncoding();
        Context ctx = encoder.getCtx();
        save(
            "route_map_import_export",
            selected ? "modified_encoding.smt2" : "original_encoding.smt2",
            smt(ctx, ctx.mkAnd(encoder.getSolver().getAssertions())));
        if (!selected) {
          continue;
        }
        assertEquals(1, encoder.getObjectFunctions().getModes().size());
        BoolExpr enabled =
            encoder.getObjectFunctions().getEnabled(
                new ConfigurationObjectFunctions.ObjectId(
                    "r0", ConfigurationObjectFunctions.Kind.ROUTE_MAP, "IMPORT"));
        assertNotNull(enabled);
        Solver solver = objectSolver(ctx);
        solver.add(encoder.getSolver().getAssertions());
        solver.add(enabled);
        ModuleInvocation imported = null, exported = null;
        for (ModuleInvocation call : encoder.getMainSlice().getModuleInvocations()) {
          if ("IMPORT".equals(call.getPolicyName())) {
            if (call.getDirection() == ModuleInvocation.Direction.IMPORT) {
              imported = call;
            } else {
              exported = call;
            }
          } else if (call.getDirection() == ModuleInvocation.Direction.IMPORT) {
            solver.add(ctx.mkNot(call.getInput().getPermitted()));
          } else if (call.getEdge().getStart().getName().equals("GigabitEthernet0/2")) {
            exported = call; // Cisco's generated wrapper retains its own entry name.
          }
        }
        assertNotNull(imported);
        assertNotNull(exported);
        RouteInterface input = imported.getEncoding().getPolicyInput();
        solver.add(
            imported.getInvoked(),
            ctx.mkEq(input.getPrefixLength(), ctx.mkInt(24)),
            ctx.mkEq(input.getMetric(), ctx.mkInt(1)),
            imported.getOutput().getPermitted(),
            ctx.mkEq(imported.getOutput().getMetric(), ctx.mkInt(1)),
            exported.getInvoked(),
            exported.getOutput().getPermitted());
        assertEquals(1, encoder.getObjectFunctions().getDeclarations().size());
        solver.push();
        solver.add(ctx.mkEq(exported.getOutput().getMetric(), ctx.mkInt(2)));
        assertEquals(Status.SATISFIABLE, solver.check());
        save(
            "route_map_import_export",
            "single_increment.smt2",
            smt(ctx, ctx.mkAnd(solver.getAssertions())));
        solver.pop();
        solver.add(ctx.mkLt(exported.getOutput().getMetric(), ctx.mkInt(2)));
        assertEquals(Status.UNSATISFIABLE, solver.check());
        save(
            "route_map_import_export",
            "too_short.smt2",
            smt(ctx, ctx.mkAnd(solver.getAssertions())));
        save("route_map_import_export", "r0.cfg", source);
        save(
            "route_map_import_export",
            "semantic_interface.json",
            org.batfish.common.util.BatfishObjectMapper.writePrettyStringRuntimeError(
                ProgrammableRepair.manifest(encoder, graph)));
      } finally {
        encoder._smtWriter.close();
        encoder.getCtx().close();
      }
    }
  }

  @Test
  public void testDefaultRepairExportIncludesBothKindsOfMatch() throws Exception {
    String source =
        config("prefix_list")
            .replace(
                "route-map IMPORT permit 10",
                "ip community-list standard MATCH permit 65000:100\nroute-map IMPORT permit 10")
            .replace(
                " match ip address prefix-list MATCH",
                " match ip address prefix-list MATCH\n match community MATCH");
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
    Path output = _temp.newFolder("all-objects").toPath();
    ProgrammableRepair.export(graph, question, ImmutableSet.of(), output);
    JsonNode objects =
        BatfishObjectMapper.mapper()
            .readTree(output.resolve("interface.json").toFile())
            .get("objects");
    assertEquals(3, objects.size());
    ImmutableSet.Builder<String> modes = ImmutableSet.builder();
    String encoding =
        new String(Files.readAllBytes(output.resolve("network.smt2")), StandardCharsets.UTF_8);
    org.junit.Assert.assertFalse(encoding.contains("(forall"));
    assertTrue(encoding.contains("(define-fun Native_r0_route_map_IMPORT "));
    assertTrue(encoding.contains("(define-fun Active_r0_route_map_IMPORT "));
    assertTrue(encoding.contains("(define-fun Native_r0_prefix_list_MATCH "));
    assertTrue(encoding.contains("(define-fun Active_r0_prefix_list_MATCH "));
    assertTrue(encoding.contains("(define-fun Native_r0_community_list_MATCH "));
    assertTrue(encoding.contains("(define-fun Active_r0_community_list_MATCH "));
    for (JsonNode object : objects) {
      assertTrue(object.get("repairable").booleanValue());
      String mode = object.get("enabled").textValue();
      assertTrue(object.get("definition").textValue().contains("(ite " + mode));
      assertTrue(object.get("nativeDefinition").textValue().contains("(define-fun Native_"));
      assertTrue(object.get("activeDefinition").textValue().contains("(define-fun Active_"));
      modes.add(mode);
    }
    assertEquals(
        ImmutableSet.of(
            "Enabled_r0_route_map_IMPORT",
            "Enabled_r0_prefix_list_MATCH",
            "Enabled_r0_community_list_MATCH"),
        modes.build());
  }

  @Test
  public void testPublicRepairExport() throws Exception {
    Batfish batfish =
        BatfishTestUtils.getBatfishFromTestrigText(
            TestrigText.builder()
                .setConfigurationBytes(
                    ImmutableMap.of("r0.cfg", config("route_map").getBytes(StandardCharsets.UTF_8)))
                .build(),
            _temp);
    Graph graph = new Graph(batfish, batfish.getSnapshot());
    HeaderQuestion question = new HeaderQuestion();
    question.setFullEncoding(true);
    question.setDstIps(ImmutableSet.of(IpWildcard.parse("203.0.113.0/24")));
    Path output = _temp.newFolder("repair-export").toPath();
    java.util.List<ProgrammableRepair.Target> targets =
        java.util.Collections.singletonList(
            new ProgrammableRepair.Target("r0", "route_map", "IMPORT"));
    ProgrammableRepair.export(graph, question, ImmutableSet.of(), targets, output);
    String wrapper =
        graph.getConfigurations().get("r0").getRoutingPolicies().keySet().stream()
            .filter(org.batfish.datamodel.routing_policy.RoutingPolicy::isGenerated)
            .findFirst()
            .get();
    try {
      ProgrammableRepair.export(
          graph,
          question,
          ImmutableSet.of(),
          java.util.Collections.singletonList(
              new ProgrammableRepair.Target("r0", "route_map", wrapper)),
          _temp.newFolder("generated-wrapper").toPath());
      org.junit.Assert.fail("Generated protocol wrappers are not source repair objects");
    } catch (IllegalArgumentException expected) {
      org.junit.Assert.assertTrue(expected.getMessage().contains("Generated routing wrappers"));
    }
    String encoding =
        new String(Files.readAllBytes(output.resolve("network.smt2")), StandardCharsets.UTF_8);
    org.junit.Assert.assertFalse(encoding.contains("(forall"));
    assertTrue(encoding.contains("(define-fun Native_r0_route_map_IMPORT "));
    assertTrue(encoding.contains("(define-fun Active_r0_route_map_IMPORT "));
    String metadata =
        new String(Files.readAllBytes(output.resolve("interface.json")), StandardCharsets.UTF_8);
    org.junit.Assert.assertTrue(metadata.contains("Function_r0_route_map_IMPORT"));
    org.junit.Assert.assertTrue(metadata.contains("preparedInput"));
    try (Context ctx = new Context()) {
      Solver check = ctx.mkSolver();
      check.add(ctx.parseSMTLIB2String(encoding, null, null, null, null));
      check.add(ctx.mkNot(ctx.mkBoolConst("Enabled_r0_route_map_IMPORT")));
      assertEquals(Status.SATISFIABLE, check.check());
    }
    try {
      ProgrammableRepair.export(graph, question, ImmutableSet.of(), targets, output);
      org.junit.Assert.fail("Export must preserve an existing artifact");
    } catch (IllegalArgumentException expected) {
      org.junit.Assert.assertTrue(expected.getMessage().contains("new repair output"));
    }
  }

  @Test
  public void testMultiPrefixRouteMap() throws Exception {
    verifyProgrammablePredicate("route_map", true);
  }

  @Test
  public void testMultiPrefixPrefixList() throws Exception {
    verifyProgrammablePredicate("prefix_list", true);
  }

  @Test
  public void testMultiPrefixCommunityList() throws Exception {
    verifyProgrammablePredicate("community_list", true);
  }

  @Test
  public void testOpenedRouteMapCannotBypassFailures() throws Exception {
    Batfish batfish =
        BatfishTestUtils.getBatfishFromTestrigText(
            TestrigText.builder()
                .setConfigurationBytes(
                    ImmutableMap.of("r0.cfg", config("route_map").getBytes(StandardCharsets.UTF_8)))
                .build(),
            _temp);
    Graph graph = new Graph(batfish, batfish.getSnapshot());
    HeaderQuestion question = new HeaderQuestion();
    question.setFullEncoding(true);
    question.setFailures(1);
    question.setNodeFailures(1);
    question.setDstIps(ImmutableSet.of(IpWildcard.parse("203.0.113.0/24")));
    Encoder.createOutputDirectory();
    Encoder encoder = new Encoder(graph, question, ImmutableSet.of());
    try {
      BoolExpr enabled =
          encoder.registerProgrammableObject(
              new ConfigurationObjectFunctions.ObjectId(
                  "r0", ConfigurationObjectFunctions.Kind.ROUTE_MAP, "IMPORT"));
      encoder.computeEncoding();
      Context ctx = encoder.getCtx();
      ModuleInvocation call =
          encoder.getMainSlice().getModuleInvocations().stream()
              .filter(c -> c.getDirection() == ModuleInvocation.Direction.IMPORT)
              .findFirst()
              .get();
      RouteInterface input = call.getEncoding().getPolicyInput();
      BoolExpr policyAccepts =
          encoder.getObjectFunctions().routeMap("r0", "IMPORT", input).getAccepted();
      for (boolean nodeFailure : new boolean[] {false, true}) {
        Solver solver = objectSolver(ctx);
        solver.add(encoder.getSolver().getAssertions());
        solver.add(
            enabled,
            call.getInput().getPermitted(),
            policyAccepts,
            ctx.mkEq(input.getPrefixLength(), ctx.mkInt(24)),
            ctx.mkEq(input.getMetric(), ctx.mkInt(1)),
            ctx.mkEq(
                encoder.getSymbolicFailures().getFailedVariable(call.getEdge()),
                ctx.mkInt(nodeFailure ? 0 : 1)),
            ctx.mkEq(
                encoder.getSymbolicFailures().getFailedStartVariable(call.getEdge()),
                ctx.mkInt(nodeFailure ? 1 : 0)));
        assertEquals(Status.SATISFIABLE, solver.check());
        save(
            "route_map_failures",
            (nodeFailure ? "node" : "link") + "_feasible.smt2",
            smt(ctx, ctx.mkAnd(solver.getAssertions())));
        solver.add(call.getOutput().getPermitted());
        assertEquals(Status.UNSATISFIABLE, solver.check());
        save(
            "route_map_failures",
            (nodeFailure ? "node" : "link") + "_accepted.smt2",
            smt(ctx, ctx.mkAnd(solver.getAssertions())));
      }
    } finally {
      encoder._smtWriter.close();
      encoder.getCtx().close();
    }
  }

  private static void findApplications(
      com.microsoft.z3.Expr expression,
      com.microsoft.z3.FuncDecl function,
      java.util.Set<com.microsoft.z3.Expr> seen,
      java.util.Set<com.microsoft.z3.Expr> result) {
    if (!expression.isApp() || !seen.add(expression)) {
      return;
    }
    if (expression.getFuncDecl().equals(function)) {
      result.add(expression);
    }
    for (com.microsoft.z3.Expr child : expression.getArgs()) {
      findApplications(child, function, seen, result);
    }
  }

  @Test
  public void testCommunityFunctionObservesPrecedingSetInPolicyIr() throws Exception {
    String source = config("community_list");
    Batfish batfish =
        BatfishTestUtils.getBatfishFromTestrigText(
            TestrigText.builder()
                .setConfigurationBytes(
                    ImmutableMap.of("r0.cfg", source.getBytes(StandardCharsets.UTF_8)))
                .build(),
            _temp);
    Graph graph = new Graph(batfish, batfish.getSnapshot());
    // Test the supported VI compiler boundary explicitly. Cisco continue lowers to an
    // unsupported CallStatement in this native baseline and is tested separately below.
    org.batfish.datamodel.routing_policy.RoutingPolicy policy =
        graph.getConfigurations().get("r0").getRoutingPolicies().get("IMPORT");
    java.util.List<org.batfish.datamodel.routing_policy.statement.Statement> statements =
        new java.util.ArrayList<>(policy.getStatements());
    statements.add(
        0,
        new org.batfish.datamodel.routing_policy.statement.SetCommunity(
            new org.batfish.datamodel.routing_policy.expr.LiteralCommunitySet(
                ImmutableSet.of(
                    org.batfish.datamodel.bgp.community.StandardCommunity.of(65000, 100)))));
    policy.setStatements(statements);
    HeaderQuestion question = new HeaderQuestion();
    question.setFullEncoding(true);
    question.setDstIps(ImmutableSet.of(IpWildcard.parse("203.0.113.0/24")));
    Encoder.createOutputDirectory();
    Encoder encoder = new Encoder(graph, question, ImmutableSet.of());
    try {
      BoolExpr enabled =
          encoder.registerProgrammableObject(
              new ConfigurationObjectFunctions.ObjectId(
                  "r0", ConfigurationObjectFunctions.Kind.COMMUNITY_LIST, "MATCH"));
      encoder.computeEncoding();
      Context ctx = encoder.getCtx();
      ModuleInvocation call =
          encoder.getMainSlice().getModuleInvocations().stream()
              .filter(c -> c.getDirection() == ModuleInvocation.Direction.IMPORT)
              .findFirst()
              .get();
      RouteInterface input = call.getInput();
      Solver solver = objectSolver(ctx);
      solver.add(encoder.getSolver().getAssertions());
      solver.add(
          enabled,
          call.getInvoked(),
          ctx.mkEq(input.getPrefixLength(), ctx.mkInt(24)),
          ctx.mkEq(input.getCommunities(), ctx.mkBV(0, input.getCommunities().getSortSize())));
      assertEquals(Status.SATISFIABLE, solver.check());
      java.util.Set<com.microsoft.z3.Expr> applications = new java.util.LinkedHashSet<>();
      com.microsoft.z3.FuncDecl function =
          encoder
              .getObjectFunctions()
              .getActiveDeclarations()
              .get(
                  new ConfigurationObjectFunctions.ObjectId(
                      "r0", ConfigurationObjectFunctions.Kind.COMMUNITY_LIST, "MATCH"));
      com.microsoft.z3.Expr parentBody =
          encoder
              .getObjectFunctions()
              .getDefinitions()
              .get(
                  new ConfigurationObjectFunctions.ObjectId(
                      "r0", ConfigurationObjectFunctions.Kind.ROUTE_MAP, "IMPORT"))
              .body;
      findApplications(parentBody, function, new java.util.HashSet<>(), applications);
      org.junit.Assert.assertFalse(applications.isEmpty());
      int bit =
          graph.getAllCommunitiesIndex().entrySet().stream()
              .filter(
                  e ->
                      e.getKey().getType() == CommunityVar.Type.EXACT
                          && e.getKey().getLiteralValue().toString().equals("65000:100"))
              .findFirst()
              .get()
              .getValue();
      for (com.microsoft.z3.Expr application : applications) {
        solver.push();
        solver.add(
            ctx.mkNot(
                ctx.mkEq(
                    application.getArgs()[0],
                    ctx.mkBV(1L << bit, input.getCommunities().getSortSize()))));
        assertEquals(Status.UNSATISFIABLE, solver.check());
        save(
            "community_list_current_state",
            "wrong_argument.smt2",
            smt(ctx, ctx.mkAnd(solver.getAssertions())));
        solver.pop();
      }
      save(
          "community_list_current_state",
          "feasible.smt2",
          smt(ctx, ctx.mkAnd(solver.getAssertions())));
      save("community_list_current_state", "r0.cfg", source);
      save(
          "community_list_current_state",
          "scope.txt",
          "Parsed r0.cfg, then prepended SetCommunity(65000:100) to IMPORT's VI statements. This"
              + " tests the supported compiler IR, not Cisco continue syntax.\n");
    } finally {
      encoder._smtWriter.close();
      encoder.getCtx().close();
    }
  }

  @Test
  public void testCiscoContinueIsExplicitlyUnsupported() throws Exception {
    String source =
        config("community_list")
            .replace(
                "route-map IMPORT permit 10\n match community MATCH",
                "route-map IMPORT permit 10\n"
                    + " set community 65000:100\n"
                    + " continue 20\n"
                    + "route-map IMPORT permit 20\n"
                    + " match community MATCH");
    Batfish batfish =
        BatfishTestUtils.getBatfishFromTestrigText(
            TestrigText.builder()
                .setConfigurationBytes(
                    ImmutableMap.of("r0.cfg", source.getBytes(StandardCharsets.UTF_8)))
                .build(),
            _temp);
    HeaderQuestion question = new HeaderQuestion();
    question.setFullEncoding(true);
    question.setDstIps(ImmutableSet.of(IpWildcard.parse("203.0.113.0/24")));
    Encoder.createOutputDirectory();
    try {
      Encoder encoder =
          new Encoder(new Graph(batfish, batfish.getSnapshot()), question, ImmutableSet.of());
      encoder._smtWriter.close();
      encoder.getCtx().close();
      org.junit.Assert.fail(
          "Native CallStatement support must be audited before enabling Cisco continue");
    } catch (org.batfish.common.BatfishException expected) {
      org.junit.Assert.assertTrue(expected.getMessage().contains("CallStatement"));
    }
  }
}
