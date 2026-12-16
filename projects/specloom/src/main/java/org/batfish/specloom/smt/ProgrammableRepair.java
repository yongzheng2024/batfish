package org.batfish.specloom.smt;

import com.microsoft.z3.BoolExpr;
import com.microsoft.z3.Expr;
import com.microsoft.z3.FuncDecl;
import com.microsoft.z3.Solver;
import java.io.IOException;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.Paths;
import java.util.ArrayList;
import java.util.Collections;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import org.batfish.common.util.BatfishObjectMapper;
import org.batfish.datamodel.acl.MatchHeaderSpace;
import org.batfish.specloom.CommunityVar;
import org.batfish.specloom.Graph;
import org.batfish.specloom.GraphEdge;
import org.batfish.specloom.question.HeaderLocationQuestion;
import org.batfish.specloom.question.HeaderQuestion;
import org.batfish.specloom.utils.PathRegexes;
import org.batfish.specloom.utils.PatternUtils;

/** Export a standalone repair problem without changing verification defaults. */
public final class ProgrammableRepair {
  private ProgrammableRepair() {}

  /** A configuration identity; kind is prefix_list, community_list, or route_map. */
  public static final class Target {
    private final ConfigurationObjectFunctions.ObjectId _id;

    public Target(String device, String kind, String name) {
      _id =
          new ConfigurationObjectFunctions.ObjectId(
              device,
              ConfigurationObjectFunctions.Kind.valueOf(kind.toUpperCase(java.util.Locale.ROOT)),
              name);
    }
  }

  /**
   * Export every supported route-map, prefix-list and community-list reached during encoding.
   * Each object has one independent mode, shared by all its calls. The consumer binds the modes
   * and provides environment assumptions and requirements separately. Uses a fresh
   * context. The question must request full encoding. Existing output files are not overwritten.
   * Supply freshly parsed configuration ASTs for each export: native initialization stores
   * context-owned SMT expressions in them. Wrapping previously encoded ASTs in a new Graph is not
   * sufficient.
   */
  public static void export(
      Graph graph, HeaderQuestion question, Set<GraphEdge> destinations, Path directory)
      throws IOException {
    export(graph, question, destinations, Collections.emptyList(), directory, true);
  }

  /** A nonempty target list restricts the export for debugging. An empty list selects all. */
  public static void export(
      Graph graph,
      HeaderQuestion question,
      Set<GraphEdge> destinations,
      List<Target> targets,
      Path directory)
      throws IOException {
    export(graph, question, destinations, targets, directory, true);
  }

  /** Baseline export for independent comparisons; no object modules or repair targets. */
  public static void exportNative(
      Graph graph, HeaderQuestion question, Set<GraphEdge> destinations, Path directory)
      throws IOException {
    export(graph, question, destinations, Collections.emptyList(), directory, false);
  }

  /** Export a benchmark's destination domain and reachability or isolation goal with all modes open. */
  public static Path exportBenchmark(Graph graph, HeaderLocationQuestion question) throws IOException {
    PathRegexes patterns = new PathRegexes(question);
    Set<GraphEdge> destinations = new LinkedHashSet<>(PatternUtils.findMatchingEdges(graph, patterns));
    List<String> sources = PatternUtils.findMatchingSourceNodes(graph, patterns);
    if (destinations.isEmpty() || sources.isEmpty()) {
      throw new IllegalArgumentException("Benchmark must match ingress nodes and destination interfaces");
    }
    Path directory = Paths.get(Encoder.createOutputDirectory());
    export(graph, question, destinations, Collections.emptyList(), directory, true, sources);
    return directory;
  }

  private static void export(
      Graph graph,
      HeaderQuestion question,
      Set<GraphEdge> destinations,
      List<Target> targets,
      Path directory,
      boolean modules)
      throws IOException {
    export(graph, question, destinations, targets, directory, modules, Collections.emptyList());
  }

  private static void export(
      Graph graph,
      HeaderQuestion question,
      Set<GraphEdge> destinations,
      List<Target> targets,
      Path directory,
      boolean modules,
      List<String> benchmarkSources)
      throws IOException {
    if (!question.getFullEncoding()) {
      throw new IllegalArgumentException("Repair export requires full encoding");
    }
    if (Files.exists(directory.resolve("network.smt2"))
        || Files.exists(directory.resolve("interface.json"))) {
      throw new IllegalArgumentException("Choose a new repair output directory");
    }
    for (Target target : targets) {
      Encoder.validateProgrammableObject(graph, target._id);
    }
    Files.createDirectories(directory);
    if (benchmarkSources.isEmpty()) {
      Encoder.createOutputDirectory();
    }
    long constructionStarted = System.nanoTime();
    Encoder encoder = new Encoder(graph, question, destinations);
    try {
      if (modules && targets.isEmpty()) {
        encoder.enableProgrammableRepair();
      } else {
        for (Target target : targets) {
          encoder.registerProgrammableObject(target._id);
        }
      }
      encoder.computeEncoding();
      if (!benchmarkSources.isEmpty()) {
        writeBenchmarkQuery(
            encoder, (HeaderLocationQuestion) question, destinations, benchmarkSources, directory);
      }
      double constructionSeconds = (System.nanoTime() - constructionStarted) / 1e9;
      Map<String, Object> metadata = manifest(encoder, graph);
      metadata.put("encodingConstructionSeconds", constructionSeconds);
      Solver exporter = encoder.getCtx().mkSolver();
      exporter.add(encoder.getSolver().getAssertions());
      Files.write(
          directory.resolve("network.smt2"),
          (exporter + "\n(check-sat)\n").getBytes(StandardCharsets.UTF_8));
      Files.write(
          directory.resolve("interface.json"),
          BatfishObjectMapper.writePrettyStringRuntimeError(metadata)
              .getBytes(StandardCharsets.UTF_8));
    } finally {
      encoder._smtWriter.close();
      encoder.getCtx().close();
    }
  }

  private static void writeBenchmarkQuery(
      Encoder encoder,
      HeaderLocationQuestion question,
      Set<GraphEdge> destinations,
      List<String> sources,
      Path directory)
      throws IOException {
    EncoderSlice slice = encoder.getMainSlice();
    Map<String, BoolExpr> reachability = new PropertyAdder(slice).instrumentReachability(destinations);
    List<BoolExpr> goals = new ArrayList<>();
    for (String source : sources) {
      BoolExpr reachable = reachability.get(source);
      goals.add(question.getNegate() ? encoder.mkNot(reachable) : reachable);
    }
    // The solver receives reachability definitions. The desired property stays in the query
    // so a broken native configuration can still be exported and repaired.
    Map<String, Boolean> modes = new LinkedHashMap<>();
    encoder.getObjectFunctions().getModes().keySet().forEach(id -> modes.put(id.getFunctionName(), true));
    SymbolicPacket packet = slice.getSymbolicPacket();
    BoolExpr environment =
        new IpAccessListToBoolExpr(encoder.getCtx(), packet)
            .visitMatchHeaderSpace(new MatchHeaderSpace(question.getHeaderSpace()));
    Map<String, Object> query = new LinkedHashMap<>();
    query.put("modes", modes);
    query.put("environment", environment.toString());
    query.put("environment_variables", Collections.singletonList(packet.getDstIp().toString()));
    query.put("guarantee", encoder.mkAnd(goals.toArray(new BoolExpr[0])).toString());
    Files.write(
        directory.resolve("input_query.json"),
        BatfishObjectMapper.writePrettyStringRuntimeError(query).getBytes(StandardCharsets.UTF_8));
  }

  private static Map<String, String> route(RouteInterface route) {
    Map<String, String> result = new LinkedHashMap<>();
    result.put("record", route.getRecordName());
    result.put("destinationIp", route.getDestinationIp().toString());
    result.put("accepted", route.getPermitted().toString());
    result.put("prefixLength", route.getPrefixLength().toString());
    if (route.getMetric() != null) {
      result.put("asPathLength", route.getMetric().toString());
    }
    if (route.getMed() != null) {
      result.put("med", route.getMed().toString());
    }
    if (route.getLocalPref() != null) {
      result.put("localPreference", route.getLocalPref().toString());
    }
    if (route.getAdminDist() != null) {
      result.put("adminDistance", route.getAdminDist().toString());
    }
    if (route.getCommunities() != null) {
      result.put("communities", route.getCommunities().toString());
    }
    return result;
  }

  private static void applications(
      Expr expression, Set<FuncDecl> functions, Set<Expr> seen, Map<String, Object> applications) {
    if (!seen.add(expression)) {
      return;
    }
    if (functions.contains(expression.getFuncDecl())) {
      Map<String, Object> item = new LinkedHashMap<>();
      item.put("function", expression.getFuncDecl().getName().toString());
      List<String> arguments = new ArrayList<>();
      for (Expr argument : expression.getArgs()) {
        arguments.add(argument.toString());
      }
      item.put("arguments", arguments);
      item.put("term", expression.toString());
      applications.put(expression.toString(), item);
    }
    for (Expr child : expression.getArgs()) {
      applications(child, functions, seen, applications);
    }
  }

  /** Metadata holds identity/provenance; consumers never need to decode native SMT suffixes. */
  static Map<String, Object> manifest(Encoder encoder, Graph graph) {
    Map<String, Object> result = new LinkedHashMap<>();
    result.put("schemaVersion", encoder.hasObjectDefinitions() ? 2 : 1);
    result.put("scope", "one configuration snapshot and community dictionary; bounded eBGP repair");
    ConfigurationObjectFunctions registry = encoder.getObjectFunctions();
    List<Object> objects = new ArrayList<>();
    for (Map.Entry<ConfigurationObjectFunctions.ObjectId, FuncDecl> entry :
        registry.getDeclarations().entrySet()) {
      ConfigurationObjectFunctions.ObjectId id = entry.getKey();
      FuncDecl function = entry.getValue();
      Map<String, Object> object = new LinkedHashMap<>();
      object.put("device", id.getDevice());
      object.put("kind", id.getKind().toString().toLowerCase(java.util.Locale.ROOT));
      object.put("name", id.getName());
      object.put("function", function.getName().toString());
      object.put("enabled", registry.mode(id).toString());
      object.put("repairable", registry.getEnabled(id) != null);
      ConfigurationObjectFunctions.Definition definition = registry.getDefinitions().get(id);
      if (definition != null) {
        object.put("definition", definition.constraint.toString());
      }
      List<String> domain = new ArrayList<>();
      for (com.microsoft.z3.Sort sort : function.getDomain()) {
        domain.add(sort.toString());
      }
      object.put("domain", domain);
      object.put("range", function.getRange().toString());
      List<String> fields = new ArrayList<>();
      if (id.getKind() != ConfigurationObjectFunctions.Kind.COMMUNITY_LIST) {
        fields.add("destinationIp");
        fields.add("prefixLength");
      }
      if (id.getKind() == ConfigurationObjectFunctions.Kind.ROUTE_MAP) {
        Collections.addAll(fields, "asPathLength", "med", "localPreference");
      }
      if (fields.size() < domain.size()) {
        fields.add("communities");
      }
      object.put("arguments", fields);
      // The converted Graph does not retain vendor source lines; do not invent them.
      object.put("sourceLocation", null);
      objects.add(object);
    }
    result.put("objects", objects);
    result.put(
        "configurationConstants",
        encoder.getConfigurationConstants().stream()
            .map(Object::toString)
            .sorted()
            .collect(java.util.stream.Collectors.toList()));
    List<Object> communities = new ArrayList<>();
    for (Map.Entry<CommunityVar, Integer> entry : encoder.getCommunityIndex().entrySet()) {
      Map<String, Object> community = new LinkedHashMap<>();
      community.put("bit", entry.getValue());
      community.put("type", entry.getKey().getType().toString());
      community.put("regex", entry.getKey().getRegex());
      community.put(
          "literal",
          entry.getKey().getLiteralValue() == null
              ? null
              : entry.getKey().getLiteralValue().toString());
      communities.add(community);
    }
    result.put("communityDictionary", communities);
    result.put(
        "communityAbstraction",
        graph.getAllCommunitiesIndex().isEmpty() && !encoder.getCommunityIndex().isEmpty()
            ? "One OTHER .* bit: empty set versus existence of any community; no literal identity"
            : "Configuration-derived EXACT/OTHER community dictionary");
    List<Object> connections = new ArrayList<>();
    Set<FuncDecl> functions = new LinkedHashSet<>(registry.getDeclarations().values());
    for (Map.Entry<String, EncoderSlice> slice : encoder.getSlices().entrySet()) {
      for (ModuleInvocation call : slice.getValue().getModuleInvocations()) {
        Map<String, Object> connection = new LinkedHashMap<>();
        connection.put("slice", slice.getKey());
        connection.put("device", call.getEdge().getRouter());
        connection.put("interface", call.getEdge().getStart().getName());
        connection.put("peerDevice", call.getEdge().getPeer());
        connection.put("direction", call.getDirection().toString());
        connection.put("entryPolicy", call.getPolicyName());
        connection.put("active", call.getInvoked().toString());
        connection.put("input", route(call.getInput()));
        connection.put("preparedInput", route(call.getEncoding().getPolicyInput()));
        connection.put("policyResult", route(call.getEncoding().getPolicyResult()));
        connection.put("output", route(call.getOutput()));
        Map<String, Object> calls = new LinkedHashMap<>();
        Set<Expr> seen = new LinkedHashSet<>();
        applications(call.getEncoding().getRelation(), functions, seen, calls);
        for (TransferEncoding.Definition definition : call.getEncoding().getDefinitions()) {
          applications(definition.getConstraint(), functions, seen, calls);
        }
        connection.put("applications", new ArrayList<>(calls.values()));
        connections.add(connection);
      }
    }
    result.put("connections", connections);
    // Independent external coordinates are a semantic boundary, not a naming convention.
    Set<String> external = new LinkedHashSet<>();
    for (EncoderSlice slice : encoder.getSlices().values()) {
      SymbolicPacket packet = slice.getSymbolicPacket();
      for (Expr value :
          new Expr[] {
            packet.getDstIp(),
            packet.getSrcIp(),
            packet.getDstPort(),
            packet.getSrcPort(),
            packet.getIcmpCode(),
            packet.getIcmpType(),
            packet.getIpProtocol(),
            packet.getTcpAck(),
            packet.getTcpCwr(),
            packet.getTcpEce(),
            packet.getTcpFin(),
            packet.getTcpPsh(),
            packet.getTcpRst(),
            packet.getTcpSyn(),
            packet.getTcpUrg()
          }) {
        external.add(value.toString());
      }
      for (SymbolicRouteBV route : slice.getLogicalGraph().getEnvironmentVars().values()) {
        for (Expr value :
            new Expr[] {
              route.getPermitted(),
              route.getPrefixLength(),
              route.getMetric(),
              route.getMed(),
              route.getLocalPref(),
              route.getAdminDist(),
              route.getRouterId(),
              route.getCommunitiesBitVec()
            }) {
          if (value != null
              && !value.isNumeral()
              && !value.toString().equals("true")
              && !value.toString().equals("false")) {
            external.add(value.toString());
          }
        }
      }
    }
    SymbolicFailures failures = encoder.getSymbolicFailures();
    failures.getFailedEdgeLinks().values().forEach(v -> external.add(v.toString()));
    failures.getFailedNodes().values().forEach(v -> external.add(v.toString()));
    failures
        .getFailedInternalLinks()
        .forEach((router, peer, value) -> external.add(value.toString()));
    result.put("externalContext", new ArrayList<>(external));
    List<Object> routing = new ArrayList<>();
    List<Object> forwarding = new ArrayList<>();
    for (Map.Entry<String, EncoderSlice> entry : encoder.getSlices().entrySet()) {
      EncoderSlice slice = entry.getValue();
      for (Map.Entry<String, SymbolicRouteBV> best :
          slice.getSymbolicDecisions().getBestNeighbor().entrySet()) {
        Map<String, Object> row = new LinkedHashMap<>();
        row.put("slice", entry.getKey());
        row.put("device", best.getKey());
        row.put(
            "best",
            route(new RouteInterface(best.getValue(), slice.getSymbolicPacket().getDstIp())));
        routing.add(row);
      }
      slice
          .getSymbolicDecisions()
          .getControlForwarding()
          .forEach(
              (device, edge, control) -> {
                Map<String, Object> row = new LinkedHashMap<>();
                row.put("slice", entry.getKey());
                row.put("device", device);
                row.put("interface", edge.getStart().getName());
                row.put("control", control.toString());
                Expr data = slice.getSymbolicDecisions().getDataForwarding().get(device, edge);
                if (data != null) {
                  row.put("data", data.toString());
                }
                forwarding.add(row);
              });
    }
    result.put("routing", routing);
    result.put("forwarding", forwarding);
    return result;
  }
}
