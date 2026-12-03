package org.batfish.minesweeper.smt;

import com.microsoft.z3.Expr;
import com.microsoft.z3.FuncDecl;
import com.microsoft.z3.Solver;
import java.io.IOException;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Collections;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import org.batfish.common.util.BatfishObjectMapper;
import org.batfish.minesweeper.CommunityVar;
import org.batfish.minesweeper.Graph;
import org.batfish.minesweeper.GraphEdge;
import org.batfish.minesweeper.question.HeaderQuestion;

/**
 * Export a standalone, explicitly selected repair problem without changing verification defaults.
 */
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
   * Export B and semantic metadata. Modes are deliberately not fixed: the consumer must choose
   * every mode, supply environment assumptions, and state its requirement separately. Uses a fresh
   * context. The question must request full encoding. Existing output files are not overwritten.
   */
  public static void export(
      Graph graph,
      HeaderQuestion question,
      Set<GraphEdge> destinations,
      List<Target> targets,
      Path directory)
      throws IOException {
    if (!question.getFullEncoding()) {
      throw new IllegalArgumentException("Repair export requires full encoding");
    }
    if (Files.exists(directory.resolve("network.smt2"))
        || Files.exists(directory.resolve("interface.json"))) {
      throw new IllegalArgumentException("Choose a new repair output directory");
    }
    Files.createDirectories(directory);
    Encoder.createOutputDirectory();
    Encoder encoder = new Encoder(graph, question, destinations);
    try {
      for (Target target : targets) {
        encoder.registerProgrammableObject(target._id);
      }
      encoder.computeEncoding();
      Solver exporter = encoder.getCtx().mkSolver();
      exporter.add(encoder.getSolver().getAssertions());
      Files.write(
          directory.resolve("network.smt2"),
          (exporter + "\n(check-sat)\n").getBytes(StandardCharsets.UTF_8));
      Files.write(
          directory.resolve("interface.json"),
          BatfishObjectMapper.writePrettyStringRuntimeError(manifest(encoder, graph))
              .getBytes(StandardCharsets.UTF_8));
    } finally {
      encoder._smtWriter.close();
      encoder.getCtx().close();
    }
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
    result.put("schemaVersion", 1);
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
      object.put("enabled", registry.getEnabled(id).toString());
      List<String> domain = new ArrayList<>();
      for (com.microsoft.z3.Sort sort : function.getDomain()) {
        domain.add(sort.toString());
      }
      object.put("domain", domain);
      object.put("range", function.getRange().toString());
      List<String> fields = new ArrayList<>();
      if (id.getKind() != ConfigurationObjectFunctions.Kind.COMMUNITY_LIST) {
        fields.add("networkAddress");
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
    List<Object> communities = new ArrayList<>();
    for (Map.Entry<CommunityVar, Integer> entry : graph.getAllCommunitiesIndex().entrySet()) {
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
    return result;
  }
}
