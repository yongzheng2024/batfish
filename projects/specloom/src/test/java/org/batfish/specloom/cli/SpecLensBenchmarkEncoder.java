package org.batfish.specloom.cli;

import com.fasterxml.jackson.databind.ObjectMapper;
import com.fasterxml.jackson.databind.SerializationFeature;
import java.io.BufferedReader;
import java.io.File;
import java.io.FileWriter;
import java.io.IOException;
import java.io.PrintWriter;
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
import java.util.SortedMap;
import java.util.TreeMap;
import java.util.stream.Stream;
import org.batfish.common.Answerer;
import org.batfish.common.util.BatfishObjectMapper;
import org.batfish.datamodel.ConcreteInterfaceAddress;
import org.batfish.datamodel.Configuration;
import org.batfish.datamodel.Interface;
import org.batfish.datamodel.IpWildcard;
import org.batfish.datamodel.Prefix;
import org.batfish.datamodel.answers.AnswerElement;
import org.batfish.main.Batfish;
import org.batfish.main.BatfishTestUtils;
import org.batfish.main.TestrigText;
import org.batfish.minesweeper.answers.SmtReachabilityAnswerElement;
import org.batfish.minesweeper.question.SmtLoadBalanceQuestionPlugin.LoadBalanceQuestion;
import org.batfish.minesweeper.question.SmtReachabilityQuestionPlugin.ReachabilityQuestion;
import org.batfish.minesweeper.smt.Encoder;
import org.batfish.minesweeper.utils.RibPrinter;
import org.batfish.question.routes.RoutesAnswerer;
import org.batfish.question.routes.RoutesQuestion;
import org.batfish.starloom.model.SpecPredicate;
import org.batfish.starloom.model.SpecPredicate.Type;
import org.junit.rules.TemporaryFolder;

/**
 * Runs the restored upstream SpecLens ({@code org.batfish.minesweeper}) SMT encoding against a
 * Cornetto-format benchmark ({@code configs/} + {@code specifications_*.csv} + optional {@code
 * topology.csv}).
 */
public final class SpecLensBenchmarkEncoder {

  private SpecLensBenchmarkEncoder() {}

  public static void main(String[] args) throws Exception {
    Path configsDir = null;
    Path specsCsv = null;
    Path topologyFile = null;
    Path outputDir = null;
    String propertyFilter = "all";
    boolean brokenOnly = false;

    for (int i = 0; i < args.length; i++) {
      switch (args[i]) {
        case "--configs":
          configsDir = Paths.get(args[++i]).toAbsolutePath();
          break;
        case "--specs":
          specsCsv = Paths.get(args[++i]).toAbsolutePath();
          break;
        case "--topology":
          topologyFile = Paths.get(args[++i]).toAbsolutePath();
          break;
        case "--output":
          outputDir = Paths.get(args[++i]).toAbsolutePath();
          break;
        case "--property":
          propertyFilter = args[++i];
          break;
        case "--broken-only":
          brokenOnly = true;
          break;
        default:
          throw new IllegalArgumentException("Unknown argument: " + args[i]);
      }
    }
    if (configsDir == null || specsCsv == null || outputDir == null) {
      throw new IllegalArgumentException(
          "Required: --configs <dir> --specs <csv> --output <dir> "
              + "[--topology <file>] [--property <1-based-idx|all>] [--broken-only]");
    }
    String smtPrefix = System.getenv("SMT_DIRECTORY_PREFIX");
    if (smtPrefix == null || smtPrefix.trim().isEmpty()) {
      throw new IllegalArgumentException(
          "SMT_DIRECTORY_PREFIX environment variable must be set to the output directory");
    }
    Files.createDirectories(outputDir);
    Files.createDirectories(Paths.get(smtPrefix));

    List<SpecPredicate> allPreds = SpecPredicate.loadCornettoCsv(specsCsv);
    List<Integer> selectedIndices = selectIndices(allPreds, propertyFilter, brokenOnly);

    TemporaryFolder temp = new TemporaryFolder();
    temp.create();
    try {
      TestrigText testrig = loadTestrig(configsDir, topologyFile);
      Batfish batfish = BatfishTestUtils.getBatfishFromTestrigText(testrig, temp);
      Map<String, Configuration> configs = batfish.loadConfigurations(batfish.getSnapshot());
      Map<Prefix, Set<String>> originators = findOriginators(configs);

      List<Map<String, Object>> results = new ArrayList<>();
      for (int idx : selectedIndices) {
        SpecPredicate pred = allPreds.get(idx);
        Set<String> origins = originators.getOrDefault(pred.getPrefix(), Collections.emptySet());
        if (origins.isEmpty()) {
          System.out.printf(
              "[!] Skipping property %d (%s %s %s): no originator found in snapshot%n",
              idx + 1, pred.getType(), pred.getNode(), pred.getPrefix());
          continue;
        }
        String finalNodeRegex = String.join("|", origins);
        String smtOut = Encoder.createOutputDirectory();
        writeSimulationOutputs(batfish, smtOut);

        Map<String, Object> propJson = new LinkedHashMap<>();
        propJson.put("index", idx + 1);
        propJson.put("predicate_type", pred.getType().name().toLowerCase());
        propJson.put("ingressNodeRegex", pred.getNode());
        propJson.put("finalNodeRegex", finalNodeRegex);
        propJson.put("dstIps", Collections.singletonList(pred.getPrefix().toString()));
        propJson.put("negate", pred.getType() == Type.ISOLATION);
        if (pred.getNumRoutes() != null) {
          propJson.put("numRoutes", pred.getNumRoutes());
        }
        propJson.put("source", pred.getSourceLabel().name().toLowerCase());
        BatfishObjectMapper.prettyWriter()
            .writeValue(new File(smtOut, "0_all_property.json"), propJson);

        long startedMs = System.currentTimeMillis();
        boolean verified;
        String questionKind;
        if (pred.getType() == Type.LOAD_BALANCING) {
          questionKind = "smt-load-balance";
          LoadBalanceQuestion q = new LoadBalanceQuestion();
          q.setIngressNodeRegex(pred.getNode());
          q.setFinalNodeRegex(finalNodeRegex);
          q.setDstIps(Collections.singleton(IpWildcard.parse(pred.getPrefix().toString())));
          q.setThreshold(pred.getNumRoutes() != null ? pred.getNumRoutes() : 2);
          AnswerElement answer = Answerer.create(q, batfish).answer(batfish.getSnapshot());
          verified =
              answer instanceof SmtReachabilityAnswerElement
                  && ((SmtReachabilityAnswerElement) answer).getResult().isVerified();
        } else {
          questionKind = "smt-reachability";
          ReachabilityQuestion q = new ReachabilityQuestion();
          q.setIngressNodeRegex(pred.getNode());
          q.setFinalNodeRegex(finalNodeRegex);
          q.setDstIps(Collections.singleton(IpWildcard.parse(pred.getPrefix().toString())));
          q.setNegate(pred.getType() == Type.ISOLATION);
          AnswerElement answer = Answerer.create(q, batfish).answer(batfish.getSnapshot());
          verified =
              answer instanceof SmtReachabilityAnswerElement
                  && ((SmtReachabilityAnswerElement) answer).getResult().isVerified();
        }
        long elapsedMs = System.currentTimeMillis() - startedMs;

        Map<String, Object> row = new LinkedHashMap<>();
        row.put("index", idx + 1);
        row.put("predicate", pred.getType().name().toLowerCase());
        row.put("node", pred.getNode());
        row.put("prefix", pred.getPrefix().toString());
        row.put("finalNodeRegex", finalNodeRegex);
        row.put("source", pred.getSourceLabel().name().toLowerCase());
        row.put("question", questionKind);
        row.put("verified", verified);
        row.put("elapsedMs", elapsedMs);
        row.put("outputDir", smtOut);
        results.add(row);

        System.out.printf(
            "[SpecLens] #%02d %-14s %-10s %-18s (%4d ms) dir=%s%n",
            idx + 1,
            pred.getType().name().toLowerCase(),
            pred.getNode(),
            pred.getPrefix(),
            elapsedMs,
            Paths.get(smtOut).getFileName());
      }

      Map<String, Object> manifest = new LinkedHashMap<>();
      manifest.put("mode", "speclens");
      manifest.put("configs", configsDir.toString());
      manifest.put("specs", specsCsv.toString());
      manifest.put("topology", topologyFile != null ? topologyFile.toString() : null);
      manifest.put("propertiesEncoded", results.size());
      manifest.put("results", results);
      ObjectMapper mapper = new ObjectMapper().enable(SerializationFeature.INDENT_OUTPUT);
      Files.write(
          outputDir.resolve("speclens_manifest.json"),
          (mapper.writeValueAsString(manifest) + "\n").getBytes(StandardCharsets.UTF_8));
    } finally {
      temp.delete();
    }
  }

  private static List<Integer> selectIndices(
      List<SpecPredicate> preds, String filter, boolean brokenOnly) {
    List<Integer> out = new ArrayList<>();
    if ("all".equalsIgnoreCase(filter)) {
      for (int i = 0; i < preds.size(); i++) {
        if (!brokenOnly || preds.get(i).getSourceLabel() != SpecPredicate.SourceLabel.INTACT) {
          out.add(i);
        }
      }
      return out;
    }
    int oneBased = Integer.parseInt(filter.trim());
    if (oneBased < 1 || oneBased > preds.size()) {
      throw new IllegalArgumentException(
          "Property index must be in 1.." + preds.size() + ", got " + oneBased);
    }
    out.add(oneBased - 1);
    return out;
  }

  private static void writeSimulationOutputs(Batfish batfish, String outputDir) throws IOException {
    try (PrintWriter bgpWriter =
            new PrintWriter(new FileWriter(new File(outputDir, "0_sim_bgp_routes.txt"), false));
        PrintWriter ospfWriter =
            new PrintWriter(new FileWriter(new File(outputDir, "0_sim_ospf_routes.txt"), false));
        PrintWriter dpWriter =
            new PrintWriter(new FileWriter(new File(outputDir, "0_sim_data_plane.txt"), false))) {
      batfish.computeDataPlane(batfish.getSnapshot(), bgpWriter, ospfWriter);
      RoutesQuestion rq = new RoutesQuestion();
      AnswerElement ans = new RoutesAnswerer(rq, batfish).answer(batfish.getSnapshot());
      RibPrinter.printRouteTable(ans, dpWriter);
    }
  }

  private static Map<Prefix, Set<String>> findOriginators(Map<String, Configuration> configs) {
    Map<Prefix, Set<String>> map = new LinkedHashMap<>();
    for (Map.Entry<String, Configuration> e : configs.entrySet()) {
      for (Interface iface : e.getValue().getAllInterfaces().values()) {
        if (!iface.getActive()) {
          continue;
        }
        ConcreteInterfaceAddress addr = iface.getConcreteAddress();
        if (addr != null) {
          map.computeIfAbsent(addr.getPrefix(), k -> new LinkedHashSet<>()).add(e.getKey());
        }
      }
    }
    return map;
  }

  static TestrigText loadTestrig(Path configsDir, Path topologyFile) throws IOException {
    SortedMap<String, byte[]> configBytes = new TreeMap<>();
    try (Stream<Path> stream = Files.list(configsDir)) {
      for (Path p :
          (Iterable<Path>) stream.filter(x -> x.toString().endsWith(".cfg")).sorted()::iterator) {
        configBytes.put(p.getFileName().toString(), Files.readAllBytes(p));
      }
    }
    if (configBytes.isEmpty()) {
      throw new IllegalArgumentException("No .cfg files found in " + configsDir);
    }
    TestrigText testrig = TestrigText.builder().setConfigurationBytes(configBytes).build();
    if (topologyFile != null && Files.isRegularFile(topologyFile)) {
      String l1Json = toLayer1TopologyJson(topologyFile);
      if (l1Json != null) {
        testrig.setLayer1TopologyBytes(l1Json.getBytes(StandardCharsets.UTF_8));
      }
    }
    return testrig;
  }

  static String toLayer1TopologyJson(Path topologyFile) throws IOException {
    String name = topologyFile.getFileName().toString().toLowerCase();
    if (name.endsWith("layer1_topology.json")) {
      return new String(Files.readAllBytes(topologyFile), StandardCharsets.UTF_8);
    }
    if (name.endsWith(".csv")) {
      List<Map<String, Object>> edges = new ArrayList<>();
      try (BufferedReader br = Files.newBufferedReader(topologyFile, StandardCharsets.UTF_8)) {
        String header = br.readLine();
        if (header == null) {
          return null;
        }
        String line;
        while ((line = br.readLine()) != null) {
          line = line.trim();
          if (line.isEmpty()) {
            continue;
          }
          String[] parts = line.split(",");
          if (parts.length < 4) {
            continue;
          }
          // Support node1,interface1,ip1,node2,interface2,ip2 or node1,interface1,node2,interface2
          String n1 = parts[0].trim();
          String i1 = parts[1].trim();
          String n2 = parts.length >= 6 ? parts[3].trim() : parts[2].trim();
          String i2 = parts.length >= 6 ? parts[4].trim() : parts[3].trim();
          edges.add(makeEdge(n1, i1, n2, i2));
          edges.add(makeEdge(n2, i2, n1, i1));
        }
      }
      Map<String, Object> root = new LinkedHashMap<>();
      root.put("edges", edges);
      return new ObjectMapper().enable(SerializationFeature.INDENT_OUTPUT).writeValueAsString(root);
    }
    return null;
  }

  private static Map<String, Object> makeEdge(String n1, String i1, String n2, String i2) {
    Map<String, Object> e = new LinkedHashMap<>();
    Map<String, String> a = new LinkedHashMap<>();
    a.put("hostname", n1);
    a.put("interfaceName", i1);
    Map<String, String> b = new LinkedHashMap<>();
    b.put("hostname", n2);
    b.put("interfaceName", i2);
    e.put("node1", a);
    e.put("node2", b);
    return e;
  }
}
