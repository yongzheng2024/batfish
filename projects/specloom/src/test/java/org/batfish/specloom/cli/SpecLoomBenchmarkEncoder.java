package org.batfish.specloom.cli;

import com.fasterxml.jackson.databind.ObjectMapper;
import com.fasterxml.jackson.databind.SerializationFeature;
import com.google.common.collect.ImmutableSet;
import com.google.common.hash.Hashing;
import java.io.BufferedReader;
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
import java.util.SortedMap;
import java.util.TreeMap;
import java.util.stream.Stream;
import org.batfish.datamodel.ConcreteInterfaceAddress;
import org.batfish.datamodel.Configuration;
import org.batfish.datamodel.Interface;
import org.batfish.datamodel.IpWildcard;
import org.batfish.datamodel.Prefix;
import org.batfish.main.Batfish;
import org.batfish.main.BatfishTestUtils;
import org.batfish.main.TestrigText;
import org.batfish.specloom.Graph;
import org.batfish.specloom.question.HeaderLocationQuestion;
import org.batfish.specloom.question.HeaderQuestion;
import org.batfish.specloom.smt.ProgrammableRepair;
import org.batfish.starloom.model.SpecPredicate;
import org.batfish.starloom.model.SpecPredicate.Type;
import org.junit.rules.TemporaryFolder;

/**
 * Runs the latest SpecLoom ({@code org.batfish.specloom}) programmable SMT encoding against a
 * Cornetto-format benchmark ({@code configs/} + {@code specifications_*.csv} + optional {@code
 * topology.csv}).
 */
public final class SpecLoomBenchmarkEncoder {

  private SpecLoomBenchmarkEncoder() {}

  public static void main(String[] args) throws Exception {
    Path configsDir = null;
    Path specsCsv = null;
    Path topologyFile = null;
    Path outputDir = null;
    String singleDevice = null;
    String propertyFilter = "all";
    List<String> targetSpecs = new ArrayList<>();
    boolean nativeBaseline = false;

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
        case "--device":
          singleDevice = args[++i].trim();
          break;
        case "--targets":
          for (String tok : args[++i].split(",")) {
            String trimmed = tok.trim();
            if (!trimmed.isEmpty()) {
              targetSpecs.add(trimmed);
            }
          }
          break;
        case "--native-baseline":
          nativeBaseline = true;
          break;
        default:
          throw new IllegalArgumentException("Unknown argument: " + args[i]);
      }
    }
    if (configsDir == null || specsCsv == null || outputDir == null) {
      throw new IllegalArgumentException(
          "Required: --configs <dir> --specs <csv> --output <dir> "
              + "[--topology <file>] [--property <1-based-idx|all>] "
              + "[--device <hostname>] [--targets <dev:kind:name,...>] [--native-baseline]");
    }
    String smtPrefix = System.getenv("SMT_DIRECTORY_PREFIX");
    if (smtPrefix == null || smtPrefix.trim().isEmpty()) {
      throw new IllegalArgumentException(
          "SMT_DIRECTORY_PREFIX environment variable must be set to a scratch directory");
    }
    Files.createDirectories(outputDir);
    Files.createDirectories(Paths.get(smtPrefix));

    List<SpecPredicate> preds = SpecPredicate.loadCornettoCsv(specsCsv);
    boolean singleProperty = !"all".equalsIgnoreCase(propertyFilter);
    SpecPredicate selectedPred = null;
    if (singleProperty) {
      int oneBased = Integer.parseInt(propertyFilter.trim());
      if (oneBased < 1 || oneBased > preds.size()) {
        throw new IllegalArgumentException(
            "Property index must be in 1.." + preds.size() + ", got " + oneBased);
      }
      selectedPred = preds.get(oneBased - 1);
    }

    Set<IpWildcard> prefixes = new LinkedHashSet<>();
    List<String> prefixStrings = new ArrayList<>();
    if (selectedPred != null) {
      String text = selectedPred.getPrefix().toString();
      prefixes.add(IpWildcard.parse(text));
      prefixStrings.add(text);
    } else {
      for (SpecPredicate p : preds) {
        String text = p.getPrefix().toString();
        if (prefixes.add(IpWildcard.parse(text))) {
          prefixStrings.add(text);
        }
      }
    }
    if (prefixes.isEmpty()) {
      throw new IllegalArgumentException("No prefixes found in " + specsCsv);
    }

    List<ProgrammableRepair.Target> targets = new ArrayList<>();
    List<Map<String, String>> targetMeta = new ArrayList<>();
    for (String spec : targetSpecs) {
      String[] parts = spec.split(":", 3);
      if (parts.length != 3) {
        throw new IllegalArgumentException(
            "Invalid target (expected device:kind:name): " + spec);
      }
      targets.add(new ProgrammableRepair.Target(parts[0], parts[1], parts[2]));
      Map<String, String> t = new LinkedHashMap<>();
      t.put("device", parts[0]);
      t.put("kind", parts[1]);
      t.put("name", parts[2]);
      targetMeta.add(t);
    }

    SortedMap<String, byte[]> configBytes = loadConfigs(configsDir, singleDevice);
    TestrigText testrig = TestrigText.builder().setConfigurationBytes(configBytes).build();
    if (singleDevice == null && topologyFile != null && Files.isRegularFile(topologyFile)) {
      String l1Json = toLayer1TopologyJson(topologyFile);
      if (l1Json != null) {
        testrig.setLayer1TopologyBytes(l1Json.getBytes(StandardCharsets.UTF_8));
      }
    }

    TemporaryFolder temp = new TemporaryFolder();
    temp.create();
    try {
      long startedMs = System.currentTimeMillis();
      Batfish batfish = BatfishTestUtils.getBatfishFromTestrigText(testrig, temp);
      Graph graph = new Graph(batfish, batfish.getSnapshot());
      Path actualOutDir = outputDir;

      if (selectedPred != null && singleDevice == null && !nativeBaseline && targets.isEmpty()) {
        Map<String, Configuration> configs = batfish.loadConfigurations(batfish.getSnapshot());
        Map<Prefix, Set<String>> originators = findOriginators(configs);
        Set<String> origins =
            originators.getOrDefault(selectedPred.getPrefix(), Collections.emptySet());
        if (origins.isEmpty()) {
          throw new IllegalArgumentException(
              "No originator found in snapshot for prefix " + selectedPred.getPrefix());
        }
        HeaderLocationQuestion q = new HeaderLocationQuestion();
        q.setFullEncoding(true);
        q.setIngressNodeRegex(selectedPred.getNode());
        q.setFinalNodeRegex(String.join("|", origins));
        q.setDstIps(prefixes);
        q.setNegate(selectedPred.getType() == Type.ISOLATION);
        actualOutDir = ProgrammableRepair.exportBenchmark(graph, q);
      } else {
        HeaderQuestion question = new HeaderQuestion();
        question.setFullEncoding(true);
        question.setDstIps(prefixes);
        if (nativeBaseline) {
          if (!targets.isEmpty()) {
            throw new IllegalArgumentException(
                "--native-baseline cannot be combined with --targets");
          }
          ProgrammableRepair.exportNative(graph, question, ImmutableSet.of(), outputDir);
        } else if (targets.isEmpty()) {
          ProgrammableRepair.export(graph, question, ImmutableSet.of(), outputDir);
        } else {
          ProgrammableRepair.export(graph, question, ImmutableSet.of(), targets, outputDir);
        }
      }
      long elapsedMs = System.currentTimeMillis() - startedMs;

      ObjectMapper mapper = new ObjectMapper().enable(SerializationFeature.INDENT_OUTPUT);
      Map<String, Object> request = new LinkedHashMap<>();
      request.put("mode", "specloom");
      request.put("configs", configsDir.toString());
      request.put("specs", specsCsv.toString());
      request.put("topology", topologyFile != null ? topologyFile.toString() : null);
      request.put("property", propertyFilter);
      if (selectedPred != null) {
        request.put("predicate_type", selectedPred.getType().name().toLowerCase());
        request.put("node", selectedPred.getNode());
        request.put("prefix", selectedPred.getPrefix().toString());
        request.put("source", selectedPred.getSourceLabel().name().toLowerCase());
      }
      request.put("deviceScope", singleDevice != null ? singleDevice : "ALL");
      request.put("nativeBaseline", nativeBaseline);
      request.put("prefixes", prefixStrings);
      request.put("targets", targetMeta);
      request.put("predicateCount", selectedPred != null ? 1 : preds.size());
      request.put("elapsedMs", elapsedMs);
      Files.write(
          actualOutDir.resolve("request.json"),
          (mapper.writeValueAsString(request) + "\n").getBytes(StandardCharsets.UTF_8));

      Map<String, String> hashes = new LinkedHashMap<>();
      configBytes.forEach((k, v) -> hashes.put(k, Hashing.sha256().hashBytes(v).toString()));
      Map<String, Object> provenance = new LinkedHashMap<>();
      provenance.put("sourceConfigSha256", hashes);
      provenance.put(
          "specsSha256", Hashing.sha256().hashBytes(Files.readAllBytes(specsCsv)).toString());
      provenance.put(
          "networkSha256",
          Hashing.sha256()
              .hashBytes(Files.readAllBytes(actualOutDir.resolve("network.smt2")))
              .toString());
      Files.write(
          actualOutDir.resolve("input_sha256.json"),
          (mapper.writeValueAsString(provenance) + "\n").getBytes(StandardCharsets.UTF_8));

      System.out.printf(
          "[SpecLoom] Exported %d device(s), %d prefix(es), property=%s, %s in %d ms -> %s%n",
          configBytes.size(),
          prefixes.size(),
          propertyFilter,
          nativeBaseline
              ? "native-baseline"
              : (targets.isEmpty() ? "all-objects-programmable" : targets.size() + " target(s)"),
          elapsedMs,
          actualOutDir);
    } finally {
      temp.delete();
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

  private static SortedMap<String, byte[]> loadConfigs(Path configsDir, String singleDevice)
      throws IOException {
    SortedMap<String, byte[]> files = new TreeMap<>();
    if (singleDevice != null) {
      Path single = configsDir.resolve(singleDevice + ".cfg");
      if (!Files.isRegularFile(single)) {
        throw new IllegalArgumentException("Device config not found: " + single);
      }
      files.put(single.getFileName().toString(), Files.readAllBytes(single));
      return files;
    }
    try (Stream<Path> stream = Files.list(configsDir)) {
      for (Path p :
          (Iterable<Path>) stream.filter(x -> x.toString().endsWith(".cfg")).sorted()::iterator) {
        files.put(p.getFileName().toString(), Files.readAllBytes(p));
      }
    }
    if (files.isEmpty()) {
      throw new IllegalArgumentException("No .cfg files found in " + configsDir);
    }
    return files;
  }

  private static String toLayer1TopologyJson(Path topologyFile) throws IOException {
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
