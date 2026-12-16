package org.batfish.specloom.smt;

import com.fasterxml.jackson.databind.JsonNode;
import com.google.common.collect.ImmutableSet;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.Paths;
import java.util.ArrayList;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import org.batfish.common.util.BatfishObjectMapper;
import org.batfish.datamodel.IpWildcard;
import org.batfish.main.Batfish;
import org.batfish.main.BatfishTestUtils;
import org.batfish.main.TestrigText;
import org.batfish.specloom.Graph;
import org.batfish.specloom.question.HeaderQuestion;
import org.junit.rules.TemporaryFolder;

/** Small configuration-to-SMT driver for reproducible repair experiments (not a server API). */
public final class RepairCaseEncoder {
  private RepairCaseEncoder() {}

  /** Arguments: config directory, request JSON with prefixes, fresh output directory. */
  public static void main(String[] args) throws Exception {
    if (args.length != 3) {
      throw new IllegalArgumentException(
          "Expected config directory, request JSON, output directory");
    }
    Path configs = Paths.get(args[0]);
    JsonNode request =
        BatfishObjectMapper.mapper().readTree(Files.readAllBytes(Paths.get(args[1])));
    Map<String, byte[]> files = new LinkedHashMap<>();
    try (java.util.stream.Stream<Path> paths = Files.list(configs)) {
      for (Path path :
          (Iterable<Path>) paths.filter(p -> p.toString().endsWith(".cfg")).sorted()::iterator) {
        files.put(path.getFileName().toString(), Files.readAllBytes(path));
      }
    }
    if (files.isEmpty()) {
      throw new IllegalArgumentException("No configuration files");
    }
    Set<IpWildcard> prefixes = new LinkedHashSet<>();
    for (JsonNode prefix : request.get("prefixes")) {
      prefixes.add(IpWildcard.parse(prefix.asText()));
    }
    if (prefixes.isEmpty()) {
      throw new IllegalArgumentException("An explicit packet domain is required");
    }
    List<ProgrammableRepair.Target> targets = new ArrayList<>();
    if (request.has("targets") && !request.get("targets").isArray()) {
      throw new IllegalArgumentException("Optional diagnostic targets must be an array");
    }
    for (JsonNode target : request.path("targets")) {
      targets.add(
          new ProgrammableRepair.Target(
              target.get("device").asText(),
              target.get("kind").asText(),
              target.get("name").asText()));
    }
    String outputPrefix = System.getenv("SMT_DIRECTORY_PREFIX");
    if (outputPrefix == null) {
      throw new IllegalArgumentException("Set SMT_DIRECTORY_PREFIX to a scratch directory");
    }
    Files.createDirectories(Paths.get(outputPrefix));
    TemporaryFolder temporary = new TemporaryFolder();
    temporary.create();
    try {
      Batfish batfish =
          BatfishTestUtils.getBatfishFromTestrigText(
              TestrigText.builder().setConfigurationBytes(files).build(), temporary);
      Graph graph = new Graph(batfish, batfish.getSnapshot());
      HeaderQuestion question = new HeaderQuestion();
      question.setFullEncoding(true);
      question.setDstIps(prefixes);
      if (request.path("nativeBaseline").asBoolean(false)) {
        if (!targets.isEmpty()) {
          throw new IllegalArgumentException("A native baseline cannot have repair targets");
        }
        ProgrammableRepair.exportNative(graph, question, ImmutableSet.of(), Paths.get(args[2]));
      } else if (targets.isEmpty()) {
        ProgrammableRepair.export(graph, question, ImmutableSet.of(), Paths.get(args[2]));
      } else {
        ProgrammableRepair.export(graph, question, ImmutableSet.of(), targets, Paths.get(args[2]));
      }
      Map<String, String> sourceHashes = new LinkedHashMap<>();
      files.forEach(
          (name, bytes) ->
              sourceHashes.put(
                  name, com.google.common.hash.Hashing.sha256().hashBytes(bytes).toString()));
      Map<String, Object> provenance = new LinkedHashMap<>();
      provenance.put("sourceConfigSha256", sourceHashes);
      provenance.put(
          "requestSha256",
          com.google.common.hash.Hashing.sha256()
              .hashBytes(Files.readAllBytes(Paths.get(args[1])))
              .toString());
      provenance.put(
          "networkSha256",
          com.google.common.hash.Hashing.sha256()
              .hashBytes(Files.readAllBytes(Paths.get(args[2], "network.smt2")))
              .toString());
      Files.write(
          Paths.get(args[2], "input_sha256.json"),
          BatfishObjectMapper.writePrettyStringRuntimeError(provenance)
              .getBytes(java.nio.charset.StandardCharsets.UTF_8));
    } finally {
      temporary.delete();
    }
  }
}
