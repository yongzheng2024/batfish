package org.batfish.specloom.cli;

import com.fasterxml.jackson.databind.ObjectMapper;
import com.fasterxml.jackson.databind.SerializationFeature;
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
import java.util.TreeMap;
import java.util.TreeSet;
import org.batfish.datamodel.Configuration;
import org.batfish.datamodel.ConcreteInterfaceAddress;
import org.batfish.datamodel.Interface;
import org.batfish.datamodel.Prefix;
import org.batfish.starloom.model.SpecPredicate;
import org.batfish.starloom.model.SpecPredicate.SourceLabel;
import org.batfish.starloom.model.SpecPredicate.Type;
import org.batfish.starloom.sim.BatfishSimulationAdapter;
import org.batfish.starloom.sim.BatfishSimulationAdapter.SimulationSnapshot;
import org.batfish.starloom.sim.ForwardingGraph;

/**
 * Generates Cornetto-compatible topology files ({@code topology.csv}, {@code
 * data_and_metrics/topology.json}, {@code batfish/layer1_topology.json}) and Batfish-verified
 * specifications ({@code specifications/specifications_100pct.csv}, {@code
 * specifications/specifications_10pct.csv}) from a reference ({@code configs_original}) and buggy
 * ({@code configs}) configuration pair.
 */
public final class CornettoExampleGenerator {

  private CornettoExampleGenerator() {}

  private static final class Endpoint implements Comparable<Endpoint> {
    final String node;
    final String iface;
    final String ip;

    Endpoint(String node, String iface, String ip) {
      this.node = node;
      this.iface = iface;
      this.ip = ip;
    }

    @Override
    public int compareTo(Endpoint other) {
      int c = node.compareTo(other.node);
      return c != 0 ? c : iface.compareTo(other.iface);
    }
  }

  public static void main(String[] args) throws Exception {
    if (args.length < 1 || args.length > 3) {
      throw new IllegalArgumentException(
          "Usage: CornettoExampleGenerator <example_dir> [configs_original_dir] [configs_dir]");
    }
    Path exampleDir = Paths.get(args[0]).toAbsolutePath().normalize();
    Path origDir =
        args.length >= 2 ? Paths.get(args[1]).toAbsolutePath() : exampleDir.resolve("configs_original");
    Path buggyDir =
        args.length >= 3 ? Paths.get(args[2]).toAbsolutePath() : exampleDir.resolve("configs");

    System.out.println("Simulating original configs: " + origDir);
    SimulationSnapshot origSnap = BatfishSimulationAdapter.simulateFromConfigsDir(origDir);
    System.out.println("Simulating buggy configs:    " + buggyDir);
    SimulationSnapshot buggySnap = BatfishSimulationAdapter.simulateFromConfigsDir(buggyDir);

    writeTopologyFiles(exampleDir, buggySnap.getConfigurations());
    writeSpecifications(exampleDir, origSnap, buggySnap);
  }

  private static void writeTopologyFiles(
      Path exampleDir, Map<String, Configuration> configurations) throws IOException {
    Map<Prefix, List<Endpoint>> bySubnet = new TreeMap<>();
    List<String> nodes = new ArrayList<>(configurations.keySet());
    Collections.sort(nodes);

    for (String hostname : nodes) {
      Configuration cfg = configurations.get(hostname);
      for (Interface iface : cfg.getAllInterfaces().values()) {
        if (!iface.getActive() || iface.getName().startsWith("Loopback")) {
          continue;
        }
        ConcreteInterfaceAddress addr = iface.getConcreteAddress();
        if (addr == null) {
          continue;
        }
        bySubnet
            .computeIfAbsent(addr.getPrefix(), k -> new ArrayList<>())
            .add(new Endpoint(hostname, iface.getName(), addr.getIp().toString()));
      }
    }

    List<Endpoint[]> links = new ArrayList<>();
    for (List<Endpoint> eps : bySubnet.values()) {
      Collections.sort(eps);
      for (int i = 0; i < eps.size(); i++) {
        for (int j = i + 1; j < eps.size(); j++) {
          links.add(new Endpoint[] {eps.get(i), eps.get(j)});
        }
      }
    }

    // 1. topology.csv
    StringBuilder csv = new StringBuilder();
    csv.append("node1,interface1,ip1,node2,interface2,ip2\n");
    for (Endpoint[] pair : links) {
      csv.append(pair[0].node)
          .append(',')
          .append(pair[0].iface)
          .append(',')
          .append(pair[0].ip)
          .append(',')
          .append(pair[1].node)
          .append(',')
          .append(pair[1].iface)
          .append(',')
          .append(pair[1].ip)
          .append('\n');
    }
    Files.write(exampleDir.resolve("topology.csv"), csv.toString().getBytes(StandardCharsets.UTF_8));

    ObjectMapper mapper = new ObjectMapper().enable(SerializationFeature.INDENT_OUTPUT);

    // 2. data_and_metrics/topology.json (Cornetto schema)
    Map<String, Object> topoJson = new LinkedHashMap<>();
    topoJson.put("topology", exampleDir.getFileName().toString());
    topoJson.put("node_count", nodes.size());
    List<Map<String, Object>> nodeList = new ArrayList<>();
    for (String hostname : nodes) {
      Map<String, Object> n = new LinkedHashMap<>();
      n.put("id", hostname);
      n.put("hostname", hostname);
      Map<String, String> paths = new LinkedHashMap<>();
      paths.put("final", "configs/" + hostname + ".cfg");
      n.put("config_paths", paths);
      nodeList.add(n);
    }
    topoJson.put("nodes", nodeList);

    List<Map<String, Object>> linkList = new ArrayList<>();
    int idx = 0;
    for (Endpoint[] pair : links) {
      Map<String, Object> l = new LinkedHashMap<>();
      l.put("id", String.format("edge-%04d", idx++));
      List<String> pairNodes = new ArrayList<>();
      pairNodes.add(pair[0].node);
      pairNodes.add(pair[1].node);
      l.put("nodes", pairNodes);
      List<Map<String, String>> ifaces = new ArrayList<>();
      Map<String, String> i0 = new LinkedHashMap<>();
      i0.put("node", pair[0].node);
      i0.put("name", pair[0].iface);
      Map<String, String> i1 = new LinkedHashMap<>();
      i1.put("node", pair[1].node);
      i1.put("name", pair[1].iface);
      ifaces.add(i0);
      ifaces.add(i1);
      l.put("interfaces", ifaces);
      linkList.add(l);
    }
    topoJson.put("links", linkList);

    Path metricsDir = exampleDir.resolve("data_and_metrics");
    Files.createDirectories(metricsDir);
    Files.write(
        metricsDir.resolve("topology.json"),
        (mapper.writeValueAsString(topoJson) + "\n").getBytes(StandardCharsets.UTF_8));

    // 3. batfish/layer1_topology.json
    List<Map<String, Object>> l1Edges = new ArrayList<>();
    for (Endpoint[] pair : links) {
      l1Edges.add(l1Edge(pair[0], pair[1]));
      l1Edges.add(l1Edge(pair[1], pair[0]));
    }
    Map<String, Object> l1Json = new LinkedHashMap<>();
    l1Json.put("edges", l1Edges);
    Path bfDir = exampleDir.resolve("batfish");
    Files.createDirectories(bfDir);
    Files.write(
        bfDir.resolve("layer1_topology.json"),
        (mapper.writeValueAsString(l1Json) + "\n").getBytes(StandardCharsets.UTF_8));

    System.out.printf("Wrote topology files (%d nodes, %d links)%n", nodes.size(), links.size());
  }

  private static Map<String, Object> l1Edge(Endpoint a, Endpoint b) {
    Map<String, Object> e = new LinkedHashMap<>();
    Map<String, String> n1 = new LinkedHashMap<>();
    n1.put("hostname", a.node);
    n1.put("interfaceName", a.iface);
    Map<String, String> n2 = new LinkedHashMap<>();
    n2.put("hostname", b.node);
    n2.put("interfaceName", b.iface);
    e.put("node1", n1);
    e.put("node2", n2);
    return e;
  }

  private static void writeSpecifications(
      Path exampleDir, SimulationSnapshot origSnap, SimulationSnapshot buggySnap)
      throws IOException {
    Set<Prefix> servicePrefixes = collectServicePrefixes(origSnap);
    List<String> nodes = new ArrayList<>(origSnap.getConfigurations().keySet());
    Collections.sort(nodes);

    List<SpecPredicate> broken = new ArrayList<>();
    List<SpecPredicate> intact = new ArrayList<>();

    for (Prefix p : servicePrefixes) {
      ForwardingGraph origFg = origSnap.getForwardingGraphs().get(p);
      ForwardingGraph buggyFg = buggySnap.getForwardingGraphs().get(p);

      for (String node : nodes) {
        if (isOriginator(origSnap.getConfigurations().get(node), p)) {
          continue;
        }
        SpecPredicate reachProbe =
            new SpecPredicate(Type.REACHABILITY, node, p, null, null, SourceLabel.INTACT);
        boolean origReach = origSnap.evaluatePredicate(reachProbe);
        boolean buggyReach = buggySnap.evaluatePredicate(reachProbe);

        if (origReach) {
          Set<String> origNh =
              origFg != null ? origFg.getForwardedTargets(node) : Collections.emptySet();
          if (origNh.size() >= 2) {
            int k = origNh.size();
            SpecPredicate probe =
                new SpecPredicate(Type.LOAD_BALANCING, node, p, null, k, SourceLabel.INTACT);
            boolean buggyOk = buggySnap.evaluatePredicate(probe);
            SpecPredicate pred =
                new SpecPredicate(
                    Type.LOAD_BALANCING,
                    node,
                    p,
                    null,
                    k,
                    buggyOk ? SourceLabel.INTACT : SourceLabel.BROKEN_REMOVED);
            if (buggyOk) {
              intact.add(pred);
            } else {
              broken.add(pred);
            }
          }
          SpecPredicate reachPred =
              new SpecPredicate(
                  Type.REACHABILITY,
                  node,
                  p,
                  null,
                  null,
                  buggyReach ? SourceLabel.INTACT : SourceLabel.BROKEN_REMOVED);
          if (buggyReach) {
            intact.add(reachPred);
          } else {
            broken.add(reachPred);
          }
        } else {
          SpecPredicate isoPred =
              new SpecPredicate(
                  Type.ISOLATION,
                  node,
                  p,
                  null,
                  null,
                  !buggyReach ? SourceLabel.INTACT : SourceLabel.BROKEN_REMOVED);
          if (!buggyReach) {
            intact.add(isoPred);
          } else {
            broken.add(isoPred);
          }
        }
      }
    }

    // Verify 100% hold on configs_original, and exact split on configs
    List<SpecPredicate> all100 = new ArrayList<>();
    all100.addAll(broken);
    all100.addAll(intact);
    for (SpecPredicate pred : all100) {
      boolean origHolds = origSnap.evaluatePredicate(pred);
      boolean buggyHolds = buggySnap.evaluatePredicate(pred);
      boolean isBroken = pred.getSourceLabel() != SourceLabel.INTACT;
      if (!origHolds) {
        throw new IllegalStateException("Original config failed generated predicate: " + pred);
      }
      if (isBroken && buggyHolds) {
        throw new IllegalStateException("Broken predicate unexpectedly passed on buggy: " + pred);
      }
      if (!isBroken && !buggyHolds) {
        throw new IllegalStateException("Intact predicate unexpectedly failed on buggy: " + pred);
      }
    }

    // Build specifications_10pct.csv: all broken + curated ~10% intact covering every service prefix
    // on r3 (plus customer/isp regression guards).
    List<SpecPredicate> spec10 = new ArrayList<>(broken);
    Set<String> seen10 = new LinkedHashSet<>();
    for (SpecPredicate p : spec10) {
      seen10.add(predKey(p));
    }
    int targetIntactCount = Math.max(4, (int) Math.ceil(intact.size() * 0.15));
    // First prioritize r3 intact predicates across all service prefixes
    for (SpecPredicate p : intact) {
      if ("r3".equals(p.getNode()) && seen10.add(predKey(p))) {
        spec10.add(p);
      }
    }
    // Then fill remaining ~10-15% evenly from other nodes
    int step = Math.max(1, intact.size() / Math.max(1, targetIntactCount));
    for (int i = 0; i < intact.size() && (spec10.size() - broken.size()) < targetIntactCount; i += step) {
      SpecPredicate p = intact.get(i);
      if (seen10.add(predKey(p))) {
        spec10.add(p);
      }
    }

    Path specDir = exampleDir.resolve("specifications");
    Files.createDirectories(specDir);
    writeCsv(specDir.resolve("specifications_100pct.csv"), all100);
    writeCsv(specDir.resolve("specifications_10pct.csv"), spec10);

    System.out.printf(
        "Wrote specifications: 100pct=%d (broken=%d, intact=%d), 10pct=%d%n",
        all100.size(), broken.size(), intact.size(), spec10.size());
    System.out.println("Broken predicates:");
    for (SpecPredicate b : broken) {
      System.out.println("  " + formatCsvRow(b));
    }
  }

  private static Set<Prefix> collectServicePrefixes(SimulationSnapshot snap) {
    Set<Prefix> prefixes = new TreeSet<>();
    for (Configuration cfg : snap.getConfigurations().values()) {
      for (Interface iface : cfg.getAllInterfaces().values()) {
        if (!iface.getActive() || !iface.getName().startsWith("Loopback")) {
          continue;
        }
        if ("Loopback0".equals(iface.getName())) {
          continue;
        }
        ConcreteInterfaceAddress addr = iface.getConcreteAddress();
        if (addr != null) {
          prefixes.add(addr.getPrefix());
        }
      }
    }
    return prefixes;
  }

  private static boolean isOriginator(Configuration cfg, Prefix prefix) {
    for (Interface iface : cfg.getAllInterfaces().values()) {
      if (iface.getActive()
          && iface.getConcreteAddress() != null
          && iface.getConcreteAddress().getPrefix().equals(prefix)) {
        return true;
      }
    }
    return false;
  }

  private static String predKey(SpecPredicate p) {
    return p.getType() + "|" + p.getNode() + "|" + p.getPrefix();
  }

  private static void writeCsv(Path path, List<SpecPredicate> preds) throws IOException {
    StringBuilder sb = new StringBuilder();
    sb.append("predicate_type,node,prefix,waypoint,num_routes,sources\n");
    for (SpecPredicate p : preds) {
      sb.append(formatCsvRow(p)).append('\n');
    }
    Files.write(path, sb.toString().getBytes(StandardCharsets.UTF_8));
  }

  private static String formatCsvRow(SpecPredicate p) {
    String type;
    switch (p.getType()) {
      case REACHABILITY:
        type = "reachability";
        break;
      case ISOLATION:
        type = "isolation";
        break;
      case WAYPOINTING:
        type = "waypointing";
        break;
      case LOAD_BALANCING:
        type = "load_balancing";
        break;
      default:
        throw new IllegalArgumentException("Unexpected type: " + p.getType());
    }
    String src;
    switch (p.getSourceLabel()) {
      case INTACT:
        src = "intact";
        break;
      case BROKEN_REMOVED:
        src = "broken_removed";
        break;
      case BROKEN_ADDED:
        src = "broken_added";
        break;
      default:
        throw new IllegalArgumentException("Unexpected source: " + p.getSourceLabel());
    }
    return type
        + ","
        + p.getNode()
        + ","
        + p.getPrefix()
        + ","
        + (p.getWaypoint() == null ? "" : p.getWaypoint())
        + ","
        + (p.getNumRoutes() == null ? "" : p.getNumRoutes())
        + ","
        + src;
  }
}
