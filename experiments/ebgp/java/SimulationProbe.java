package org.batfish.starloom;

import com.google.common.graph.ValueGraph;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.Paths;
import java.nio.file.StandardOpenOption;
import java.util.ArrayList;
import java.util.Comparator;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.TreeMap;
import java.util.stream.Collectors;
import org.batfish.common.util.BatfishObjectMapper;
import org.batfish.datamodel.AbstractRoute;
import org.batfish.datamodel.BgpPeerConfigId;
import org.batfish.datamodel.BgpSessionProperties;
import org.batfish.datamodel.Bgpv4Route;
import org.batfish.datamodel.DataPlane;
import org.batfish.datamodel.Flow;
import org.batfish.datamodel.Ip;
import org.batfish.datamodel.IpProtocol;
import org.batfish.datamodel.flow.Trace;
import com.fasterxml.jackson.databind.JsonNode;
import org.batfish.datamodel.answers.ConvertConfigurationAnswerElement;
import org.batfish.datamodel.answers.DataPlaneAnswerElement;
import org.batfish.datamodel.answers.ParseVendorConfigurationAnswerElement;
import org.batfish.dataplane.ibdp.RouteMessageObserver;
import org.batfish.main.Batfish;
import org.batfish.main.BatfishTestUtils;
import org.batfish.main.TestrigText;
import org.junit.rules.TemporaryFolder;

/** Concrete parsing and native IBDP simulation only. No Minesweeper/SMT invocation. */
public final class SimulationProbe {
  private SimulationProbe() {}

  private static Map<String, Object> route(AbstractRoute r) {
    Map<String, Object> row = new LinkedHashMap<>();
    row.put("prefix", r.getNetwork().toString());
    row.put("protocol", r.getProtocol().toString());
    row.put("next_hop_ip", r.getNextHopIp().toString());
    row.put("next_hop_interface", r.getNextHopInterface());
    row.put("admin", r.getAdministrativeCost());
    row.put("metric", r.getMetric());
    if (r instanceof Bgpv4Route) {
      Bgpv4Route b = (Bgpv4Route) r;
      row.put("as_path", b.getAsPath().toString());
      row.put("local_preference", b.getLocalPreference());
      row.put(
          "communities",
          b.getCommunitiesAsSet().stream()
              .map(Object::toString)
              .sorted()
              .collect(Collectors.toList()));
    }
    return row;
  }

  public static void main(String[] args) throws Exception {
    if (args.length != 2)
      throw new IllegalArgumentException("Expected configs directory and fresh JSON output");
    Path output = Paths.get(args[1]);
    if (Files.exists(output))
      throw new IllegalArgumentException("Output already exists: " + output);
    Map<String, byte[]> files = new TreeMap<>();
    try (java.util.stream.Stream<Path> paths = Files.list(Paths.get(args[0]))) {
      for (Path p : (Iterable<Path>) paths.filter(x -> x.toString().endsWith(".cfg"))::iterator) {
        files.put(p.getFileName().toString(), Files.readAllBytes(p));
      }
    }
    if (files.isEmpty()) throw new IllegalArgumentException("No configurations");
    TemporaryFolder temporary = new TemporaryFolder();
    temporary.create();
    long started = System.nanoTime();
    try {
      Batfish bf =
          BatfishTestUtils.getBatfishFromTestrigText(
              TestrigText.builder().setConfigurationBytes(files).build(), temporary);
      bf.loadConfigurations(bf.getSnapshot());
      ParseVendorConfigurationAnswerElement parse =
          bf.loadParseVendorConfigurationAnswerElement(bf.getSnapshot());
      ConvertConfigurationAnswerElement convert =
          bf.loadConvertConfigurationAnswerElementOrReparse(bf.getSnapshot());
      if (!parse.getErrors().isEmpty() || !convert.getErrors().isEmpty()) {
        throw new IllegalStateException("Configuration parsing/conversion failed");
      }
      long parsed = System.nanoTime();
      RouteMessageObserver.start(
          Integer.getInteger("starloom.trace.limit", 512),
          System.getProperty("starloom.trace.prefix"));
      DataPlaneAnswerElement answer = bf.computeDataPlane(bf.getSnapshot());
      DataPlane dp = bf.loadDataPlane(bf.getSnapshot());
      long simulated = System.nanoTime();
      Map<String, Object> main = new TreeMap<>(), bgp = new TreeMap<>();
      Comparator<Map<String, Object>> ordering = Comparator.comparing(Object::toString);
      dp.getRibs()
          .forEach(
              (node, vrfs) ->
                  vrfs.forEach(
                      (vrf, rib) -> {
                        List<Map<String, Object>> rows = new ArrayList<>();
                        rib.getTypedRoutes().forEach(r -> rows.add(route(r.getRoute())));
                        rows.sort(ordering);
                        main.put(node + "/" + vrf, rows);
                      }));
      dp.getBgpRoutes()
          .cellSet()
          .forEach(
              cell -> {
                List<Map<String, Object>> rows =
                    cell.getValue().stream()
                        .map(SimulationProbe::route)
                        .sorted(ordering)
                        .collect(Collectors.toList());
                bgp.put(cell.getRowKey() + "/" + cell.getColumnKey(), rows);
              });
      List<Map<String, Object>> sessions = new ArrayList<>();
      ValueGraph<BgpPeerConfigId, BgpSessionProperties> graph =
          bf.getTopologyProvider().getBgpTopology(bf.getSnapshot()).getGraph();
      graph
          .edges()
          .forEach(
              edge -> {
                BgpSessionProperties p = graph.edgeValue(edge.source(), edge.target()).get();
                Map<String, Object> row = new LinkedHashMap<>();
                row.put("source", edge.source().getHostname());
                row.put("target", edge.target().getHostname());
                row.put("source_vrf", edge.source().getVrfName());
                row.put("target_vrf", edge.target().getVrfName());
                row.put("ebgp", p.isEbgp());
                row.put("session_type", p.getSessionType().toString());
                sessions.add(row);
              });
      sessions.sort(ordering);
      Map<String, Object> result = new LinkedHashMap<>();
      result.put("schema_version", 1);
      result.put("engine", "Batfish native IBDP concrete route-message computation");
      result.put(
          "scope",
          "One concrete snapshot; main-RIB/session checks, not packet delivery or universal"
              + " convergence proof");
      result.put("parse_status", parse.getParseStatus());
      result.put("parse_warnings", parse.getWarnings());
      result.put("conversion_warnings", convert.getWarnings());
      result.put("undefined_references", convert.getUndefinedReferences());
      result.put("main_ribs", main);
      result.put("bgp_ribs", bgp);
      result.put("sessions", sessions);
      result.put("prefix_trace_summary", dp.getPrefixTracingInfoSummary());
      result.put(
          "trace_scope",
          "Native aggregate prefix tracing; not a chronological message trace or a causal proof");
      result.put("iterations", answer);
      result.put("route_message_observation", RouteMessageObserver.snapshot());
      result.put("parse_seconds", (parsed - started) / 1e9);
      result.put("simulation_seconds", (simulated - parsed) / 1e9);
      String requestsPath = System.getProperty("starloom.flow.requests");
      if (requestsPath != null) {
        JsonNode requests = BatfishObjectMapper.mapper().readTree(Files.readAllBytes(Paths.get(requestsPath)));
        Map<Flow, List<String>> identifiers = new TreeMap<>();
        for (JsonNode request : requests) {
          Flow flow = Flow.builder().setIngressNode(request.get("source").asText())
              .setIngressVrf("default").setSrcIp(Ip.parse("10.255.255.254"))
              .setDstIp(Ip.parse(request.get("destination").asText()))
              .setIpProtocol(IpProtocol.TCP).setSrcPort(40000).setDstPort(443).build();
          identifiers.computeIfAbsent(flow, k -> new ArrayList<>()).add(request.get("id").asText());
        }
        Map<Flow, List<Trace>> traces = bf.getTracerouteEngine(bf.getSnapshot())
            .computeTraces(identifiers.keySet(), false);
        List<Map<String, Object>> records = new ArrayList<>();
        traces.forEach((flow, pathsForFlow) -> {
          Map<String, Object> record = new LinkedHashMap<>();
          record.put("ids", identifiers.get(flow));
          record.put("source", flow.getIngressNode());
          record.put("destination", flow.getDstIp().toString());
          record.put("traces", pathsForFlow.stream().map(trace -> {
            Map<String, Object> path = new LinkedHashMap<>();
            path.put("disposition", trace.getDisposition().toString());
            path.put("hops", trace.getHops().stream().map(hop -> hop.getNode().getName()).collect(Collectors.toList()));
            return path;
          }).collect(Collectors.toList()));
          records.add(record);
        });
        result.put("flow_traces", records);
      }
      Files.write(
          output,
          (BatfishObjectMapper.writePrettyStringRuntimeError(result) + "\n")
              .getBytes(StandardCharsets.UTF_8),
          StandardOpenOption.CREATE_NEW);
    } finally {
      RouteMessageObserver.stop();
      temporary.delete();
    }
  }
}
