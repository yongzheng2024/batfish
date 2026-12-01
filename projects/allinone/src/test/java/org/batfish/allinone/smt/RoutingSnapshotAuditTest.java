package org.batfish.allinone.smt;

import static org.junit.Assume.assumeNotNull;

import com.fasterxml.jackson.databind.JsonNode;
import java.io.File;
import java.util.ArrayList;
import java.util.Collections;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.SortedMap;
import org.batfish.common.util.BatfishObjectMapper;
import org.batfish.datamodel.Configuration;
import org.batfish.datamodel.Flow;
import org.batfish.datamodel.Ip;
import org.batfish.datamodel.IpProtocol;
import org.batfish.datamodel.Prefix;
import org.batfish.datamodel.flow.Trace;
import org.batfish.datamodel.isis.IsisTopology;
import org.batfish.main.Batfish;
import org.junit.Rule;
import org.junit.Test;
import org.junit.rules.TemporaryFolder;

/** Repeatable snapshot diagnostics, independent of symbolic verification success. */
public final class RoutingSnapshotAuditTest {
  @Rule public TemporaryFolder folder = new TemporaryFolder();

  @Test
  public void exportParsedConfigurationAndSimulation() throws Exception {
    String snapshot = System.getenv("SPECLENS_AUDIT_SNAPSHOT");
    String output = System.getenv("SPECLENS_AUDIT_OUTPUT");
    assumeNotNull(snapshot, output);
    File directory = new File(output);
    if (!directory.mkdirs() && !directory.isDirectory()) {
      throw new IllegalArgumentException("Cannot create audit directory: " + output);
    }
    BatfishSimulationRunner simulation = BatfishSimulationRunner.create(snapshot, folder);
    Batfish batfish = simulation.getBatfish();
    SortedMap<String, Configuration> configs = batfish.loadConfigurations(batfish.getSnapshot());
    BatfishObjectMapper.prettyWriter()
        .writeValue(new File(directory, "configurations.json"), configs);
    BatfishObjectMapper.prettyWriter()
        .writeValue(
            new File(directory, "parse.json"),
            batfish.loadParseVendorConfigurationAnswerElement(batfish.getSnapshot()));
    BatfishObjectMapper.prettyWriter()
        .writeValue(
            new File(directory, "conversion.json"),
            batfish.loadConvertConfigurationAnswerElementOrReparse(batfish.getSnapshot()));
    simulation.computeAndPrintDataPlane(output);
    BatfishObjectMapper.prettyWriter()
        .writeValue(
            new File(directory, "isis-topology.json"),
            IsisTopology.initIsisTopology(
                configs, batfish.getTopologyProvider().getLayer3Topology(batfish.getSnapshot())));
    BatfishObjectMapper.prettyWriter()
        .writeValue(
            new File(directory, "bgp-topology.json"),
            batfish.getTopologyProvider().getBgpTopology(batfish.getSnapshot()));
    String properties = System.getenv("SPECLENS_AUDIT_PROPERTIES");
    if (properties != null) {
      List<Map<String, Object>> probes = new ArrayList<>();
      for (JsonNode property :
          BatfishObjectMapper.mapper().readTree(new File(properties)).get("properties")) {
        for (JsonNode destination : property.get("dstIps")) {
          Prefix prefix = Prefix.parse(destination.asText());
          for (String source : configs.keySet()) {
            if (!source.matches(property.get("ingressNodeRegex").asText())) {
              continue;
            }
            java.util.Set<Ip> addresses = new java.util.LinkedHashSet<>();
            addresses.add(prefix.getStartIp());
            addresses.add(
                Ip.create(Math.min(prefix.getStartIp().asLong() + 1, prefix.getEndIp().asLong())));
            addresses.add(prefix.getEndIp());
            for (Ip address : addresses) {
              Flow flow =
                  Flow.builder()
                      .setIngressNode(source)
                      .setIngressVrf("default")
                      .setSrcIp(Ip.parse("198.18.0.1"))
                      .setDstIp(address)
                      .setIpProtocol(IpProtocol.TCP)
                      .setSrcPort(49152)
                      .setDstPort(80)
                      .build();
              List<Trace> traces =
                  batfish
                      .getTracerouteEngine(batfish.getSnapshot())
                      .computeTraces(Collections.singleton(flow), false)
                      .get(flow);
              Map<String, Object> probe = new LinkedHashMap<>();
              probe.put("description", property.path("description").asText());
              probe.put("source", source);
              probe.put("destination", address.toString());
              probe.put("traces", traces);
              probe.put(
                  "all_paths_reach_target",
                  !traces.isEmpty()
                      && traces.stream()
                          .allMatch(
                              trace ->
                                  trace.getDisposition().isSuccessful()
                                      && !trace.getHops().isEmpty()
                                      && trace
                                          .getHops()
                                          .get(trace.getHops().size() - 1)
                                          .getNode()
                                          .getName()
                                          .matches(property.get("finalNodeRegex").asText())));
              probes.add(probe);
            }
          }
        }
      }
      BatfishObjectMapper.prettyWriter().writeValue(new File(directory, "probes.json"), probes);
    }
  }
}
