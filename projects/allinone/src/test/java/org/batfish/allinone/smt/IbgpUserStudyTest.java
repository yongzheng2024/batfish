package org.batfish.allinone.smt;

import static org.junit.Assert.assertEquals;
import static org.junit.Assume.assumeNotNull;

import com.fasterxml.jackson.databind.JsonNode;
import java.io.File;
import java.util.ArrayList;
import java.util.Collections;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.stream.Collectors;
import org.batfish.common.util.BatfishObjectMapper;
import org.batfish.datamodel.Flow;
import org.batfish.datamodel.Ip;
import org.batfish.datamodel.IpProtocol;
import org.batfish.datamodel.Prefix;
import org.batfish.datamodel.flow.Trace;
import org.batfish.main.Batfish;
import org.batfish.minesweeper.smt.Encoder;
import org.junit.Rule;
import org.junit.Test;
import org.junit.rules.TemporaryFolder;

/** Real Cisco configurations, independent simulation traces, and fresh symbolic verification. */
public class IbgpUserStudyTest {
  @Rule public TemporaryFolder folder = new TemporaryFolder();

  @Test
  public void compareSimulationAndSymbolicProperties() throws Exception {
    String manifest = System.getenv("SPECLENS_IBGP_MANIFEST");
    assumeNotNull(manifest);
    JsonNode scenarios = BatfishObjectMapper.mapper().readTree(new File(manifest));
    List<Map<String, Object>> results = new ArrayList<>();
    List<String> failures = new ArrayList<>();
    for (JsonNode scenario : scenarios) {
      String name = scenario.get("name").asText();
      JsonNode property = scenario.get("property");
      BatfishSimulationRunner simulation =
          BatfishSimulationRunner.create(scenario.get("snapshot").asText(), folder);
      Batfish batfish = simulation.getBatfish();
      String output = Encoder.createOutputDirectory();
      simulation.computeAndPrintDataPlane(output);
      // Probe the first host address as well as the prefix boundaries. The SMT property
      // covers the entire prefix; these independent dataplane probes are additional evidence.
      Prefix prefix = Prefix.parse(property.get("dstIps").get(0).asText());
      List<Boolean> observed = new ArrayList<>();
      List<Object> traceEvidence = new ArrayList<>();
      for (Ip destination :
          new Ip[] {
            prefix.getStartIp(),
            // BUGFIX: For /32, start+1 is outside the verified prefix. Keep every probe inside it.
            Ip.create(Math.min(prefix.getStartIp().asLong() + 1, prefix.getEndIp().asLong())),
            prefix.getEndIp()
          }) {
        Flow flow =
            Flow.builder()
                .setIngressNode(property.get("ingressNodeRegex").asText())
                .setIngressVrf("default")
                .setSrcIp(Ip.parse("198.18.0.1"))
                .setDstIp(destination)
                .setIpProtocol(IpProtocol.TCP)
                .setSrcPort(49152)
                .setDstPort(80)
                .build();
        List<Trace> traces =
            batfish
                .getTracerouteEngine(batfish.getSnapshot())
                .computeTraces(Collections.singleton(flow), false)
                .get(flow);
        boolean reached =
            traces.stream()
                .anyMatch(
                    trace ->
                        trace.getDisposition().isSuccessful()
                            && trace
                                .getHops()
                                .get(trace.getHops().size() - 1)
                                .getNode()
                                .getName()
                                .equals(property.get("finalNodeRegex").asText()));
        boolean satisfied =
            property.path("type").asText().equals("isolation_new") ? !reached : reached;
        observed.add(property.path("negate").asBoolean(false) ? !satisfied : satisfied);
        for (Trace trace : traces) {
          Map<String, Object> entry = new LinkedHashMap<>();
          entry.put("destination", destination.toString());
          entry.put("disposition", trace.getDisposition().toString());
          entry.put(
              "hops",
              trace.getHops().stream()
                  .map(h -> h.getNode().getName())
                  .collect(Collectors.toList()));
          if (scenario.has("expected_hops")
              && !BatfishObjectMapper.mapper()
                  .valueToTree(entry.get("hops"))
                  .equals(scenario.get("expected_hops"))) {
            failures.add(name + ": unexpected forwarding path " + entry.get("hops"));
          }
          traceEvidence.add(entry);
        }
      }
      boolean symbolic = new MinesweeperPropertyRunner(batfish).verify(property);
      Map<String, Object> result = new LinkedHashMap<>();
      result.put("name", name);
      result.put("output", output);
      result.put("expected", scenario.get("expected").asBoolean());
      result.put("simulation", observed);
      result.put("symbolic", symbolic);
      result.put("traces", traceEvidence);
      results.add(result);
      BatfishObjectMapper.prettyWriter()
          .writeValue(
              new File(System.getenv("SMT_DIRECTORY_PREFIX"), "observations.json"), results);
      if (symbolic != scenario.get("expected").asBoolean()
          || observed.stream().anyMatch(value -> value != symbolic)) {
        failures.add(
            name
                + ": expected="
                + scenario.get("expected")
                + ", simulation="
                + observed
                + ", symbolic="
                + symbolic);
      }
    }
    assertEquals(String.join("\n", failures), Collections.emptyList(), failures);
  }
}
