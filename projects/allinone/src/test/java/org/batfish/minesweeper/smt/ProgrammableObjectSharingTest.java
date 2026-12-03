package org.batfish.minesweeper.smt;

import static org.junit.Assert.assertEquals;

import com.google.common.collect.ImmutableMap;
import com.google.common.collect.ImmutableSet;
import com.microsoft.z3.BoolExpr;
import com.microsoft.z3.Context;
import com.microsoft.z3.Solver;
import com.microsoft.z3.Status;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Paths;
import java.util.ArrayList;
import java.util.List;
import java.util.Map;
import org.batfish.datamodel.IpWildcard;
import org.batfish.main.Batfish;
import org.batfish.main.BatfishTestUtils;
import org.batfish.main.TestrigText;
import org.batfish.minesweeper.CommunityVar;
import org.batfish.minesweeper.Graph;
import org.batfish.minesweeper.question.HeaderQuestion;
import org.junit.Rule;
import org.junit.Test;
import org.junit.rules.TemporaryFolder;

/** Actual compiler checks of object identity, independently of function-construction unit tests. */
public final class ProgrammableObjectSharingTest {
  @Rule public TemporaryFolder _temp = new TemporaryFolder();

  private static String configuration(String device, int deviceIndex, String kind, int peers) {
    StringBuilder result = new StringBuilder("version 15.2\nhostname " + device + "\n!\n");
    for (int i = 1; i <= peers; i++) {
      result
          .append("interface GigabitEthernet0/")
          .append(i)
          .append("\n ip address 10.")
          .append(deviceIndex)
          .append('.')
          .append(i)
          .append(".1 255.255.255.252\n no shutdown\n!\n");
    }
    result
        .append("router bgp ")
        .append(65000 + deviceIndex)
        .append("\n bgp router-id 10.255.0.")
        .append(deviceIndex + 1)
        .append('\n');
    for (int i = 1; i <= peers; i++) {
      String neighbor = "10." + deviceIndex + "." + i + ".2";
      result
          .append(" neighbor ")
          .append(neighbor)
          .append(" remote-as ")
          .append(65100 + i)
          .append('\n')
          .append(" neighbor ")
          .append(neighbor)
          .append(" route-map IMPORT in\n");
    }
    if (kind.equals("prefix_list")) {
      result.append(
          "!\n"
              + "ip prefix-list MATCH deny 203.0.113.0/24\n"
              + "route-map IMPORT permit 10\n"
              + " match ip address prefix-list MATCH\n");
    } else if (kind.equals("community_list")) {
      result.append(
          "!\n"
              + "ip community-list standard MATCH deny 65000:100\n"
              + "route-map IMPORT permit 10\n"
              + " match community MATCH\n");
    } else {
      result.append("!\nroute-map IMPORT deny 10\n");
    }
    return result.append("!\nend\n").toString();
  }

  private void verify(String kind, boolean differentDevices) throws Exception {
    Map<String, byte[]> configurations =
        differentDevices
            ? ImmutableMap.of(
                "r0.cfg",
                configuration("r0", 0, kind, 1).getBytes(StandardCharsets.UTF_8),
                "r1.cfg",
                configuration("r1", 1, kind, 1).getBytes(StandardCharsets.UTF_8))
            : ImmutableMap.of(
                "r0.cfg", configuration("r0", 0, kind, 3).getBytes(StandardCharsets.UTF_8));
    Batfish batfish =
        BatfishTestUtils.getBatfishFromTestrigText(
            TestrigText.builder().setConfigurationBytes(configurations).build(), _temp);
    Graph graph = new Graph(batfish, batfish.getSnapshot());
    HeaderQuestion question = new HeaderQuestion();
    question.setFullEncoding(true);
    question.setDstIps(ImmutableSet.of(IpWildcard.parse("203.0.113.0/24")));
    Files.createDirectories(Paths.get(System.getenv("SMT_DIRECTORY_PREFIX")));
    Encoder.createOutputDirectory();
    Encoder encoder = new Encoder(graph, question, ImmutableSet.of());
    try {
      ConfigurationObjectFunctions.Kind objectKind =
          kind.equals("route_map")
              ? ConfigurationObjectFunctions.Kind.ROUTE_MAP
              : kind.equals("prefix_list")
                  ? ConfigurationObjectFunctions.Kind.PREFIX_LIST
                  : ConfigurationObjectFunctions.Kind.COMMUNITY_LIST;
      String objectName = kind.equals("route_map") ? "IMPORT" : "MATCH";
      List<BoolExpr> modes = new ArrayList<>();
      modes.add(
          encoder.registerProgrammableObject(
              new ConfigurationObjectFunctions.ObjectId("r0", objectKind, objectName)));
      if (differentDevices) {
        modes.add(
            encoder.registerProgrammableObject(
                new ConfigurationObjectFunctions.ObjectId("r1", objectKind, objectName)));
      }
      encoder.computeEncoding();
      Context ctx = encoder.getCtx();
      Solver solver = ConfigurationObjectEncodingTest.objectSolver(ctx);
      solver.add(encoder.getSolver().getAssertions());
      solver.add(modes.toArray(new BoolExpr[0]));
      List<ModuleInvocation> imports = new ArrayList<>();
      for (ModuleInvocation call : encoder.getMainSlice().getModuleInvocations()) {
        if (call.getDirection() != ModuleInvocation.Direction.IMPORT) {
          continue;
        }
        imports.add(call);
        RouteInterface input = call.getEncoding().getPolicyInput();
        solver.add(
            call.getInvoked(),
            ctx.mkEq(input.getPrefixLength(), ctx.mkInt(24)),
            ctx.mkEq(input.getMetric(), ctx.mkInt(1)),
            ctx.mkEq(input.getMed(), ctx.mkInt(0)));
        if (!kind.equals("community_list")) {
          solver.add(
              ctx.mkEq(input.getCommunities(), ctx.mkBV(0, input.getCommunities().getSortSize())));
        }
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
          solver.add(
              ctx.mkEq(
                  input.getCommunities(),
                  ctx.mkBV(1L << bit, input.getCommunities().getSortSize())));
        }
      }
      assertEquals(differentDevices ? 2 : 3, imports.size());
      assertEquals(
          encoder.getObjectFunctions().getDeclarations().size(),
          encoder.getObjectFunctions().getDefinitions().size());
      assertEquals(differentDevices ? 2 : 1, encoder.getObjectFunctions().getModes().size());
      assertEquals(Status.SATISFIABLE, solver.check());
      for (int i = 0; i < imports.size(); i++) {
        BoolExpr accepted = imports.get(i).getOutput().getPermitted();
        solver.add(i == 0 ? accepted : ctx.mkNot(accepted));
      }
      assertEquals(differentDevices ? Status.SATISFIABLE : Status.UNSATISFIABLE, solver.check());
      String root = System.getenv("TEST_UNDECLARED_OUTPUTS_DIR");
      if (root != null) {
        java.nio.file.Path output =
            Paths.get(
                root, "object_interfaces", kind + (differentDevices ? "_devices" : "_shared"));
        Files.createDirectories(output);
        for (Map.Entry<String, byte[]> entry : configurations.entrySet()) {
          Files.write(output.resolve(entry.getKey()), entry.getValue());
        }
        Solver network = ConfigurationObjectEncodingTest.objectSolver(ctx);
        network.add(encoder.getSolver().getAssertions());
        Files.write(
            output.resolve("network.smt2"),
            (network + "\n(check-sat)\n").getBytes(StandardCharsets.UTF_8));
        Files.write(
            output.resolve("interface.json"),
            org.batfish.common.util.BatfishObjectMapper.writePrettyStringRuntimeError(
                    ProgrammableRepair.manifest(encoder, graph))
                .getBytes(StandardCharsets.UTF_8));
        Solver exporter = ConfigurationObjectEncodingTest.objectSolver(ctx);
        exporter.add(solver.getAssertions());
        Files.write(
            output.resolve("query.smt2"),
            (exporter + "\n(check-sat)\n").getBytes(StandardCharsets.UTF_8));
      }
    } finally {
      encoder._smtWriter.close();
      encoder.getCtx().close();
    }
  }

  @Test
  public void testSharedPrefixList() throws Exception {
    verify("prefix_list", false);
  }

  @Test
  public void testSharedCommunityList() throws Exception {
    verify("community_list", false);
  }

  @Test
  public void testDeviceLocalPrefixLists() throws Exception {
    verify("prefix_list", true);
  }

  @Test
  public void testDeviceLocalCommunityLists() throws Exception {
    verify("community_list", true);
  }

  @Test
  public void testSharedRouteMap() throws Exception {
    verify("route_map", false);
  }

  @Test
  public void testDeviceLocalRouteMaps() throws Exception {
    verify("route_map", true);
  }
}
