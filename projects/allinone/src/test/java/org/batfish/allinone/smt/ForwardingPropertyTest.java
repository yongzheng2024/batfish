package org.batfish.allinone.smt;

import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertTrue;
import static org.junit.Assert.fail;
import static org.junit.Assume.assumeNotNull;

import com.fasterxml.jackson.databind.node.ObjectNode;
import com.google.devtools.build.runfiles.Runfiles;
import java.io.File;
import java.io.IOException;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.Set;
import java.util.stream.Collectors;
import org.batfish.common.util.BatfishObjectMapper;
import org.batfish.minesweeper.smt.Encoder;
import org.junit.Before;
import org.junit.Rule;
import org.junit.Test;
import org.junit.rules.TemporaryFolder;

/** Exercise the JSON runner, native question plugins and exported global SMT roots together. */
public class ForwardingPropertyTest {
  @Rule public TemporaryFolder folder = new TemporaryFolder();

  @Before
  public void requireExportDirectory() {
    assumeNotNull(System.getenv("SMT_DIRECTORY_PREFIX"));
  }

  private static ObjectNode query(String type, String source) {
    ObjectNode q = BatfishObjectMapper.mapper().createObjectNode();
    q.put("type", type).put("ingressNodeRegex", source);
    q.putArray("dstIps").add("203.0.113.0/24");
    return q;
  }

  private boolean verify(BatfishSimulationRunner simulation, ObjectNode q, String... sources)
      throws IOException {
    String output = Encoder.createOutputDirectory();
    BatfishObjectMapper.prettyWriter().writeValue(new File(output, "0_all_property.json"), q);
    simulation.computeAndPrintDataPlane(output);
    boolean result = new MinesweeperPropertyRunner(simulation.getBatfish()).verify(q);
    Set<String> expected =
        sources.length == 0 ? Set.of(q.get("ingressNodeRegex").asText()) : Set.of(sources);
    String prefix = "|0_GLOBAL-PROPERTY_" + q.get("type").asText() + "_";
    assertEquals(
        expected.stream().map(source -> prefix + source + "|").collect(Collectors.toSet()),
        Set.copyOf(Files.readAllLines(Path.of(output, "0_smt_property_variables.txt"))));
    if ("isolation_new".equals(q.get("type").asText())) {
      assertIsolationExport(Path.of(output), expected, q.path("negate").asBoolean(false));
    }
    return result;
  }

  private static void assertIsolationExport(Path dir, Set<String> sources, boolean negate)
      throws IOException {
    String smt = Files.readString(dir.resolve("smt_encoding.smt2")).replaceAll("\\s+", " ");
    String goal =
        Files.readString(dir.resolve("0_smt_property.txt")).trim().replaceAll("\\s+", " ");
    assertTrue(smt.contains("(assert " + goal + ")"));
    for (String source : sources) {
      String root = "|0_GLOBAL-PROPERTY_isolation_new_" + source + "|";
      String reach = "|0_GLOBAL-PROPERTY_reach_" + source + "|";
      assertTrue(smt.contains("(declare-fun " + root + " () Bool)"));
      assertTrue(smt.contains("(assert (= " + root + " (not " + reach + ")))"));
      assertTrue(goal.contains(root));
      assertEquals(negate, goal.contains("(not " + root + ")"));
    }
  }

  @Test
  public void multiplePrefixesUseTheSamePredicateForEveryPacket() throws IOException {
    String snapshot = Runfiles.create().rlocation("batfish/user-study/userstudy_task1");
    BatfishSimulationRunner simulation = BatfishSimulationRunner.create(snapshot, folder);
    // r3 has two next hops toward isp2. Only traffic to isp1 must traverse r1.
    checkPrefixes(simulation, query("reachability_new", "r3"), true, true);
    checkPrefixes(
        simulation, query("reachability_new", "r3").put("finalNodeRegex", "isp2"), true, false);
    checkPrefixes(
        simulation, query("isolation_new", "r3").put("finalNodeRegex", "isp2"), false, true);
    checkPrefixes(simulation, query("load_balancing_new", "r3").put("numRoutes", 2), true, false);
    checkPrefixes(simulation, query("waypointing_new", "r3").put("waypoint", "r1"), false, true);
  }

  private void checkPrefixes(
      BatfishSimulationRunner simulation, ObjectNode q, boolean holdsForIsp2, boolean holdsForIsp1)
      throws IOException {
    assertEquals(holdsForIsp2, verify(simulation, q));
    ObjectNode isp1 = q.deepCopy();
    isp1.putArray("dstIps").add("192.0.2.0/24");
    assertEquals(holdsForIsp1, verify(simulation, isp1));

    // Negation applies to each packet before the universal check.
    ObjectNode both = q.deepCopy();
    both.withArray("dstIps").add("192.0.2.0/24");
    assertEquals(holdsForIsp2 && holdsForIsp1, verify(simulation, both));
    assertEquals(!holdsForIsp2 && !holdsForIsp1, verify(simulation, both.put("negate", true)));

    // Two distinct prefixes originated by isp1 agree on the predicate.
    isp1.withArray("dstIps").add("198.51.100.0/24");
    assertEquals(holdsForIsp1, verify(simulation, isp1));
    assertEquals(!holdsForIsp1, verify(simulation, isp1.put("negate", true)));
  }

  @Test
  public void reachabilityAndIsolationUseTheSameDeliveryRules() throws IOException {
    String snapshot = Runfiles.create().rlocation("batfish/user-study/userstudy_task1");
    BatfishSimulationRunner simulation = BatfishSimulationRunner.create(snapshot, folder);
    ObjectNode reach = query("reachability_new", "r3").put("finalNodeRegex", "isp2");
    ObjectNode isolation = query("isolation_new", "r3").put("finalNodeRegex", "isp2");
    assertTrue(verify(simulation, reach));
    assertFalse(verify(simulation, isolation));
    assertFalse(verify(simulation, reach.put("negate", true)));
    assertTrue(verify(simulation, isolation.put("negate", true)));
    // The same prefix is delivered at isp2, outside the selected destination.
    reach.put("finalNodeRegex", "isp1").put("negate", false);
    isolation.put("finalNodeRegex", "isp1").put("negate", false);
    assertFalse(verify(simulation, reach));
    assertTrue(verify(simulation, isolation));
    assertTrue(verify(simulation, reach.put("negate", true)));
    assertFalse(verify(simulation, isolation.put("negate", true)));
  }

  @Test
  public void userStudyPrivatePrefixFiltering() throws IOException {
    String snapshot = Runfiles.create().rlocation("batfish/user-study/userstudy_task2");
    BatfishSimulationRunner simulation = BatfishSimulationRunner.create(snapshot, folder);
    ObjectNode isolation = query("isolation_new", "r3").put("finalNodeRegex", "customer");
    isolation.putArray("dstIps").add("192.168.128.0/24");
    assertTrue(verify(simulation, isolation));
    assertFalse(verify(simulation, isolation.put("type", "reachability_new")));
  }

  @Test
  public void isolationIsPerPacketAndPerSource() throws IOException {
    BatfishSimulationRunner simulation = network(" ip access-group 101 out\n", "", true);
    // Only c can deliver. Neither uniform requirement holds for both sources.
    for (String type : new String[] {"reachability_new", "isolation_new"}) {
      ObjectNode mixed = query(type, "a|c");
      assertFalse(verify(simulation, mixed, "a", "c"));
      assertFalse(verify(simulation, mixed.put("negate", true), "a", "c"));
      // At a, c's own interface address is reachable but the external prefix is blocked.
      ObjectNode packets = query(type, "a").put("finalNodeRegex", "c");
      packets.withArray("dstIps").add("10.0.2.2/32");
      assertFalse(verify(simulation, packets));
      assertFalse(verify(simulation, packets.put("negate", true)));
    }
  }

  @Test
  public void partiallyFilteredPrefix() throws IOException {
    BatfishSimulationRunner simulation = network("", " ip access-group 102 in\n", true);
    ObjectNode reach = query("reachability_new", "a");
    ObjectNode isolation = query("isolation_new", "a");
    assertFalse(verify(simulation, reach));
    assertFalse(verify(simulation, isolation));
    reach.putArray("dstIps").add("203.0.113.0/25");
    isolation.putArray("dstIps").add("203.0.113.128/25");
    assertTrue(verify(simulation, reach));
    assertTrue(verify(simulation, isolation));
  }

  @Test
  public void userStudyEcmpAndDominators() throws IOException {
    String snapshot = Runfiles.create().rlocation("batfish/user-study/userstudy_task1");
    BatfishSimulationRunner simulation = BatfishSimulationRunner.create(snapshot, folder);
    ObjectNode lb = query("load_balancing_new", "r3").put("finalNodeRegex", "isp2");
    assertTrue(verify(simulation, lb.put("numRoutes", 2)));
    assertFalse(verify(simulation, lb.put("numRoutes", 3)));
    assertTrue(verify(simulation, lb.put("negate", true)));
    // Both r3 -> r2 -> isp2 and r3 -> r1 -> r2 -> isp2 deliver.
    ObjectNode wp = query("waypointing_new", "r3");
    assertTrue(verify(simulation, wp.put("waypoint", "r2")));
    assertFalse(verify(simulation, wp.put("waypoint", "r1")));
    assertTrue(verify(simulation, wp.put("waypoint", "isp2")));
    assertFalse(verify(simulation, wp.put("waypoint", "r3")));
    MinesweeperPropertyRunner runner = new MinesweeperPropertyRunner(simulation.getBatfish());
    for (ObjectNode invalid :
        new ObjectNode[] {lb.put("numRoutes", 1), query("waypointing_new", "r3")}) {
      try {
        runner.verify(invalid);
        fail("Expected rejection of " + invalid);
      } catch (IllegalArgumentException expected) {
        assertTrue(expected.getMessage().contains(invalid == lb ? "numRoutes" : "waypoint"));
      }
    }
  }

  @Test
  public void negateAppliesToTheWholePredicateAtEachSource() throws IOException {
    String snapshot = Runfiles.create().rlocation("batfish/user-study/userstudy_task1");
    BatfishSimulationRunner simulation = BatfishSimulationRunner.create(snapshot, folder);
    ObjectNode lb = query("load_balancing_new", "r3").put("numRoutes", 2).put("negate", true);
    assertFalse(verify(simulation, lb));
    ObjectNode wp = query("waypointing_new", "r3").put("negate", true);
    assertTrue(verify(simulation, wp.put("waypoint", "r1")));
    assertFalse(verify(simulation, wp.put("waypoint", "r2")));
    // Only r3 has two next hops. Neither property holds for every matched source.
    lb.put("ingressNodeRegex", "r1|r3");
    assertFalse(verify(simulation, lb, "r1", "r3"));
    assertFalse(verify(simulation, lb.put("negate", false), "r1", "r3"));
    // With an unreachable destination, the complete predicate is false in both cases.
    assertTrue(verify(simulation, wp.put("finalNodeRegex", "isp1")));
    assertTrue(
        verify(simulation, lb.put("finalNodeRegex", "isp1").put("negate", true), "r1", "r3"));
  }

  private static String port(int id, String ip) {
    return "interface GigabitEthernet"
        + id
        + "/0\n ip address "
        + ip
        + " 255.255.255.252\n no shutdown\n";
  }

  private static String route(int id) {
    return "ip route 203.0.113.0 255.255.255.0 GigabitEthernet" + id + "/0\n";
  }

  private static void config(Path dir, String router, String body) throws IOException {
    Files.writeString(
        dir.resolve(router + ".cfg"),
        "version 15.2\nhostname " + router + "\n!\n" + body + "!\nend\n");
  }

  // Two parallel links to b, one to c. The b -> a cycle has an exit through c.
  private BatfishSimulationRunner network(String outbound, String inbound, boolean exit)
      throws IOException {
    Path root = folder.newFolder().toPath();
    Path dir = Files.createDirectory(root.resolve("configs"));
    String acl =
        "access-list 101 deny ip any 203.0.113.0 0.0.0.255\naccess-list 101 permit ip any any\n"
            + "access-list 102 deny ip any 203.0.113.128 0.0.0.127\n"
            + "access-list 102 permit ip any any\n";
    config(
        dir,
        "a",
        port(0, "10.0.0.1")
            + port(1, "10.0.1.1")
            + port(2, "10.0.2.1")
            + outbound
            + route(0)
            + route(1)
            + route(2)
            + acl);
    config(dir, "b", port(0, "10.0.0.2") + port(1, "10.0.1.2") + route(0));
    config(
        dir,
        "c",
        port(0, "10.0.2.2")
            + inbound
            + port(1, "172.16.3.201")
            + (exit ? route(1) : "ip route 203.0.113.0 255.255.255.0 Null0\n")
            + acl);
    return BatfishSimulationRunner.create(root.toString(), folder);
  }

  @Test
  public void parallelLinksAndCycleWithExit() throws IOException {
    BatfishSimulationRunner simulation = network("", "", true);
    assertTrue(verify(simulation, query("reachability_new", "a")));
    assertFalse(verify(simulation, query("isolation_new", "a")));
    ObjectNode lb = query("load_balancing_new", "a").put("num_routes", 2);
    assertTrue(verify(simulation, lb));
    assertFalse(verify(simulation, lb.put("num_routes", 3)));
    ObjectNode wp = query("waypointing_new", "a");
    assertTrue(verify(simulation, wp.put("waypoint", "c")));
    assertFalse(verify(simulation, wp.put("waypoint", "b")));
  }

  @Test
  public void countLocalSendsForEachPacketInPrefix() throws IOException {
    // Only b delivers. At a, the outbound ACL on the third link distinguishes the two /25s.
    Path root = folder.newFolder().toPath();
    Path dir = Files.createDirectory(root.resolve("configs"));
    config(
        dir,
        "a",
        port(0, "10.0.0.1")
            + port(1, "10.0.1.1")
            + port(2, "10.0.2.1")
            + " ip access-group 101 out\n"
            + route(0)
            + route(1)
            + route(2)
            + "access-list 101 deny ip any 203.0.113.128 0.0.0.127\n"
            + "access-list 101 permit ip any any\n");
    config(dir, "b", port(0, "10.0.0.2") + port(1, "172.16.2.201") + route(1));
    String discard = "ip route 203.0.113.0 255.255.255.0 Null0\n";
    config(dir, "c", port(0, "10.0.1.2") + discard);
    config(dir, "d", port(0, "10.0.2.2") + discard);
    BatfishSimulationRunner simulation = BatfishSimulationRunner.create(root.toString(), folder);
    ObjectNode lb = query("load_balancing_new", "a").put("numRoutes", 2);
    assertFalse(verify(simulation, lb));
    // Half the /24 has two next hops and half has three. Neither universal query holds.
    assertFalse(verify(simulation, lb.deepCopy().put("negate", true)));
    lb.putArray("dstIps").add("203.0.113.0/25");
    assertFalse(verify(simulation, lb));
    assertTrue(verify(simulation, lb.put("numRoutes", 3)));
    lb.putArray("dstIps").add("203.0.113.128/25");
    assertTrue(verify(simulation, lb.put("numRoutes", 2)));
    assertTrue(verify(simulation, query("waypointing_new", "a").put("waypoint", "b")));
  }

  @Test
  public void noVacuousSuccessForDropOrBlockedExit() throws IOException {
    for (BatfishSimulationRunner simulation :
        new BatfishSimulationRunner[] {
          network("", "", false),
          network(" ip access-group 101 out\n", "", true),
          network("", " ip access-group 101 in\n", true)
        }) {
      assertFalse(verify(simulation, query("reachability_new", "a")));
      assertTrue(verify(simulation, query("isolation_new", "a")));
      assertFalse(verify(simulation, query("load_balancing_new", "a").put("numRoutes", 2)));
      assertFalse(verify(simulation, query("waypointing_new", "a").put("waypoint", "c")));
    }
  }
}
