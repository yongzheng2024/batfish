package org.batfish.starloom.fixtures;

import com.google.common.collect.ImmutableMap;
import java.io.IOException;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.util.HashMap;
import java.util.Map;
import java.util.function.BiFunction;
import org.batfish.starloom.sim.BatfishSimulationAdapter;
import org.batfish.starloom.sim.BatfishSimulationAdapter.SimulationSnapshot;
import org.junit.rules.TemporaryFolder;

/**
 * Suite-scoped, read-only IOS baselines. Keys contain every filename and the complete rendered
 * text, so changing a builder, policy line, VRF or peer produces a distinct simulation. Never put
 * an inspector, messenger, context or edited configuration into this cache.
 */
public final class IosFixtures {
  private static final Map<Map<String, String>, SimulationSnapshot> BASELINES = new HashMap<>();

  private IosFixtures() {}

  /** Each value is an entire IOS configuration, including the hostname. */
  public static synchronized SimulationSnapshot simulateConfigs(Map<String, String> configs)
      throws IOException {
    ImmutableMap<String, String> inputs = ImmutableMap.copyOf(configs);
    SimulationSnapshot existing = BASELINES.get(inputs);
    if (existing != null) {
      return existing;
    }
    TemporaryFolder folder = new TemporaryFolder();
    folder.create();
    try {
      for (Map.Entry<String, String> entry : inputs.entrySet()) {
        Files.write(
            folder.newFile(entry.getKey() + ".cfg").toPath(),
            entry.getValue().getBytes(StandardCharsets.UTF_8));
      }
      SimulationSnapshot baseline =
          BatfishSimulationAdapter.simulateFromConfigsDir(folder.getRoot().toPath());
      BASELINES.put(inputs, baseline);
      return baseline;
    } finally {
      folder.delete();
    }
  }

  /** Render r1, r2, ... using the fixture's original IOS header and terminator. */
  public static SimulationSnapshot numbered(
      BiFunction<String, String, String> render, String... bodies) throws IOException {
    ImmutableMap.Builder<String, String> configs = ImmutableMap.builder();
    for (int i = 0; i < bodies.length; i++) {
      String host = "r" + (i + 1);
      configs.put(host, render.apply(host, bodies[i]));
    }
    return simulateConfigs(configs.build());
  }

  public static SimulationSnapshot versioned(String... bodies) throws IOException {
    return numbered(
        (host, body) -> "version 15.2\nhostname " + host + "\n!\n" + body + "end\n", bodies);
  }

  public static SimulationSnapshot routers(String... bodies) throws IOException {
    return numbered(IosFixtures::router, bodies);
  }

  public static SimulationSnapshot routers(Map<String, String> bodies) throws IOException {
    ImmutableMap.Builder<String, String> configs = ImmutableMap.builder();
    bodies.forEach((host, body) -> configs.put(host, router(host, body)));
    return simulateConfigs(configs.build());
  }

  private static String router(String host, String body) {
    return "hostname " + host + "\n!\n" + body + "\n!\n";
  }

  /** Alternating hostname and body pairs. Bodies already contain their terminators. */
  public static SimulationSnapshot namedRouters(String... pairs) throws IOException {
    ImmutableMap.Builder<String, String> configs = ImmutableMap.builder();
    if (pairs.length % 2 != 0) {
      throw new IllegalArgumentException("Expected hostname and configuration pairs");
    }
    for (int i = 0; i < pairs.length; i += 2) {
      configs.put(pairs[i], "hostname " + pairs[i] + "\n!\n" + pairs[i + 1]);
    }
    return simulateConfigs(configs.build());
  }

  public static String link(int port, String address) {
    return link(port, address, "");
  }

  public static String link(int port, String address, String settings) {
    return "interface GigabitEthernet0/"
        + port
        + "\n ip address "
        + address
        + " 255.255.255.252\n"
        + settings
        + "!\n";
  }

  public static String peer(String address, int asn) {
    return " neighbor " + address + " remote-as " + asn + "\n";
  }

  public static String communityPeer(String ip, int asn) {
    return peer(ip, asn) + " neighbor " + ip + " send-community\n";
  }
}
