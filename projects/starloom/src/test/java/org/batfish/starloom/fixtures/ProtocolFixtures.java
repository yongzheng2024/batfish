package org.batfish.starloom.fixtures;

import static org.batfish.starloom.fixtures.IosFixtures.link;
import static org.batfish.starloom.fixtures.IosFixtures.versioned;
import static org.hamcrest.MatcherAssert.assertThat;
import static org.hamcrest.Matchers.equalTo;
import static org.hamcrest.Matchers.hasSize;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableMap;
import java.io.IOException;
import java.util.List;
import org.batfish.datamodel.Bgpv4Route;
import org.batfish.datamodel.Configuration;
import org.batfish.datamodel.Prefix;
import org.batfish.starloom.model.StarLoomEdit;
import org.batfish.starloom.model.StarLoomEdit.Kind;
import org.batfish.starloom.sim.BatfishSimulationAdapter.SimulationSnapshot;

/** IOS links, BGP peers and route checks shared by config edits and policy inspection. */
public final class ProtocolFixtures {
  public static final Prefix DEST = Prefix.parse("3.3.3.3/32");
  public static final String OSPF = " ip ospf 1 area 0\n ip ospf cost 10\n";
  public static final Prefix NET = Prefix.parse("192.0.2.0/24");
  public static final String LAN = "interface Loopback0\n ip address 192.0.2.1 255.255.255.0\n!\n";
  public static final String NETWORK = " network 192.0.2.0 mask 255.255.255.0\n";
  public static final String SELECT = "ip prefix-list SELECT permit 192.0.2.0/24\n";
  public static final String MATCH = " match ip address prefix-list SELECT\n";

  public static String loopback(int node, String settings) {
    return "interface Loopback0\n ip address "
        + node
        + "."
        + node
        + "."
        + node
        + "."
        + node
        + " 255.255.255.255\n"
        + settings
        + "!\n";
  }

  public static String process(int node, String protocol) {
    if (protocol.equals(OSPF)) {
      return "router ospf 1\n router-id " + node + "." + node + "." + node + "." + node + "\n!\n";
    }
    return "router isis CORE\n net 49.0001.0000.0000.000"
        + node
        + ".00\n is-type level-2-only\n!\n";
  }

  public static SimulationSnapshot triangle(String protocol, String r1Extra) throws IOException {
    return versioned(
        loopback(1, protocol)
            + link(0, "10.0.12.1", protocol)
            + link(1, "10.0.13.1", protocol)
            + process(1, protocol)
            + r1Extra,
        loopback(2, protocol)
            + link(0, "10.0.12.2", protocol)
            + link(1, "10.0.23.1", protocol)
            + process(2, protocol),
        loopback(3, protocol)
            + link(0, "10.0.13.2", protocol)
            + link(1, "10.0.23.2", protocol)
            + process(3, protocol));
  }

  // r3 originates DEST with two communities. Only the r1-r2 link and loopbacks run OSPF.
  // The unpaired neighbor gives r2 a local ASN in the 2021 vendor-independent model.
  public static SimulationSnapshot bgp(String r1Extra, String r3NeighborOptions)
      throws IOException {
    return versioned(
        loopback(1, OSPF)
            + link(0, "10.0.12.1", OSPF)
            + link(1, "10.0.13.1", "")
            + process(1, OSPF)
            + "router bgp 65001\n neighbor 10.0.13.2 remote-as 65003\n!\n"
            + r1Extra,
        loopback(2, OSPF)
            + link(0, "10.0.12.2", OSPF)
            + process(2, OSPF)
            + "router bgp 65001\n neighbor 192.0.2.254 remote-as 65004\n!\n",
        loopback(3, "")
            + link(0, "10.0.13.2", "")
            + "router bgp 65003\n"
            + " network 3.3.3.3 mask 255.255.255.255\n neighbor 10.0.13.1 remote-as 65001\n"
            + " neighbor 10.0.13.1 send-community\n neighbor 10.0.13.1 route-map TAG out\n"
            + r3NeighborOptions
            + "!\nroute-map TAG permit 10\n set community 65003:1 65003:2\n!\n");
  }

  public static StarLoomEdit edit(Kind kind, String node, String target, String... params) {
    ImmutableMap.Builder<String, String> values = ImmutableMap.builder();
    for (int i = 0; i < params.length; i += 2) {
      values.put(params[i], params[i + 1]);
    }
    return new StarLoomEdit(kind, node, target, values.build(), kind.name());
  }

  public static Bgpv4Route route(SimulationSnapshot snap, String node) {
    List<Bgpv4Route> matches = routes(snap, node, DEST);
    assertThat("Expected one BGP route on " + node, matches.size(), equalTo(1));
    return matches.get(0);
  }

  public static StarLoomEdit ibgp(boolean nextHopSelf) {
    return edit(
        Kind.ADD_IBGP_PEER,
        "r1",
        "r2",
        "peerDevice",
        "r2",
        "nextHopSelf",
        Boolean.toString(nextHopSelf));
  }

  public static String bgp(int asn, String id, String commands) {
    return "router bgp " + asn + "\n bgp router-id " + id + "\n" + commands + "!\n";
  }

  public static List<Bgpv4Route> routes(SimulationSnapshot snap, String node, Prefix network) {
    return snap.getBgpRoutes(node, Configuration.DEFAULT_VRF_NAME).stream()
        .filter(r -> network.equals(r.getNetwork()))
        .collect(ImmutableList.toImmutableList());
  }

  public static Bgpv4Route route(SimulationSnapshot snap, String node, Prefix network) {
    List<Bgpv4Route> matches = routes(snap, node, network);
    assertThat(node + " " + network, matches, hasSize(1));
    return matches.get(0);
  }

  private ProtocolFixtures() {}
}
