package org.batfish.starloom.fixtures;

import static org.batfish.starloom.fixtures.IosFixtures.link;
import static org.batfish.starloom.fixtures.IosFixtures.namedRouters;

import java.io.IOException;
import org.batfish.datamodel.Configuration;
import org.batfish.datamodel.Prefix;
import org.batfish.starloom.model.PrefixTarget;
import org.batfish.starloom.sim.BatfishSimulationAdapter.SimulationSnapshot;

/** BGP origins, import policies and recursive underlays for differential tests. */
public final class BgpFixtures {
  public static final String VRF = Configuration.DEFAULT_VRF_NAME;
  public static final Prefix P = Prefix.parse("192.0.2.0/24");
  public static final Prefix Q = Prefix.parse("198.51.100.0/24");
  public static final Prefix LINK = Prefix.parse("10.0.23.0/30");
  public static final PrefixTarget ONE = PrefixTarget.of(P);
  public static final String G0 = "GigabitEthernet0/0";
  public static final String ORIGIN =
      "interface Loopback0\n ip address 192.0.2.1 255.255.255.0\n!\n";
  public static final String NET = " network 192.0.2.0 mask 255.255.255.0\n";
  public static final String EBGP_RECEIVER =
      "interface GigabitEthernet0/0\n ip address 10.0.12.1 255.255.255.252\n!\n"
          + "router bgp 100\n bgp router-id 1.1.1.1\n neighbor 10.0.12.2 remote-as 200\n!\n";
  private static final String EBGP_TRANSIT =
      "interface GigabitEthernet0/0\n ip address 10.0.12.2 255.255.255.252\n!\n"
          + "interface GigabitEthernet0/1\n ip address 10.0.23.1 255.255.255.252\n!\n"
          + "router bgp 200\n bgp router-id 2.2.2.2\n"
          + " neighbor 10.0.12.1 remote-as 100\n neighbor 10.0.23.2 remote-as 300\n!\n";
  public static final String BLOCK =
      "ip prefix-list ONLYP permit 192.0.2.0/24\n"
          + "route-map INBOUND deny 10\n match ip address prefix-list ONLYP\n!\n"
          + "route-map INBOUND permit 20\n";

  public static String bgp(int id, int asn) {
    return "router bgp " + asn + "\n bgp router-id " + id + ".0.0." + id + "\n";
  }

  public static String peer(String address, int asn, String policy) {
    String neighbor = " neighbor " + address;
    return neighbor
        + " remote-as "
        + asn
        + "\n"
        + (policy.isEmpty() ? "" : neighbor + " route-map " + policy + "\n");
  }

  public static SimulationSnapshot network(String... routers) throws IOException {
    return IosFixtures.numbered((name, body) -> "hostname " + name + "\n" + body + "!\n", routers);
  }

  public static SimulationSnapshot inbound(String policy) throws IOException {
    return network(
        link(0, "10.0.12.1", "")
            + policy
            + "!\n"
            + bgp(1, 101)
            + peer("10.0.12.2", 102, "INBOUND in"),
        link(0, "10.0.12.2", "") + ORIGIN + bgp(2, 102) + NET + peer("10.0.12.1", 101, ""));
  }

  public static SimulationSnapshot twoOrigins(String policy, String options) throws IOException {
    return network(
        link(0, "10.0.12.1", "")
            + link(1, "10.0.13.1", "")
            + policy
            + bgp(1, 101)
            + options
            + peer("10.0.12.2", 102, "INBOUND in")
            + peer("10.0.13.2", 102, "INBOUND in"),
        link(0, "10.0.12.2", "") + ORIGIN + bgp(2, 102) + NET + peer("10.0.12.1", 101, ""),
        link(0, "10.0.13.2", "")
            + ORIGIN.replace("192.0.2.1 ", "192.0.2.2 ")
            + bgp(3, 102)
            + NET
            + peer("10.0.13.1", 101, ""));
  }

  public static SimulationSnapshot shadowedPermit() throws IOException {
    return inbound(
        "ip prefix-list OLD seq 5 deny 192.0.2.0/24\n"
            + "ip prefix-list GOOD permit 192.0.2.0/24\n"
            + "route-map INBOUND permit 10\n match ip address prefix-list OLD\n");
  }

  // A real iBGP third-party next hop. Only r2 and r3 know the transit subnet at baseline.
  public static SimulationSnapshot passiveChain() throws IOException {
    String ospf = " ip ospf 1 area 0\n";
    return network(
        link(0, "10.0.12.1", ospf)
            + "router ospf 1\n router-id 1.1.1.1\n passive-interface GigabitEthernet0/0\n!\n"
            + bgp(1, 101)
            + peer("10.0.12.2", 101, ""),
        link(0, "10.0.12.2", ospf)
            + link(1, "10.0.23.1", ospf)
            + "router ospf 1\n router-id 2.2.2.2\n!\n"
            + bgp(2, 101)
            + peer("10.0.12.1", 101, "")
            + peer("10.0.23.2", 103, ""),
        link(0, "10.0.23.2", "") + ORIGIN + bgp(3, 103) + NET + peer("10.0.23.1", 101, ""));
  }

  // r2 advertises P with its OSPF loopback as the recursive BGP next hop.
  public static SimulationSnapshot passiveLoopbackChain() throws IOException {
    String ospf = " ip ospf 1 area 0\n";
    return network(
        link(0, "10.0.12.1", ospf)
            + "router ospf 1\n router-id 1.1.1.1\n passive-interface GigabitEthernet0/0\n!\n"
            + bgp(1, 101)
            + peer("10.0.12.2", 101, ""),
        link(0, "10.0.12.2", ospf)
            + link(1, "10.0.23.1", "")
            + "interface Loopback0\n ip address 198.51.100.2 255.255.255.255\n"
            + ospf
            + "!\n"
            + "router ospf 1\n router-id 2.2.2.2\n!\n"
            + "route-map HANDOFF permit 10\n set ip next-hop 198.51.100.2\n!\n"
            + bgp(2, 101)
            + peer("10.0.12.1", 101, "HANDOFF out")
            + peer("10.0.23.2", 103, ""),
        link(0, "10.0.23.2", "") + ORIGIN + bgp(3, 103) + NET + peer("10.0.23.1", 101, ""));
  }

  public static SimulationSnapshot twoImportedPrefixes() throws IOException {
    return network(
        link(0, "10.0.12.1", "")
            + BLOCK
            + " set local-preference 200\n!\n"
            + bgp(1, 101)
            + peer("10.0.12.2", 102, "INBOUND in"),
        link(0, "10.0.12.2", "")
            + ORIGIN
            + "interface Loopback1\n ip address 198.51.100.1 255.255.255.0\n!\n"
            + bgp(2, 102)
            + NET
            + " network 198.51.100.0 mask 255.255.255.0\n"
            + peer("10.0.12.1", 101, ""));
  }

  public static SimulationSnapshot colored(String list, String colors) throws IOException {
    return colored(list, colors, "");
  }

  public static SimulationSnapshot colored(String list, String colors, String prefixGuard)
      throws IOException {
    return network(
        link(0, "10.0.12.1", "")
            + "ip community-list "
            + list
            + "\n"
            + "ip prefix-list ONE permit 192.0.2.0/24\n"
            + "ip prefix-list TWO permit 198.51.100.0/24\n"
            + "route-map INBOUND deny 10\n"
            + prefixGuard
            + " match community COLOR\n!\n"
            + "route-map INBOUND permit 20\n!\n"
            + bgp(1, 101)
            + peer("10.0.12.2", 102, "INBOUND in"),
        link(0, "10.0.12.2", "")
            + link(1, "10.0.23.1", "")
            + "route-map DYE permit 10\n set community "
            + colors
            + "\n!\n"
            + bgp(2, 102)
            + peer("10.0.12.1", 101, "")
            + " neighbor 10.0.12.1 send-community\n"
            + peer("10.0.23.2", 103, "DYE in"),
        link(0, "10.0.23.2", "") + ORIGIN + bgp(3, 103) + NET + peer("10.0.23.1", 102, ""));
  }

  public static SimulationSnapshot singleExportDenyTopology() throws IOException {
    String r2 =
        "interface GigabitEthernet0/0\n ip address 10.0.12.2 255.255.255.252\n!\n"
            + "interface Loopback0\n ip address 192.0.2.1 255.255.255.0\n!\n"
            + "ip prefix-list PL_P1 permit 192.0.2.0/24\n"
            + "route-map OUT2 deny 10\n match ip address prefix-list PL_P1\n!\n"
            + "route-map OUT2 permit 20\n!\n"
            + "router bgp 200\n bgp router-id 2.2.2.2\n"
            + " network 192.0.2.0 mask 255.255.255.0\n"
            + " neighbor 10.0.12.1 remote-as 100\n neighbor 10.0.12.1 route-map OUT2 out\n!\n";
    return namedRouters("r1", EBGP_RECEIVER, "r2", r2);
  }

  public static SimulationSnapshot twoFaultCascadingTopology() throws IOException {
    String r3 =
        "interface GigabitEthernet0/0\n ip address 10.0.23.2 255.255.255.252\n!\n"
            + "interface Loopback0\n ip address 192.0.2.1 255.255.255.0\n!\n"
            + "ip prefix-list PL_P1 permit 192.0.2.0/24\n"
            + "route-map OUT3 deny 10\n match ip address prefix-list PL_P1\n!\n"
            + "route-map OUT3 permit 20\n!\n"
            + "router bgp 300\n bgp router-id 3.3.3.3\n"
            + " neighbor 10.0.23.1 remote-as 200\n neighbor 10.0.23.1 route-map OUT3 out\n!\n";
    return namedRouters("r1", EBGP_RECEIVER, "r2", EBGP_TRANSIT, "r3", r3);
  }

  /** r4 originates the prefix. A prepend at r2 breaks the ECMP tie at r1. */
  public static SimulationSnapshot ecmpDiamondWithPrepend() throws IOException {
    String r1 =
        "interface GigabitEthernet0/0\n ip address 10.0.12.1 255.255.255.252\n!\n"
            + "interface GigabitEthernet0/1\n ip address 10.0.13.1 255.255.255.252\n!\n"
            + "router bgp 100\n bgp router-id 1.1.1.1\n bgp bestpath as-path multipath-relax\n"
            + " neighbor 10.0.12.2 remote-as 200\n neighbor 10.0.13.2 remote-as 300\n"
            + " maximum-paths 2\n!\n";
    String r2 =
        "interface GigabitEthernet0/0\n ip address 10.0.12.2 255.255.255.252\n!\n"
            + "interface GigabitEthernet0/1\n ip address 10.0.24.1 255.255.255.252\n!\n"
            + "route-map OUT2 permit 10\n set as-path prepend 200 200\n!\n"
            + "router bgp 200\n bgp router-id 2.2.2.2\n"
            + " neighbor 10.0.12.1 remote-as 100\n neighbor 10.0.12.1 route-map OUT2 out\n"
            + " neighbor 10.0.24.2 remote-as 400\n!\n";
    String r3 =
        "interface GigabitEthernet0/0\n ip address 10.0.13.2 255.255.255.252\n!\n"
            + "interface GigabitEthernet0/1\n ip address 10.0.34.1 255.255.255.252\n!\n"
            + "route-map OUT3 permit 10\n!\n"
            + "router bgp 300\n bgp router-id 3.3.3.3\n"
            + " neighbor 10.0.13.1 remote-as 100\n neighbor 10.0.13.1 route-map OUT3 out\n"
            + " neighbor 10.0.34.2 remote-as 400\n!\n";
    String r4 =
        "interface GigabitEthernet0/0\n ip address 10.0.24.2 255.255.255.252\n!\n"
            + "interface GigabitEthernet0/1\n ip address 10.0.34.2 255.255.255.252\n!\n"
            + "interface Loopback0\n ip address 192.0.2.1 255.255.255.0\n!\n"
            + "router bgp 400\n bgp router-id 4.4.4.4\n"
            + " network 192.0.2.0 mask 255.255.255.0\n"
            + " neighbor 10.0.24.1 remote-as 200\n neighbor 10.0.34.1 remote-as 300\n!\n";

    return namedRouters("r1", r1, "r2", r2, "r3", r3, "r4", r4);
  }

  /** The missing r1-r3 session competes with an existing filtered path via r2. */
  public static SimulationSnapshot missingEbgpPeer() throws IOException {
    String r1 =
        "interface GigabitEthernet0/0\n ip address 10.0.12.1 255.255.255.252\n!\n"
            + "interface GigabitEthernet0/1\n ip address 10.0.13.1 255.255.255.252\n!\n"
            + "interface Loopback0\n ip address 192.0.2.1 255.255.255.0\n!\n"
            + "interface Loopback1\n ip address 198.51.100.1 255.255.255.0\n!\n"
            + "ip prefix-list PL_P1 permit 192.0.2.0/24\n"
            + "ip prefix-list PL_P2 permit 198.51.100.0/24\n"
            + "route-map ONLY_P1 permit 10\n match ip address prefix-list PL_P1\n!\n"
            + "route-map ONLY_P2 permit 10\n match ip address prefix-list PL_P2\n!\n"
            + "router bgp 100\n bgp router-id 1.1.1.1\n"
            + " network 192.0.2.0 mask 255.255.255.0\n"
            + " network 198.51.100.0 mask 255.255.255.0\n"
            + " neighbor 10.0.12.2 remote-as 200\n neighbor 10.0.12.2 route-map ONLY_P2 out\n!\n";
    String r3 =
        "interface GigabitEthernet0/0\n ip address 10.0.23.2 255.255.255.252\n!\n"
            + "interface GigabitEthernet0/1\n ip address 10.0.13.2 255.255.255.252\n!\n"
            + "router bgp 300\n bgp router-id 3.3.3.3\n neighbor 10.0.23.1 remote-as 200\n!\n";

    return namedRouters("r1", r1, "r2", EBGP_TRANSIT, "r3", r3);
  }

  private BgpFixtures() {}
}
