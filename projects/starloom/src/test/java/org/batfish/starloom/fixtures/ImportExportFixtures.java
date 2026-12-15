package org.batfish.starloom.fixtures;

import org.batfish.datamodel.Prefix;

/** Two BGP peers with independently configurable import and export policies. */
public final class ImportExportFixtures {
  public static final Prefix P = Prefix.parse("203.0.113.0/24");

  public static String r1Base(String importRmBody) {
    return "hostname r1\n"
        + "interface GigabitEthernet0/0\n"
        + " ip address 10.0.12.1 255.255.255.252\n"
        + "!\n"
        + importRmBody
        + "router bgp 65001\n"
        + " neighbor 10.0.12.2 remote-as 65002\n"
        + " address-family ipv4\n"
        + "  neighbor 10.0.12.2 activate\n"
        + "  neighbor 10.0.12.2 route-map IN_R2 in\n"
        + " exit-address-family\n"
        + "!\n";
  }

  public static String r2Origin(boolean blockExport) {
    String exportRm =
        blockExport
            ? "ip prefix-list PL_P seq 10 permit 203.0.113.0/24\n"
                + "route-map OUT_R1 deny 10\n"
                + " match ip address prefix-list PL_P\n"
                + "!\n"
                + "route-map OUT_R1 permit 20\n"
                + "!\n"
            : "";
    String attach = blockExport ? "  neighbor 10.0.12.1 route-map OUT_R1 out\n" : "";
    return "hostname r2\n"
        + "interface Loopback0\n"
        + " ip address 203.0.113.1 255.255.255.0\n"
        + "!\n"
        + "interface Loopback1\n"
        + " ip address 198.51.100.1 255.255.255.0\n"
        + "!\n"
        + "interface GigabitEthernet0/0\n"
        + " ip address 10.0.12.2 255.255.255.252\n"
        + "!\n"
        + exportRm
        + "router bgp 65002\n"
        + " neighbor 10.0.12.1 remote-as 65001\n"
        + " address-family ipv4\n"
        + "  network 203.0.113.0 mask 255.255.255.0\n"
        + "  network 198.51.100.0 mask 255.255.255.0\n"
        + "  neighbor 10.0.12.1 activate\n"
        + attach
        + " exit-address-family\n"
        + "!\n";
  }

  private ImportExportFixtures() {}
}
