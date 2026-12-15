package org.batfish.starloom.sym;

import static org.batfish.starloom.fixtures.BgpFixtures.P;
import static org.batfish.starloom.fixtures.BgpFixtures.Q;
import static org.batfish.starloom.fixtures.IosFixtures.simulateConfigs;
import static org.batfish.starloom.sym.SymbolicFixtures.Router;
import static org.batfish.starloom.sym.SymbolicFixtures.best;
import static org.batfish.starloom.sym.SymbolicFixtures.edit;
import static org.batfish.starloom.sym.SymbolicFixtures.edits;
import static org.batfish.starloom.sym.SymbolicFixtures.origin;
import static org.batfish.starloom.sym.SymbolicFixtures.reach;
import static org.batfish.starloom.sym.SymbolicFixtures.receiver;
import static org.batfish.starloom.sym.SymbolicFixtures.run;
import static org.batfish.starloom.sym.SymbolicFixtures.scope;
import static org.batfish.starloom.sym.SymbolicFixtures.snapshot;
import static org.junit.Assert.assertEquals;
import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertTrue;

import com.google.common.collect.ImmutableList;
import java.io.IOException;
import java.util.ArrayList;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.SortedMap;
import org.batfish.datamodel.Configuration;
import org.batfish.datamodel.Flow;
import org.batfish.datamodel.Interface;
import org.batfish.datamodel.Ip;
import org.batfish.datamodel.IpAccessList;
import org.batfish.datamodel.IpProtocol;
import org.batfish.datamodel.LineAction;
import org.batfish.datamodel.RoutingProtocol;
import org.batfish.starloom.edit.BatfishConfigEditor;
import org.batfish.starloom.model.NetworkIntent;
import org.batfish.starloom.model.StarLoomEdit;
import org.batfish.starloom.model.StarLoomEdit.Kind;
import org.batfish.starloom.sim.BatfishSimulationAdapter.SimulationSnapshot;
import org.batfish.starloom.sim.PolicySliceInspector;
import org.batfish.starloom.sym.SelectiveSymbolicSimulator.SymbolicSimulationResult;
import org.batfish.starloom.sym.SymbolicRepairPlan.SymbolicAclLineEdit;
import org.batfish.starloom.sym.SymbolicRepairPlan.SymbolicFlowSpec;
import org.junit.Test;

/** Packet match boundaries, ordered ACL edits and interface bindings. */
public final class SymbolicAclTest {
  private static final Ip SRC = Ip.parse("203.0.113.9");

  private static Flow packet(IpProtocol protocol, Integer srcPort, Integer dstPort) {
    Flow.Builder builder =
        Flow.builder()
            .setIngressNode("r2")
            .setSrcIp(SRC)
            .setDstIp(Ip.parse("192.0.2.1"))
            .setIpProtocol(protocol)
            .setSrcPort(srcPort)
            .setDstPort(dstPort);
    if (protocol == IpProtocol.ICMP) {
      builder.setIcmpType(8).setIcmpCode(0);
    }
    return builder.build();
  }

  private static boolean permits(Configuration config, String ifaceName, boolean ingress, Flow f) {
    Interface iface = config.getAllInterfaces().get(ifaceName);
    IpAccessList acl = ingress ? iface.getIncomingFilter() : iface.getOutgoingFilter();
    return acl == null
        || acl.filter(f, ifaceName, config.getIpAccessLists(), config.getIpSpaces()).getAction()
            == LineAction.PERMIT;
  }

  // The reactive entry point translates the edits but has no packet argument. Replay its exact
  // bindings and ordered line edits in the builder that accepts a per-prefix flow.
  private static void copyFilter(
      SymbolicRepairPlan changes,
      SymbolicRepairPlan.Builder probe,
      String owner,
      String iface,
      String direction,
      String acl) {
    if (changes.hasIfaceAclBinding(owner, iface, direction)) {
      probe.putIfaceAclBinding(
          owner, iface, direction, changes.getIfaceAclBinding(owner, iface, direction));
    }
    for (SymbolicAclLineEdit line : changes.getAclLineEdits(owner, acl)) {
      probe.addAclLineEdit(PolicySliceInspector.configKey(owner, "acl", acl), line);
    }
  }

  @Test
  public void udpTcpPortBoundariesAndSequentialAclEdits() throws IOException {
    Router r1 = origin();
    Router r2 =
        receiver()
            .lines(
                "ip access-list extended OUT",
                " deny tcp any 192.0.2.0 0.0.0.255 eq 443",
                " permit tcp any 192.0.2.0 0.0.0.255 eq 8443",
                " deny ip any 192.0.2.0 0.0.0.255",
                " permit ip any any");
    SimulationSnapshot base = snapshot(r1, r2);
    List<StarLoomEdit> changes =
        ImmutableList.of(
            edit(Kind.CREATE_ACL, "r1", "IN"),
            edit(
                Kind.ATTACH_INTERFACE_ACL, "r1", "Ethernet0/2", "direction", "in", "aclName", "IN"),
            edit(
                Kind.ATTACH_INTERFACE_ACL,
                "r2",
                "Ethernet0/1",
                "direction",
                "out",
                "aclName",
                "OUT"),
            edit(
                Kind.ADD_ACL_LINE,
                "r1",
                "IN",
                "action",
                "PERMIT",
                "ipProtocol",
                "UDP",
                "srcPrefix",
                "203.0.113.0/24",
                "dstPrefix",
                P.toString(),
                "srcPort",
                "40000-40002",
                "dstPort",
                "53,1000-1002"),
            edit(
                Kind.ADD_ACL_LINE,
                "r1",
                "IN",
                "action",
                "PERMIT",
                "ipProtocol",
                "TCP",
                "srcPort",
                "40000-40002",
                "dstPort",
                "443,8443"),
            edit(
                Kind.ADD_ACL_LINE,
                "r2",
                "OUT",
                "index",
                "0",
                "action",
                "PERMIT",
                "ipProtocol",
                "17",
                "dstPort",
                "53,1000-1002"),
            edit(Kind.DELETE_ACL_LINE, "r2", "OUT", "index", "2"),
            edit(Kind.FLIP_ACL_LINE, "r2", "OUT", "index", "1"));
    NetworkIntent goal = reach("r2", P);
    SymbolicRepairPlan translated = edits(base, changes, goal);
    SortedMap<String, Configuration> real =
        BatfishConfigEditor.applyEdits(base.getConfigurations(), base.getLayer3Topology(), changes);
    SymbolicRepairPlan.Builder plan =
        scope(P).addLocalizedTargets(translated.getLocalizedTargets());
    copyFilter(translated, plan, "r1", "Ethernet0/2", "in", "IN");
    copyFilter(translated, plan, "r2", "Ethernet0/1", "out", "OUT");
    List<Boolean> oracle = new ArrayList<>();
    List<Boolean> observed = new ArrayList<>();
    for (Flow flow :
        ImmutableList.of(
            packet(IpProtocol.UDP, 40000, 53),
            packet(IpProtocol.UDP, 40002, 1002),
            packet(IpProtocol.UDP, 40003, 1002),
            packet(IpProtocol.UDP, 40001, 999),
            packet(IpProtocol.TCP, 40001, 443),
            packet(IpProtocol.TCP, 40001, 8443),
            packet(IpProtocol.TCP, 40001, 53))) {
      oracle.add(
          permits(real.get("r2"), "Ethernet0/1", false, flow)
              && permits(real.get("r1"), "Ethernet0/2", true, flow));
      plan.putFlowSpec(
          P, new SymbolicFlowSpec(SRC, flow.getIpProtocol(), flow.getSrcPort(), flow.getDstPort()));
      SymbolicSimulationResult result = run(base, plan.build(), goal);
      assertEquals(RoutingProtocol.BGP, best(result, "r2", P).getProtocol());
      observed.add(result.getSatisfiedViolatedIntents().contains(goal));
    }
    assertEquals(ImmutableList.of(true, true, false, false, true, false, false), oracle);
    assertEquals(oracle, observed);
    assertFalse(base.getConfigurations().get("r1").getIpAccessLists().containsKey("IN"));
  }

  @Test
  public void explicitAclBindingsDoNotFreeTheOppositeDirection() throws IOException {
    Router r1 = new Router(1, 65001).originate(P, 0).link(2).peer(2, 65002);
    Router r2 =
        new Router(2, 65002)
            .originate(Q, 0)
            .link(1, "ip access-group BLOCK in", "ip access-group BLOCK out")
            .peer(1, 65001);
    for (String name : ImmutableList.of("BLOCK", "OTHER")) {
      r2.lines(
          "ip access-list extended " + name,
          " deny ip any 192.0.2.0 0.0.0.255",
          " deny ip any 198.51.100.0 0.0.0.255",
          " permit ip any any");
    }
    SimulationSnapshot base = snapshot(r1, r2);
    NetworkIntent out = reach("r2", P);
    NetworkIntent in = reach("r1", Q);
    SymbolicRepairPlan.Builder coarse = scope(P).addLocalizedTarget("r2|acl|BLOCK");
    assertTrue(run(base, coarse.build(), out).isFeasible());
    coarse.addAclLineEdit(
        "r2|acl|BLOCK",
        new SymbolicAclLineEdit(
            SymbolicAclLineEdit.Op.ADD,
            null,
            LineAction.PERMIT,
            null,
            null,
            null,
            null,
            null,
            "after-deny"));
    assertFalse(run(base, coarse.build(), out).isFeasible());

    List<Boolean> expected = new ArrayList<>();
    List<Boolean> observed = new ArrayList<>();
    for (StarLoomEdit e :
        ImmutableList.of(
            edit(
                Kind.ATTACH_INTERFACE_ACL,
                "r2",
                "Ethernet0/1",
                "direction",
                "out",
                "aclName",
                "OTHER"),
            edit(Kind.DETACH_INTERFACE_ACL, "r2", "Ethernet0/1", "direction", "out"))) {
      List<StarLoomEdit> change = ImmutableList.of(e);
      Configuration applied =
          BatfishConfigEditor.applyEdits(base.getConfigurations(), base.getLayer3Topology(), change)
              .get("r2");
      Flow p = packet(IpProtocol.UDP, 40000, 53);
      expected.add(permits(applied, "Ethernet0/1", false, p));
      expected.add(
          permits(
              applied,
              "Ethernet0/1",
              true,
              p.toBuilder().setDstIp(Ip.parse("198.51.100.1")).build()));
      SymbolicSimulationResult result = run(base, edits(base, change, out, in), out, in);
      observed.add(result.getSatisfiedViolatedIntents().contains(out));
      observed.add(result.getSatisfiedViolatedIntents().contains(in));
    }
    assertEquals(ImmutableList.of(false, false, true, false), expected);
    assertEquals("attach out / retain in, detach out / retain in", expected, observed);
  }

  @Test
  public void protocolOnlyIcmpPermitAcceptsEcho() throws IOException {
    Router sink =
        new Router(2, 65002)
            .link(1, "ip access-group OUT out")
            .peer(1, 65001)
            .lines(
                "ip access-list extended OUT",
                " deny ip any 192.0.2.0 0.0.0.255",
                " permit ip any any");
    SimulationSnapshot base = snapshot(origin(), sink);
    NetworkIntent goal = reach("r2", P);
    List<StarLoomEdit> changes =
        ImmutableList.of(
            edit(
                Kind.ADD_ACL_LINE,
                "r2",
                "OUT",
                "index",
                "0",
                "action",
                "PERMIT",
                "ipProtocol",
                "ICMP",
                "dstPrefix",
                P.toString()));
    Configuration concrete =
        BatfishConfigEditor.applyEdits(base.getConfigurations(), base.getLayer3Topology(), changes)
            .get("r2");
    assertTrue(permits(concrete, "Ethernet0/1", false, packet(IpProtocol.ICMP, null, null)));
    SymbolicRepairPlan.Builder audit =
        scope(P).putFlowSpec(P, new SymbolicFlowSpec(SRC, IpProtocol.ICMP, null, null));
    copyFilter(edits(base, changes, goal), audit, "r2", "Ethernet0/1", "out", "OUT");
    assertTrue(run(base, audit.build(), goal).isFeasible());
  }

  /**
   * Fine-grained line-level L3/L4 ACL overlay ({@code FLIP_ACL_LINE} and {@code ADD_ACL_LINE} with
   * srcPrefix, dstPrefix, TCP protocol, and dstPort): verifies flipping line 0 unblocks HTTPS (443)
   * to {@code P} without falsely unblocking {@code Q} (still caught by line 2 {@code DENY any}),
   * and inserting a port-specific line unblocks port 8443 while keeping port 22 denied.
   */
  @Test
  public void testFineGrainedLineLevelL4AclOverlay() throws IOException {
    Map<String, String> cfgs = new LinkedHashMap<>();
    cfgs.put(
        "r1",
        "hostname r1\n"
            + "interface Ethernet0/0\n ip address 10.0.12.1 255.255.255.252\n"
            + " ip access-group EDGE_OUT out\n!\n"
            + "ip access-list extended EDGE_OUT\n"
            + " deny tcp 10.1.0.0 0.0.0.255 192.0.2.0 0.0.0.255 eq 443\n"
            + " permit tcp 10.1.0.0 0.0.0.255 192.0.2.0 0.0.0.255 eq 80\n"
            + " deny ip 10.1.0.0 0.0.0.255 any\n"
            + " permit ip any any\n!\n"
            + "router bgp 65001\n bgp router-id 1.1.1.1\n"
            + " neighbor 10.0.12.2 remote-as 65002\n!\n");
    cfgs.put(
        "r2",
        "hostname r2\n"
            + "interface Loopback0\n ip address 192.0.2.1 255.255.255.0\n!\n"
            + "interface Loopback1\n ip address 198.51.100.1 255.255.255.0\n!\n"
            + "interface Ethernet0/0\n ip address 10.0.12.2 255.255.255.252\n!\n"
            + "router bgp 65002\n bgp router-id 2.2.2.2\n"
            + " network 192.0.2.0 mask 255.255.255.0\n"
            + " network 198.51.100.0 mask 255.255.255.0\n"
            + " neighbor 10.0.12.1 remote-as 65001\n!\n");

    SimulationSnapshot base = simulateConfigs(cfgs);
    PolicySliceInspector insp = new PolicySliceInspector(base);
    NetworkIntent r1ReachP = reach("r1", "default", P);
    NetworkIntent r1ReachQ = reach("r1", "default", Q);

    // 1. Flip line 0 (deny tcp ... 192.0.2.0/24 eq 443 -> permit): HTTPS 443 to P succeeds, while
    // HTTPS 443 to Q still hits line 2 (deny ip any any) and fails!
    SymbolicRepairPlan flipPlan =
        SymbolicRepairPlan.builder()
            .addTargetPrefix(P)
            .addTargetPrefix(Q)
            .addLocalizedTarget("r1|acl|EDGE_OUT")
            .addAclLineEdit(
                "r1|acl|EDGE_OUT",
                new SymbolicRepairPlan.SymbolicAclLineEdit(
                    SymbolicRepairPlan.SymbolicAclLineEdit.Op.FLIP,
                    0,
                    null,
                    null,
                    null,
                    null,
                    null,
                    null,
                    null))
            .putFlowSpec(P, new SymbolicFlowSpec(Ip.parse("10.1.0.5"), IpProtocol.TCP, 50000, 443))
            .putFlowSpec(Q, new SymbolicFlowSpec(Ip.parse("10.1.0.5"), IpProtocol.TCP, 50000, 443))
            .build();

    SymbolicSimulationResult flipRes =
        SelectiveSymbolicSimulator.simulate(
            base,
            insp,
            flipPlan,
            ImmutableList.of(r1ReachP, r1ReachQ),
            ImmutableList.of(r1ReachP, r1ReachQ));

    assertEquals(ImmutableList.of(r1ReachP), flipRes.getSatisfiedViolatedIntents());
    assertEquals(ImmutableList.of(r1ReachQ), flipRes.getUnsatisfiedViolatedIntents());

    // 2. Insert port-specific permit line (index 0: permit tcp 10.1.0.0/24 -> Q dstPort 8443):
    // port 8443 passes while port 22 remains blocked!
    SymbolicRepairPlan.Builder addLineBase =
        SymbolicRepairPlan.builder()
            .addTargetPrefix(Q)
            .addLocalizedTarget("r1|acl|EDGE_OUT")
            .addAclLineEdit(
                "r1|acl|EDGE_OUT",
                new SymbolicRepairPlan.SymbolicAclLineEdit(
                    SymbolicRepairPlan.SymbolicAclLineEdit.Op.ADD,
                    0,
                    org.batfish.datamodel.LineAction.PERMIT,
                    "10.1.0.0/24",
                    Q.toString(),
                    "TCP",
                    null,
                    "8443",
                    "allow_q_8443"));

    SymbolicSimulationResult res8443 =
        SelectiveSymbolicSimulator.simulate(
            base,
            insp,
            addLineBase
                .putFlowSpec(
                    Q, new SymbolicFlowSpec(Ip.parse("10.1.0.5"), IpProtocol.TCP, 50000, 8443))
                .build(),
            ImmutableList.of(r1ReachQ),
            ImmutableList.of(r1ReachQ));
    assertTrue("Port 8443 should be permitted: " + res8443.getConflicts(), res8443.isFeasible());

    SymbolicSimulationResult res22 =
        SelectiveSymbolicSimulator.simulate(
            base,
            insp,
            addLineBase
                .putFlowSpec(
                    Q, new SymbolicFlowSpec(Ip.parse("10.1.0.5"), IpProtocol.TCP, 50000, 22))
                .build(),
            ImmutableList.of(r1ReachQ),
            ImmutableList.of(r1ReachQ));
    assertFalse("Port 22 must remain denied", res22.isFeasible());
  }
}
