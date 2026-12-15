package org.batfish.starloom.sym;

import static org.batfish.starloom.fixtures.BgpFixtures.P;
import static org.batfish.starloom.fixtures.BgpFixtures.Q;
import static org.batfish.starloom.fixtures.BgpFixtures.VRF;
import static org.batfish.starloom.fixtures.IosFixtures.simulateConfigs;
import static org.batfish.starloom.fixtures.RouteGoals.intent;
import static org.junit.Assert.assertNotNull;
import static org.junit.Assert.assertTrue;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableMap;
import java.io.IOException;
import java.util.ArrayList;
import java.util.List;
import org.batfish.datamodel.AsPath;
import org.batfish.datamodel.Bgpv4Route;
import org.batfish.datamodel.ConcreteInterfaceAddress;
import org.batfish.datamodel.Ip;
import org.batfish.datamodel.OriginType;
import org.batfish.datamodel.Prefix;
import org.batfish.starloom.model.NetworkIntent;
import org.batfish.starloom.model.PrefixTarget;
import org.batfish.starloom.model.ReactiveMessage.Option;
import org.batfish.starloom.model.SpecPredicate;
import org.batfish.starloom.model.SpecPredicate.SourceLabel;
import org.batfish.starloom.model.StarLoomEdit;
import org.batfish.starloom.model.StarLoomEdit.Kind;
import org.batfish.starloom.model.SymbolicConstraint;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintOp;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintValue;
import org.batfish.starloom.model.SymbolicConstraint.ObservationPoint;
import org.batfish.starloom.model.SymbolicConstraint.RouteField;
import org.batfish.starloom.sim.BatfishSimulationAdapter.SimulationSnapshot;
import org.batfish.starloom.sim.PolicySliceInspector;
import org.batfish.starloom.sym.SelectiveSymbolicSimulator.SymbolicSimulationResult;

/** Mutable IOS builders and fresh symbolic runs over read-only rendered baselines. */
final class SymbolicFixtures {

  static final String OSPF = "ip ospf 1 area 0";

  /** Directly addressed IOS peers. Interface Ethernet0/N connects to rN. */
  static final class Router {
    final int id;
    final long asn;
    final List<String> config = new ArrayList<>();
    final List<String> bgp = new ArrayList<>();

    Router(int id, long asn) {
      this.id = id;
      this.asn = asn;
    }

    Router lines(String... lines) {
      config.addAll(ImmutableList.copyOf(lines));
      config.add("!");
      return this;
    }

    Router iface(String name, String address, String... options) {
      ConcreteInterfaceAddress addr = ConcreteInterfaceAddress.parse(address);
      config.add("interface " + name);
      config.add(
          " ip address "
              + addr.getIp()
              + " "
              + Ip.numSubnetBitsToSubnetMask(addr.getNetworkBits()));
      for (String option : options) {
        config.add(" " + option);
      }
      config.add("!");
      return this;
    }

    Router link(int other, String... options) {
      return iface("Ethernet0/" + other, linkIp(id, other) + "/30", options);
    }

    Router originate(Prefix prefix, int loopback) {
      Ip local = Ip.create(prefix.getStartIp().asLong() + (prefix.getPrefixLength() == 32 ? 0 : 1));
      iface("Loopback" + loopback, local + "/" + prefix.getPrefixLength());
      bgp.add(
          " network "
              + prefix.getStartIp()
              + " mask "
              + Ip.numSubnetBitsToSubnetMask(prefix.getPrefixLength()));
      return this;
    }

    Router peer(int other, long remoteAs, String... options) {
      String neighbor = " neighbor " + linkIp(other, id) + " ";
      bgp.add(neighbor + "remote-as " + remoteAs);
      for (String option : options) {
        bgp.add(neighbor + option);
      }
      return this;
    }

    Router ospf(String... commands) {
      config.add("router ospf 1");
      config.add(" router-id " + routerId(id));
      return lines(commands);
    }

    Router isis() {
      return lines(
          "router isis CORE", " net 49.0001.0000.0000.000" + id + ".00", " is-type level-2-only");
    }

    String render() {
      List<String> lines = new ArrayList<>();
      lines.add("hostname r" + id);
      lines.addAll(config);
      if (asn != 0) {
        lines.add("router bgp " + asn);
        lines.add(" bgp router-id " + routerId(id));
        lines.addAll(bgp);
        lines.add("!");
      }
      return String.join("\n", lines) + "\n";
    }
  }

  static Ip routerId(int id) {
    return Ip.parse("10.255.0." + id);
  }

  static Ip linkIp(int owner, int other) {
    return Ip.parse(
        "10."
            + Math.min(owner, other)
            + "."
            + Math.max(owner, other)
            + (owner < other ? ".1" : ".2"));
  }

  static SimulationSnapshot snapshot(Router... routers) throws IOException {
    ImmutableMap.Builder<String, String> configs = ImmutableMap.builder();
    for (Router router : routers) {
      configs.put("r" + router.id, router.render());
    }
    return simulateConfigs(configs.build());
  }

  static Router origin(String... peerOptions) {
    return new Router(1, 65001).link(2).originate(P, 0).originate(Q, 1).peer(2, 65002, peerOptions);
  }

  static Router receiver(String... peerOptions) {
    return new Router(2, 65002).link(1).peer(1, 65001, peerOptions);
  }

  static SymbolicRepairPlan.Builder scope(Prefix... prefixes) {
    return SymbolicRepairPlan.builder().addTargetPrefixes(ImmutableList.copyOf(prefixes));
  }

  static SymbolicSimulationResult run(
      SimulationSnapshot base, SymbolicRepairPlan plan, NetworkIntent... goals) {
    List<NetworkIntent> requested = ImmutableList.copyOf(goals);
    return SelectiveSymbolicSimulator.simulate(
        base, new PolicySliceInspector(base), plan, requested, requested);
  }

  static SymbolicConstraint present(String dev, String vrf, Prefix p, boolean value) {
    return new SymbolicConstraint(
        ObservationPoint.bestRoute(vrf, dev, PrefixTarget.of(p), RouteField.PRESENT),
        ConstraintOp.EQ,
        ConstraintValue.ofBool(value));
  }

  static NetworkIntent reach(String dev, Prefix p) {
    return intent(
        new SymbolicConstraint(
            ObservationPoint.forwarding(VRF, dev, PrefixTarget.of(p), RouteField.PRESENT),
            ConstraintOp.EQ,
            ConstraintValue.ofBool(true)));
  }

  static SymbolicRouteState best(SymbolicSimulationResult result, String dev, Prefix p) {
    String key = SymbolicRepairPlan.nodeKey(dev, VRF, p);
    SymbolicRouteState route = result.getConvergedRoutes().get(key);
    assertNotNull(
        "Expected installed route at " + key + ", conflicts " + result.getConflicts(), route);
    return route;
  }

  static SymbolicRouteState edge(SymbolicSimulationResult result, int from, int to, Prefix p) {
    String key = SymbolicRepairPlan.edgeKey(VRF, "r" + from, "r" + to, p);
    SymbolicRouteState route = result.getEdgeRoutes().get(key);
    assertNotNull("Missing session observation " + key, route);
    return route;
  }

  static SymbolicRouteState received(SymbolicSimulationResult result, int from, int to, Prefix p) {
    SymbolicRouteState route = edge(result, from, to, p);
    assertTrue(
        "Expected advertisement r" + from + " -> r" + to + " for " + p,
        route.isReachableCandidate());
    return route;
  }

  static StarLoomEdit edit(Kind kind, String owner, String object, String... params) {
    ImmutableMap.Builder<String, String> map = ImmutableMap.builder();
    for (int i = 0; i < params.length; i += 2) {
      map.put(params[i], params[i + 1]);
    }
    return new StarLoomEdit(kind, owner, object, map.build(), kind.name());
  }

  static SymbolicRepairPlan edits(
      SimulationSnapshot base, List<StarLoomEdit> changes, NetworkIntent... goals) {
    Option option =
        new Option(
            "audit",
            ImmutableList.of(),
            ImmutableList.of(),
            changes,
            ImmutableList.of(),
            ImmutableList.of(),
            ImmutableList.of());
    return SymbolicRepairPlan.fromReactivePlan(
        base,
        new PolicySliceInspector(base),
        ImmutableList.copyOf(goals),
        ImmutableList.of(option),
        ImmutableList.of());
  }

  static Bgpv4Route probe(AsPath path) {
    return Bgpv4Route.testBuilder()
        .setNetwork(P)
        .setReceivedFromIp(Ip.ZERO)
        .setOriginType(OriginType.IGP)
        .setAsPath(path)
        .build();
  }

  static NetworkIntent reach(String dev, String vrf, Prefix p) {
    return NetworkIntent.fromSpecPredicate(
        new SpecPredicate(
            SpecPredicate.Type.REACHABILITY, dev, p, null, null, SourceLabel.BROKEN_REMOVED),
        vrf);
  }

  static NetworkIntent isolate(String dev, String vrf, Prefix p) {
    return NetworkIntent.fromSpecPredicate(
        new SpecPredicate(SpecPredicate.Type.ISOLATION, dev, p, null, null, SourceLabel.INTACT),
        vrf);
  }

  private SymbolicFixtures() {}
}
