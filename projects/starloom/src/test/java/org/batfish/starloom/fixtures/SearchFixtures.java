package org.batfish.starloom.fixtures;

import static org.batfish.starloom.fixtures.IosFixtures.communityPeer;
import static org.batfish.starloom.fixtures.IosFixtures.link;
import static org.batfish.starloom.fixtures.IosFixtures.routers;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableMap;
import java.io.IOException;
import java.util.ArrayList;
import java.util.Collection;
import java.util.List;
import org.batfish.datamodel.Configuration;
import org.batfish.datamodel.Prefix;
import org.batfish.datamodel.bgp.community.StandardCommunity;
import org.batfish.starloom.model.NetworkIntent;
import org.batfish.starloom.model.PrefixTarget;
import org.batfish.starloom.model.ReactiveMessage.Option;
import org.batfish.starloom.model.SpecPredicate;
import org.batfish.starloom.model.StarLoomEdit;
import org.batfish.starloom.model.StarLoomEdit.Kind;
import org.batfish.starloom.model.SymbolicConstraint;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintOp;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintValue;
import org.batfish.starloom.model.SymbolicConstraint.ObservationPoint;
import org.batfish.starloom.model.SymbolicConstraint.RouteField;
import org.batfish.starloom.reactive.ContractSynthesizer;
import org.batfish.starloom.reactive.ContractSynthesizer.DerivationStep;
import org.batfish.starloom.reactive.ContractSynthesizer.SynthesisResult;
import org.batfish.starloom.reactive.ReactiveRepairContributor;
import org.batfish.starloom.reactive.StarLoomEngine;
import org.batfish.starloom.reactive.StarLoomEngine.EngineConfig;
import org.batfish.starloom.reactive.StarLoomEngine.StarLoomResult;
import org.batfish.starloom.sim.BatfishSimulationAdapter.SimulationSnapshot;
import org.batfish.starloom.sim.PolicySliceInspector;

/** Engine inputs, policy chains and contract synthesis for end-to-end checks. */
public final class SearchFixtures {
  public static final String DEFAULT = Configuration.DEFAULT_VRF_NAME;
  public static final String BLUE = "BLUE";
  public static final Prefix P = Prefix.parse("192.0.2.0/24");
  public static final Prefix Q = Prefix.parse("198.51.100.0/24");
  public static final Prefix T = Prefix.parse("203.0.113.0/24");
  public static final Prefix U = Prefix.parse("10.99.0.0/24");
  public static final String ORIGIN =
      "interface Loopback0\n ip address 192.0.2.1 255.255.255.0\n!\n"
          + "interface Loopback1\n ip address 198.51.100.1 255.255.255.0\n!\n";
  public static final String NETWORKS =
      " network 192.0.2.0 mask 255.255.255.0\n network 198.51.100.0 mask 255.255.255.0\n";
  private static final String TAGS = "route-map TAG permit 10\n set community 3:10 3:20\n!\n";
  private static final String MATCH = "route-map MATCH permit 10\n match community REQUIRED\n!\n";
  private static final String OUT = " neighbor 10.0.12.1 route-map FILTER out\n";

  public static String bgp(int asn) {
    return "router bgp " + asn + "\n bgp router-id " + asn + ".0.0.1\n";
  }

  public static SymbolicConstraint present(
      String device, String vrf, Prefix prefix, boolean value) {
    return new SymbolicConstraint(
        ObservationPoint.bestRoute(vrf, device, PrefixTarget.of(prefix), RouteField.PRESENT),
        ConstraintOp.EQ,
        ConstraintValue.ofBool(value));
  }

  public static SymbolicConstraint present(String device, Prefix prefix) {
    return present(device, DEFAULT, prefix, true);
  }

  public static NetworkIntent intent(SymbolicConstraint goal) {
    ObservationPoint lhs = goal.getLhs();
    return NetworkIntent.ofConstraints(
        goal.canonicalKey(),
        "route",
        lhs.getDevice(),
        lhs.getVrf(),
        lhs.getTarget(),
        ImmutableList.of(goal));
  }

  public static NetworkIntent spec(SpecPredicate.Type type, String device, Prefix prefix) {
    return NetworkIntent.fromSpecPredicate(
        new SpecPredicate(type, device, prefix, null, null, SpecPredicate.SourceLabel.INTACT));
  }

  public static Option option(
      Collection<SymbolicConstraint> assume,
      SymbolicConstraint goal,
      List<StarLoomEdit> edits,
      Collection<String> written) {
    return new Option(
        "trial",
        assume,
        ImmutableList.of(goal),
        edits,
        ImmutableList.of(),
        written,
        ImmutableList.of());
  }

  public static StarLoomEdit route(String device, String vrf, Prefix p, int cost, int admin) {
    return new StarLoomEdit(
        Kind.ADD_STATIC_ROUTE,
        device,
        vrf,
        cost,
        ImmutableMap.of(
            "vrf",
            vrf,
            "prefix",
            p.toString(),
            "discard",
            "true",
            "admin",
            Integer.toString(admin)),
        "install static route");
  }

  public static StarLoomEdit route(Prefix p, int cost) {
    return route("r1", DEFAULT, p, cost, 1);
  }

  /**
   * The fixture supplies options. Production code dispatches, merges, applies and verifies them.
   */
  public interface Contributor extends ReactiveRepairContributor {
    @Override
    default String getName() {
      return "fixture";
    }
  }

  public static EngineConfig.Builder config(Contributor contributor) {
    return EngineConfig.builder().setContributors(ImmutableList.of(contributor));
  }

  public static StarLoomResult solve(
      SimulationSnapshot snap, EngineConfig.Builder builder, NetworkIntent... intents)
      throws IOException {
    return StarLoomEngine.solveIntents(snap, ImmutableList.copyOf(intents), builder.build());
  }

  public static SymbolicConstraint present(String device, Prefix p, boolean value) {
    return present(device, DEFAULT, p, value);
  }

  public static SynthesisResult synth(
      SimulationSnapshot snap,
      NetworkIntent goal,
      List<StarLoomEdit> edits,
      Option trace,
      NetworkIntent... intact) {
    List<NetworkIntent> all = new ArrayList<>();
    all.add(goal);
    all.addAll(ImmutableList.copyOf(intact));
    return ContractSynthesizer.synthesize(
        snap,
        new PolicySliceInspector(snap),
        all,
        ImmutableList.of(goal),
        edits,
        ImmutableList.of(new DerivationStep(1, goal.getDevice(), goal.getVrf(), trace)));
  }

  private static String addressFamily(String body, String vrf, int asn) {
    if (DEFAULT.equals(vrf)) {
      return body;
    }
    String process = bgp(asn);
    return "ip vrf "
        + vrf
        + "\n rd 10:1\n!\n"
        + body.replace(" ip address ", " ip vrf forwarding " + vrf + "\n ip address ")
            .replace(
                process,
                process
                    + " address-family ipv4 vrf "
                    + vrf
                    + "\n"
                    + " bgp router-id "
                    + asn
                    + ".0.0.1\n")
        + " exit-address-family\n";
  }

  public static SimulationSnapshot communityChain(
      String vrf, boolean onImport, String list, String transitPolicy) throws IOException {
    String receiver =
        link(0, "10.0.12.1")
            + (onImport ? list + MATCH : "")
            + bgp(1)
            + communityPeer("10.0.12.2", 2)
            + (onImport ? " neighbor 10.0.12.2 route-map MATCH in\n" : "");
    String transit =
        link(0, "10.0.12.2")
            + link(1, "10.0.23.1")
            + transitPolicy
            + (onImport ? "" : list + MATCH)
            + bgp(2)
            + communityPeer("10.0.12.1", 1)
            + communityPeer("10.0.23.2", 3)
            + (onImport ? "" : " neighbor 10.0.12.1 route-map MATCH out\n")
            + (transitPolicy.isEmpty() ? "" : " neighbor 10.0.12.1 route-map RETAG out\n");
    String origin =
        ORIGIN
            + link(0, "10.0.23.2")
            + TAGS
            + bgp(3)
            + NETWORKS
            + communityPeer("10.0.23.1", 2)
            + " neighbor 10.0.23.1 route-map TAG out\n";
    return routers(
        addressFamily(receiver, vrf, 1),
        addressFamily(transit, vrf, 2),
        addressFamily(origin, vrf, 3));
  }

  public static SymbolicConstraint community(String dev, String vrf, Prefix p, String tag) {
    return new SymbolicConstraint(
        ObservationPoint.bestRoute(vrf, dev, PrefixTarget.of(p), RouteField.COMMUNITIES),
        ConstraintOp.CONTAINS,
        ConstraintValue.ofCommunity(StandardCommunity.parse(tag)));
  }

  public static SimulationSnapshot policyPair(
      String receiverPolicy,
      String senderPolicy,
      String receiverBinding,
      String senderBinding,
      boolean ibgp)
      throws IOException {
    int senderAs = ibgp ? 1 : 2;
    return routers(
        link(0, "10.0.12.1")
            + receiverPolicy
            + bgp(1)
            + communityPeer("10.0.12.2", senderAs)
            + receiverBinding,
        link(0, "10.0.12.2")
            + ORIGIN
            + senderPolicy
            + bgp(senderAs)
            + NETWORKS
            + communityPeer("10.0.12.1", 1)
            + senderBinding,
        link(0, "10.99.0.1"));
  }

  public static SimulationSnapshot denied(String clauses) throws IOException {
    return policyPair("", clauses, "", OUT, false);
  }

  private SearchFixtures() {}
}
