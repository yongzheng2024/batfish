package org.batfish.starloom.reactive;

import static org.batfish.starloom.fixtures.ConcreteReplay.replay;
import static org.batfish.starloom.fixtures.IosFixtures.communityPeer;
import static org.batfish.starloom.fixtures.IosFixtures.routers;
import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertTrue;

import com.google.common.collect.ImmutableList;
import java.io.IOException;
import java.util.Collection;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import org.batfish.datamodel.Configuration;
import org.batfish.datamodel.Prefix;
import org.batfish.starloom.model.NetworkIntent;
import org.batfish.starloom.model.PrefixTarget;
import org.batfish.starloom.model.ReactiveMessage.Option;
import org.batfish.starloom.model.SpecPredicate;
import org.batfish.starloom.model.SpecPredicate.Type;
import org.batfish.starloom.model.StarLoomEdit;
import org.batfish.starloom.model.StarLoomEdit.Kind;
import org.batfish.starloom.model.SymbolicConstraint;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintOp;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintValue;
import org.batfish.starloom.model.SymbolicConstraint.ObservationPoint;
import org.batfish.starloom.model.SymbolicConstraint.RouteField;
import org.batfish.starloom.reactive.ContractSynthesizer.DerivationStep;
import org.batfish.starloom.reactive.ContractSynthesizer.SynthesisResult;
import org.batfish.starloom.reactive.StarLoomEngine.EngineConfig;
import org.batfish.starloom.reactive.StarLoomEngine.RepairSolution;
import org.batfish.starloom.reactive.StarLoomEngine.StarLoomResult;
import org.batfish.starloom.sim.BatfishSimulationAdapter.SimulationSnapshot;
import org.batfish.starloom.sim.PolicySliceInspector;

/** Physical policy aliases across best-route and forwarding slices. */
final class SharedPolicyFixtures {
  static final String VRF = Configuration.DEFAULT_VRF_NAME;
  static final Prefix P = Prefix.parse("192.0.2.0/24");
  static final Prefix Q = Prefix.parse("198.51.100.0/24");
  static final String RM = "RM_SHARED";
  static final String PL = "PL_SHARED";
  static final String CL = "CL_SHARED";
  private static final String LEFT = "RM_TO_R1";
  private static final String RIGHT = "RM_TO_R3";
  static final String ORIGIN =
      "interface Loopback0\n ip address 192.0.2.1 255.255.255.0\n!\n"
          + "interface Loopback1\n ip address 198.51.100.1 255.255.255.0\n!\n";
  static final String NETWORKS =
      " network 192.0.2.0 mask 255.255.255.0\n network 198.51.100.0 mask 255.255.255.0\n";
  static final String ONLY_Q = "ip prefix-list " + PL + " permit " + Q + "\n";
  static final String MATCH_PL = " match ip address prefix-list " + PL + "\n";
  private static final String MATCH_CL = " match community " + CL + "\n";
  static final String BLUE = "BLUE";

  static String link(int port, String ip) {
    return "interface GigabitEthernet0/" + port + "\n ip address " + ip + " 255.255.255.252\n";
  }

  static String bgp(int asn) {
    return "!\nrouter bgp " + asn + "\n bgp router-id " + asn + ".0.0.1\n";
  }

  static String attach(String ip, String rm, String dir) {
    return " neighbor " + ip + " route-map " + rm + " " + dir + "\n";
  }

  static String clause(String rm, String action, int seq, String body) {
    return "route-map " + rm + " " + action + " " + seq + "\n" + body + "!\n";
  }

  static String r1() {
    return link(0, "10.0.12.1") + bgp(1) + communityPeer("10.0.12.2", 2);
  }

  static String r3() {
    return link(0, "10.0.23.2") + bgp(3) + communityPeer("10.0.23.1", 2);
  }

  static String upstream(String policy, String left, String right) {
    return link(0, "10.0.12.2")
        + link(1, "10.0.23.1")
        + "!\n"
        + policy
        + bgp(2)
        + communityPeer("10.0.12.1", 1)
        + communityPeer("10.0.23.2", 3)
        + attach("10.0.12.1", left, "out")
        + attach("10.0.23.2", right, "out");
  }

  static SimulationSnapshot shared(String policy) throws IOException {
    return routers(r1(), ORIGIN + upstream(policy, RM, RM) + NETWORKS, r3());
  }

  static NetworkIntent spec(Type type, String dev, Prefix p) {
    return spec(type, dev, p, VRF);
  }

  static NetworkIntent spec(Type type, String dev, Prefix p, String vrf) {
    return NetworkIntent.fromSpecPredicate(
        new SpecPredicate(type, dev, p, null, null, SpecPredicate.SourceLabel.INTACT), vrf);
  }

  static NetworkIntent reach(String dev, Prefix p) {
    return spec(Type.REACHABILITY, dev, p);
  }

  static NetworkIntent isolate(String dev, Prefix p) {
    return spec(Type.ISOLATION, dev, p);
  }

  static SymbolicConstraint present(String dev, Prefix p) {
    return present(VRF, dev, p);
  }

  static SymbolicConstraint present(String vrf, String dev, Prefix p) {
    return new SymbolicConstraint(
        ObservationPoint.bestRoute(vrf, dev, PrefixTarget.of(p), RouteField.PRESENT),
        ConstraintOp.EQ,
        ConstraintValue.ofBool(true));
  }

  static NetworkIntent numeric(String dev, Prefix p, RouteField field, long value) {
    return numeric(VRF, dev, p, field, value);
  }

  static NetworkIntent numeric(String vrf, String dev, Prefix p, RouteField field, long value) {
    SymbolicConstraint c =
        new SymbolicConstraint(
            ObservationPoint.bestRoute(vrf, dev, PrefixTarget.of(p), field),
            ConstraintOp.EQ,
            ConstraintValue.ofLong(value));
    return NetworkIntent.ofConstraints(
        c.canonicalKey(), "route", dev, vrf, PrefixTarget.of(p), ImmutableList.of(c));
  }

  static void holds(SimulationSnapshot snap, NetworkIntent... intents) {
    ConstraintEvaluator eval = new ConstraintEvaluator(snap);
    for (NetworkIntent intent : intents) {
      assertTrue(intent.toString(), eval.evaluateIntent(intent));
    }
  }

  static void baseline(SimulationSnapshot base, NetworkIntent repair, NetworkIntent... keep) {
    assertFalse(repair.toString(), new ConstraintEvaluator(base).evaluateIntent(repair));
    holds(base, keep);
  }

  static List<RepairSolution> solve(
      SimulationSnapshot base, ReactiveRepairContributor contributor, NetworkIntent... intents)
      throws IOException {
    StarLoomResult result =
        StarLoomEngine.solveIntents(
            base,
            ImmutableList.copyOf(intents),
            EngineConfig.builder().setContributors(ImmutableList.of(contributor)).build());
    assertTrue("No verified repair: " + result.getTerminationReason(), result.isSolved());
    for (RepairSolution sol : result.getSolutions()) {
      holds(replay(base, sol.getNormalizedEdits()), intents);
      assertTrue(sol.getContractWitnessErrors().toString(), sol.isContractsWitnessed());
    }
    assertFalse(result.getSolutions().isEmpty());
    return result.getSolutions();
  }

  static SynthesisResult synth(
      SimulationSnapshot after,
      List<StarLoomEdit> edits,
      List<DerivationStep> steps,
      NetworkIntent repair,
      NetworkIntent... keep) {
    holds(after, repair);
    holds(after, keep);
    List<NetworkIntent> all = ImmutableList.<NetworkIntent>builder().add(repair).add(keep).build();
    SynthesisResult result =
        ContractSynthesizer.synthesize(
            after, new PolicySliceInspector(after), all, ImmutableList.of(repair), edits, steps);
    assertTrue(result.getWitnessErrors().toString(), result.isDependencyGraphAcyclic());
    assertTrue(result.getWitnessErrors().toString(), result.isAllWitnessed());
    return result;
  }

  static Collection<Option> unblock(
      SimulationSnapshot base, NetworkIntent repair, NetworkIntent... keep) {
    PolicySliceInspector index = new PolicySliceInspector(base);
    Map<String, Option> options = new LinkedHashMap<>();
    PolicyObjectRepairHelper.proposeUnblockPolicyEdits(
        "r2",
        "r1",
        "out",
        index.getExportTrace(repair.getVrf(), "r2", "r1", P),
        P,
        present(repair.getVrf(), "r2", P),
        repair.getGoalConstraints().first(),
        new ReactiveContext(base, index, ImmutableList.copyOf(keep)),
        options);
    return options.values();
  }

  static boolean has(List<StarLoomEdit> edits, Kind kind) {
    return edits.stream().anyMatch(e -> e.getKind() == kind);
  }

  static Option withKind(Collection<Option> options, Kind kind) {
    for (Option option : options) {
      if (has(option.getEdits(), kind)) {
        return option;
      }
    }
    throw new AssertionError("Missing candidate with " + kind + " among " + options);
  }

  // r4 supplies route P with 4:10 and route Q with 4:20 to r2.
  static SimulationSnapshot tagged(String policy, String left, String right) throws IOException {
    String tag =
        ONLY_Q
            + clause("TAG", "permit", 1, MATCH_PL + " set community 4:20\n")
            + clause("TAG", "permit", 5, " set community 4:10\n");
    return routers(
        r1(),
        link(2, "10.0.24.1") + upstream(policy, left, right) + communityPeer("10.0.24.2", 4),
        r3(),
        ORIGIN
            + link(0, "10.0.24.2")
            + "!\n"
            + tag
            + bgp(4)
            + NETWORKS
            + communityPeer("10.0.24.1", 2)
            + attach("10.0.24.1", "TAG", "out"));
  }

  static SimulationSnapshot lists(boolean communities) throws IOException {
    String guard = communities ? MATCH_CL : MATCH_PL;
    String definitions =
        communities
            ? "ip community-list standard "
                + CL
                + " permit 4:20\n"
                + "ip community-list standard BOTH_TAGS permit 4:10\n"
                + "ip community-list standard BOTH_TAGS permit 4:20\n"
            : ONLY_Q;
    return tagged(
        definitions + clause(LEFT, "permit", 10, guard) + clause(RIGHT, "permit", 10, guard),
        LEFT,
        RIGHT);
  }

  static Collection<Option> tune(
      SimulationSnapshot base,
      String peerDevice,
      String direction,
      String attribute,
      String value,
      NetworkIntent repair,
      NetworkIntent... keep) {
    Map<String, Option> options = new LinkedHashMap<>();
    PolicyObjectRepairHelper.proposeSetPeerAttribute(
        "r2",
        peerDevice,
        direction,
        repair.getVrf(),
        repair.getTarget().getRepresentative(),
        attribute,
        value,
        repair.getGoalConstraints().first(),
        new ReactiveContext(base, new PolicySliceInspector(base), ImmutableList.copyOf(keep)),
        options);
    return options.values();
  }

  private static String blue(String body, int asn) {
    return "ip vrf BLUE\n rd 2:1\n!\n"
        + body.replace("\n ip address ", "\n ip vrf forwarding BLUE\n ip address ")
            .replace(
                bgp(asn),
                bgp(asn) + " address-family ipv4 vrf BLUE\n bgp router-id " + asn + ".0.0.1\n")
        + " exit-address-family\n";
  }

  static SimulationSnapshot blueExports(String policy) throws IOException {
    return routers(
        blue(r1(), 1), blue(ORIGIN + upstream(policy, RM, RM) + NETWORKS, 2), blue(r3(), 3));
  }

  static SimulationSnapshot sharedImports() throws IOException {
    String center =
        link(0, "10.0.12.2")
            + link(1, "10.0.23.1")
            + "!\n"
            + clause(RM, "permit", 10, " set local-preference 130\n")
            + bgp(2)
            + communityPeer("10.0.12.1", 1)
            + communityPeer("10.0.23.2", 3)
            + attach("10.0.12.1", RM, "in")
            + attach("10.0.23.2", RM, "in");
    return routers(
        "interface Loopback0\n ip address 192.0.2.1 255.255.255.0\n!\n"
            + r1()
            + " network 192.0.2.0 mask 255.255.255.0\n",
        center,
        "interface Loopback0\n ip address 198.51.100.1 255.255.255.0\n!\n"
            + r3()
            + " network 198.51.100.0 mask 255.255.255.0\n");
  }

  private SharedPolicyFixtures() {}
}
