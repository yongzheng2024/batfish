package org.batfish.starloom.core;

import static org.hamcrest.Matchers.containsString;
import static org.hamcrest.Matchers.empty;
import static org.hamcrest.Matchers.equalTo;
import static org.hamcrest.Matchers.greaterThan;
import static org.hamcrest.Matchers.hasItem;
import static org.hamcrest.Matchers.hasSize;
import static org.hamcrest.Matchers.is;
import static org.hamcrest.Matchers.not;
import static org.hamcrest.Matchers.nullValue;
import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertThat;
import static org.junit.Assert.assertTrue;
import static org.junit.Assert.fail;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableMap;
import com.google.common.collect.ImmutableSet;
import java.io.IOException;
import java.util.List;
import java.util.Map;
import java.util.Set;
import org.batfish.datamodel.Ip;
import org.batfish.datamodel.OriginType;
import org.batfish.datamodel.Prefix;
import org.batfish.datamodel.RoutingProtocol;
import org.batfish.datamodel.bgp.community.StandardCommunity;
import org.batfish.starloom.core.BgpAttributeRules.BgpEdgeParams;
import org.batfish.starloom.core.BgpAttributeRules.BgpRouteAttrs;
import org.batfish.starloom.core.BgpAttributeRules.PreExportResult;
import org.batfish.starloom.core.DifferenceSolver.SolveResult;
import org.batfish.starloom.core.DifferenceSolver.SolveStatus;
import org.batfish.starloom.core.LocalDeviceView.ForwardingAdjacency;
import org.batfish.starloom.core.ObservationRef.ChannelKind;
import org.batfish.starloom.core.ObservationRef.Field;
import org.batfish.starloom.core.ProofBundle.CertificationResult;
import org.batfish.starloom.core.SymbolicExpr.AffineConstraint;
import org.batfish.starloom.core.SymbolicExpr.AffineProvenance;
import org.batfish.starloom.core.SymbolicExpr.ConstantSource;
import org.batfish.starloom.core.SymbolicExpr.DeltaRequirement;
import org.batfish.starloom.core.SymbolicExpr.Op;
import org.batfish.starloom.core.SymbolicExpr.Value;
import org.batfish.starloom.core.TransferRouteDiff.BaselineBehavior;
import org.batfish.starloom.core.TransferRouteDiff.CostTuple;
import org.batfish.starloom.core.TransferRouteDiff.CreationMode;
import org.batfish.starloom.core.TransferRouteDiff.LogicalPolicy;
import org.batfish.starloom.core.TransferRouteDiff.OperationKind;
import org.batfish.starloom.core.TransferRouteDiff.RepairObject;
import org.batfish.starloom.fixtures.IosFixtures;
import org.batfish.starloom.model.NetworkIntent;
import org.batfish.starloom.model.SpecPredicate;
import org.batfish.starloom.reactive.TriggerLocalizer;
import org.batfish.starloom.reactive.TriggerLocalizer.IntentEvaluator;
import org.batfish.starloom.reactive.TriggerLocalizer.LocalizationResult;
import org.batfish.starloom.sim.BatfishSimulationAdapter.SimulationSnapshot;
import org.batfish.starloom.sim.PolicySliceInspector;
import org.junit.Test;

/**
 * Clean Core Phase 1 verification suite covering all 10 adversarial counterexamples plus RFC 4271 /
 * RFC 4456 attribute rules, affine symbolic lifting, and real {@code example2} device isolation.
 */
public final class CleanCoreCounterexampleTest {

  private static final Prefix P1 = Prefix.parse("192.168.129.0/24");
  private static final Prefix P2 = Prefix.parse("203.0.113.0/24");
  private static final Prefix P_INTACT = Prefix.parse("198.51.100.0/24");
  private static final StandardCommunity COMM_DENY = StandardCommunity.parse("65000:666");
  private static final StandardCommunity COMM_ISP2 = StandardCommunity.parse("500:200");

  /**
   * Counterexample 1: Two prefixes demand conflicting costs (cost=10 vs cost=20) on the SAME IGP
   * interface. Both single-router Bellman-Ford and TransferRouteDiff support compatibility must
   * prove UNSAT/conflict.
   */
  @Test
  public void testCounterexample1_sharedIgpInterfaceConflictingCostsProvedUnsat() {
    DifferenceSolver solver = new DifferenceSolver();
    String costE1 = "r1|IGP_INTERFACE|GigabitEthernet0/0";
    String costE2 = "r1|IGP_INTERFACE|GigabitEthernet1/0";
    solver.addDomain(costE1, 1, 65535);
    solver.addDomain(costE2, 1, 65535);
    // Fix e2 = 25; P1 requires e1 = 10 (e1 - e2 == -15), P2 requires e1 = 20 (e1 - e2 == -5).
    solver.addDiffEq(costE1, costE2, -15);
    solver.addDiffEq(costE1, costE2, -5);

    SolveResult res = solver.solveWitness();
    assertThat(res.getStatus(), is(SolveStatus.PROVEN_UNSAT));

    RepairObject iface = RepairObject.igpInterface("r1", "GigabitEthernet0/0", ChannelKind.OSPF);
    TransferRouteDiff d1 = TransferRouteDiff.igpCost(iface, 10, 10, 10);
    TransferRouteDiff d2 = TransferRouteDiff.igpCost(iface, 20, 20, 20);
    List<String> conflicts = TransferRouteDiff.checkCompatibility(ImmutableList.of(d1, d2));
    assertThat(conflicts, is(not(empty())));
    // Same supportKey deduplicates compatible cost tightening (billing once, not twice).
    TransferRouteDiff dTightA = TransferRouteDiff.igpCost(iface, 20, 10, 30);
    TransferRouteDiff dTightB = TransferRouteDiff.igpCost(iface, 25, 20, 40);
    assertThat(TransferRouteDiff.checkCompatibility(ImmutableList.of(dTightA, dTightB)), is(empty()));
    assertThat(
        TransferRouteDiff.computeCost(ImmutableList.of(dTightA, dTightB)),
        equalTo(new CostTuple(1, 1, 1)));
  }

  /**
   * Counterexample 2: A shared route-map bound to two peers without CLONE/SPLIT cannot be assigned
   * two conflicting parameters/operations on the same prefix guard.
   */
  @Test
  public void testCounterexample2_sharedRouteMapConflictingAssignmentsRejected() {
    RepairObject sharedRm =
        RepairObject.existingRouteMap("r3", "R3_IN_FROM_Customer", ChannelKind.EBGP, "in");
    TransferRouteDiff allowP1 = TransferRouteDiff.bgpFilter(sharedRm, P1, true, null);
    TransferRouteDiff blockP1 = TransferRouteDiff.bgpFilter(sharedRm, P1, false, null);

    List<String> conflicts =
        TransferRouteDiff.checkCompatibility(ImmutableList.of(allowP1, blockP1));
    assertThat(conflicts, is(not(empty())));

    // Cloning into a dedicated per-peer binding gives distinct objectIds and resolves the conflict.
    RepairObject clonedForC1 =
        RepairObject.clonedPeerPolicy("r3", "customer1", ChannelKind.EBGP, "in");
    TransferRouteDiff allowOnClone = TransferRouteDiff.bgpFilter(clonedForC1, P1, true, null);
    assertThat(
        TransferRouteDiff.checkCompatibility(ImmutableList.of(blockP1, allowOnClone)), is(empty()));
  }

  /**
   * Counterexample 3: A zero-edit ("OBSERVED") candidate depends on an upstream advertisement that
   * another repair withdraws. ProofBundle must catch the invalidated input assumption.
   */
  @Test
  public void testCounterexample3_zeroEditObservedOptionInvalidatedByUpstreamWithdrawal() {
    ObservationRef nAdvP =
        ObservationRef.advertisement("r2", ChannelKind.EBGP, "r1", P2, Field.PRESENT);
    ObservationRef r1FibP = ObservationRef.forwarding("r1", P2, Field.PRESENT);

    LocalOption r1ZeroEdit =
        new LocalOption(
            "opt_r1_zero",
            "r1",
            ImmutableList.of(),
            ImmutableList.of(new AffineConstraint(nAdvP, Op.EQ, Value.ofBool(true))),
            ImmutableList.of(new AffineConstraint(r1FibP, Op.EQ, Value.ofBool(true))),
            ImmutableList.of(),
            ImmutableList.of(nAdvP.canonicalKey()));
    assertTrue(r1ZeroEdit.isZeroEdit());

    RepairObject r2Out = RepairObject.newPeerPolicy("r2", "r1", ChannelKind.EBGP, "out");
    LocalOption r2Withdraw =
        new LocalOption(
            "opt_r2_block",
            "r2",
            ImmutableList.of(TransferRouteDiff.bgpFilter(r2Out, P2, false, null)),
            ImmutableList.of(),
            ImmutableList.of(new AffineConstraint(nAdvP, Op.EQ, Value.ofBool(false))),
            ImmutableList.of(),
            ImmutableList.of());

    ProofBundle bundle =
        new ProofBundle(
            ImmutableMap.of(
                r1ZeroEdit.getOptionId(), r1ZeroEdit, r2Withdraw.getOptionId(), r2Withdraw),
            ImmutableList.of(r1ZeroEdit.getOptionId(), r2Withdraw.getOptionId()));

    List<String> errors = bundle.validateBundleIntegrity();
    assertThat(errors, is(not(empty())));
    assertThat(errors.get(0), containsString("Input assumption invalidated"));
  }

  /**
   * Counterexample 4: A newly created deny policy must explicitly preserve {@code
   * PERMIT_ALL_IDENTITY} as its baseline frame outside the override guard (avoiding Cisco
   * implicit-deny wipeout on unrelated intact prefixes).
   */
  @Test
  public void testCounterexample4_newCreatePolicyEnforcesPermitAllFrame() {
    LogicalPolicy newPolicy =
        new LogicalPolicy(
            "customer2",
            "peer(r3,out)",
            CreationMode.CREATE,
            BaselineBehavior.PERMIT_ALL_IDENTITY,
            "SL_NEW_OUT_R3",
            null,
            ImmutableList.of("r3"));
    assertTrue(newPolicy.preservesUnmatchedPrefix(P_INTACT, P1));
    assertFalse(newPolicy.preservesUnmatchedPrefix(P1, P1));

    try {
      new LogicalPolicy(
          "customer2",
          "peer(r3,out)",
          CreationMode.CREATE,
          BaselineBehavior.EXISTING_POLICY_TRANSFER,
          "BAD",
          null,
          ImmutableList.of("r3"));
      fail("CREATE policy without PERMIT_ALL_IDENTITY baseline must be rejected");
    } catch (IllegalArgumentException expected) {
      assertThat(expected.getMessage(), containsString("PERMIT_ALL_IDENTITY"));
    }
  }

  /**
   * Counterexample 5: Sequential clause path condition ({@code guard_i ∧ ∧_{j<i} ¬guard_j})
   * detects when an upstream community addition triggers an earlier deny clause.
   */
  @Test
  public void testCounterexample5_sequentialPathConditionCatchesEarlierDenyClause() {
    List<Set<StandardCommunity>> clauses =
        ImmutableList.of(
            ImmutableSet.of(COMM_DENY), // clause 0: deny if COMM_DENY present
            ImmutableSet.of(COMM_ISP2)); // clause 1: permit if COMM_ISP2 present

    // Without COMM_DENY, clause 1 matches cleanly.
    assertTrue(ProofBundle.matchesSequentialClause(1, clauses, ImmutableSet.of(COMM_ISP2)));
    // When upstream adds COMM_DENY alongside COMM_ISP2, clause 0 intercepts!
    assertFalse(
        ProofBundle.matchesSequentialClause(1, clauses, ImmutableSet.of(COMM_ISP2, COMM_DENY)));
  }

  /**
   * Counterexample 6: OSPF E2 routes with differing external metrics cannot be tied by tuning
   * internal IGP interface costs (RFC 2328 §16.4).
   */
  @Test
  public void testCounterexample6_ospfE2DifferentExternalMetricCannotBeTiedInternally() {
    assertFalse(DifferenceSolver.canOspfE2BeTiedByInternalCost(20L, 10L));
    assertTrue(DifferenceSolver.canOspfE2BeTiedByInternalCost(20L, 20L));
  }

  /**
   * Counterexample 7: Removing a Static route does NOT guarantee prefix absence when a backup BGP
   * or Connected route exists in Main RIB.
   */
  @Test
  public void testCounterexample7_removingStaticRouteWithBackupRouteDetectedLocally()
      throws IOException {
    String r1 =
        "interface GigabitEthernet0/0\n ip address 10.0.12.1 255.255.255.252\n!\n"
            + "interface Loopback1\n ip address 192.168.129.1 255.255.255.0\n!\n"
            + "ip route 192.168.129.0 255.255.255.0 Null0\n!\n";
    String r2 =
        "interface GigabitEthernet0/0\n ip address 10.0.12.2 255.255.255.252\n!\n";
    SimulationSnapshot snap = IosFixtures.versioned(r1, r2);
    PolicySliceInspector inspector = new PolicySliceInspector(snap);

    LocalDeviceView view =
        LocalDeviceView.extractForDevice(
            snap, inspector, "r1", ImmutableList.of(), ImmutableList.of());
    assertTrue(view.getConnectedPrefixes().contains(P1));
    assertTrue(view.hasNonStaticBackupRoute(P1));
  }

  /**
   * Counterexample 8: Two logical BGP peers resolving to the exact same resolved {@link
   * ForwardingAdjacency} (same egress interface + next-hop IP) count as 1 FIB next-hop, not 2-way
   * ECMP.
   */
  @Test
  public void testCounterexample8_twoLogicalBgpPeersSameFibAdjacencyCountAsOne() {
    ForwardingAdjacency viaPeerA =
        new ForwardingAdjacency("GigabitEthernet0/0", Ip.parse("10.0.12.2"), "r2");
    ForwardingAdjacency viaPeerB =
        new ForwardingAdjacency("GigabitEthernet0/0", Ip.parse("10.0.12.2"), "r2");
    assertThat(
        ProofBundle.deduplicatedFibNextHopCount(ImmutableList.of(viaPeerA, viaPeerB)), equalTo(1));

    ForwardingAdjacency distinctAdj =
        new ForwardingAdjacency("GigabitEthernet1/0", Ip.parse("10.0.13.2"), "r3");
    assertThat(
        ProofBundle.deduplicatedFibNextHopCount(ImmutableList.of(viaPeerA, distinctAdj)),
        equalTo(2));
  }

  /**
   * Counterexample 9: Independent FIB loop-freedom certifier detects a real forwarding cycle even
   * when no contract dependency cycle exists, and computes descending ranks on acyclic FIBs.
   */
  @Test
  public void testCounterexample9_fibCycleRejectedIndependentlyOfContractDag() {
    Map<String, Set<ForwardingAdjacency>> loopingFib =
        ImmutableMap.of(
            "r1",
            ImmutableSet.of(new ForwardingAdjacency("Gi0/0", Ip.parse("10.0.12.2"), "r2")),
            "r2",
            ImmutableSet.of(new ForwardingAdjacency("Gi0/0", Ip.parse("10.0.12.1"), "r1")));
    CertificationResult loopRes =
        ProofBundle.certifyFibAcyclic(P2, loopingFib, ImmutableSet.of());
    assertFalse(loopRes.isCertified());
    assertThat(loopRes.getErrors().get(0), containsString("FIB forwarding cycle"));

    Map<String, Set<ForwardingAdjacency>> acyclicFib =
        ImmutableMap.of(
            "r3",
            ImmutableSet.of(
                new ForwardingAdjacency("Gi0/0", Ip.parse("192.18.1.5"), "r1"),
                new ForwardingAdjacency("Gi1/0", Ip.parse("192.18.2.1"), "r2")),
            "r1",
            ImmutableSet.of(new ForwardingAdjacency("Gi0/0", Ip.parse("192.18.1.2"), "r2")),
            "r2",
            ImmutableSet.of(new ForwardingAdjacency("Gi2/0", Ip.parse("192.18.5.1"), "isp2")));
    CertificationResult okRes =
        ProofBundle.certifyFibAcyclic(P2, acyclicFib, ImmutableSet.of("isp2"));
    assertTrue(okRes.isCertified());
    assertThat(okRes.getFibRanks().get("r3"), greaterThan(okRes.getFibRanks().get("r1")));
    assertThat(okRes.getFibRanks().get("r1"), greaterThan(okRes.getFibRanks().get("r2")));
    assertThat(okRes.getFibRanks().get("r2"), greaterThan(okRes.getFibRanks().get("isp2")));
  }

  /**
   * Counterexample 10: Pigeonhole disequality trap ({@code 0 <= x,y,z <= 1, x!=y, y!=z, x!=z}) is
   * pairwise consistent yet jointly UNSAT. {@link DifferenceSolver} must NOT falsely certify SAT.
   */
  @Test
  public void testCounterexample10_pigeonholeDisequalityNotFalselyCertifiedSat() {
    DifferenceSolver solver = new DifferenceSolver();
    solver.addDomain("x", 0, 1);
    solver.addDomain("y", 0, 1);
    solver.addDomain("z", 0, 1);
    solver.addDiffNe("x", "y", 0);
    solver.addDiffNe("y", "z", 0);
    solver.addDiffNe("x", "z", 0);

    SolveResult res = solver.solveWitness();
    assertFalse(res.isSatWitnessed());
    assertThat(res.getStatus(), is(SolveStatus.PROVEN_UNSAT));
  }

  /** Verifies RFC 4271 / RFC 4456 eBGP non-transitivity vs iBGP transitivity & RR checks. */
  @Test
  public void testBgpAttributeRules_ebgpResetVsIbgpTransitiveAndRrSplitHorizon() {
    // 1. ObservationRef forbids LOCAL_PREF on eBGP ADVERTISEMENT wire.
    try {
      ObservationRef.advertisement("r2", ChannelKind.EBGP, "r3", P2, Field.LOCAL_PREF);
      fail("LOCAL_PREF must be forbidden on eBGP ADVERTISEMENT");
    } catch (IllegalArgumentException expected) {
      assertThat(expected.getMessage(), containsString("LOCAL_PREF"));
    }
    // Allowed on iBGP ADVERTISEMENT.
    ObservationRef ibgpLp =
        ObservationRef.advertisement("r2", ChannelKind.IBGP, "r3", P2, Field.LOCAL_PREF);
    assertThat(ibgpLp.getChannel().getKind(), is(ChannelKind.IBGP));

    ObservationRef rootAs = ObservationRef.bestRoute("isp2", P2, Field.AS_PATH_LEN);
    ObservationRef rootLp = ObservationRef.bestRoute("r2", P2, Field.LOCAL_PREF);
    ObservationRef rootMed = ObservationRef.bestRoute("r2", P2, Field.MED);
    BgpRouteAttrs senderBest =
        new BgpRouteAttrs(
            RoutingProtocol.IBGP,
            AffineProvenance.freeRoot(rootLp, 250L),
            AffineProvenance.freeRoot(rootAs, 1L),
            AffineProvenance.freeRoot(rootMed, 50L),
            OriginType.IGP,
            ImmutableList.of(500L),
            ImmutableList.of(COMM_ISP2),
            Ip.parse("192.18.5.1"),
            false,
            false,
            Ip.parse("2.2.2.2"),
            ImmutableList.of());

    // 2. eBGP pre-export resets LP (null on wire) and MED (constant 0), shifts AS_PATH_LEN + 1.
    BgpEdgeParams ebgpEdge =
        new BgpEdgeParams(
            true,
            200L,
            300L,
            true,
            true,
            Ip.parse("192.18.2.1"),
            Ip.parse("192.18.2.101"),
            Ip.parse("192.18.3.101"),
            false,
            null,
            ImmutableList.of());
    PreExportResult ebgpOut = BgpAttributeRules.preExportTransform(senderBest, ebgpEdge);
    assertTrue(ebgpOut.isPermitted());
    assertThat(ebgpOut.getAttrs().getLocalPref(), is(nullValue()));
    assertTrue(ebgpOut.getAttrs().getMed().isConstant());
    assertThat(ebgpOut.getAttrs().getMed().getConcreteWitness(), equalTo(0L));
    assertThat(ebgpOut.getAttrs().getAsPathLen().getOffset(), equalTo(1L));
    assertThat(ebgpOut.getAttrs().getAsPathLen().getConcreteWitness(), equalTo(2L));

    // Pre-import on eBGP restores receiver default LP = 100.
    BgpRouteAttrs ebgpIn = BgpAttributeRules.preImportTransform(ebgpOut.getAttrs(), ebgpEdge);
    assertTrue(ebgpIn.getLocalPref().isConstant());
    assertThat(ebgpIn.getLocalPref().getConcreteWitness(), equalTo(100L));

    // 3. iBGP non-RR split-horizon rejects re-advertising iBGP-learned route to non-client.
    BgpEdgeParams ibgpNonRr =
        new BgpEdgeParams(
            false,
            200L,
            200L,
            true,
            false,
            Ip.parse("10.0.0.1"),
            Ip.parse("192.18.2.101"),
            Ip.parse("192.18.3.101"),
            false,
            null,
            ImmutableList.of());
    PreExportResult ibgpBlocked = BgpAttributeRules.preExportTransform(senderBest, ibgpNonRr);
    assertFalse(ibgpBlocked.isPermitted());
    assertThat(ibgpBlocked.getRejectReason(), containsString("split-horizon"));

    // 4. iBGP RR client reflection preserves LP, MED, AS_PATH_LEN (+0), and appends cluster-id.
    BgpEdgeParams ibgpToClient =
        new BgpEdgeParams(
            false,
            200L,
            200L,
            true,
            false,
            Ip.parse("10.0.0.1"),
            Ip.parse("192.18.2.101"),
            Ip.parse("192.18.3.101"),
            true,
            42L,
            ImmutableList.of());
    PreExportResult ibgpReflected = BgpAttributeRules.preExportTransform(senderBest, ibgpToClient);
    assertTrue(ibgpReflected.isPermitted());
    assertThat(ibgpReflected.getAttrs().getLocalPref().getRoot(), equalTo(rootLp));
    assertThat(ibgpReflected.getAttrs().getMed().getRoot(), equalTo(rootMed));
    assertThat(ibgpReflected.getAttrs().getAsPathLen().getOffset(), equalTo(0L));
    assertThat(ibgpReflected.getAttrs().getClusterList(), hasItem(42L));
  }

  /**
   * Verifies that concrete local witness deltas lift back into free symbolic root equations and
   * positively discharge cross-neighbor relational assumptions for ALL upstream path lengths {@code
   * k}, and that reducing an existing prepend (3 -> 1) is permitted on policy input.
   */
  @Test
  public void testAffineSymbolicLiftingAndShorteningExistingPrepend() {
    // 1. Reducing existing prepend from 3 to 1 (delta = -2) has prependCount = 1 >= 0 -> valid!
    RepairObject rm =
        RepairObject.existingRouteMap("r2", "R2_OUT_TO_R3", ChannelKind.EBGP, "out");
    DeltaRequirement reqShorten =
        DeltaRequirement.deltaFromBaseline(
            ObservationRef.advertisement("r2", ChannelKind.EBGP, "r3", P2, Field.AS_PATH_LEN),
            Op.EQ,
            -2L);
    long newPrepend = 3L + reqShorten.getValue().getLongValue();
    TransferRouteDiff reducedPrepend =
        TransferRouteDiff.bgpPrepend(rm, P2, newPrepend, 1L, 1L, null);
    assertThat(reducedPrepend.getWitnessParam(), equalTo(1L));

    // 2. Affine provenance lifts example2's concrete witness (+1 prepend on r2) back to free root k.
    ObservationRef isp2Root = ObservationRef.bestRoute("isp2", P2, Field.AS_PATH_LEN);
    ObservationRef r1Adv =
        ObservationRef.advertisement("r1", ChannelKind.EBGP, "r3", P2, Field.AS_PATH_LEN);
    ObservationRef r2Adv =
        ObservationRef.advertisement("r2", ChannelKind.EBGP, "r3", P2, Field.AS_PATH_LEN);

    AffineProvenance pIsp2 = AffineProvenance.freeRoot(isp2Root, 0L);
    AffineProvenance pR2ToR3 = pIsp2.shift(2L); // isp2 + 2 (witness 2)
    AffineProvenance pR1ToR3 = pIsp2.shift(3L); // isp2 + 3 (witness 3)
    // After r3 applies local prepend +1 on r2, both equal isp2 + 3 for ALL k!
    assertTrue(pR2ToR3.shift(1L).isSymbolicallyEqual(pR1ToR3));
    assertThat(pR1ToR3.exactSymbolicDifference(pR2ToR3), equalTo(1L));

    // Positive compositional discharge via DifferenceSolver over full ObservationRef keys.
    DifferenceSolver discharge = new DifferenceSolver();
    discharge.addConstraint(pR1ToR3.toTransferGuarantee(r1Adv, ConstantSource.PROTOCOL_SEMANTICS));
    discharge.addConstraint(pR2ToR3.toTransferGuarantee(r2Adv, ConstantSource.PROTOCOL_SEMANTICS));

    AffineConstraint r3Assume =
        new AffineConstraint(r2Adv, Op.EQ, Value.relativeRef(r1Adv, -1L));
    assertTrue(discharge.positivelyEntails(r3Assume));
    // Distinct stage (BEST_ROUTE vs ADVERTISEMENT) must NOT accidentally conflate keys!
    ObservationRef r2Best = ObservationRef.bestRoute("r2", P2, Field.AS_PATH_LEN);
    AffineConstraint wrongStage =
        new AffineConstraint(r2Best, Op.EQ, Value.relativeRef(r1Adv, -1L));
    assertFalse(discharge.positivelyEntails(wrongStage));
  }

  /**
   * Verifies {@link LocalDeviceView} strict encapsulation on a hermetic {@code example2}-structure
   * topology: {@code r3} sees ONLY its own configuration, Adj-RIB-In for {@code P1}/{@code P2},
   * shared {@code R3_IN_FROM_Customer} bindings, and local intents owned by {@code r3}.
   */
  @Test
  public void testLocalDeviceViewStrictIsolationOnExample2() throws IOException {
    String r3 =
        "interface GigabitEthernet0/0\n ip address 192.18.1.6 255.255.255.252\n!\n"
            + "interface GigabitEthernet1/0\n ip address 192.18.2.2 255.255.255.252\n!\n"
            + "interface GigabitEthernet2/0\n ip address 192.18.3.1 255.255.255.252\n!\n"
            + "interface GigabitEthernet3/0\n ip address 192.18.3.5 255.255.255.252\n!\n"
            + "ip prefix-list private_ips seq 5 permit 192.168.128.0/24 ge 24\n"
            + "ip community-list expanded isp2_comm permit 500:200\n"
            + "route-map R3_IN_FROM_R2 permit 20\n match community isp2_comm\n!\n"
            + "route-map R3_IN_FROM_R2 deny 100\n!\n"
            + "route-map R3_IN_FROM_Customer deny 10\n match ip address prefix-list private_ips\n!\n"
            + "route-map R3_IN_FROM_Customer permit 100\n!\n"
            + "router bgp 300\n bgp router-id 192.18.3.101\n bgp bestpath as-path multipath-relax\n"
            + " neighbor 192.18.1.5 remote-as 100\n neighbor 192.18.1.5 send-community both\n"
            + " neighbor 192.18.2.1 remote-as 200\n neighbor 192.18.2.1 send-community both\n"
            + " neighbor 192.18.2.1 route-map R3_IN_FROM_R2 in\n"
            + " neighbor 192.18.3.2 remote-as 600\n neighbor 192.18.3.2 send-community both\n"
            + " neighbor 192.18.3.2 route-map R3_IN_FROM_Customer in\n"
            + " neighbor 192.18.3.6 remote-as 700\n neighbor 192.18.3.6 send-community both\n"
            + " neighbor 192.18.3.6 route-map R3_IN_FROM_Customer in\n"
            + " maximum-paths 4\n!\n";
    String r1 =
        "interface GigabitEthernet0/0\n ip address 192.18.1.1 255.255.255.252\n!\n"
            + "interface GigabitEthernet1/0\n ip address 192.18.1.5 255.255.255.252\n!\n"
            + "router bgp 100\n bgp router-id 192.18.1.101\n"
            + " neighbor 192.18.1.2 remote-as 200\n neighbor 192.18.1.2 send-community both\n"
            + " neighbor 192.18.1.6 remote-as 300\n neighbor 192.18.1.6 send-community both\n!\n";
    String r2 =
        "interface GigabitEthernet0/0\n ip address 192.18.1.2 255.255.255.252\n!\n"
            + "interface GigabitEthernet1/0\n ip address 192.18.2.1 255.255.255.252\n!\n"
            + "interface Loopback102\n ip address 203.0.113.1 255.255.255.0\n!\n"
            + "route-map TAG_ISP2 permit 10\n set community 500:200 additive\n!\n"
            + "router bgp 200\n bgp router-id 192.18.2.101\n"
            + " network 203.0.113.0 mask 255.255.255.0\n"
            + " neighbor 192.18.1.1 remote-as 100\n neighbor 192.18.1.1 send-community both\n"
            + " neighbor 192.18.1.1 route-map TAG_ISP2 out\n"
            + " neighbor 192.18.2.2 remote-as 300\n neighbor 192.18.2.2 send-community both\n"
            + " neighbor 192.18.2.2 route-map TAG_ISP2 out\n!\n";
    String c1 =
        "interface GigabitEthernet0/0\n ip address 192.18.3.2 255.255.255.252\n!\n"
            + "interface Loopback100\n ip address 192.168.128.1 255.255.255.0\n!\n"
            + "router bgp 600\n bgp router-id 192.18.6.101\n"
            + " network 192.168.128.0 mask 255.255.255.0\n"
            + " neighbor 192.18.3.1 remote-as 300\n neighbor 192.18.3.1 send-community both\n!\n";
    String c2 =
        "interface GigabitEthernet0/0\n ip address 192.18.3.6 255.255.255.252\n!\n"
            + "interface Loopback101\n ip address 192.168.129.1 255.255.255.0\n!\n"
            + "router bgp 700\n bgp router-id 192.18.7.101\n"
            + " network 192.168.129.0 mask 255.255.255.0\n"
            + " neighbor 192.18.3.5 remote-as 300\n neighbor 192.18.3.5 send-community both\n!\n";

    SimulationSnapshot snap =
        IosFixtures.routers(
            ImmutableMap.of("r3", r3, "r1", r1, "r2", r2, "customer1", c1, "customer2", c2));
    PolicySliceInspector inspector = new PolicySliceInspector(snap);
    List<NetworkIntent> intents =
        ImmutableList.of(
            NetworkIntent.fromSpecPredicate(
                new SpecPredicate(
                    SpecPredicate.Type.ISOLATION,
                    "r3",
                    P1,
                    null,
                    null,
                    SpecPredicate.SourceLabel.BROKEN_REMOVED)),
            NetworkIntent.fromSpecPredicate(
                new SpecPredicate(
                    SpecPredicate.Type.LOAD_BALANCING,
                    "r3",
                    P2,
                    null,
                    2,
                    SpecPredicate.SourceLabel.BROKEN_REMOVED)),
            NetworkIntent.fromSpecPredicate(
                new SpecPredicate(
                    SpecPredicate.Type.REACHABILITY,
                    "r3",
                    P2,
                    null,
                    null,
                    SpecPredicate.SourceLabel.INTACT)),
            NetworkIntent.fromSpecPredicate(
                new SpecPredicate(
                    SpecPredicate.Type.ISOLATION,
                    "customer1",
                    P1,
                    null,
                    null,
                    SpecPredicate.SourceLabel.BROKEN_REMOVED)));
    LocalizationResult loc =
        TriggerLocalizer.localizeIntents(snap, intents, IntentEvaluator.DEFAULT);

    LocalDeviceView r3View =
        LocalDeviceView.extractForDevice(
            snap, inspector, "r3", loc.getIntactIntents(), loc.getViolatedIntents());
    assertThat(r3View.getDevice(), equalTo("r3"));
    assertThat(r3View.getLocalAsn(), equalTo(300L));
    assertTrue(r3View.isRouteMapSharedAcrossPeers("R3_IN_FROM_Customer"));
    assertFalse(r3View.isRouteMapSharedAcrossPeers("R3_IN_FROM_R2"));
    assertThat(r3View.getAdjRibIn(P2).keySet(), hasSize(2));
    assertTrue(r3View.getAdjRibIn(P2).containsKey("r1"));
    assertTrue(r3View.getAdjRibIn(P2).containsKey("r2"));
    assertTrue(r3View.getAdjRibIn(P1).containsKey("customer2"));
    // Every visible intent must strictly belong to r3 (customer1's intent is excluded!).
    for (NetworkIntent intent : r3View.getLocalIntactIntents()) {
      assertThat(intent.getDevice(), equalTo("r3"));
    }
    for (NetworkIntent intent : r3View.getLocalViolatedIntents()) {
      assertThat(intent.getDevice(), equalTo("r3"));
    }
    assertThat(r3View.getLocalViolatedIntents(), hasSize(2));
    assertThat(r3View.getLocalIntactIntents(), hasSize(1));
  }
}
