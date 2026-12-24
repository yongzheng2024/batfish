package org.batfish.starloom.core;

import static org.hamcrest.MatcherAssert.assertThat;
import static org.hamcrest.Matchers.containsString;
import static org.hamcrest.Matchers.empty;
import static org.hamcrest.Matchers.equalTo;
import static org.hamcrest.Matchers.greaterThanOrEqualTo;
import static org.hamcrest.Matchers.is;
import static org.hamcrest.Matchers.lessThanOrEqualTo;
import static org.hamcrest.Matchers.not;
import static org.hamcrest.Matchers.notNullValue;
import static org.junit.Assert.assertFalse;
import static org.junit.Assert.assertTrue;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableMap;
import com.google.common.collect.ImmutableSortedMap;
import java.io.IOException;
import java.util.Collections;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.SortedMap;
import java.util.TreeMap;
import java.util.TreeSet;
import org.batfish.datamodel.AsPath;
import org.batfish.datamodel.AsSet;
import org.batfish.datamodel.Ip;
import org.batfish.datamodel.MultipathEquivalentAsPathMatchMode;
import org.batfish.datamodel.OriginType;
import org.batfish.datamodel.Prefix;
import org.batfish.datamodel.RoutingProtocol;
import org.batfish.datamodel.bgp.community.StandardCommunity;
import org.batfish.starloom.core.BgpAttributeRules.BgpEdgeParams;
import org.batfish.starloom.core.BgpAttributeRules.BgpRouteAttrs;
import org.batfish.starloom.core.BgpAttributeRules.PreExportResult;
import org.batfish.starloom.core.CapabilityProfile.CertificationStatus;
import org.batfish.starloom.core.CertifiedContract.BehaviorContract;
import org.batfish.starloom.core.CertifiedContract.RealizabilityCertificate;
import org.batfish.starloom.core.ContractVerifier.VerificationReport;
import org.batfish.starloom.core.DeviceSemantics.BgpCandidate;
import org.batfish.starloom.core.DeviceSemantics.BgpSelectionConfig;
import org.batfish.starloom.core.DeviceSemantics.BgpSelectionResult;
import org.batfish.starloom.core.DeviceSemantics.PolicyEvalTrace;
import org.batfish.starloom.core.DifferenceSolver.SolveResult;
import org.batfish.starloom.core.DifferenceSolver.SolveStatus;
import org.batfish.starloom.core.LocalOption.NegotiationReply;
import org.batfish.starloom.core.LocalOption.ReplyStatus;
import org.batfish.starloom.core.ObservationRef.ChannelKind;
import org.batfish.starloom.core.ObservationRef.Field;
import org.batfish.starloom.core.SymbolicExpr.AffineConstraint;
import org.batfish.starloom.core.SymbolicExpr.AffineProvenance;
import org.batfish.starloom.core.SymbolicExpr.ConstantSource;
import org.batfish.starloom.core.SymbolicExpr.DeltaRequirement;
import org.batfish.starloom.core.SymbolicExpr.Op;
import org.batfish.starloom.core.SymbolicExpr.Value;
import org.batfish.starloom.core.SymbolicNegotiator.NegotiationRequest;
import org.batfish.starloom.core.SymbolicRouteSimulator.SimulationResult;
import org.batfish.starloom.core.SymbolicStarLoomEngine.Config;
import org.batfish.starloom.core.SymbolicStarLoomEngine.EngineResult;
import org.batfish.starloom.core.SymbolicStarLoomEngine.SymbolicSolution;
import org.batfish.starloom.core.TransferRouteDiff.BaselineBehavior;
import org.batfish.starloom.core.TransferRouteDiff.CreationMode;
import org.batfish.starloom.core.TransferRouteDiff.LogicalPolicy;
import org.batfish.starloom.core.TransferRouteDiff.OperationKind;
import org.batfish.starloom.core.TransferRouteDiff.RepairObject;
import org.batfish.starloom.fixtures.IosFixtures;
import org.batfish.starloom.model.NetworkIntent;
import org.batfish.starloom.model.PrefixTarget;
import org.batfish.starloom.model.SpecPredicate;
import org.batfish.starloom.model.SpecPredicate.SourceLabel;
import org.batfish.starloom.model.SpecPredicate.Type;
import org.batfish.starloom.model.SymbolicConstraint;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintOp;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintValue;
import org.batfish.starloom.model.SymbolicConstraint.ObservationPoint;
import org.batfish.starloom.model.SymbolicConstraint.RouteField;
import org.batfish.starloom.sim.BatfishSimulationAdapter.SimulationSnapshot;
import org.batfish.starloom.sim.PolicySliceInspector;
import org.junit.Test;

/**
 * Adversarial hardening, protocol fidelity, scoping, and input-perturbation soundness suite for
 * StarLoom Clean Core (covering Codex's adversarial review findings &amp; priority legacy
 * counterexamples).
 */
public final class CleanCoreHardeningTest {

  private static final Prefix P = Prefix.parse("203.0.113.0/24");
  private static final Prefix Q = Prefix.parse("198.51.100.0/24");

  // =========================================================================
  // Layer A: Exact BigInteger Algebra & Normalized Diff Identity
  // =========================================================================

  @Test
  public void testDifferenceSolverLongMinValueOverflowIsProvenUnsat() {
    DifferenceSolver ds = new DifferenceSolver();
    // 0 <= Long.MIN_VALUE is provably unsatisfiable; must NEVER overflow into SAT_WITNESSED!
    ds.addDiffLe("x", "x", Long.MIN_VALUE);
    SolveResult sr = ds.solveWitness();
    assertThat(sr.getStatus(), is(SolveStatus.PROVEN_UNSAT));

    // Extreme equality x == Long.MIN_VALUE must succeed cleanly without -Long.MIN_VALUE overflow!
    DifferenceSolver extremeEq = new DifferenceSolver();
    extremeEq.addDiffEq("x", "__ZERO__", Long.MIN_VALUE);
    SolveResult eqRes = extremeEq.solveWitness();
    assertThat(eqRes.getStatus(), is(SolveStatus.SAT_WITNESSED));
    assertThat(eqRes.getWitness().get("x"), equalTo(Long.MIN_VALUE));

    // Exact BigInteger witness outside long range returns UNKNOWN_OVERFLOW rather than truncating.
    DifferenceSolver huge = new DifferenceSolver();
    huge.addLowerBound("a", Long.MAX_VALUE);
    huge.addDiffLe("a", "b", -100L); // b >= a + 100 > Long.MAX_VALUE
    SolveResult hugeRes = huge.solveWitness();
    assertThat(hugeRes.getStatus(), is(SolveStatus.UNKNOWN_OVERFLOW));
  }

  @Test
  public void testTransferRouteDiffMergeNormalizesCommonWitnessAndProtocolQualifiedIgp() {
    RepairObject rm = RepairObject.existingRouteMap("r1", "RM_IN", ChannelKind.EBGP, "in");
    TransferRouteDiff d1 =
        TransferRouteDiff.bgpSetAttr(rm, OperationKind.SET_LOCAL_PREF, P, 10L, 10L, 30L, null);
    TransferRouteDiff d2 =
        TransferRouteDiff.bgpSetAttr(rm, OperationKind.SET_LOCAL_PREF, P, 40L, 20L, 40L, null);
    TransferRouteDiff.MergeResult merged =
        TransferRouteDiff.mergeAndNormalize(ImmutableList.of(d1, d2));
    assertTrue("Overlapping [10,30] and [20,40] must merge", merged.isCompatible());
    assertThat(merged.getNormalizedDiffs().size(), equalTo(1));
    TransferRouteDiff norm = merged.getNormalizedDiffs().get(0);
    assertThat(norm.getParamMin(), equalTo(20L));
    assertThat(norm.getParamMax(), equalTo(30L));
    assertThat(norm.getWitnessParam(), greaterThanOrEqualTo(20L));
    assertThat(norm.getWitnessParam(), lessThanOrEqualTo(30L));

    // 3-item community conflict between 2nd and 3rd diff must be rejected!
    StandardCommunity c1 = StandardCommunity.of(65000, 1);
    StandardCommunity c2 = StandardCommunity.of(65000, 2);
    TransferRouteDiff cm1 =
        new TransferRouteDiff(
            rm, OperationKind.MODIFY_COMMUNITIES, P.toString(), P, null, null, null,
            Collections.singleton(c1), Collections.emptySet(), null);
    TransferRouteDiff cm2 =
        new TransferRouteDiff(
            rm, OperationKind.MODIFY_COMMUNITIES, P.toString(), P, null, null, null,
            Collections.singleton(c2), Collections.emptySet(), null);
    TransferRouteDiff cm3 =
        new TransferRouteDiff(
            rm, OperationKind.MODIFY_COMMUNITIES, P.toString(), P, null, null, null,
            Collections.emptySet(), Collections.singleton(c2), null);
    assertThat(
        TransferRouteDiff.checkCompatibility(ImmutableList.of(cm1, cm2, cm3)),
        is(not(empty())));

    // OSPF vs IS-IS on the same physical interface MUST have distinct objectIds!
    RepairObject ospfIf = RepairObject.igpInterface("r1", "GigabitEthernet0/0", ChannelKind.OSPF);
    RepairObject isisIf = RepairObject.igpInterface("r1", "GigabitEthernet0/0", ChannelKind.ISIS);
    assertFalse(ospfIf.objectId().equals(isisIf.objectId()));

    // CREATE vs CLONE on the same binding must NOT silently merge in TreeSet!
    RepairObject createObj = RepairObject.newPeerPolicy("r1", "r2", ChannelKind.EBGP, "in");
    RepairObject cloneObj = RepairObject.clonedPeerPolicy("r1", "r2", ChannelKind.EBGP, "in");
    LogicalPolicy lpCreate =
        new LogicalPolicy(
            "r1", "peer(r2,in)", CreationMode.CREATE, BaselineBehavior.PERMIT_ALL_IDENTITY,
            "SL_NEW", null, ImmutableList.of("r2"));
    LogicalPolicy lpClone =
        new LogicalPolicy(
            "r1", "peer(r2,in)", CreationMode.CLONE, BaselineBehavior.EXISTING_POLICY_TRANSFER,
            "SL_CLONE", "RM_IN", ImmutableList.of("r2"));
    TransferRouteDiff dc = TransferRouteDiff.bgpFilter(createObj, P, false, lpCreate);
    TransferRouteDiff dl = TransferRouteDiff.bgpFilter(cloneObj, P, false, lpClone);
    Set<TransferRouteDiff> set = new TreeSet<>();
    set.add(dc);
    set.add(dl);
    assertThat(set.size(), equalTo(2));
  }

  // =========================================================================
  // Layer B: Protocol Fidelity (RR Direction, Multipath, MED, Static AD/LPM, Redist)
  // =========================================================================

  @Test
  public void testBgpRrReflectionMatrixDirectionIsReceiverSide() {
    BgpRouteAttrs extRoute =
        new BgpRouteAttrs(
            RoutingProtocol.BGP,
            AffineProvenance.constant(100L),
            AffineProvenance.constant(1L),
            AffineProvenance.constant(0L),
            OriginType.IGP,
            AsPath.ofSingletonAsSets(65500L),
            Collections.emptySet(),
            Ip.parse("10.0.0.1"),
            false,
            false,
            Ip.parse("1.1.1.1"),
            Collections.emptySet(),
            0);

    // Case A: Client C -> RR -> NonClient N.
    // On C -> RR: sender C does NOT have RR as client (sendingToRrClient=false),
    // receiver RR DOES have C as client (receivingFromRrClient=true)!
    BgpEdgeParams cToRr =
        new BgpEdgeParams(
            false, 65000L, 65000L, true, true, Ip.parse("10.0.1.1"),
            Ip.parse("2.2.2.2"), Ip.parse("3.3.3.3"), false, true, null, Collections.emptySet());
    PreExportResult expC = BgpAttributeRules.preExportTransform(extRoute, cToRr);
    assertTrue(expC.isPermitted());
    BgpRouteAttrs atRr = BgpAttributeRules.preImportTransform(expC.getAttrs(), cToRr);
    assertTrue("RR must mark route from client as receivedFromRrClient=true", atRr.isReceivedFromRrClient());

    // Now RR -> NonClient N (sendingToRrClient=false, receivingFromRrClient=false): MUST reflect!
    BgpEdgeParams rrToNonClient =
        new BgpEdgeParams(
            false, 65000L, 65000L, true, false, Ip.parse("10.0.2.1"),
            Ip.parse("3.3.3.3"), Ip.parse("4.4.4.4"), false, false, 333L, Collections.emptySet());
    PreExportResult expRr = BgpAttributeRules.preExportTransform(atRr, rrToNonClient);
    assertTrue("RR must reflect client route to non-client (RFC 4456)", expRr.isPermitted());
    assertTrue(expRr.getAttrs().getClusterList().contains(333L));

    // Case B: RR -> Client C -> NonClient N.
    // On RR -> C: sendingToRrClient=true, receivingFromRrClient=false!
    BgpEdgeParams rrToClient =
        new BgpEdgeParams(
            false, 65000L, 65000L, true, false, Ip.parse("10.0.1.2"),
            Ip.parse("3.3.3.3"), Ip.parse("2.2.2.2"), true, false, 333L, Collections.emptySet());
    PreExportResult expToC = BgpAttributeRules.preExportTransform(extRoute, rrToClient);
    assertTrue(expToC.isPermitted());
    BgpRouteAttrs atClient = BgpAttributeRules.preImportTransform(expToC.getAttrs(), rrToClient);
    assertFalse("Client C must NOT mark route from RR as receivedFromRrClient", atClient.isReceivedFromRrClient());

    // Now Client C -> plain iBGP peer N MUST be rejected by iBGP split-horizon!
    BgpEdgeParams cToPeer =
        new BgpEdgeParams(
            false, 65000L, 65000L, true, false, Ip.parse("10.0.3.1"),
            Ip.parse("2.2.2.2"), Ip.parse("5.5.5.5"), false, false, null, Collections.emptySet());
    PreExportResult expClientToPeer = BgpAttributeRules.preExportTransform(atClient, cToPeer);
    assertFalse("Client C must NOT re-advertise iBGP route to plain peer N", expClientToPeer.isPermitted());
  }

  @Test
  public void testSinglePathBgpProcessCannotPromiseEcmpAndMedIsSameNeighboringAsOnly() {
    // 1. Single-path BGP config (no maximum-paths): two equal candidates -> ONLY 1 winner!
    BgpRouteAttrs aAttrs =
        new BgpRouteAttrs(
            RoutingProtocol.BGP, AffineProvenance.constant(100L), AffineProvenance.constant(2L),
            AffineProvenance.constant(50L), OriginType.IGP, AsPath.ofSingletonAsSets(65001L, 65010L),
            Collections.emptySet(), Ip.parse("10.0.0.1"), false, false, Ip.parse("1.1.1.1"),
            Collections.emptySet(), 0);
    BgpRouteAttrs bAttrs =
        new BgpRouteAttrs(
            RoutingProtocol.BGP, AffineProvenance.constant(100L), AffineProvenance.constant(2L),
            AffineProvenance.constant(0L), OriginType.IGP, AsPath.ofSingletonAsSets(65002L, 65010L),
            Collections.emptySet(), Ip.parse("10.0.0.2"), false, false, Ip.parse("2.2.2.2"),
            Collections.emptySet(), 0);
    BgpCandidate candA =
        new BgpCandidate(
            "a", ChannelKind.EBGP, "sA", aAttrs, aAttrs, 0L, Ip.parse("1.1.1.1"),
            Ip.parse("10.0.0.1"), PolicyEvalTrace.identityPermitted(aAttrs));
    BgpCandidate candB =
        new BgpCandidate(
            "b", ChannelKind.EBGP, "sB", bAttrs, bAttrs, 0L, Ip.parse("2.2.2.2"),
            Ip.parse("10.0.0.2"), PolicyEvalTrace.identityPermitted(bAttrs));

    // Single-path config: MUST return 1 winner (never 2!) AND because neighboring AS differs
    // (65001 vs 65002), MED 50 vs 0 is NOT compared -> lower router-id (1.1.1.1 -> a) wins!
    BgpSelectionConfig singlePath =
        new BgpSelectionConfig(false, false, 1, MultipathEquivalentAsPathMatchMode.PATH_LENGTH, false);
    BgpSelectionResult res =
        DeviceSemantics.selectBgpBestAndMultipath(null, ImmutableList.of(candA, candB), singlePath);
    assertThat("Single-path must install only 1 winner", res.multipathWinners.size(), equalTo(1));
    assertThat(
        "Different neighboring ASes must NOT compare MED (lower Router-ID wins)",
        res.multipathWinners.get(0).sender,
        equalTo("a"));
    assertThat(res.defeated.size(), equalTo(1));
  }

  @Test
  public void testStaticFloatingAdUnresolvableNextHopAndNull0LpmShadowing() throws IOException {
    // r1 has:
    //  - floating static to P via r2 with AD=250, PLUS OSPF route to P via r3 (AD=110) -> OSPF wins!
    //  - static to Q via unreachable 10.99.99.2 -> MUST NOT teleport to r4!
    //  - default route 0.0.0.0/0 via r3 + more-specific 192.0.2.0/24 Null0 -> 192.0.2.0/24 isolated!
    Prefix pNull = Prefix.parse("192.0.2.0/24");
    String r1 =
        "interface GigabitEthernet0/0\n ip address 10.0.12.1 255.255.255.252\n!\n"
            + "interface GigabitEthernet1/0\n ip address 10.0.13.1 255.255.255.252\n ip ospf cost 10\n!\n"
            + "router ospf 1\n router-id 1.1.1.1\n network 10.0.13.0 0.0.0.3 area 0\n!\n"
            + "ip route 203.0.113.0 255.255.255.0 10.0.12.2 250\n"
            + "ip route 198.51.100.0 255.255.255.0 10.99.99.2\n"
            + "ip route 0.0.0.0 0.0.0.0 10.0.13.2\n"
            + "ip route 192.0.2.0 255.255.255.0 Null0\n";
    String r2 =
        "interface GigabitEthernet0/0\n ip address 10.0.12.2 255.255.255.252\n!\n"
            + "interface Loopback0\n ip address 203.0.113.1 255.255.255.0\n!\n";
    String r3 =
        "interface GigabitEthernet0/0\n ip address 10.0.13.2 255.255.255.252\n ip ospf cost 10\n!\n"
            + "interface Loopback0\n ip address 203.0.113.1 255.255.255.0\n ip ospf network point-to-point\n!\n"
            + "interface Loopback1\n ip address 192.0.2.1 255.255.255.0\n!\n"
            + "router ospf 1\n router-id 3.3.3.3\n network 10.0.13.0 0.0.0.3 area 0\n"
            + " network 203.0.113.0 0.0.0.255 area 0\n!\n";
    String r4 =
        "interface Loopback0\n ip address 10.99.99.2 255.255.255.255\n!\n"
            + "interface Loopback1\n ip address 198.51.100.1 255.255.255.0\n!\n";

    SimulationSnapshot snap =
        IosFixtures.routers(ImmutableMap.of("r1", r1, "r2", r2, "r3", r3, "r4", r4));
    PolicySliceInspector insp = new PolicySliceInspector(snap);
    List<NetworkIntent> intents =
        ImmutableList.of(
            NetworkIntent.fromSpecPredicate(
                new SpecPredicate(Type.WAYPOINTING, "r1", P, "r3", null, SourceLabel.INTACT)),
            NetworkIntent.fromSpecPredicate(
                new SpecPredicate(Type.ISOLATION, "r1", Q, null, null, SourceLabel.INTACT)),
            NetworkIntent.fromSpecPredicate(
                new SpecPredicate(Type.ISOLATION, "r1", pNull, null, null, SourceLabel.INTACT)));
    SimulationResult sim =
        SymbolicRouteSimulator.simulate(snap, insp, Collections.emptyList(), intents);
    assertTrue(
        "Floating static must lose to OSPF (via r3), unreachable static NH must not teleport, and Null0 must shadow default route: "
            + sim.getViolatedIntents(),
        sim.isFeasible());
  }

  @Test
  public void testStructuredRedistributionRespectsDenyRouteMap() throws IOException {
    // r2 redistributes static into BGP WITH route-map DENY_P denying P!
    String r1 =
        "interface GigabitEthernet0/0\n ip address 10.0.12.1 255.255.255.252\n!\n"
            + "router bgp 100\n bgp router-id 1.1.1.1\n neighbor 10.0.12.2 remote-as 200\n!\n";
    String r2 =
        "interface GigabitEthernet0/0\n ip address 10.0.12.2 255.255.255.252\n!\n"
            + "interface GigabitEthernet1/0\n ip address 10.0.23.1 255.255.255.252\n!\n"
            + "ip prefix-list P_ONLY seq 5 permit 203.0.113.0/24\n"
            + "route-map DENY_P deny 10\n match ip address prefix-list P_ONLY\n!\n"
            + "route-map DENY_P permit 100\n!\n"
            + "ip route 203.0.113.0 255.255.255.0 10.0.23.2\n"
            + "router bgp 200\n bgp router-id 2.2.2.2\n"
            + " redistribute static route-map DENY_P\n"
            + " neighbor 10.0.12.1 remote-as 100\n!\n";
    String r3 =
        "interface GigabitEthernet0/0\n ip address 10.0.23.2 255.255.255.252\n!\n"
            + "interface Loopback0\n ip address 203.0.113.1 255.255.255.0\n!\n";

    SimulationSnapshot snap = IosFixtures.routers(ImmutableMap.of("r1", r1, "r2", r2, "r3", r3));
    PolicySliceInspector insp = new PolicySliceInspector(snap);
    NetworkIntent isoR1 =
        NetworkIntent.fromSpecPredicate(
            new SpecPredicate(Type.ISOLATION, "r1", P, null, null, SourceLabel.INTACT));
    SimulationResult sim =
        SymbolicRouteSimulator.simulate(snap, insp, Collections.emptyList(), ImmutableList.of(isoR1));
    assertTrue("DENY_P redistribution route-map must block P from reaching r1", sim.isFeasible());
  }

  // =========================================================================
  // Layer C: Strict Encapsulation, Fencing, Negative DELTA, Joint IGP & Double-Filter Cascade
  // =========================================================================

  @Test
  public void testEncapsulationLocalLsdbUnaffectedByNeighborPrivateStaticRoute() throws IOException {
    String baseR1 =
        "interface GigabitEthernet0/0\n ip address 10.0.12.1 255.255.255.252\n ip ospf cost 10\n!\n"
            + "router ospf 1\n router-id 1.1.1.1\n network 10.0.12.0 0.0.0.3 area 0\n!\n";
    String baseR2 =
        "interface GigabitEthernet0/0\n ip address 10.0.12.2 255.255.255.252\n ip ospf cost 10\n!\n"
            + "interface GigabitEthernet1/0\n ip address 10.0.23.1 255.255.255.252\n ip ospf cost 10\n!\n"
            + "router ospf 1\n router-id 2.2.2.2\n network 10.0.12.0 0.0.0.3 area 0\n"
            + " network 10.0.23.0 0.0.0.3 area 0\n!\n";
    String r3 =
        "interface GigabitEthernet0/0\n ip address 10.0.23.2 255.255.255.252\n ip ospf cost 10\n!\n"
            + "interface Loopback0\n ip address 203.0.113.1 255.255.255.0\n ip ospf network point-to-point\n ip ospf cost 1\n!\n"
            + "router ospf 1\n router-id 3.3.3.3\n network 10.0.23.0 0.0.0.3 area 0\n"
            + " network 203.0.113.0 0.0.0.255 area 0\n!\n";
    // Add a private static route on r2 that masks OSPF in r2's Main RIB!
    String r2WithStatic = baseR2 + "ip route 203.0.113.0 255.255.255.0 10.0.23.2\n";

    SimulationSnapshot snap1 = IosFixtures.routers(ImmutableMap.of("r1", baseR1, "r2", baseR2, "r3", r3));
    SimulationSnapshot snap2 = IosFixtures.routers(ImmutableMap.of("r1", baseR1, "r2", r2WithStatic, "r3", r3));
    NetworkIntent intent =
        NetworkIntent.fromSpecPredicate(
            new SpecPredicate(Type.REACHABILITY, "r1", P, null, null, SourceLabel.INTACT));
    LocalDeviceView v1 =
        LocalDeviceView.extractForDevice(
            snap1, new PolicySliceInspector(snap1), "r1", ImmutableList.of(intent), ImmutableList.of());
    LocalDeviceView v2 =
        LocalDeviceView.extractForDevice(
            snap2, new PolicySliceInspector(snap2), "r1", ImmutableList.of(intent), ImmutableList.of());
    assertThat(
        "r1's LSDB logical distance MUST NOT change when r2 adds a private static route!",
        v2.getLsdbNeighborDistances(P),
        equalTo(v1.getLsdbNeighborDistances(P)));
    assertThat(v1.getLsdbNeighborDistances(P).get("GigabitEthernet0/0"), equalTo(11L));
  }

  @Test
  public void testNegotiatorFencingAndNegativeDeltaWithRealBaselinePrepend() throws IOException {
    // r2 already prepends 3 times toward r1; DELTA(-2) must yield newPrepend = 1!
    String r1 =
        "interface GigabitEthernet0/0\n ip address 10.0.12.1 255.255.255.252\n!\n"
            + "router bgp 100\n bgp router-id 1.1.1.1\n neighbor 10.0.12.2 remote-as 200\n!\n";
    String r2 =
        "interface GigabitEthernet0/0\n ip address 10.0.12.2 255.255.255.252\n!\n"
            + "interface Loopback0\n ip address 203.0.113.1 255.255.255.0\n!\n"
            + "route-map EXP_PREP permit 10\n set as-path prepend 200 200 200\n!\n"
            + "router bgp 200\n bgp router-id 2.2.2.2\n network 203.0.113.0 mask 255.255.255.0\n"
            + " neighbor 10.0.12.1 remote-as 100\n neighbor 10.0.12.1 route-map EXP_PREP out\n!\n";

    SimulationSnapshot snap = IosFixtures.routers(ImmutableMap.of("r1", r1, "r2", r2));
    PolicySliceInspector insp = new PolicySliceInspector(snap);
    Map<String, LocalDeviceView> views = new TreeMap<>();
    for (String d : snap.getConfigurations().keySet()) {
      views.put(d, LocalDeviceView.extractForDevice(snap, insp, d, ImmutableList.of(), ImmutableList.of()));
    }
    SymbolicNegotiator neg = new SymbolicNegotiator(views, 4, 64);

    // 1. Request fencing: sending r1-owned target to r2 MUST return INVALID!
    ObservationRef wrongOwnerRef = ObservationRef.forwarding("r1", P, Field.PRESENT);
    NegotiationReply fenced =
        neg.dispatchRequest(
            new NegotiationRequest(
                "q_fence", "engine", "r2", 0, P,
                ImmutableList.of(DeltaRequirement.explicitValue(wrongOwnerRef, Op.EQ, Value.ofBool(true)))));
    assertThat(fenced.getStatus(), is(ReplyStatus.INVALID));

    // 2. Real baseline prepend=3 + DELTA(-2) => newPrepend=1!
    ObservationRef r2AdvAs = ObservationRef.advertisement("r2", ChannelKind.EBGP, "r1", P, Field.AS_PATH_LEN);
    NegotiationReply shortenRep =
        neg.dispatchRequest(
            new NegotiationRequest(
                "q_delta_neg", "r1", "r2", 1, P,
                ImmutableList.of(DeltaRequirement.deltaFromBaseline(r2AdvAs, Op.EQ, -2L))));
    assertThat("Baseline prepend 3 + delta(-2) must succeed with prepend 1", shortenRep.getStatus(), is(ReplyStatus.OPTIONS));
    TransferRouteDiff prepDiff = shortenRep.getOptions().get(0).getLocalDiffs().first();
    assertThat(prepDiff.getWitnessParam(), equalTo(1L));

    // 3. Strict GT operator: DELTA(GT, 1) on baseline prepend 3 => newPrepend = 3 + 2 = 5!
    NegotiationReply gtRep =
        neg.dispatchRequest(
            new NegotiationRequest(
                "q_delta_gt", "r1", "r2", 1, P,
                ImmutableList.of(DeltaRequirement.deltaFromBaseline(r2AdvAs, Op.GT, 1L))));
    assertThat(gtRep.getStatus(), is(ReplyStatus.OPTIONS));
    assertThat(gtRep.getOptions().get(0).getLocalDiffs().first().getWitnessParam(), equalTo(5L));
  }

  @Test
  public void testDoubleFilterExportDenyPlusImportDenyDepth2Cascade() throws IOException {
    // s exports P with DENY_ALL, AND r imports from s with DENY_ALL!
    // Round 1 must unblock s's export -> DeviceState exposes import-denied pre-import wire ad on r ->
    // Round 2 unblocks r's import -> certified reachability!
    String s =
        "interface GigabitEthernet0/0\n ip address 10.0.12.1 255.255.255.252\n!\n"
            + "interface Loopback0\n ip address 203.0.113.1 255.255.255.0\n!\n"
            + "route-map S_EXP deny 10\n!\n"
            + "router bgp 200\n bgp router-id 2.2.2.2\n network 203.0.113.0 mask 255.255.255.0\n"
            + " neighbor 10.0.12.2 remote-as 100\n neighbor 10.0.12.2 route-map S_EXP out\n!\n";
    String r =
        "interface GigabitEthernet0/0\n ip address 10.0.12.2 255.255.255.252\n!\n"
            + "route-map R_IMP deny 10\n!\n"
            + "router bgp 100\n bgp router-id 1.1.1.1\n"
            + " neighbor 10.0.12.1 remote-as 200\n neighbor 10.0.12.1 route-map R_IMP in\n!\n";

    SimulationSnapshot snap = IosFixtures.routers(ImmutableMap.of("s", s, "r", r));
    List<SpecPredicate> specs =
        ImmutableList.of(
            new SpecPredicate(Type.REACHABILITY, "r", P, null, null, SourceLabel.BROKEN_REMOVED));

    // Verify DeviceState explicitly records import-denied pre-import ad once s's export is unblocked!
    PolicySliceInspector insp = new PolicySliceInspector(snap);
    TransferRouteDiff allowS =
        TransferRouteDiff.bgpFilter(
            RepairObject.existingRouteMap("s", "S_EXP", ChannelKind.EBGP, "out"), P, true, null);
    SimulationResult midSim =
        SymbolicRouteSimulator.simulate(
            snap, insp, ImmutableList.of(allowS), ImmutableList.of(NetworkIntent.fromSpecPredicate(specs.get(0))));
    DeviceState rState = midSim.getNetworkState().getDeviceState("r");
    assertThat("Pre-import wire ad must be preserved even when import-denied!", rState.getPreImportBgpAds(P).get("s"), is(notNullValue()));
    assertFalse(rState.getPreImportBgpAds(P).get("s").acceptedByImport);

    // Full engine must solve!
    EngineResult res = SymbolicStarLoomEngine.solvePredicates(snap, specs, Config.defaults());
    assertTrue("Double-filter export+import cascade must be solved", res.isSolved());
  }

  // =========================================================================
  // Layer D: Independent ContractVerifier, Two-Layer Schema & Input-Perturbation Soundness
  // =========================================================================

  @Test
  public void testContractVerifierRejectsSelfProofCircularDependencyAndSiblingLeak() throws IOException {
    String r1 =
        "interface Loopback0\n ip address 203.0.113.1 255.255.255.0\n!\n";
    SimulationSnapshot snap = IosFixtures.routers(ImmutableMap.of("r1", r1));
    SimulationResult sim =
        SymbolicRouteSimulator.simulate(
            snap, new PolicySliceInspector(snap), Collections.emptyList(), Collections.emptyList());

    // 1. Self-assumption on r1 referencing r1 -> MUST be rejected!
    ObservationRef r1As = ObservationRef.bestRoute("r1", P, Field.AS_PATH_LEN);
    AffineConstraint selfConstraint =
        new AffineConstraint(r1As, Op.EQ, Value.ofLong(1L, ConstantSource.REPAIR_WITNESS));
    CertifiedContract selfContract =
        makeContract("r1", Collections.singleton(selfConstraint), Collections.singleton(selfConstraint));
    VerificationReport selfRep =
        ContractVerifier.verify(ImmutableSortedMap.of("r1", selfContract), sim, Collections.emptyList());
    assertFalse("Self-proof must be rejected", selfRep.isCertified());

    // 2. Circular mutual PRESENT assumption a <-> b -> MUST be rejected!
    ObservationRef aToB = ObservationRef.advertisement("a", ChannelKind.EBGP, "b", P, Field.PRESENT);
    ObservationRef bToA = ObservationRef.advertisement("b", ChannelKind.EBGP, "a", P, Field.PRESENT);
    CertifiedContract ca =
        makeContract(
            "a",
            Collections.singleton(new AffineConstraint(bToA, Op.EQ, Value.ofBool(true))),
            Collections.singleton(new AffineConstraint(aToB, Op.EQ, Value.ofBool(true))));
    CertifiedContract cb =
        makeContract(
            "b",
            Collections.singleton(new AffineConstraint(aToB, Op.EQ, Value.ofBool(true))),
            Collections.singleton(new AffineConstraint(bToA, Op.EQ, Value.ofBool(true))));
    VerificationReport cycRep =
        ContractVerifier.verify(ImmutableSortedMap.of("a", ca, "b", cb), sim, Collections.emptyList());
    assertFalse("Circular mutual dependency must be rejected", cycRep.isCertified());
    assertFalse(cycRep.isDependencyAcyclic());

    // 3. Unrelated sibling S cannot discharge consumer C's numeric assumption about P!
    ObservationRef provX = ObservationRef.advertisement("prov", ChannelKind.EBGP, "cons", P, Field.AS_PATH_LEN);
    ObservationRef sibY = ObservationRef.bestRoute("sib", P, Field.AS_PATH_LEN);
    CertifiedContract cons =
        makeContract(
            "cons",
            Collections.singleton(
                new AffineConstraint(provX, Op.GE, Value.ofLong(10L, ConstantSource.USER_SPEC))),
            Collections.emptySet());
    CertifiedContract prov = makeContract("prov", Collections.emptySet(), Collections.emptySet());
    CertifiedContract sib =
        makeContract(
            "sib",
            Collections.emptySet(),
            ImmutableList.of(
                new AffineConstraint(sibY, Op.EQ, Value.relativeRef(provX, 0L)),
                new AffineConstraint(sibY, Op.GE, Value.ofLong(10L, ConstantSource.PROTOCOL_SEMANTICS))));
    VerificationReport sibRep =
        ContractVerifier.verify(
            ImmutableSortedMap.of("cons", cons, "prov", prov, "sib", sib),
            sim,
            Collections.emptyList());
    assertFalse("Unrelated sibling must NOT discharge consumer assumption", sibRep.isCertified());

    // 4. ProofBundle cycle check!
    LocalOption oa =
        new LocalOption("oa", "a", ImmutableList.of(), ImmutableList.of(), ImmutableList.of(), ImmutableList.of("ob"), ImmutableList.of());
    LocalOption ob =
        new LocalOption("ob", "b", ImmutableList.of(), ImmutableList.of(), ImmutableList.of(), ImmutableList.of("oa"), ImmutableList.of());
    ProofBundle cycBundle =
        new ProofBundle(ImmutableMap.of("oa", oa, "ob", ob), ImmutableList.of("oa"));
    assertThat(cycBundle.validateBundleIntegrity().toString(), containsString("Cyclic"));
  }

  @Test
  public void testInputPerturbationSoundnessFixedRepairHoldsForAllAllowedUpstreamInputs() throws IOException {
    // 3-router eBGP diamond with fixed local repair on r3 (prepend=1 on r2), verifying:
    //  1) Two-layer BehaviorContract + RealizabilityCertificate is certified;
    //  2) Fixed local policy + repair satisfies G_r3 for arbitrary upstream AS-path lengths k in {1, 4, 9}
    //     whenever A_r3 (r2.adv.as == r1.adv.as - 1, comm 500:200 present) holds;
    //  3) Competitor suppression on a 3rd peer c3 is emitted in A_r3!
    String r3 =
        "interface GigabitEthernet0/0\n ip address 10.0.13.2 255.255.255.252\n!\n"
            + "interface GigabitEthernet1/0\n ip address 10.0.23.2 255.255.255.252\n!\n"
            + "interface GigabitEthernet2/0\n ip address 10.0.34.2 255.255.255.252\n!\n"
            + "ip community-list expanded isp2_comm permit 500:200\n"
            + "route-map R3_IN_R2 permit 10\n match community isp2_comm\n!\n"
            + "route-map R3_IN_R2 deny 100\n!\n"
            + "router bgp 300\n bgp router-id 3.3.3.3\n bgp bestpath as-path multipath-relax\n"
            + " maximum-paths 4\n"
            + " neighbor 10.0.13.1 remote-as 100\n neighbor 10.0.13.1 send-community both\n"
            + " neighbor 10.0.23.1 remote-as 200\n neighbor 10.0.23.1 send-community both\n"
            + " neighbor 10.0.23.1 route-map R3_IN_R2 in\n"
            + " neighbor 10.0.34.1 remote-as 400\n neighbor 10.0.34.1 send-community both\n!\n";
    String r1 =
        "interface GigabitEthernet0/0\n ip address 10.0.13.1 255.255.255.252\n!\n"
            + "interface GigabitEthernet1/0\n ip address 10.0.12.1 255.255.255.252\n!\n"
            + "router bgp 100\n bgp router-id 1.1.1.1\n"
            + " neighbor 10.0.13.2 remote-as 300\n neighbor 10.0.13.2 send-community both\n"
            + " neighbor 10.0.12.2 remote-as 200\n neighbor 10.0.12.2 send-community both\n!\n";
    String r2 =
        "interface GigabitEthernet0/0\n ip address 10.0.23.1 255.255.255.252\n!\n"
            + "interface GigabitEthernet1/0\n ip address 10.0.12.2 255.255.255.252\n!\n"
            + "interface Loopback0\n ip address 203.0.113.1 255.255.255.0\n!\n"
            + "route-map TAG_R2 permit 10\n set community 500:200 additive\n!\n"
            + "router bgp 200\n bgp router-id 2.2.2.2\n network 203.0.113.0 mask 255.255.255.0\n"
            + " neighbor 10.0.23.2 remote-as 300\n neighbor 10.0.23.2 send-community both\n"
            + " neighbor 10.0.23.2 route-map TAG_R2 out\n"
            + " neighbor 10.0.12.1 remote-as 100\n neighbor 10.0.12.1 send-community both\n!\n";
    // 3rd competitor peer c3 advertising a longer path (prepend 3 times -> len 4 > 2)!
    String c3 =
        "interface GigabitEthernet0/0\n ip address 10.0.34.1 255.255.255.252\n!\n"
            + "interface Loopback0\n ip address 203.0.113.1 255.255.255.0\n!\n"
            + "route-map LONG_C3 permit 10\n set as-path prepend 400 400 400\n!\n"
            + "router bgp 400\n bgp router-id 4.4.4.4\n network 203.0.113.0 mask 255.255.255.0\n"
            + " neighbor 10.0.34.2 remote-as 300\n neighbor 10.0.34.2 route-map LONG_C3 out\n!\n";

    SimulationSnapshot snap = IosFixtures.routers(ImmutableMap.of("r3", r3, "r1", r1, "r2", r2, "c3", c3));
    List<SpecPredicate> specs =
        ImmutableList.of(
            new SpecPredicate(Type.LOAD_BALANCING, "r3", P, null, 2, SourceLabel.BROKEN_REMOVED),
            new SpecPredicate(Type.REACHABILITY, "r3", P, null, null, SourceLabel.INTACT));
    EngineResult res = SymbolicStarLoomEngine.solvePredicates(snap, specs, Config.defaults());
    assertTrue("3-peer diamond must be solved", res.isSolved());
    SymbolicSolution best = res.getBestSolution();
    assertTrue(
        "Contracts must be independently certified: " + best.getContracts().getCertificationErrors(),
        best.getContracts().isFullyCertified());

    CertifiedContract r3c = best.getContracts().getContractsByDevice().get("r3");
    assertThat(r3c.getStatus(), is(CertificationStatus.CERTIFIED));
    assertThat(r3c.getCertificate().getRealizationDiffs(), is(not(empty())));
    // Must include competitor suppression constraint referencing c3!
    boolean hasC3Suppression =
        r3c.getAssumptions().stream()
            .anyMatch(a -> "c3".equals(a.getLhs().getOwner()) && a.getLhs().getField() == Field.AS_PATH_LEN);
    assertTrue("r3 contract MUST emit competitor suppression on c3: " + r3c.getAssumptions(), hasC3Suppression);

    // Input-perturbation soundness check: fix r3's config + witness diffs, perturb upstream input
    // lengths k in {1, 4, 9} while keeping A_r3 satisfied (r2 = k, r1 = k+1, c3 = k+3, comm 500:200)!
    BgpSelectionConfig r3SelCfg =
        BgpSelectionConfig.fromConfiguration(snap.getConfigurations().get("r3"));
    List<TransferRouteDiff> r3Diffs = r3c.getCertificate().getRealizationDiffs();
    for (int k : new int[] {1, 4, 9}) {
      AsPath pathR2 = makeSeqPath(200L, k);
      AsPath pathR1 = makeSeqPath(100L, k + 1);
      AsPath pathC3 = makeSeqPath(400L, k + 3);
      BgpRouteAttrs inR1 =
          new BgpRouteAttrs(
              RoutingProtocol.BGP, AffineProvenance.constant(100L), AffineProvenance.constant(k + 1),
              AffineProvenance.constant(0L), OriginType.IGP, pathR1, Collections.emptySet(),
              Ip.parse("10.0.13.1"), false, false, Ip.parse("1.1.1.1"), Collections.emptySet(), 0);
      BgpRouteAttrs inR2 =
          new BgpRouteAttrs(
              RoutingProtocol.BGP, AffineProvenance.constant(100L), AffineProvenance.constant(k),
              AffineProvenance.constant(0L), OriginType.IGP, pathR2,
              Collections.singleton(StandardCommunity.of(500, 200)),
              Ip.parse("10.0.23.1"), false, false, Ip.parse("2.2.2.2"), Collections.emptySet(), 0);
      BgpRouteAttrs inC3 =
          new BgpRouteAttrs(
              RoutingProtocol.BGP, AffineProvenance.constant(100L), AffineProvenance.constant(k + 3),
              AffineProvenance.constant(0L), OriginType.IGP, pathC3, Collections.emptySet(),
              Ip.parse("10.0.34.1"), false, false, Ip.parse("4.4.4.4"), Collections.emptySet(), 0);

      PolicyEvalTrace tr1 =
          DeviceSemantics.evaluateBgpPolicy(
              snap.getConfigurations().get("r3"), null, "r1", P, inR1, "in", true, 300L, Collections.emptyList());
      PolicyEvalTrace tr2 =
          DeviceSemantics.evaluateBgpPolicy(
              snap.getConfigurations().get("r3"), "R3_IN_R2", "r2", P, inR2, "in", true, 300L, r3Diffs);
      PolicyEvalTrace tr3 =
          DeviceSemantics.evaluateBgpPolicy(
              snap.getConfigurations().get("r3"), null, "c3", P, inC3, "in", true, 300L, Collections.emptyList());
      assertTrue("Perturbed k=" + k + " must be permitted", tr1.permitted && tr2.permitted && tr3.permitted);
      BgpSelectionResult sel =
          DeviceSemantics.selectBgpBestAndMultipath(
              null,
              ImmutableList.of(
                  new BgpCandidate("r1", ChannelKind.EBGP, "s1", inR1, tr1.outputAttrs, 0L, Ip.parse("1.1.1.1"), Ip.parse("10.0.13.1"), tr1),
                  new BgpCandidate("r2", ChannelKind.EBGP, "s2", inR2, tr2.outputAttrs, 0L, Ip.parse("2.2.2.2"), Ip.parse("10.0.23.1"), tr2),
                  new BgpCandidate("c3", ChannelKind.EBGP, "s3", inC3, tr3.outputAttrs, 0L, Ip.parse("4.4.4.4"), Ip.parse("10.0.34.1"), tr3)),
              r3SelCfg);
      assertThat(
          "Fixed r3 repair MUST preserve 2-way ECMP (r1, r2) under perturbed upstream length k=" + k,
          sel.multipathWinners.size(),
          equalTo(2));
    }
  }

  @Test
  public void testGenericNetworkIntentNotSilentlyIgnored() throws IOException {
    String r1 =
        "interface GigabitEthernet0/0\n ip address 10.0.12.1 255.255.255.252\n!\n"
            + "router bgp 100\n bgp router-id 1.1.1.1\n neighbor 10.0.12.2 remote-as 200\n!\n";
    String r2 =
        "interface GigabitEthernet0/0\n ip address 10.0.12.2 255.255.255.252\n!\n"
            + "interface Loopback0\n ip address 203.0.113.1 255.255.255.0\n!\n"
            + "router bgp 200\n bgp router-id 2.2.2.2\n network 203.0.113.0 mask 255.255.255.0\n"
            + " neighbor 10.0.12.1 remote-as 100\n!\n";
    SimulationSnapshot snap = IosFixtures.routers(ImmutableMap.of("r1", r1, "r2", r2));

    // Generic NetworkIntent requiring LOCAL_PREF <= 50 (baseline is 100 -> violated!).
    SymbolicConstraint lpConstraint =
        new SymbolicConstraint(
            ObservationPoint.bestRoute("default", "r1", PrefixTarget.of(P), RouteField.LOCAL_PREF),
            ConstraintOp.LE,
            ConstraintValue.ofLong(50L));
    NetworkIntent genericLp =
        NetworkIntent.ofConstraints("gen_lp", "r1", "default", PrefixTarget.of(P), ImmutableList.of(lpConstraint));
    SimulationResult sim =
        SymbolicRouteSimulator.simulate(
            snap, new PolicySliceInspector(snap), Collections.emptyList(), ImmutableList.of(genericLp));
    assertFalse("Generic LOCAL_PREF <= 50 intent MUST NOT be silently satisfied when LP=100", sim.isFeasible());
    assertThat(sim.getViolatedIntents().size(), equalTo(1));
  }

  @Test
  public void testBgpOverwriteVsPassthroughMedAndConstantSetProbe() throws IOException {
    // r3 has `set local-preference 100` (equals witness 100!) AND `set metric 0` on r1 import,
    // while r2 passes through MED! Verify:
    //  1) Perturbation probe detects `overwroteLocalPref == true` even when witness == 100;
    //  2) `overwroteMed == true` on r1 causes CertifiedContract to constrain r2.med == 0 (constant),
    //     NOT the unsound wire-diff `r2.med == r1.med - 30`!
    String r3 =
        "interface GigabitEthernet0/0\n ip address 10.0.13.2 255.255.255.252\n!\n"
            + "interface GigabitEthernet1/0\n ip address 10.0.23.2 255.255.255.252\n!\n"
            + "route-map RM_SET_CONST permit 10\n set local-preference 100\n set metric 0\n!\n"
            + "router bgp 300\n bgp router-id 3.3.3.3\n bgp bestpath as-path multipath-relax\n"
            + " maximum-paths 4\n"
            + " neighbor 10.0.13.1 remote-as 100\n neighbor 10.0.13.1 route-map RM_SET_CONST in\n"
            + " neighbor 10.0.23.1 remote-as 100\n!\n";
    String r1 =
        "interface GigabitEthernet0/0\n ip address 10.0.13.1 255.255.255.252\n!\n"
            + "interface Loopback0\n ip address 203.0.113.1 255.255.255.0\n!\n"
            + "route-map SET_MED30 permit 10\n set metric 30\n!\n"
            + "router bgp 100\n bgp router-id 1.1.1.1\n network 203.0.113.0 mask 255.255.255.0\n"
            + " neighbor 10.0.13.2 remote-as 300\n neighbor 10.0.13.2 route-map SET_MED30 out\n!\n";
    String r2 =
        "interface GigabitEthernet0/0\n ip address 10.0.23.1 255.255.255.252\n!\n"
            + "interface Loopback0\n ip address 203.0.113.1 255.255.255.0\n!\n"
            + "router bgp 100\n bgp router-id 2.2.2.2\n network 203.0.113.0 mask 255.255.255.0\n"
            + " neighbor 10.0.23.2 remote-as 300\n!\n";

    SimulationSnapshot snap = IosFixtures.routers(ImmutableMap.of("r3", r3, "r1", r1, "r2", r2));
    PolicySliceInspector insp = new PolicySliceInspector(snap);
    NetworkIntent lb =
        NetworkIntent.fromSpecPredicate(
            new SpecPredicate(Type.LOAD_BALANCING, "r3", P, null, 2, SourceLabel.INTACT));
    SimulationResult sim =
        SymbolicRouteSimulator.simulate(snap, insp, Collections.emptyList(), ImmutableList.of(lb));
    assertTrue(sim.isFeasible());
    DeviceState r3State = sim.getNetworkState().getDeviceState("r3");
    BgpCandidate c1 = r3State.getPostImportBgpCandidates(P).get("r1");
    assertTrue(
        "Perturbation probe MUST detect `set local-preference 100` as overwrite even when inLp==100",
        c1.importTrace.overwroteLocalPref);
    assertTrue("Perturbation probe MUST detect `set metric 0` as overwrite", c1.importTrace.overwroteMed);

    // Under 2-stage OVERALL_BEST semantics, eBGP Stage A (`r2 -> r3`) resets MED=0 before export
    // policy, so `r3` does NOT over-constrain `r2.best[P].med` across an eBGP boundary!
    CertifiedContract.SynthesisBundle syn =
        CertifiedContract.synthesizeAndCertify(
            sim, Collections.emptyList(), ImmutableList.of(lb), Collections.emptyList());
    assertTrue("Bundle must certify: " + syn.getCertificationErrors(), syn.isFullyCertified());
    CertifiedContract r3c = syn.getContractsByDevice().get("r3");
    boolean hasSpuriousEbgpMed =
        r3c.getAssumptions().stream()
            .anyMatch(a -> "r2".equals(a.getLhs().getOwner()) && a.getLhs().getField() == Field.MED);
    assertFalse(
        "Under 2-stage eBGP semantics, Stage A resets MED=0 so A_r3 must NOT assume r2.best.med: "
            + r3c.getAssumptions(),
        hasSpuriousEbgpMed);
  }

  @Test
  public void testSameAsCandidateIbgpOfferAndOspfAreaMismatchFailClosed() throws IOException {
    // 1. Two same-AS routers missing iBGP session -> provider emits CANDIDATE_IBGP OFFER!
    String r1 =
        "interface GigabitEthernet0/0\n ip address 10.0.12.1 255.255.255.252\n!\n"
            + "router bgp 65000\n bgp router-id 1.1.1.1\n!\n";
    String r2 =
        "interface GigabitEthernet0/0\n ip address 10.0.12.2 255.255.255.252\n!\n"
            + "interface Loopback0\n ip address 203.0.113.1 255.255.255.0\n!\n"
            + "router bgp 65000\n bgp router-id 2.2.2.2\n network 203.0.113.0 mask 255.255.255.0\n!\n";
    SimulationSnapshot ibgpSnap = IosFixtures.routers(ImmutableMap.of("r1", r1, "r2", r2));
    List<SpecPredicate> ibgpSpecs =
        ImmutableList.of(
            new SpecPredicate(Type.REACHABILITY, "r1", P, null, null, SourceLabel.BROKEN_REMOVED));
    EngineResult ibgpRes = SymbolicStarLoomEngine.solvePredicates(ibgpSnap, ibgpSpecs, Config.defaults());
    assertTrue("Missing same-AS iBGP peer must be solvable via OFFER", ibgpRes.isSolved());
    boolean sawIbgpOffer =
        ibgpRes.getMessageTrace().stream()
            .anyMatch(e -> "OFFER".equals(e.getKind()) && e.toString().contains("CANDIDATE_IBGP"));
    assertTrue("Provider must emit CANDIDATE_IBGP OFFER for same-AS neighbor", sawIbgpOffer);

    // 2. OSPF area mismatch (r1 area 0 vs r2 area 1): NO adjacency formed!
    String o1 =
        "interface GigabitEthernet0/0\n ip address 10.0.12.1 255.255.255.252\n ip ospf cost 10\n!\n"
            + "router ospf 1\n router-id 1.1.1.1\n network 10.0.12.0 0.0.0.3 area 0\n!\n";
    String o2 =
        "interface GigabitEthernet0/0\n ip address 10.0.12.2 255.255.255.252\n ip ospf cost 10\n!\n"
            + "interface Loopback0\n ip address 203.0.113.1 255.255.255.0\n ip ospf network point-to-point\n!\n"
            + "router ospf 1\n router-id 2.2.2.2\n network 10.0.12.0 0.0.0.3 area 1\n"
            + " network 203.0.113.0 0.0.0.255 area 1\n!\n";
    SimulationSnapshot areaSnap = IosFixtures.routers(ImmutableMap.of("o1", o1, "o2", o2));
    NetworkIntent areaIso =
        NetworkIntent.fromSpecPredicate(
            new SpecPredicate(Type.ISOLATION, "o1", P, null, null, SourceLabel.INTACT));
    SimulationResult areaSim =
        SymbolicRouteSimulator.simulate(
            areaSnap, new PolicySliceInspector(areaSnap), Collections.emptyList(), ImmutableList.of(areaIso));
    assertTrue("Mismatched OSPF areas must NOT form adjacency (o1 remains isolated)", areaSim.isFeasible());
  }

  @Test
  public void testJointMultiPrefixIgpBellmanFordPreservesIntactPrefix() throws IOException {
    // r1 connects to a (cost 1), b (cost 1), c (cost 5).
    // P reachable via a (D=1) and b (D=11) -> ECMP needs cA - cB == 10 (e.g. cA=11, cB=1).
    // Q intact reachable via a (D=1) and c (D=1) -> keeping Q via a requires cA < cC (so cC >= 12)!
    // Single-interface change to cA=11 breaks Q (11 > 5); joint Bellman-Ford solves (cA=11, cC=12)!
    String r1 =
        "interface GigabitEthernet0/0\n ip address 10.0.1.1 255.255.255.252\n ip ospf cost 1\n!\n"
            + "interface GigabitEthernet1/0\n ip address 10.0.2.1 255.255.255.252\n ip ospf cost 1\n!\n"
            + "interface GigabitEthernet2/0\n ip address 10.0.3.1 255.255.255.252\n ip ospf cost 5\n!\n"
            + "router ospf 1\n router-id 1.1.1.1\n network 10.0.1.0 0.0.0.3 area 0\n"
            + " network 10.0.2.0 0.0.0.3 area 0\n network 10.0.3.0 0.0.0.3 area 0\n!\n";
    String ra =
        "interface GigabitEthernet0/0\n ip address 10.0.1.2 255.255.255.252\n ip ospf cost 1\n!\n"
            + "interface Loopback0\n ip address 203.0.113.1 255.255.255.0\n ip ospf network point-to-point\n ip ospf cost 1\n!\n"
            + "interface Loopback1\n ip address 198.51.100.1 255.255.255.0\n ip ospf network point-to-point\n ip ospf cost 1\n!\n"
            + "router ospf 1\n router-id 2.2.2.2\n network 10.0.1.0 0.0.0.3 area 0\n"
            + " network 203.0.113.0 0.0.0.255 area 0\n network 198.51.100.0 0.0.0.255 area 0\n!\n";
    String rb =
        "interface GigabitEthernet0/0\n ip address 10.0.2.2 255.255.255.252\n ip ospf cost 1\n!\n"
            + "interface Loopback0\n ip address 203.0.113.1 255.255.255.0\n ip ospf network point-to-point\n ip ospf cost 11\n!\n"
            + "router ospf 1\n router-id 3.3.3.3\n network 10.0.2.0 0.0.0.3 area 0\n"
            + " network 203.0.113.0 0.0.0.255 area 0\n!\n";
    String rc =
        "interface GigabitEthernet0/0\n ip address 10.0.3.2 255.255.255.252\n ip ospf cost 1\n!\n"
            + "interface Loopback1\n ip address 198.51.100.1 255.255.255.0\n ip ospf network point-to-point\n ip ospf cost 1\n!\n"
            + "router ospf 1\n router-id 4.4.4.4\n network 10.0.3.0 0.0.0.3 area 0\n"
            + " network 198.51.100.0 0.0.0.255 area 0\n!\n";

    SimulationSnapshot snap = IosFixtures.routers(ImmutableMap.of("r1", r1, "ra", ra, "rb", rb, "rc", rc));
    List<SpecPredicate> specs =
        ImmutableList.of(
            new SpecPredicate(Type.LOAD_BALANCING, "r1", P, null, 2, SourceLabel.BROKEN_REMOVED),
            new SpecPredicate(Type.WAYPOINTING, "r1", Q, "ra", null, SourceLabel.INTACT));
    EngineResult res = SymbolicStarLoomEngine.solvePredicates(snap, specs, Config.defaults());
    assertTrue("Joint multi-prefix Bellman-Ford must solve (cA, cC) simultaneously!", res.isSolved());
    assertTrue(res.getBestSolution().getContracts().isFullyCertified());
  }

  // =========================================================================
  // Phase 3.5 Adversarial Re-Audit Counterexample Regression Suite (#1 - #11)
  // =========================================================================

  @Test
  public void testVerifierRejectsInequalityMutualDischargeCycle() throws IOException {
    // Counterexample #1: A assumes B.LP >= 100 => guarantees A.LP >= 100;
    // B assumes A.LP >= 100 => guarantees B.LP >= 100. Must be REJECTED as cyclic!
    String aCfg = "interface Loopback0\n ip address 203.0.113.1 255.255.255.0\n!\n";
    String bCfg = "interface Loopback0\n ip address 198.51.100.1 255.255.255.0\n!\n";
    SimulationSnapshot snap = IosFixtures.routers(ImmutableMap.of("ra", aCfg, "rb", bCfg));
    SimulationResult sim =
        SymbolicRouteSimulator.simulate(
            snap, new PolicySliceInspector(snap), Collections.emptyList(), Collections.emptyList());

    ObservationRef aLp = ObservationRef.advertisement("ra", ChannelKind.IBGP, "rb", P, Field.LOCAL_PREF);
    ObservationRef bLp = ObservationRef.advertisement("rb", ChannelKind.IBGP, "ra", P, Field.LOCAL_PREF);
    Value v100 = Value.ofLong(100L, ConstantSource.REPAIR_WITNESS);
    CertifiedContract ca =
        makeContract(
            "ra",
            ImmutableList.of(new AffineConstraint(bLp, Op.GE, v100)),
            ImmutableList.of(new AffineConstraint(aLp, Op.GE, v100)));
    CertifiedContract cb =
        makeContract(
            "rb",
            ImmutableList.of(new AffineConstraint(aLp, Op.GE, v100)),
            ImmutableList.of(new AffineConstraint(bLp, Op.GE, v100)));

    SortedMap<String, CertifiedContract> contracts = new TreeMap<>();
    contracts.put("ra", ca);
    contracts.put("rb", cb);
    VerificationReport rep = ContractVerifier.verify(contracts, sim, Collections.emptyList());
    assertFalse("Inequality mutual-discharge cycle MUST NOT be certified", rep.isCertified());
    assertFalse("Unified DAG MUST report cycle on GE mutual discharge", rep.isDependencyAcyclic());
  }

  @Test
  public void testVerifierAndProofBundleRejectUnprovidedPresentNeFalse() throws IOException {
    // Counterexample #2: unprovided `PRESENT != false` must be rejected by BOTH ContractVerifier
    // AND ProofBundle.validateClosedProof()!
    String aCfg = "interface Loopback0\n ip address 203.0.113.1 255.255.255.0\n!\n";
    String bCfg = "interface Loopback0\n ip address 198.51.100.1 255.255.255.0\n!\n";
    SimulationSnapshot snap = IosFixtures.routers(ImmutableMap.of("ra", aCfg, "rb", bCfg));
    SimulationResult sim =
        SymbolicRouteSimulator.simulate(
            snap, new PolicySliceInspector(snap), Collections.emptyList(), Collections.emptyList());

    ObservationRef bPres = ObservationRef.advertisement("rb", ChannelKind.EBGP, "ra", P, Field.PRESENT);
    AffineConstraint neFalse = new AffineConstraint(bPres, Op.NE, Value.ofBool(false));
    CertifiedContract ca = makeContract("ra", ImmutableList.of(neFalse), Collections.emptyList());
    CertifiedContract cb = makeContract("rb", Collections.emptyList(), Collections.emptyList());
    SortedMap<String, CertifiedContract> contracts = new TreeMap<>();
    contracts.put("ra", ca);
    contracts.put("rb", cb);

    VerificationReport rep = ContractVerifier.verify(contracts, sim, Collections.emptyList());
    assertFalse("Unprovided PRESENT != false MUST NOT be certified", rep.isCertified());
    assertFalse("Unprovided PRESENT != false MUST fail discharge", rep.isCompositionalDischargeValid());

    LocalOption optA =
        new LocalOption(
            "opt_a",
            "ra",
            Collections.emptyList(),
            ImmutableList.of(neFalse),
            Collections.emptyList(),
            Collections.emptyList(),
            Collections.emptyList());
    ProofBundle pb = new ProofBundle(ImmutableMap.of("opt_a", optA), ImmutableList.of("opt_a"));
    assertFalse(
        "ProofBundle.validateClosedProof MUST reject unprovided PRESENT != false",
        pb.validateClosedProof().isEmpty());
  }

  @Test
  public void testVerifierRejectsEmptyFibWithHandmadeReachGuarantee() throws IOException {
    // Counterexample #3: r1 has NO route to P (empty FIB), handmade contract claims
    // `r1.fib[P].PRESENT == true`. ContractVerifier MUST reject (sim unsatisfied + FIB mismatch)!
    String r1 = "interface GigabitEthernet0/0\n ip address 10.0.0.1 255.255.255.252\n!\n";
    SimulationSnapshot snap = IosFixtures.routers(ImmutableMap.of("r1", r1));
    NetworkIntent reach =
        NetworkIntent.fromSpecPredicate(
            new SpecPredicate(Type.REACHABILITY, "r1", P, null, null, SourceLabel.BROKEN_REMOVED));
    SimulationResult sim =
        SymbolicRouteSimulator.simulate(
            snap, new PolicySliceInspector(snap), Collections.emptyList(), ImmutableList.of(reach));
    assertFalse("r1 has no route to P", sim.isAllIntentsSatisfied());

    CertifiedContract forged =
        makeContract(
            "r1",
            Collections.emptyList(),
            ImmutableList.of(
                new AffineConstraint(
                    ObservationRef.forwarding("r1", P, Field.PRESENT), Op.EQ, Value.ofBool(true))));
    VerificationReport rep =
        ContractVerifier.verify(
            ImmutableSortedMap.of("r1", forged), sim, ImmutableList.of(reach));
    assertFalse("Handmade reachability on empty FIB MUST NOT certify", rep.isCertified());
    assertFalse("Independent FIB reachability check MUST fail", rep.isFibValid());
  }

  @Test
  public void testHigherMedCompetitorLocksEarlierLpAndAsPathStages() throws IOException {
    // Counterexample #4: 3rd iBGP competitor `c3` defeated strictly by HIGHER_MED (same LP=100,
    // same AS_PATH len=1, MED=50 > 10). `A_r3` MUST lock c3's LP (<= best.LP), AS_PATH (>= best.AS),
    // AND MED (>= best.MED + 1) so raising c3's LP breaks A_r3!
    String r3 =
        "interface GigabitEthernet0/0\n ip address 10.0.13.2 255.255.255.252\n!\n"
            + "interface GigabitEthernet1/0\n ip address 10.0.23.2 255.255.255.252\n!\n"
            + "interface GigabitEthernet2/0\n ip address 10.0.34.2 255.255.255.252\n!\n"
            + "router bgp 65000\n bgp router-id 3.3.3.3\n bgp bestpath as-path multipath-relax\n"
            + " maximum-paths ibgp 4\n"
            + " neighbor 10.0.13.1 remote-as 65000\n"
            + " neighbor 10.0.23.1 remote-as 65000\n"
            + " neighbor 10.0.34.1 remote-as 65000\n!\n";
    String r1 =
        "interface GigabitEthernet0/0\n ip address 10.0.13.1 255.255.255.252\n!\n"
            + "interface Loopback0\n ip address 203.0.113.1 255.255.255.0\n!\n"
            + "route-map MED10 permit 10\n set metric 10\n!\n"
            + "router bgp 65000\n bgp router-id 1.1.1.1\n network 203.0.113.0 mask 255.255.255.0\n"
            + " neighbor 10.0.13.2 remote-as 65000\n neighbor 10.0.13.2 next-hop-self\n"
            + " neighbor 10.0.13.2 route-map MED10 out\n!\n";
    String r2 =
        "interface GigabitEthernet0/0\n ip address 10.0.23.1 255.255.255.252\n!\n"
            + "interface Loopback0\n ip address 203.0.113.1 255.255.255.0\n!\n"
            + "route-map MED10 permit 10\n set metric 10\n!\n"
            + "router bgp 65000\n bgp router-id 2.2.2.2\n network 203.0.113.0 mask 255.255.255.0\n"
            + " neighbor 10.0.23.2 remote-as 65000\n neighbor 10.0.23.2 next-hop-self\n"
            + " neighbor 10.0.23.2 route-map MED10 out\n!\n";
    String c3 =
        "interface GigabitEthernet0/0\n ip address 10.0.34.1 255.255.255.252\n!\n"
            + "interface Loopback0\n ip address 203.0.113.1 255.255.255.0\n!\n"
            + "route-map MED50 permit 10\n set metric 50\n!\n"
            + "router bgp 65000\n bgp router-id 4.4.4.4\n network 203.0.113.0 mask 255.255.255.0\n"
            + " neighbor 10.0.34.2 remote-as 65000\n neighbor 10.0.34.2 next-hop-self\n"
            + " neighbor 10.0.34.2 route-map MED50 out\n!\n";

    SimulationSnapshot snap = IosFixtures.routers(ImmutableMap.of("r3", r3, "r1", r1, "r2", r2, "c3", c3));
    List<NetworkIntent> intents =
        ImmutableList.of(
            NetworkIntent.fromSpecPredicate(
                new SpecPredicate(Type.LOAD_BALANCING, "r3", P, null, 2, SourceLabel.INTACT)));
    SimulationResult sim =
        SymbolicRouteSimulator.simulate(snap, new PolicySliceInspector(snap), Collections.emptyList(), intents);
    assertTrue("r3 should achieve 2-way iBGP ECMP over r1+r2 while c3 loses on HIGHER_MED", sim.isFeasible());
    CertifiedContract.SynthesisBundle syn =
        CertifiedContract.synthesizeAndCertify(sim, Collections.emptyList(), intents, Collections.emptyList());
    assertTrue("Bundle must certify: " + syn.getCertificationErrors(), syn.isFullyCertified());

    CertifiedContract r3c = syn.getContractsByDevice().get("r3");
    boolean locksC3Lp =
        r3c.getAssumptions().stream()
            .anyMatch(a -> "c3".equals(a.getLhs().getOwner()) && a.getLhs().getField() == Field.LOCAL_PREF);
    boolean locksC3As =
        r3c.getAssumptions().stream()
            .anyMatch(a -> "c3".equals(a.getLhs().getOwner()) && a.getLhs().getField() == Field.AS_PATH_LEN);
    boolean locksC3Med =
        r3c.getAssumptions().stream()
            .anyMatch(a -> "c3".equals(a.getLhs().getOwner()) && a.getLhs().getField() == Field.MED);
    assertTrue("HIGHER_MED competitor MUST lock LP stage: " + r3c.getAssumptions(), locksC3Lp);
    assertTrue("HIGHER_MED competitor MUST lock AS_PATH stage: " + r3c.getAssumptions(), locksC3As);
    // In 2-stage Slice(r3), c3's `MED50 out` and r1's `MED10 out` overwrite MED inside Stage A,
    // so A_r3 rightly eliminates redundant upstream c3.best.med dependencies!
    assertFalse(
        "When Stage A export unconditionally overwrites MED (MED50/MED10 out), A_r3 must NOT over-constrain c3.best.med: "
            + r3c.getAssumptions(),
        locksC3Med);
  }

  @Test
  public void testBgpStagedSelectionDeterministicOnNonTransitiveMedTriple() {
    // Counterexample #5: A (AS100, MED=10, IGP=5), B (AS100, MED=20, IGP=1), C (AS200, MED=100, IGP=3).
    // Pairwise Comparator has cycle A < B < C < A; RFC 4271 staged elimination MUST pick C on all 6 permutations!
    BgpCandidate a =
        makeMedCand("ra", 100L, 10L, 5L, Ip.parse("1.1.1.1"));
    BgpCandidate b =
        makeMedCand("rb", 100L, 20L, 1L, Ip.parse("2.2.2.2"));
    BgpCandidate c =
        makeMedCand("rc", 200L, 100L, 3L, Ip.parse("3.3.3.3"));
    BgpSelectionConfig cfg =
        new BgpSelectionConfig(false, false, 1, MultipathEquivalentAsPathMatchMode.EXACT_PATH, false);

    List<List<BgpCandidate>> perms =
        ImmutableList.of(
            ImmutableList.of(a, b, c),
            ImmutableList.of(a, c, b),
            ImmutableList.of(b, a, c),
            ImmutableList.of(b, c, a),
            ImmutableList.of(c, a, b),
            ImmutableList.of(c, b, a));
    for (List<BgpCandidate> perm : perms) {
      BgpSelectionResult res = DeviceSemantics.selectBgpBestAndMultipath(null, perm, cfg);
      assertThat("Staged elimination must deterministically elect rc", res.multipathWinners.get(0).sender, equalTo("rc"));
    }
  }

  @Test
  public void testPolicyEvalDistinguishesAdditiveMedIncrementFromConstantOverwrite() {
    // Counterexample #6: `set metric +10` is an AFFINE SHIFT (+10), NOT a constant overwrite!
    org.batfish.datamodel.Configuration cfg =
        org.batfish.datamodel.Configuration.builder()
            .setHostname("r1")
            .setConfigurationFormat(org.batfish.datamodel.ConfigurationFormat.CISCO_IOS)
            .build();
    org.batfish.datamodel.routing_policy.RoutingPolicy.builder()
        .setOwner(cfg)
        .setName("ADD_MED_10")
        .setStatements(
            ImmutableList.of(
                new org.batfish.datamodel.routing_policy.statement.SetMetric(
                    new org.batfish.datamodel.routing_policy.expr.IncrementMetric(10L)),
                org.batfish.datamodel.routing_policy.statement.Statements.ExitAccept.toStaticStatement()))
        .build();
    ObservationRef inMedRef = ObservationRef.advertisement("r0", ChannelKind.EBGP, "r1", P, Field.MED);
    BgpRouteAttrs in =
        new BgpRouteAttrs(
            RoutingProtocol.BGP,
            AffineProvenance.constant(100L),
            AffineProvenance.constant(1L),
            AffineProvenance.freeRoot(inMedRef, 0L),
            OriginType.IGP,
            makeSeqPath(100L, 1),
            Collections.emptySet(),
            Ip.parse("10.0.0.1"),
            false,
            false,
            Ip.parse("1.1.1.1"),
            Collections.emptySet(),
            0);

    PolicyEvalTrace trace =
        DeviceSemantics.evaluateBgpPolicy(
            cfg, "ADD_MED_10", "r0", P, in, "in", true, 200L, Collections.emptyList());
    assertTrue(trace.permitted);
    assertFalse("Additive `set metric +10` MUST NOT be misclassified as constant overwrite", trace.overwroteMed);
    assertThat("Additive shift must be +10", trace.effectiveMedShift, equalTo(10L));
    assertFalse("Output MED provenance must stay symbolic (non-constant)", trace.outputAttrs.getMed().isConstant());
    assertThat("Output MED witness must be 10", trace.outputAttrs.getMed().getConcreteWitness(), equalTo(10L));
  }

  @Test
  public void testMultiPrefixSameEdgeCertifiesAsPureSliceWithoutObjectLockIn() throws IOException {
    // Counterexample #7: modifying BOTH P and Q on the same slice certifies cleanly as a pure
    // Router-Slice I/O contract (marking the slice modified and covering both P and Q in
    // repairPrefixes, with NO artificial config-object FrameCondition lock-in!).
    String r1 = "interface Loopback0\n ip address 203.0.113.1 255.255.255.0\n!\n";
    SimulationSnapshot snap = IosFixtures.routers(ImmutableMap.of("r1", r1));
    SimulationResult sim =
        SymbolicRouteSimulator.simulate(
            snap, new PolicySliceInspector(snap), Collections.emptyList(), Collections.emptyList());

    RepairObject rm = RepairObject.existingRouteMap("r1", "RM_IN", ChannelKind.EBGP, "in");
    TransferRouteDiff dP = TransferRouteDiff.bgpPrepend(rm, P, 1L, 1L, 1L, null);
    TransferRouteDiff dQ = TransferRouteDiff.bgpPrepend(rm, Q, 2L, 2L, 2L, null);
    CertifiedContract.SynthesisBundle syn =
        CertifiedContract.synthesizeAndCertify(
            sim, ImmutableList.of(dP, dQ), Collections.emptyList(), Collections.emptyList());
    assertTrue("Multi-prefix same-slice diffs must certify cleanly: " + syn.getCertificationErrors(), syn.isFullyCertified());
    CertifiedContract c = syn.getContractsByDevice().get("r1");
    assertTrue("r1 slice must be marked modified", c.isModified());
    assertTrue("repairPrefixes must contain P", c.getRepairPrefixes().contains(P));
    assertTrue("repairPrefixes must contain Q", c.getRepairPrefixes().contains(Q));
  }

  @Test
  public void testDeltaGeAndNegativeLbNeverReturnFalseProvenUnsat() throws IOException {
    // Counterexample #8:
    // (a) Originator with prepend=0 receiving DELTA(AS_PATH_LEN, GE, -1) MUST return OPTIONS (zero-edit),
    //     NEVER PROVEN_UNSAT!
    // (b) 1-neighbor router receiving NEXT_HOP_COUNT != 2 MUST return OPTIONS, NEVER PROVEN_UNSAT!
    // (c) Budget-exhausted engine (maxMessages=1) MUST NEVER claim NO_SOLUTION_IN_SPACE or OPTIMAL!
    String r1 =
        "interface GigabitEthernet0/0\n ip address 10.0.12.1 255.255.255.252\n!\n"
            + "interface Loopback0\n ip address 203.0.113.1 255.255.255.0\n!\n"
            + "router bgp 100\n bgp router-id 1.1.1.1\n network 203.0.113.0 mask 255.255.255.0\n"
            + " neighbor 10.0.12.2 remote-as 200\n!\n";
    String r2 =
        "interface GigabitEthernet0/0\n ip address 10.0.12.2 255.255.255.252\n!\n"
            + "router bgp 200\n bgp router-id 2.2.2.2\n neighbor 10.0.12.1 remote-as 100\n!\n";
    SimulationSnapshot snap = IosFixtures.routers(ImmutableMap.of("r1", r1, "r2", r2));
    PolicySliceInspector insp = new PolicySliceInspector(snap);
    Map<String, LocalDeviceView> views =
        ImmutableMap.of(
            "r1", LocalDeviceView.extractForDevice(snap, insp, "r1", Collections.emptyList(), Collections.emptyList()),
            "r2", LocalDeviceView.extractForDevice(snap, insp, "r2", Collections.emptyList(), Collections.emptyList()));
    SymbolicNegotiator neg = new SymbolicNegotiator(views);

    // (a) DELTA GE -1 on originator r1:
    ObservationRef r1Adv = ObservationRef.advertisement("r1", ChannelKind.EBGP, "r2", P, Field.AS_PATH_LEN);
    NegotiationReply deltaRep =
        neg.dispatchRequest(
            new NegotiationRequest(
                "q_delta_ge",
                "r2",
                "r1",
                1,
                P,
                ImmutableList.of(DeltaRequirement.deltaFromBaseline(r1Adv, Op.GE, -1L))));
    assertThat("DELTA GE -1 on originator must return OPTIONS, not PROVEN_UNSAT", deltaRep.getStatus(), is(ReplyStatus.OPTIONS));
    assertTrue("Zero-edit satisfies DELTA GE -1", deltaRep.getOptions().get(0).isZeroEdit());

    // (b) Negative LB (NEXT_HOP_COUNT != 2) on 1-neighbor router r2:
    ObservationRef r2Cnt = ObservationRef.forwarding("r2", P, Field.NEXT_HOP_COUNT);
    NegotiationReply negLbRep =
        neg.dispatchRequest(
            new NegotiationRequest(
                "q_neg_lb",
                "engine",
                "r2",
                0,
                P,
                ImmutableList.of(
                    DeltaRequirement.explicitValue(
                        r2Cnt, Op.NE, Value.ofLong(2L, ConstantSource.USER_SPEC)))));
    assertThat("NEXT_HOP_COUNT != 2 on 1-neighbor router must return OPTIONS, not PROVEN_UNSAT", negLbRep.getStatus(), is(ReplyStatus.OPTIONS));

    // (c) Budget-exhausted engine must return EXHAUSTED_BUDGET, never NO_SOLUTION_IN_SPACE!
    List<SpecPredicate> isoSpecs =
        ImmutableList.of(new SpecPredicate(Type.ISOLATION, "r2", P, null, null, SourceLabel.BROKEN_REMOVED));
    EngineResult budgetRes =
        SymbolicStarLoomEngine.solvePredicates(snap, isoSpecs, new Config(12, 80, 3, 4, 1, true));
    assertThat(
        "Truncated negotiation must never overclaim NO_SOLUTION_IN_SPACE or OPTIMAL",
        budgetRes.getTerminationStatus(),
        not(is(SymbolicStarLoomEngine.SearchTerminationStatus.NO_SOLUTION_IN_SPACE)));
    assertThat(
        budgetRes.getTerminationStatus(),
        not(is(SymbolicStarLoomEngine.SearchTerminationStatus.OPTIMAL_WITHIN_DECLARED_SPACE)));
  }

  @Test
  public void testStaticFixpointRecursionAndFallbackAdResolvability() throws IOException {
    // Batch 2A: (1) unresolvable AD=1 static falls back to resolvable AD=200 static;
    // (2) recursive static 10.1.0.0/24 -> 192.0.2.1 resolves via 192.0.2.0/24 static regardless of prefix sort order!
    String r1 =
        "interface GigabitEthernet0/0\n ip address 10.0.12.1 255.255.255.252\n!\n"
            + "ip route 192.0.2.0 255.255.255.0 10.99.99.99 1\n"
            + "ip route 192.0.2.0 255.255.255.0 10.0.12.2 200\n"
            + "ip route 10.1.0.0 255.255.255.0 192.0.2.1\n!\n";
    String r2 =
        "interface GigabitEthernet0/0\n ip address 10.0.12.2 255.255.255.252\n!\n"
            + "interface Loopback0\n ip address 10.1.0.1 255.255.255.0\n!\n"
            + "interface Loopback1\n ip address 192.0.2.1 255.255.255.0\n!\n";
    SimulationSnapshot snap = IosFixtures.routers(ImmutableMap.of("r1", r1, "r2", r2));
    Prefix pRec = Prefix.parse("10.1.0.0/24");
    List<NetworkIntent> intents =
        ImmutableList.of(
            NetworkIntent.fromSpecPredicate(
                new SpecPredicate(Type.REACHABILITY, "r1", pRec, null, null, SourceLabel.INTACT)));
    SimulationResult sim =
        SymbolicRouteSimulator.simulate(snap, new PolicySliceInspector(snap), Collections.emptyList(), intents);
    assertTrue("Unresolvable AD=1 static must fall back to AD=200 static and resolve recursive 10.1.0.0/24!", sim.isFeasible());
  }

  private static BgpCandidate makeMedCand(
      String sender, long nas, long med, long igpCost, Ip rid) {
    BgpRouteAttrs attrs =
        new BgpRouteAttrs(
            RoutingProtocol.BGP,
            AffineProvenance.constant(100L),
            AffineProvenance.constant(1L),
            AffineProvenance.constant(med),
            OriginType.IGP,
            makeSeqPath(nas, 1),
            Collections.emptySet(),
            rid,
            false,
            false,
            rid,
            Collections.emptySet(),
            0);
    return new BgpCandidate(
        sender,
        ChannelKind.EBGP,
        sender,
        attrs,
        attrs,
        igpCost,
        rid,
        rid,
        PolicyEvalTrace.identityPermitted(attrs));
  }

  private static AsPath makeSeqPath(long firstAsn, int length) {
    List<AsSet> sets = new java.util.ArrayList<>(length);
    sets.add(AsSet.of(firstAsn));
    for (int i = 1; i < length; i++) {
      sets.add(AsSet.of(65000L + i));
    }
    return AsPath.of(sets);
  }

  @Test
  public void testOutboundDiffSliceMappingConflictingDiffsFailClosedAndProtocolAdapter() throws IOException {
    // 1. Outbound export diff on r1's R1_OUT_R2 / R1_OUT_R3 maps to receiving 2-stage slices
    //    Slice(r2) / Slice(r3), while ALL devices receive pure I/O BehaviorContracts!
    String r1 =
        "interface GigabitEthernet0/0\n ip address 10.0.12.1 255.255.255.252\n!\n"
            + "interface GigabitEthernet1/0\n ip address 10.0.13.1 255.255.255.252\n!\n"
            + "ip prefix-list PL_SHARED seq 5 permit 203.0.113.0/24\n"
            + "route-map R1_IN permit 10\n match ip address prefix-list PL_SHARED\n!\n"
            + "route-map R1_OUT_R2 permit 10\n match ip address prefix-list PL_SHARED\n!\n"
            + "route-map R1_OUT_R3 permit 10\n match ip address prefix-list PL_SHARED\n!\n"
            + "router bgp 100\n bgp router-id 1.1.1.1\n"
            + " neighbor 10.0.12.2 remote-as 200\n neighbor 10.0.12.2 route-map R1_IN in\n"
            + " neighbor 10.0.12.2 route-map R1_OUT_R2 out\n"
            + " neighbor 10.0.13.2 remote-as 300\n neighbor 10.0.13.2 route-map R1_IN in\n"
            + " neighbor 10.0.13.2 route-map R1_OUT_R3 out\n!\n";
    String r2 =
        "interface GigabitEthernet0/0\n ip address 10.0.12.2 255.255.255.252\n!\n"
            + "interface Loopback0\n ip address 203.0.113.1 255.255.255.0\n!\n"
            + "router bgp 200\n bgp router-id 2.2.2.2\n network 203.0.113.0 mask 255.255.255.0\n"
            + " neighbor 10.0.12.1 remote-as 100\n!\n";
    String r3 =
        "interface GigabitEthernet0/0\n ip address 10.0.13.2 255.255.255.252\n!\n"
            + "router bgp 300\n bgp router-id 3.3.3.3\n"
            + " neighbor 10.0.13.1 remote-as 100\n!\n";

    SimulationSnapshot snap = IosFixtures.routers(ImmutableMap.of("r1", r1, "r2", r2, "r3", r3));
    List<NetworkIntent> intents =
        ImmutableList.of(
            NetworkIntent.fromSpecPredicate(
                new SpecPredicate(Type.REACHABILITY, "r3", P, null, null, SourceLabel.INTACT)));
    SimulationResult sim =
        SymbolicRouteSimulator.simulate(snap, new PolicySliceInspector(snap), Collections.emptyList(), intents);
    assertTrue(sim.isFeasible());
    assertTrue(
        "r1 outbound R1_OUT_R3 must resolve to peer r3",
        sim.getBgpPeersForPolicy("r1", "OUT", "R1_OUT_R3").contains("r3"));
    assertTrue(
        "r1 outbound R1_OUT_R2 must resolve to peer r2",
        sim.getBgpPeersForPolicy("r1", "OUT", "R1_OUT_R2").contains("r2"));

    // 2. R3-08 Fail-Closed: conflicting diffs on the same SupportKey MUST NEVER fall back to raw diffs!
    TransferRouteDiff.RepairObject rmObj =
        TransferRouteDiff.RepairObject.existingRouteMap("r1", "R1_IN", ChannelKind.EBGP, "in");
    TransferRouteDiff block = TransferRouteDiff.bgpFilter(rmObj, P, false, null);
    TransferRouteDiff allow = TransferRouteDiff.bgpFilter(rmObj, P, true, null);
    SimulationResult conflictSim =
        SymbolicRouteSimulator.simulate(
            snap, new PolicySliceInspector(snap), ImmutableList.of(block, allow), intents);
    assertFalse("Conflicting diffs must fail closed in simulator", conflictSim.isSupportedByCapabilityProfile());
    CertifiedContract.SynthesisBundle conflictSyn =
        CertifiedContract.synthesizeAndCertify(
            sim, ImmutableList.of(block, allow), intents, Collections.emptyList());
    org.junit.Assert.assertEquals(CertificationStatus.UNSUPPORTED, conflictSyn.getStatus());

    // 3. R3-12 + ProtocolAdapter: overflow-safe prepend window & eBGP vs iBGP pullback rules.
    ProtocolAdapter.PrependWindow emptyRange =
        ProtocolAdapter.computePrependWindow(0L, Op.GE, 20L);
    assertFalse("GE +20 exceeds MAX_PREPEND=16 -> must be infeasible (not empty [20,16])", emptyRange.feasible);
    ProtocolAdapter.PrependWindow overflow =
        ProtocolAdapter.computePrependWindow(1L, Op.GE, Long.MAX_VALUE);
    assertFalse("Long.MAX_VALUE delta must not overflow into negative feasible range", overflow.feasible);
    org.junit.Assert.assertEquals(
        ProtocolAdapter.PullbackDisposition.BLOCKED_AT_BOUNDARY,
        ProtocolAdapter.pullbackDisposition(ProtocolAdapter.ProtocolKind.EBGP, Field.LOCAL_PREF));
    org.junit.Assert.assertEquals(
        ProtocolAdapter.PullbackDisposition.PASSES_THROUGH,
        ProtocolAdapter.pullbackDisposition(ProtocolAdapter.ProtocolKind.IBGP, Field.LOCAL_PREF));
    org.junit.Assert.assertEquals(
        ProtocolAdapter.PullbackDisposition.DIRECT_EXPORT_ONLY,
        ProtocolAdapter.pullbackDisposition(ProtocolAdapter.ProtocolKind.EBGP, Field.MED));
  }

  @Test
  public void testPrefixIncrementalWavefrontMatchesFullSimAndGeneralizedDeltaAttributes()
      throws IOException {
    // 1. Prefix-incremental forward wavefront: changing ONLY P on a 2-prefix BGP topology must
    //    simulate ONLY 1 dirty BGP prefix (skipping untouched Q!) while matching full simulation
    //    100% identically in RIB, BGP best, FIB acyclicity, and certified contracts!
    String r1 =
        "interface GigabitEthernet0/0\n ip address 10.0.12.1 255.255.255.252\n!\n"
            + "interface Loopback0\n ip address 203.0.113.1 255.255.255.0\n!\n"
            + "interface Loopback1\n ip address 198.51.100.1 255.255.255.0\n!\n"
            + "router bgp 100\n bgp router-id 1.1.1.1\n"
            + " network 203.0.113.0 mask 255.255.255.0\n"
            + " network 198.51.100.0 mask 255.255.255.0\n"
            + " neighbor 10.0.12.2 remote-as 200\n!\n";
    String r2 =
        "interface GigabitEthernet0/0\n ip address 10.0.12.2 255.255.255.252\n!\n"
            + "router bgp 200\n bgp router-id 2.2.2.2\n"
            + " neighbor 10.0.12.1 remote-as 100\n!\n";

    SimulationSnapshot snap = IosFixtures.routers(ImmutableMap.of("r1", r1, "r2", r2));
    PolicySliceInspector insp = new PolicySliceInspector(snap);
    List<NetworkIntent> intents =
        ImmutableList.of(
            NetworkIntent.fromSpecPredicate(
                new SpecPredicate(Type.ISOLATION, "r2", P, null, null, SourceLabel.BROKEN_REMOVED)),
            NetworkIntent.fromSpecPredicate(
                new SpecPredicate(Type.REACHABILITY, "r2", Q, null, null, SourceLabel.INTACT)));

    SimulationResult baseline =
        SymbolicRouteSimulator.simulate(snap, insp, Collections.emptyList(), intents);
    org.junit.Assert.assertEquals("Baseline must simulate both BGP prefixes", 2, baseline.getSimulatedBgpPrefixCount());

    TransferRouteDiff blockP =
        TransferRouteDiff.bgpFilter(
            TransferRouteDiff.RepairObject.newPeerPolicy("r2", "r1", ChannelKind.EBGP, "in"),
            P,
            false,
            new TransferRouteDiff.LogicalPolicy(
                "r2",
                "peer(r1,in)",
                TransferRouteDiff.CreationMode.CREATE,
                TransferRouteDiff.BaselineBehavior.PERMIT_ALL_IDENTITY,
                "SL_IN_r1",
                null,
                ImmutableList.of("r1")));
    SimulationResult full =
        SymbolicRouteSimulator.simulate(snap, insp, ImmutableList.of(blockP), intents);
    SimulationResult inc =
        SymbolicRouteSimulator.simulate(snap, insp, ImmutableList.of(blockP), intents, baseline);

    org.junit.Assert.assertEquals(
        "Incremental wavefront must simulate ONLY dirty prefix P (not untouched Q!)",
        1,
        inc.getSimulatedBgpPrefixCount());
    assertTrue("Incremental sim must be feasible", inc.isFeasible());
    org.junit.Assert.assertEquals(full.isFeasible(), inc.isFeasible());
    org.junit.Assert.assertEquals(full.getConvergedRibDiffCount(), inc.getConvergedRibDiffCount());
    org.junit.Assert.assertEquals(full.getMainRib().get(P).keySet(), inc.getMainRib().get(P).keySet());
    org.junit.Assert.assertEquals(full.getMainRib().get(Q).keySet(), inc.getMainRib().get(Q).keySet());
    CertifiedContract.SynthesisBundle incSyn =
        CertifiedContract.synthesizeAndCertify(inc, ImmutableList.of(blockP), intents, ImmutableList.of(intents.get(0)));
    assertTrue("Incremental wavefront contracts must fully certify: " + incSyn.getCertificationErrors(), incSyn.isFullyCertified());

    // 2. Generalized ProtocolAdapter-driven DELTA handler:
    //    (a) ObservationRef enforces RFC 4271 at construction time (forbids eBGP LOCAL_PREF adv!);
    //    (b) eBGP MED export delta returns a local SET_MED option;
    //    (c) iBGP LOCAL_PREF delta returns a local SET_LOCAL_PREF option!
    boolean rejectedEbgpLp = false;
    try {
      ObservationRef.advertisement("r1", ChannelKind.EBGP, "r2", P, Field.LOCAL_PREF);
    } catch (IllegalArgumentException expected) {
      rejectedEbgpLp = true;
    }
    assertTrue("ObservationRef must forbid eBGP LOCAL_PREF per RFC 4271", rejectedEbgpLp);

    Map<String, LocalDeviceView> views =
        ImmutableMap.of(
            "r1", LocalDeviceView.extractForDevice(snap, insp, "r1", Collections.emptyList(), Collections.emptyList()),
            "r2", LocalDeviceView.extractForDevice(snap, insp, "r2", Collections.emptyList(), Collections.emptyList()));
    SymbolicNegotiator neg = new SymbolicNegotiator(views);

    ObservationRef r1EbgpMed = ObservationRef.advertisement("r1", ChannelKind.EBGP, "r2", P, Field.MED);
    NegotiationReply ebgpMedRep =
        neg.dispatchRequest(
            new NegotiationRequest(
                "q_ebgp_med",
                "r2",
                "r1",
                1,
                P,
                ImmutableList.of(DeltaRequirement.deltaFromBaseline(r1EbgpMed, Op.EQ, 25L))));
    assertThat("eBGP MED export delta must return local SET_MED option", ebgpMedRep.getStatus(), is(ReplyStatus.OPTIONS));
    assertTrue(
        "Option must use SET_MED",
        ebgpMedRep.getOptions().get(0).getLocalDiffs().stream()
            .anyMatch(d -> d.getOperation() == TransferRouteDiff.OperationKind.SET_MED));

    ObservationRef r1IbgpLp = ObservationRef.advertisement("r1", ChannelKind.IBGP, "r2", P, Field.LOCAL_PREF);
    NegotiationReply ibgpLpRep =
        neg.dispatchRequest(
            new NegotiationRequest(
                "q_ibgp_lp",
                "r2",
                "r1",
                1,
                P,
                ImmutableList.of(DeltaRequirement.deltaFromBaseline(r1IbgpLp, Op.EQ, 50L))));
    assertThat("iBGP LOCAL_PREF delta must return local SET_LOCAL_PREF option", ibgpLpRep.getStatus(), is(ReplyStatus.OPTIONS));
    assertTrue(
        "Option must use SET_LOCAL_PREF",
        ibgpLpRep.getOptions().get(0).getLocalDiffs().stream()
            .anyMatch(d -> d.getOperation() == TransferRouteDiff.OperationKind.SET_LOCAL_PREF));
  }

  private static CertifiedContract makeContract(
      String owner,
      java.util.Collection<AffineConstraint> assumptions,
      java.util.Collection<AffineConstraint> guarantees) {
    BehaviorContract bc =
        new BehaviorContract(
            owner,
            "default",
            CapabilityProfile.PROFILE_VERSION,
            false,
            Collections.emptySet(),
            Collections.emptySet(),
            Collections.emptySet(),
            assumptions,
            guarantees,
            Collections.emptySet(),
            Collections.emptyMap(),
            Collections.emptyList());
    RealizabilityCertificate cert =
        new RealizabilityCertificate(
            Collections.emptyList(), Collections.emptySet(), CertificationStatus.UNKNOWN, Collections.emptyList());
    return new CertifiedContract(bc, cert);
  }
}
