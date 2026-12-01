package org.batfish.minesweeper.smt;

import static org.batfish.minesweeper.smt.ProgrammableTransferTest.*;
import static org.junit.Assert.*;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableSet;
import com.microsoft.z3.*;
import java.io.IOException;
import java.util.*;
import org.batfish.datamodel.*;
import org.batfish.datamodel.bgp.Ipv4UnicastAddressFamily;
import org.batfish.datamodel.routing_policy.RoutingPolicy;
import org.batfish.datamodel.routing_policy.expr.*;
import org.batfish.datamodel.routing_policy.statement.*;
import org.batfish.minesweeper.Graph;
import org.batfish.minesweeper.question.HeaderQuestion;
import org.junit.Rule;
import org.junit.Test;
import org.junit.rules.TemporaryFolder;

/** Two guarded prefixes, two explicit parent references, native P/Q and one shared NEW. */
public final class ProgrammableRoutingPolicyTest {
  @Rule public TemporaryFolder temp = new TemporaryFolder();

  private Graph graph(boolean export) throws IOException {
    return graph(export, false);
  }

  private Graph graph(boolean export, boolean realized) throws IOException {
    return graph(export, realized, false);
  }

  private Graph graph(boolean export, boolean realized, boolean sharedOriginal) throws IOException {
    return FullEncodingTest.graph(
        temp,
        false,
        false,
        nodes -> {
          Configuration r0 = nodes.get(0);
          for (String name : new String[] {"P", "Q"}) {
            r0.getRouteFilterLists()
                .put(
                    name,
                    new RouteFilterList(
                        name,
                        ImmutableList.of(
                            new RouteFilterLine(
                                LineAction.PERMIT,
                                IpWildcard.parse(
                                    name.equals("P") ? "198.51.100.0/24" : "203.0.113.0/24"),
                                new SubRange(24, 24)))));
            RoutingPolicy.builder()
                .setOwner(r0)
                .setName(name)
                .setStatements(
                    ImmutableList.of(
                        new If(
                            new MatchPrefixSet(
                                DestinationNetwork.instance(), new NamedPrefixSet(name)),
                            ImmutableList.of(Statements.ExitAccept.toStaticStatement()),
                            ImmutableList.of(Statements.ExitReject.toStaticStatement()))))
                .build();
          }
          for (int i = 1; i <= 2; i++) {
            Ipv4UnicastAddressFamily.Builder family = Ipv4UnicastAddressFamily.builder();
            if (export) family.setExportPolicy(i == 1 || sharedOriginal ? "P" : "Q");
            else family.setImportPolicy(i == 1 || sharedOriginal ? "P" : "Q");
            if (realized && i == 1) {
              RoutingPolicy.builder()
                  .setOwner(r0)
                  .setName("REALIZED")
                  .setStatements(ImmutableList.of(Statements.ExitAccept.toStaticStatement()))
                  .build();
              if (export) family.setExportPolicy("REALIZED");
              else family.setImportPolicy("REALIZED");
            }
            BgpActivePeerConfig.builder()
                .setBgpProcess(r0.getDefaultVrf().getBgpProcess())
                .setLocalAs(65000L)
                .setRemoteAs(65000L + i)
                .setLocalIp(Ip.parse("10.0." + i + ".1"))
                .setPeerAddress(Ip.parse("10.0." + i + ".2"))
                .setIpv4UnicastAddressFamily(family.build())
                .build();
          }
        });
  }

  private Encoder encode(boolean separateObjects, boolean export) throws IOException {
    return encode(separateObjects, export, false);
  }

  private Encoder encode(boolean separateObjects, boolean export, boolean sharedOriginal)
      throws IOException {
    java.nio.file.Files.createDirectories(
        java.nio.file.Paths.get(System.getenv("SMT_DIRECTORY_PREFIX")));
    Encoder.createOutputDirectory();
    HeaderQuestion q = new HeaderQuestion();
    q.setFullRepair(true);
    q.setDstIps(
        ImmutableSet.of(IpWildcard.parse("203.0.113.0/24"), IpWildcard.parse("198.51.100.0/24")));
    Encoder e = new Encoder(graph(export, false, sharedOriginal), q, ImmutableSet.of());
    ModuleInvocation.Direction direction =
        export ? ModuleInvocation.Direction.EXPORT : ModuleInvocation.Direction.IMPORT;
    e.getMainSlice()
        .addRoutingPolicyReference("r0", "to-r1", direction, ImmutableList.of("Q"), "NEW");
    e.getMainSlice()
        .addRoutingPolicyReference(
            "r0",
            "to-r2",
            direction,
            ImmutableList.of(sharedOriginal ? "Q" : "P"),
            separateObjects ? "OTHER" : "NEW");
    e.computeEncoding();
    return e;
  }

  private Encoder nativeEncoder(boolean realized) throws IOException {
    Encoder.createOutputDirectory();
    HeaderQuestion q = new HeaderQuestion();
    q.setFullEncoding(true);
    q.setDstIps(
        ImmutableSet.of(IpWildcard.parse("203.0.113.0/24"), IpWildcard.parse("198.51.100.0/24")));
    Encoder e = new Encoder(graph(false, realized), q, ImmutableSet.of());
    e.computeEncoding();
    return e;
  }

  private static List<ModuleInvocation> targets(Encoder e, boolean export) {
    List<ModuleInvocation> result = new ArrayList<>();
    for (ModuleInvocation call : e.getMainSlice().getModuleInvocations()) {
      if (call.getEdge().getRouter().equals("r0")
          && call.getDirection()
              == (export ? ModuleInvocation.Direction.EXPORT : ModuleInvocation.Direction.IMPORT))
        result.add(call);
    }
    result.sort(Comparator.comparing(c -> c.getEdge().getStart().getName()));
    assertEquals(2, result.size());
    return result;
  }

  private static BoolExpr context(Encoder e, int firstChoice, int secondChoice, boolean export) {
    Context c = e.getCtx();
    List<BoolExpr> parts = new ArrayList<>();
    parts.add(c.mkAnd(e.getSolver().getAssertions()));
    parts.add(environment(e));
    List<ModuleInvocation> selected = targets(e, export);
    for (ModuleInvocation call : e.getMainSlice().getModuleInvocations()) {
      if (!selected.contains(call)) parts.add(c.mkNot(call.getProgrammable().getEnabled()));
    }
    for (ProgrammablePrefixSet object : e.getMainSlice().getProgrammablePrefixSets())
      parts.add(c.mkNot(object.getEnabled()));
    for (ProgrammableCommunitySet object : e.getMainSlice().getProgrammableCommunitySets())
      parts.add(c.mkNot(object.getEnabled()));
    List<ProgrammableReference> refs = e.getMainSlice().getRoutingPolicyReferences();
    for (int i = 0; i < 2; i++) {
      int value = i == 0 ? firstChoice : secondChoice;
      parts.add(c.mkEq(refs.get(i).getChoice(), c.mkInt(value)));
      parts.add(c.mkEq(refs.get(i).getEnabled(), c.mkBool(value != 0)));
    }
    return c.mkAnd(parts.toArray(new BoolExpr[0]));
  }

  private static BoolExpr isTarget(Encoder e) {
    Context c = e.getCtx();
    return c.mkEq(
        c.mkBVAND(e.getMainSlice().getSymbolicPacket().getDstIp(), c.mkBV(0xffffff00L, 32)),
        c.mkBV(0xcb007100L, 32));
  }

  private static BoolExpr goals(Encoder e) {
    Context c = e.getCtx();
    BoolExpr second = c.mkBoolConst("0_CONTROL-FORWARDING_r0_to-r2");
    BoolExpr protectedGoal = (BoolExpr) guarantee(e).substitute(second, c.mkNot(second));
    return (BoolExpr) c.mkITE(isTarget(e), guarantee(e), protectedGoal);
  }

  private static Set<Expr> variables(Expr formula) {
    Set<Expr> seen = new HashSet<>(), result = new HashSet<>();
    Deque<Expr> queue = new ArrayDeque<>();
    queue.add(formula);
    while (!queue.isEmpty()) {
      Expr term = queue.remove();
      if (!seen.add(term)) continue;
      if (term.isConst()
          && !term.isNumeral()
          && !term.toString().equals("true")
          && !term.toString().equals("false")) result.add(term);
      Collections.addAll(queue, term.getArgs());
    }
    return result;
  }

  @Test
  public void testSharedNativeAlternativeAndFreshCandidateAcrossBothPrefixes() throws IOException {
    Encoder e = encode(false, false);
    try {
      Context c = e.getCtx();
      BoolExpr goal = goals(e);
      assertEquals(1, e.getMainSlice().getFreshRoutingPolicies().size());
      assertEquals(2, e.getMainSlice().getFreshRoutingPolicies().get(0).getCalls().size());
      check(c, Status.SATISFIABLE, context(e, 0, 0, false), c.mkNot(isTarget(e)), goal);
      check(c, Status.UNSATISFIABLE, context(e, 0, 0, false), isTarget(e), goal);
      // Selecting existing Q fixes the target but removes the protected route.
      check(c, Status.SATISFIABLE, context(e, 1, 0, false), isTarget(e), goal);
      check(c, Status.SATISFIABLE, context(e, 1, 0, false), c.mkNot(goal));
      // Same input to the same NEW cannot accept on one parent and reject on another.
      check(c, Status.UNSATISFIABLE, context(e, 2, 2, false), c.mkNot(isTarget(e)), goal);
      ModuleInvocation first = targets(e, false).get(0);
      // Selected-native metadata must switch with the actual native relation.
      BoolExpr selectedAccept = first.getEncoding().getPolicyResult().getPermitted();
      check(c, Status.UNSATISFIABLE, context(e, 1, 0, false), isTarget(e), c.mkNot(selectedAccept));
      check(c, Status.UNSATISFIABLE, context(e, 1, 0, false), c.mkNot(isTarget(e)), selectedAccept);
      RouteInterface out = first.getOutput();
      BoolExpr candidate =
          c.mkAnd(
              out.getPermitted(),
              c.mkEq(out.getMetric(), c.mkInt(3)),
              c.mkEq(out.getMed(), c.mkInt(0)),
              c.mkEq(out.getLocalPref(), c.mkInt(100)));
      BoolExpr chosen = c.mkAnd(context(e, 2, 0, false), candidate);
      check(c, Status.SATISFIABLE, chosen, goal);
      check(c, Status.UNSATISFIABLE, chosen, c.mkNot(goal));
      save("route_map_reference_original_encoding.smt2", c, context(e, 0, 0, false));
      save("route_map_reference_modified_encoding.smt2", c, c.mkAnd(e.getSolver().getAssertions()));
      save("route_map_reference_functional_base.smt2", c, context(e, 2, 0, false));
      save("route_map_reference_functional_seed.smt2", c, c.mkAnd(context(e, 2, 0, false), goal));
      save("route_map_reference_candidate_no_bad.smt2", c, c.mkAnd(chosen, c.mkNot(goal)));
    } finally {
      e.getCtx().close();
    }
  }

  @Test
  public void testDistinctFreshObjectsCanDiverge() throws IOException {
    Encoder e = encode(true, false);
    try {
      assertEquals(2, e.getMainSlice().getFreshRoutingPolicies().size());
      check(
          e.getCtx(),
          Status.SATISFIABLE,
          context(e, 2, 2, false),
          e.getCtx().mkNot(isTarget(e)),
          goals(e));
    } finally {
      e.getCtx().close();
    }
  }

  @Test
  public void testOriginallySharedPolicyCanSplitOneParentWithoutHarmingProtectedEcmp()
      throws IOException {
    Encoder e = encode(false, false, true);
    try {
      Context c = e.getCtx();
      BoolExpr second = c.mkBoolConst("0_CONTROL-FORWARDING_r0_to-r2");
      BoolExpr targetOnlyFirst = (BoolExpr) guarantee(e).substitute(second, c.mkNot(second));
      BoolExpr goal = (BoolExpr) c.mkITE(isTarget(e), targetOnlyFirst, guarantee(e));
      check(c, Status.SATISFIABLE, context(e, 0, 0, false), c.mkNot(isTarget(e)), goal);
      check(c, Status.UNSATISFIABLE, context(e, 0, 0, false), isTarget(e), goal);
      RouteInterface out = targets(e, false).get(0).getOutput();
      BoolExpr candidate =
          c.mkAnd(
              out.getPermitted(),
              c.mkEq(out.getMetric(), c.mkInt(3)),
              c.mkEq(out.getMed(), c.mkInt(0)),
              c.mkEq(out.getLocalPref(), c.mkInt(100)));
      check(c, Status.SATISFIABLE, context(e, 2, 0, false), candidate, goal);
      check(c, Status.UNSATISFIABLE, context(e, 2, 0, false), candidate, c.mkNot(goal));
      // Replacing the shared object at BOTH parents cannot implement the required asymmetry.
      check(c, Status.UNSATISFIABLE, context(e, 2, 2, false), isTarget(e), goal);
    } finally {
      e.getCtx().close();
    }
  }

  @Test
  public void testClosedModeNativeEquivalenceAndIndependentNativeRealization() throws IOException {
    Encoder e = encode(false, false);
    Encoder original = nativeEncoder(false);
    Encoder repaired = nativeEncoder(true);
    try {
      Context c = e.getCtx();
      BoolExpr nativeFormula =
          (BoolExpr) original.getCtx().mkAnd(original.getSolver().getAssertions()).translate(c);
      save("route_map_reference_native_original_encoding.smt2", c, nativeFormula);
      List<BoolExpr> modes = new ArrayList<>();
      for (ModuleInvocation call : e.getMainSlice().getModuleInvocations())
        modes.add(c.mkNot(call.getProgrammable().getEnabled()));
      for (ProgrammableReference ref : e.getMainSlice().getRoutingPolicyReferences())
        modes.add(c.mkNot(ref.getEnabled()));
      for (ProgrammablePrefixSet object : e.getMainSlice().getProgrammablePrefixSets())
        modes.add(c.mkNot(object.getEnabled()));
      BoolExpr closed =
          c.mkAnd(c.mkAnd(e.getSolver().getAssertions()), c.mkAnd(modes.toArray(new BoolExpr[0])));
      BoolExpr projected = project(c, closed, variables(nativeFormula));
      check(c, Status.UNSATISFIABLE, c.mkXor(nativeFormula, projected));
      Context rc = repaired.getCtx();
      BoolExpr nativeRepaired = rc.mkAnd(repaired.getSolver().getAssertions());
      check(rc, Status.SATISFIABLE, nativeRepaired, environment(repaired));
      check(
          rc,
          Status.UNSATISFIABLE,
          nativeRepaired,
          environment(repaired),
          rc.mkNot(goals(repaired)));
      save(
          "route_map_reference_native_realized_no_bad.smt2",
          rc,
          rc.mkAnd(nativeRepaired, environment(repaired), rc.mkNot(goals(repaired))));
    } finally {
      e.getCtx().close();
      original.getCtx().close();
      repaired.getCtx().close();
    }
  }

  @Test
  public void testExportReferencesUsePreparedInputsAndShareFreshObject() throws IOException {
    Encoder e = encode(false, true);
    try {
      Context c = e.getCtx();
      List<ModuleInvocation> calls = targets(e, true);
      List<BoolExpr> sameInput = new ArrayList<>();
      RouteInterface a = calls.get(0).getEncoding().getPolicyInput();
      RouteInterface b = calls.get(1).getEncoding().getPolicyInput();
      sameInput.add(c.mkEq(a.getPrefixLength(), b.getPrefixLength()));
      sameInput.add(c.mkEq(a.getMetric(), b.getMetric()));
      sameInput.add(c.mkEq(a.getMed(), b.getMed()));
      sameInput.add(c.mkEq(a.getLocalPref(), b.getLocalPref()));
      if (a.getCommunities() != null) sameInput.add(c.mkEq(a.getCommunities(), b.getCommunities()));
      BoolExpr bothActive = c.mkAnd(calls.get(0).getInvoked(), calls.get(1).getInvoked());
      // The shared relation itself is tested independently of topology feedback.
      BoolExpr consistent =
          c.mkAnd(
              e.getMainSlice()
                  .getFreshRoutingPolicies()
                  .get(0)
                  .consistencyConstraints(c)
                  .toArray(new BoolExpr[0]));
      check(
          c,
          Status.UNSATISFIABLE,
          consistent,
          bothActive,
          calls.get(0).getProgrammable().getEnabled(),
          calls.get(1).getProgrammable().getEnabled(),
          c.mkAnd(sameInput.toArray(new BoolExpr[0])),
          calls.get(0).getOutput().getPermitted(),
          c.mkNot(calls.get(1).getOutput().getPermitted()));
      // Receiver-local administrative distance is deliberately absent from the observer.
      assertFalse(consistent.toString().contains("adminDist"));
      ProgrammableRoutingPolicy mixed = new ProgrammableRoutingPolicy();
      mixed.addCall(calls.get(0));
      ModuleInvocation imported =
          e.getMainSlice().getModuleInvocations().stream()
              .filter(
                  call ->
                      call.getDirection() == ModuleInvocation.Direction.IMPORT
                          && call.getProgrammable() != null)
              .findFirst()
              .get();
      try {
        mixed.addCall(imported);
        fail("Mixed import/export sharing must await a separated policy-result boundary");
      } catch (IllegalArgumentException expected) {
        assertTrue(expected.getMessage().contains("direction"));
      }
    } finally {
      e.getCtx().close();
    }
  }
}
