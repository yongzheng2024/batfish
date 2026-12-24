package org.batfish.starloom.core;

import java.nio.file.Path;
import java.nio.file.Paths;
import java.util.List;
import org.batfish.starloom.core.SymbolicExpr.AffineConstraint;
import org.batfish.starloom.core.SymbolicStarLoomEngine.Config;
import org.batfish.starloom.core.SymbolicStarLoomEngine.EngineResult;
import org.batfish.starloom.core.SymbolicStarLoomEngine.SymbolicSolution;
import org.batfish.starloom.model.SpecPredicate;
import org.batfish.starloom.reactive.StarLoomEngine;
import org.batfish.starloom.reactive.StarLoomEngine.EngineConfig;
import org.batfish.starloom.reactive.StarLoomEngine.SearchMode;
import org.batfish.starloom.reactive.StarLoomEngine.StarLoomResult;
import org.batfish.starloom.sim.BatfishSimulationAdapter;
import org.batfish.starloom.sim.BatfishSimulationAdapter.SimulationSnapshot;

/**
 * CLI runner comparing the new pure-symbolic {@link SymbolicStarLoomEngine} against the legacy
 * {@link StarLoomEngine} on real Batfish config directories and printing certified {@code A_R =>
 * G_R} contracts.
 */
public final class SymbolicStarLoomCli {

  private SymbolicStarLoomCli() {}

  public static void main(String[] args) throws Exception {
    if (args.length < 2) {
      System.err.println("Usage: SymbolicStarLoomCli <configsDir> <specsCsv> [--all]");
      System.exit(2);
    }
    Path configsDir = Paths.get(args[0]);
    Path specsCsv = Paths.get(args[1]);
    boolean printAll = args.length >= 3 && "--all".equals(args[2]);
    List<SpecPredicate> specs = SpecPredicate.loadCornettoCsv(specsCsv);
    SimulationSnapshot base = BatfishSimulationAdapter.simulateFromConfigsDir(configsDir);

    System.out.println("============================================================");
    System.out.println("Scenario: " + configsDir + " | Specs: " + specsCsv + " (" + specs.size() + ")");
    System.out.println("============================================================");

    // 1. Run new Clean Core SymbolicStarLoomEngine.
    long t0 = System.currentTimeMillis();
    EngineResult coreRes = SymbolicStarLoomEngine.solvePredicates(base, specs, Config.defaults());
    long coreMs = System.currentTimeMillis() - t0;

    System.out.println("\n[Clean Core SymbolicStarLoomEngine]");
    System.out.println(
        "  solved="
            + coreRes.isSolved()
            + " status="
            + coreRes.getTerminationStatus()
            + " timeMs="
            + coreMs
            + " sims="
            + coreRes.getSimulationsRun()
            + " msgs="
            + coreRes.getMessagesDispatched());
    if (!coreRes.getDiagnostics().isEmpty()) {
      System.out.println("  diagnostics=" + coreRes.getDiagnostics());
    }
    if (coreRes.isSolved()) {
      SymbolicSolution sol = coreRes.getBestSolution();
      System.out.println(
          "  bestCost="
              + sol.getCost()
              + " ribDiff="
              + sol.getConvergedRibDiffCount()
              + " certStatus="
              + sol.getContracts().getStatus()
              + " certified="
              + sol.getContracts().isFullyCertified()
              + " fibAcyclic="
              + sol.getContracts().isFibAcyclic());
      System.out.println("  TransferRouteDiffs:");
      for (TransferRouteDiff d : sol.getDiffs()) {
        System.out.println("    - " + d);
      }
      System.out.println(
          printAll
              ? "  ALL Device CertifiedContracts (BehaviorContract + RealizabilityCertificate):"
              : "  Modified Device CertifiedContracts (BehaviorContract + RealizabilityCertificate):");
      for (CertifiedContract cc : sol.getContracts().getContractsByDevice().values()) {
        if (!printAll && !cc.isModified()) {
          continue;
        }
        System.out.println(
            "    BehaviorContract("
                + cc.getOwner()
                + ") ["
                + cc.getStatus()
                + (cc.isModified() ? ", MODIFIED" : ", UNCHANGED")
                + "]:");
        if (!cc.getAffectedEdges().isEmpty()) {
          System.out.println("      affectedEdges (hint): " + cc.getAffectedEdges());
        }
        System.out.println("      repairPrefixes: " + cc.getRepairPrefixes());
        System.out.println("      protectedPrefixes: " + cc.getProtectedPrefixes());
        System.out.println("      providerDependencies: " + cc.getCertificate().getProviderDependencies());
        System.out.println("      assume (A_R) — relational & policy constraints:");
        for (AffineConstraint a : cc.getAssumptions()) {
          System.out.println("        " + a);
        }
        System.out.println("      assume (A_R) — complete peer boundary (all peers x all prefixes):");
        for (CertifiedContract.PeerBoundaryAssumption pba :
            cc.getBehaviorContract().getPeerBoundaryAssumptions()) {
          StringBuilder sb = new StringBuilder();
          sb.append("        peer=")
              .append(pba.getPeer())
              .append(" prefix=")
              .append(pba.getPrefix())
              .append(" role=")
              .append(pba.getRole())
              .append(" CF(")
              .append(pba.getPeer())
              .append("->")
              .append(cc.getOwner())
              .append(")=")
              .append(pba.isPeerForwardsToLocal());
          if (!pba.getPeerRouteCases().isEmpty()) {
            sb.append(" cases=");
            for (int ci = 0; ci < pba.getPeerRouteCases().size(); ci++) {
              if (ci > 0) {
                sb.append(" OR ");
              }
              sb.append(pba.getPeerRouteCases().get(ci));
            }
          }
          System.out.println(sb);
        }
        System.out.println("      guarantee (G_R) — multipath best-route cases (OR branches):");
        for (java.util.Map.Entry<org.batfish.datamodel.Prefix, com.google.common.collect.ImmutableList<CertifiedContract.RouteCase>> e :
            cc.getBehaviorContract().getGuaranteedRouteCases().entrySet()) {
          StringBuilder sb = new StringBuilder();
          sb.append("        ").append(cc.getOwner()).append(".best[").append(e.getKey()).append("]: ");
          if (e.getValue().isEmpty()) {
            sb.append("ABSENT (present == false)");
          } else {
            for (int ci = 0; ci < e.getValue().size(); ci++) {
              if (ci > 0) {
                sb.append(" OR ");
              }
              sb.append(e.getValue().get(ci));
            }
          }
          System.out.println(sb);
        }
        System.out.println("      guarantee (G_R) — flat transfer & forwarding constraints:");
        for (AffineConstraint g : cc.getGuarantees()) {
          System.out.println("        " + g);
        }
      }
    }

    // 2. Compare with legacy StarLoomEngine.
    long t1 = System.currentTimeMillis();
    StarLoomResult legacyRes =
        StarLoomEngine.solvePredicates(
            base,
            specs,
            EngineConfig.builder().setSearchMode(SearchMode.FIRST_OPTIMAL).setMaxCost(10).build());
    long legacyMs = System.currentTimeMillis() - t1;
    System.out.println("\n[Legacy StarLoomEngine]");
    System.out.println(
        "  solved="
            + legacyRes.isSolved()
            + " timeMs="
            + legacyMs
            + " bestCost="
            + legacyRes.getBestCost()
            + " symSims="
            + legacyRes.getSymbolicSimulationsRun()
            + " concreteSims="
            + legacyRes.getConcreteSimulationsRun());
    if (legacyRes.isSolved()) {
      System.out.println("  Edits: " + legacyRes.getBestSolution().getNormalizedEdits());
    }
  }
}
