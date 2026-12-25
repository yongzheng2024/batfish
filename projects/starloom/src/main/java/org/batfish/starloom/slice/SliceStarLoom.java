package org.batfish.starloom.slice;

import static java.util.Objects.requireNonNull;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableSortedMap;
import java.nio.file.Path;
import java.nio.file.Paths;
import java.util.ArrayList;
import java.util.List;
import java.util.Map;
import javax.annotation.Nonnull;
import javax.annotation.Nullable;
import org.batfish.datamodel.Prefix;
import org.batfish.starloom.core.CertifiedContract;
import org.batfish.starloom.core.CertifiedContract.PeerBoundaryAssumption;
import org.batfish.starloom.core.CertifiedContract.RouteCase;
import org.batfish.starloom.core.CertifiedContract.SynthesisBundle;
import org.batfish.starloom.core.SymbolicExpr.AffineConstraint;
import org.batfish.starloom.model.SpecPredicate;
import org.batfish.starloom.sim.BatfishSimulationAdapter;
import org.batfish.starloom.sim.BatfishSimulationAdapter.SimulationSnapshot;
import org.batfish.starloom.slice.SlicePartitioner.RepairPartition;
import org.batfish.starloom.slice.SliceModel.LocalIntent;
import org.batfish.starloom.slice.SliceModel.SliceAction;
import org.batfish.starloom.slice.SliceNegotiator.NegotiationResult;
import org.batfish.starloom.slice.SliceNegotiator.SearchConfig;

/**
 * Clean public facade for the minimal eBGP {@code SlicePE + REQUEST | OFFER(side-effect) | REPLY}
 * StarLoom core.
 */
public final class SliceStarLoom {

  /** Complete output combining negotiation trace, winning actions, and certified A-G contracts. */
  public static final class SliceResult {
    public final boolean solved;
    @Nonnull public final SliceNetwork network;
    @Nonnull public final NegotiationResult negotiation;
    @Nullable public final SynthesisBundle contracts;
    @Nonnull public final ImmutableSortedMap<String, ImmutableList<RepairPartition>> partitionsByDevice;

    public SliceResult(
        boolean solved,
        @Nonnull SliceNetwork network,
        @Nonnull NegotiationResult negotiation,
        @Nullable SynthesisBundle contracts,
        @Nonnull Map<String, ImmutableList<RepairPartition>> partitionsByDevice) {
      this.solved = solved;
      this.network = requireNonNull(network, "network");
      this.negotiation = requireNonNull(negotiation, "negotiation");
      this.contracts = contracts;
      this.partitionsByDevice = ImmutableSortedMap.copyOf(partitionsByDevice);
    }

    /** Formats a human-readable summary of actions, message counts, and certified contracts. */
    @Nonnull
    public String formatSummary(boolean includeUnchangedSlices) {
      StringBuilder sb = new StringBuilder();
      sb.append("SliceStarLoom: solved=").append(solved);
      sb.append(" expansions=").append(negotiation.expansions);
      sb.append(" sims=").append(negotiation.simulations);
      sb.append(" requests=").append(negotiation.requestsTrace.size());
      sb.append(" offers=").append(negotiation.offersTrace.size());
      sb.append(" replies=").append(negotiation.repliesTrace.size()).append('\n');
      if (!solved || negotiation.solution == null || contracts == null) {
        return sb.toString();
      }
      sb.append("  cost=").append(negotiation.solution.plan.totalCost());
      sb.append(" certified=").append(contracts.isFullyCertified());
      sb.append(" fibAcyclic=").append(contracts.isFibAcyclic()).append('\n');
      sb.append("  Actions:\n");
      for (SliceAction a : negotiation.solution.plan.actions) {
        sb.append("    - ").append(a).append('\n');
      }
      for (CertifiedContract cc : contracts.getContractsByDevice().values()) {
        if (!includeUnchangedSlices && !cc.isModified()) {
          continue;
        }
        sb.append("  BehaviorContract(")
            .append(cc.getOwner())
            .append(") [")
            .append(cc.isModified() ? "MODIFIED" : "UNCHANGED")
            .append("]:\n");
        if (!cc.getAffectedEdges().isEmpty()) {
          sb.append("    affectedEdges: ").append(cc.getAffectedEdges()).append('\n');
        }
        ImmutableList<RepairPartition> devPartitions = partitionsByDevice.get(cc.getOwner());
        if (devPartitions != null && !devPartitions.isEmpty()) {
          sb.append("    repairPartitions:\n");
          for (RepairPartition part : devPartitions) {
            sb.append("      ").append(part.formatSummary()).append('\n');
          }
        }
        sb.append("    assume (A_R):\n");
        for (AffineConstraint a : cc.getAssumptions()) {
          sb.append("      ").append(a).append('\n');
        }
        sb.append("    peerBoundary:\n");
        for (PeerBoundaryAssumption pba :
            cc.getBehaviorContract().getPeerBoundaryAssumptions()) {
          sb.append("      ")
              .append(pba.getPeer())
              .append(" [")
              .append(pba.getPrefix())
              .append("] ")
              .append(pba.getRole())
              .append(" CF=")
              .append(pba.isPeerForwardsToLocal())
              .append('\n');
        }
        sb.append("    guarantee (G_R) RouteCases:\n");
        int ecmpIdx = 0;
        for (Map.Entry<Prefix, com.google.common.collect.ImmutableList<RouteCase>> e :
            cc.getBehaviorContract().getGuaranteedRouteCases().entrySet()) {
          sb.append("      ").append(cc.getOwner()).append(".best[").append(e.getKey()).append("]: ");
          if (e.getValue().isEmpty()) {
            sb.append("ABSENT\n");
          } else {
            for (int i = 0; i < e.getValue().size(); i++) {
              if (i > 0) {
                sb.append(" OR ");
              }
              sb.append(e.getValue().get(i));
            }
            if (e.getValue().size() >= 2) {
              ecmpIdx++;
              sb.append("  [ECMP tie: AS-len=L_")
                  .append(ecmpIdx)
                  .append(", LP=P_")
                  .append(ecmpIdx)
                  .append(", MED=M_")
                  .append(ecmpIdx)
                  .append(", comm=*]");
            }
            sb.append('\n');
          }
        }
        sb.append("    guarantee (G_R) flat:\n");
        for (AffineConstraint g : cc.getGuarantees()) {
          sb.append("      ").append(g).append('\n');
        }
      }
      return sb.toString();
    }
  }

  private SliceStarLoom() {}

  /** Solves Cornetto {@link SpecPredicate}s on a Batfish snapshot. */
  @Nonnull
  public static SliceResult solvePredicates(
      @Nonnull SimulationSnapshot snap,
      @Nonnull List<SpecPredicate> predicates,
      @Nonnull SearchConfig config) {
    List<LocalIntent> intents = new ArrayList<>(predicates.size());
    for (SpecPredicate p : predicates) {
      intents.add(LocalIntent.fromSpecPredicate(p));
    }
    return solveIntents(snap, intents, config);
  }

  /** Solves {@link LocalIntent}s on a Batfish snapshot. */
  @Nonnull
  public static SliceResult solveIntents(
      @Nonnull SimulationSnapshot snap,
      @Nonnull List<LocalIntent> intents,
      @Nonnull SearchConfig config) {
    SliceNetwork net = SliceNetwork.fromSnapshot(snap, intents);
    NegotiationResult neg = SliceNegotiator.solve(net, config);
    SynthesisBundle bundle = neg.solved ? SliceContractBuilder.buildContracts(net, neg) : null;
    ImmutableSortedMap<String, ImmutableList<RepairPartition>> partitions =
        bundle != null
            ? SlicePartitioner.partitionAll(net, neg, bundle)
            : ImmutableSortedMap.of();
    return new SliceResult(neg.solved, net, neg, bundle, partitions);
  }

  /** CLI entry point: {@code SliceStarLoom <configsDir> <specsCsv> [--all]}. */
  public static void main(String[] args) throws Exception {
    if (args.length < 2) {
      System.err.println("Usage: SliceStarLoom <configsDir> <specsCsv> [--all]");
      System.exit(2);
    }
    Path configsDir = Paths.get(args[0]);
    Path specsCsv = Paths.get(args[1]);
    boolean showAll = args.length >= 3 && "--all".equals(args[2]);
    SimulationSnapshot snap = BatfishSimulationAdapter.simulateFromConfigsDir(configsDir);
    List<SpecPredicate> specs = SpecPredicate.loadCornettoCsv(specsCsv);
    long t0 = System.currentTimeMillis();
    SliceResult res = solvePredicates(snap, specs, SearchConfig.defaults());
    long ms = System.currentTimeMillis() - t0;
    System.out.println("Elapsed: " + ms + " ms");
    System.out.print(res.formatSummary(showAll));
  }
}
