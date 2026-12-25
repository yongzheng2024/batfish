package org.batfish.specloom.cli;

import com.fasterxml.jackson.databind.ObjectMapper;
import com.fasterxml.jackson.databind.SerializationFeature;
import com.google.common.collect.ImmutableSet;
import java.io.IOException;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.Paths;
import java.util.ArrayList;
import java.util.Collections;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.SortedMap;
import java.util.SortedSet;
import java.util.TreeMap;
import java.util.TreeSet;
import java.util.stream.Stream;
import org.batfish.datamodel.AbstractRoute;
import org.batfish.datamodel.BgpActivePeerConfig;
import org.batfish.datamodel.BgpProcess;
import org.batfish.datamodel.Bgpv4Route;
import org.batfish.datamodel.ConcreteInterfaceAddress;
import org.batfish.datamodel.Configuration;
import org.batfish.datamodel.Interface;
import org.batfish.datamodel.Ip;
import org.batfish.datamodel.IpWildcard;
import org.batfish.datamodel.Prefix;
import org.batfish.datamodel.RoutingProtocol;
import org.batfish.datamodel.Vrf;
import org.batfish.main.Batfish;
import org.batfish.main.BatfishTestUtils;
import org.batfish.main.TestrigText;
import org.batfish.specloom.Graph;
import org.batfish.specloom.question.HeaderQuestion;
import org.batfish.specloom.smt.ProgrammableRepair;
import org.batfish.starloom.core.CertifiedContract;
import org.batfish.starloom.core.CertifiedContract.BehaviorContract;
import org.batfish.starloom.core.CertifiedContract.PeerBoundaryAssumption;
import org.batfish.starloom.core.CertifiedContract.RouteCase;
import org.batfish.starloom.core.ObservationRef;
import org.batfish.starloom.core.SymbolicExpr.AffineConstraint;
import org.batfish.starloom.core.SymbolicExpr.Value;
import org.batfish.starloom.core.SymbolicRouteSimulator.ConvergedRoute;
import org.batfish.starloom.core.SymbolicRouteSimulator.SimulationResult;
import org.batfish.starloom.core.SymbolicStarLoomEngine;
import org.batfish.starloom.core.SymbolicStarLoomEngine.Config;
import org.batfish.starloom.core.SymbolicStarLoomEngine.EngineResult;
import org.batfish.starloom.core.SymbolicStarLoomEngine.SymbolicSolution;
import org.batfish.starloom.core.TransferRouteDiff;
import org.batfish.starloom.model.DeviceContract;
import org.batfish.starloom.model.SpecPredicate;
import org.batfish.starloom.model.StarLoomEdit;
import org.batfish.starloom.model.SymbolicConstraint;
import org.batfish.starloom.model.SymbolicConstraint.ConstraintValue;
import org.batfish.starloom.model.SymbolicConstraint.ObservationPoint;
import org.batfish.starloom.reactive.StarLoomEngine;
import org.batfish.starloom.reactive.StarLoomEngine.EngineConfig;
import org.batfish.starloom.reactive.StarLoomEngine.RepairSolution;
import org.batfish.starloom.reactive.StarLoomEngine.SearchMode;
import org.batfish.starloom.reactive.StarLoomEngine.StarLoomResult;
import org.batfish.starloom.sim.BatfishSimulationAdapter;
import org.batfish.starloom.sim.BatfishSimulationAdapter.SimulationSnapshot;
import org.batfish.starloom.sim.PolicySliceInspector;
import org.batfish.starloom.slice.SlicePartitioner.PartitionObject;
import org.batfish.starloom.slice.SlicePartitioner.RepairPartition;
import org.batfish.starloom.slice.SliceModel.SliceAction;
import org.batfish.starloom.slice.SliceNegotiator.SearchConfig;
import org.batfish.starloom.slice.SliceStarLoom;
import org.batfish.starloom.slice.SliceStarLoom.SliceResult;
import org.junit.rules.TemporaryFolder;

/**
 * End-to-end Step 1 (StarLoom multi-prefix Assume-Guarantee synthesis) + Step 2 (per-device
 * isolated multi-prefix SpecLoom slice export) CLI driver.
 */
public final class StarLoomHandoffExporter {

  private StarLoomHandoffExporter() {}

  public static void main(String[] args) throws Exception {
    Path configsDir = null;
    Path specsCsv = null;
    Path outputDir = null;
    String scenarioName = null;
    String engineMode = "clean";
    boolean exportAllSlices = false;
    int maxCost = 10;

    for (int i = 0; i < args.length; i++) {
      switch (args[i]) {
        case "--configs":
          configsDir = Paths.get(args[++i]).toAbsolutePath();
          break;
        case "--specs":
          specsCsv = Paths.get(args[++i]).toAbsolutePath();
          break;
        case "--output":
          outputDir = Paths.get(args[++i]).toAbsolutePath();
          break;
        case "--scenario":
          scenarioName = args[++i];
          break;
        case "--engine":
          engineMode = args[++i];
          break;
        case "--export-all-slices":
          exportAllSlices = true;
          break;
        case "--max-cost":
          maxCost = Integer.parseInt(args[++i]);
          break;
        default:
          throw new IllegalArgumentException("Unknown argument: " + args[i]);
      }
    }
    if (configsDir == null || specsCsv == null || outputDir == null) {
      throw new IllegalArgumentException(
          "Required: --configs <dir> --specs <csv> --output <dir> "
              + "[--scenario <name>] [--engine clean|legacy] [--max-cost <int>]");
    }
    if (scenarioName == null) {
      scenarioName = configsDir.getParent() != null
          ? configsDir.getParent().getFileName().toString()
          : "scenario";
    }
    String smtPrefix = System.getenv("SMT_DIRECTORY_PREFIX");
    if (smtPrefix == null || smtPrefix.trim().isEmpty()) {
      smtPrefix = outputDir.resolve("_smt_scratch").toAbsolutePath().toString();
    }
    Files.createDirectories(outputDir);
    Files.createDirectories(Paths.get(smtPrefix));

    if ("slice".equalsIgnoreCase(engineMode)) {
      runSliceCoreHandoff(
          configsDir, specsCsv, outputDir, scenarioName, maxCost, smtPrefix, exportAllSlices);
      return;
    }
    if ("clean".equalsIgnoreCase(engineMode)) {
      runCleanCoreHandoff(configsDir, specsCsv, outputDir, scenarioName, maxCost, smtPrefix);
      return;
    }

    long t0 = System.nanoTime();
    List<SpecPredicate> specs = SpecPredicate.loadCornettoCsv(specsCsv);
    SimulationSnapshot base = BatfishSimulationAdapter.simulateFromConfigsDir(configsDir);
    EngineConfig engineCfg =
        EngineConfig.builder()
            .setSearchMode(SearchMode.FIRST_OPTIMAL)
            .setMaxCost(maxCost)
            .build();
    StarLoomResult result = StarLoomEngine.solvePredicates(base, specs, engineCfg);
    long starloomMs = (System.nanoTime() - t0) / 1_000_000L;

    System.out.printf(
        "[StarLoom] scenario=%s solved=%s cost=%d solutions=%d sym=%d concrete=%d "
            + "violated=%d intact=%d time=%dms%n",
        scenarioName,
        result.isSolved(),
        result.getBestCost(),
        result.getSolutions().size(),
        result.getSymbolicSimulationsRun(),
        result.getConcreteSimulationsRun(),
        result.getInitiallyViolatedIntents().size(),
        result.getInitiallyIntactIntents().size(),
        starloomMs);

    if (!result.isSolved() || result.getBestSolution() == null) {
      throw new IllegalStateException(
          "StarLoom did not find a solution: termination=" + result.getTerminationReason());
    }

    RepairSolution sol = result.getBestSolution();
    System.out.printf(
        "[StarLoom] bestCost=%d contracts=%d witnessed=%s acyclic=%s%n",
        sol.getTotalCost(),
        sol.getContracts().size(),
        sol.isContractsWitnessed(),
        sol.isDependencyGraphAcyclic());
    for (StarLoomEdit edit : sol.getNormalizedEdits()) {
      System.out.println(
          "  EDIT: "
              + edit.getKind()
              + " "
              + edit.getDevice()
              + ":"
              + edit.getTargetObject()
              + " "
              + edit.getParams());
    }

    SimulationSnapshot effectiveSnap =
        sol.getRepairedSnapshot() != null ? sol.getRepairedSnapshot() : base;
    PolicySliceInspector baseInspector = new PolicySliceInspector(base);
    PolicySliceInspector repairedInspector =
        sol.getRepairedSnapshot() != null ? new PolicySliceInspector(sol.getRepairedSnapshot()) : null;

    List<Map<String, Object>> synthesisUnits = new ArrayList<>();
    Set<String> exportedUnitKeys = new TreeSet<>();
    Path unitsDir = outputDir.resolve("units");
    Files.createDirectories(unitsDir);

    for (DeviceContract contract : sol.getContracts().values()) {
      if (!contract.isModified()) {
        continue;
      }
      String device = contract.getDevice();
      String vrf = contract.getVrf();
      String unitId = device + "|" + vrf;
      exportedUnitKeys.add(unitId);

      Map<String, Object> unit = new LinkedHashMap<>();
      unit.put("unitId", unitId);
      unit.put("mode", "SINGLE_DEVICE");
      unit.put("devices", Collections.singletonList(device));
      unit.put("contracts", Collections.singletonList(serializeContract(contract)));
      unit.put(
          "peerBindings",
          buildPeerBindings(device, vrf, contract, base, effectiveSnap));
      synthesisUnits.add(unit);

      // Export isolated single-device multi-prefix SpecLoom slice
      Path devUnitDir = unitsDir.resolve(device);
      exportIsolatedDeviceSlice(configsDir, device, contract.getAllTargetPrefixes(), devUnitDir);
      Files.write(
          devUnitDir.resolve("contract_summary.txt"),
          contract.formatSummary().getBytes(StandardCharsets.UTF_8));
    }

    List<String> uncoveredConsumerSlices =
        findUncoveredConsumerSlices(sol, baseInspector, repairedInspector, exportedUnitKeys);

    Map<String, Object> handoff = new LinkedHashMap<>();
    handoff.put("schemaVersion", 1);
    handoff.put("scenario", scenarioName);
    handoff.put("starloomMs", starloomMs);
    handoff.put("bestCost", sol.getTotalCost());
    handoff.put("contractsWitnessed", sol.isContractsWitnessed());
    handoff.put("dependencyGraphAcyclic", sol.isDependencyGraphAcyclic());
    handoff.put("synthesisUnits", synthesisUnits);
    handoff.put("uncoveredConsumerSlices", uncoveredConsumerSlices);

    // Also export full-network zero-forall SpecLoom encoding covering the union of all unit
    // target prefixes, so Stage 2 can slice a true 2-stage router-local encoding
    // (peer OVERALL_BEST -> peer BGP_EXPORT -> local BGP_IMPORT -> local OVERALL_BEST).
    Set<Prefix> unionPrefixes = new TreeSet<>();
    for (DeviceContract contract : sol.getContracts().values()) {
      if (contract.isModified()) {
        unionPrefixes.addAll(contract.getAllTargetPrefixes());
      }
    }
    if (!unionPrefixes.isEmpty()) {
      exportGlobalNetwork(configsDir, unionPrefixes, outputDir.resolve("global"), smtPrefix);
    }

    ObjectMapper mapper = new ObjectMapper().enable(SerializationFeature.INDENT_OUTPUT);
    Path handoffPath = outputDir.resolve("handoff.json");
    mapper.writeValue(handoffPath.toFile(), handoff);
    System.out.printf(
        "[Handoff] Wrote %s (%d modified synthesis unit(s))%n",
        handoffPath, synthesisUnits.size());
  }

  private static Map<String, Object> serializeContract(DeviceContract contract) {
    Map<String, Object> out = new LinkedHashMap<>();
    out.put("device", contract.getDevice());
    out.put("vrf", contract.getVrf());

    List<Map<String, String>> repairedObjects = new ArrayList<>();
    for (String raw : contract.getRepairedObjects()) {
      String[] parts = raw.split("\\|", 3);
      if (parts.length == 3) {
        Map<String, String> item = new LinkedHashMap<>();
        item.put("device", parts[0]);
        item.put("kind", parts[1]);
        item.put("name", parts[2]);
        repairedObjects.add(item);
      }
    }
    out.put("repairedObjects", repairedObjects);

    List<String> repairPrefixes = new ArrayList<>();
    for (Prefix p : contract.getRepairPrefixes()) {
      repairPrefixes.add(p.toString());
    }
    out.put("repairPrefixes", repairPrefixes);

    List<String> protectedPrefixes = new ArrayList<>();
    for (Prefix p : contract.getProtectedPrefixes()) {
      protectedPrefixes.add(p.toString());
    }
    out.put("protectedPrefixes", protectedPrefixes);

    List<Map<String, Object>> assumptions = new ArrayList<>();
    for (SymbolicConstraint c : contract.getAssumptions()) {
      for (Prefix p : c.getLhs().getTarget().getMembers()) {
        assumptions.add(serializeConstraint(c, p));
      }
    }
    out.put("assumptions", assumptions);

    List<Map<String, Object>> guarantees = new ArrayList<>();
    for (SymbolicConstraint c : contract.getGuarantees()) {
      for (Prefix p : c.getLhs().getTarget().getMembers()) {
        guarantees.add(serializeConstraint(c, p));
      }
    }
    out.put("guarantees", guarantees);
    return out;
  }

  private static Map<String, Object> serializeConstraint(SymbolicConstraint c, Prefix prefix) {
    Map<String, Object> out = new LinkedHashMap<>();
    out.put("lhs", serializePoint(c.getLhs(), prefix));
    out.put("op", c.getOp().name());
    out.put("rhs", serializeValue(c.getRhs(), prefix));
    return out;
  }

  private static Map<String, Object> serializePoint(ObservationPoint pt, Prefix prefix) {
    Map<String, Object> out = new LinkedHashMap<>();
    out.put("vrf", pt.getVrf());
    out.put("device", pt.getDevice());
    out.put("stage", pt.getStage().name());
    out.put("prefix", prefix.toString());
    out.put("field", pt.getField().name());
    out.put("qualifier", pt.getQualifier());
    return out;
  }

  private static Map<String, Object> serializeValue(ConstraintValue val, Prefix prefix) {
    Map<String, Object> out = new LinkedHashMap<>();
    out.put("kind", val.getKind().name());
    switch (val.getKind()) {
      case BOOLEAN:
        out.put("value", val.getBoolValue());
        break;
      case LONG:
        out.put("value", val.getLongValue());
        break;
      case STRING:
        out.put("value", val.getStringValue());
        break;
      case PROTOCOL:
        out.put("value", val.getProtocolValue().name());
        break;
      case IP:
        out.put("value", val.getIpValue().toString());
        break;
      case COMMUNITY:
        out.put("value", val.getCommunityValue().toString());
        break;
      case COMMUNITY_SET:
        List<String> comms = new ArrayList<>();
        val.getCommunitySet().forEach(sc -> comms.add(sc.toString()));
        out.put("values", comms);
        break;
      case STRING_SET:
        out.put("values", new ArrayList<>(val.getStringSet()));
        break;
      case RELATIVE_REF:
        Prefix refPrefix =
            val.getRefPoint().getTarget().getMembers().size() == 1
                ? val.getRefPoint().getTarget().getRepresentative()
                : prefix;
        out.put("refPoint", serializePoint(val.getRefPoint(), refPrefix));
        out.put("offset", val.getOffset());
        break;
      default:
        throw new IllegalArgumentException("Unsupported ConstraintValue kind: " + val.getKind());
    }
    return out;
  }

  private static List<Map<String, Object>> buildPeerBindings(
      String device,
      String vrfName,
      DeviceContract contract,
      SimulationSnapshot base,
      SimulationSnapshot effectiveSnap) {
    Configuration localConf = base.getConfigurations().get(device);
    if (localConf == null) {
      return Collections.emptyList();
    }
    Vrf vrf = localConf.getVrfs().get(vrfName);
    BgpProcess bgp = vrf != null ? vrf.getBgpProcess() : null;
    if (bgp == null) {
      return Collections.emptyList();
    }
    Map<Ip, Set<String>> ipOwners = base.getIpOwners();
    SortedSet<Prefix> allPrefixes = contract.getAllTargetPrefixes();
    List<Map<String, Object>> bindings = new ArrayList<>();

    for (BgpActivePeerConfig peer : bgp.getActiveNeighbors().values()) {
      Ip peerIp = peer.getPeerAddress();
      if (peerIp == null) {
        continue;
      }
      String localInterface = findLocalInterfaceForPeer(localConf, vrfName, peerIp);
      String peerDevice = findPeerDevice(ipOwners, peerIp, device);
      String peerInterface = "";
      if (peerDevice != null) {
        Configuration peerConf = base.getConfigurations().get(peerDevice);
        if (peerConf != null) {
          peerInterface = findInterfaceOwningIp(peerConf, vrfName, peerIp);
        }
      }
      long localAsn = peer.getLocalAs() != null ? peer.getLocalAs() : 0L;
      long peerAsn =
          peer.getRemoteAsns().enumerate().isEmpty()
              ? 0L
              : peer.getRemoteAsns().enumerate().iterator().next();
      boolean isIbgp = localAsn != 0L && localAsn == peerAsn;

      // Determine prefixes genuinely advertised by peerDevice -> localDevice, plus boundary
      // loop-prevention CONTROL-FORWARDING state and winning protocol on peerDevice per prefix.
      Set<String> advertised = new LinkedHashSet<>();
      Map<String, Boolean> peerForwardsToLocalByPrefix = new LinkedHashMap<>();
      Map<String, String> peerProtocolByPrefix = new LinkedHashMap<>();
      if (peerDevice != null) {
        Ip localIp = peer.getLocalIp();
        Set<Prefix> bgpAdvertisable = new LinkedHashSet<>();
        Set<Prefix> bgpLearnedFromLocal = new LinkedHashSet<>();
        for (Bgpv4Route br : effectiveSnap.getBgpRoutes(peerDevice, vrfName)) {
          if (!allPrefixes.contains(br.getNetwork())) {
            continue;
          }
          boolean fromLocal =
              (localAsn != 0L && br.getAsPath().containsAs(localAsn))
                  || (localIp != null && localIp.equals(br.getNextHopIp()));
          if (fromLocal) {
            bgpLearnedFromLocal.add(br.getNetwork());
            continue;
          }
          bgpAdvertisable.add(br.getNetwork());
        }
        Map<Prefix, String> bestProto = new LinkedHashMap<>();
        for (AbstractRoute r : effectiveSnap.getMainRibRoutes(peerDevice, vrfName)) {
          if (!allPrefixes.contains(r.getNetwork())) {
            continue;
          }
          if (r.getProtocol() == RoutingProtocol.BGP || r.getProtocol() == RoutingProtocol.IBGP) {
            if (bgpAdvertisable.contains(r.getNetwork())) {
              advertised.add(r.getNetwork().toString());
              bestProto.putIfAbsent(r.getNetwork(), "BGP");
            }
          } else {
            if (bgpAdvertisable.contains(r.getNetwork())
                || isOriginatedInBgp(effectiveSnap.getConfigurations().get(peerDevice), r.getNetwork())) {
              advertised.add(r.getNetwork().toString());
              if (r.getProtocol() == RoutingProtocol.STATIC) {
                bestProto.put(r.getNetwork(), "STATIC");
              } else if (r.getProtocol() == RoutingProtocol.CONNECTED) {
                bestProto.putIfAbsent(r.getNetwork(), "CONNECTED");
              } else if (r.getProtocol() == RoutingProtocol.OSPF) {
                bestProto.putIfAbsent(r.getNetwork(), "OSPF");
              }
            }
          }
        }
        // Also include any prefix where A_R explicitly says peer PRESENT == true
        for (SymbolicConstraint a : contract.getAssumptions()) {
          if (peerDevice.equals(a.getLhs().getDevice())
              && a.getLhs().getField() == SymbolicConstraint.RouteField.PRESENT
              && a.getRhs().getKind() == ConstraintValue.Kind.BOOLEAN
              && Boolean.TRUE.equals(a.getRhs().getBoolValue())) {
            for (Prefix mp : a.getLhs().getTarget().getMembers()) {
              advertised.add(mp.toString());
              bestProto.putIfAbsent(mp, "BGP");
            }
          }
        }
        for (Prefix p : allPrefixes) {
          String pStr = p.toString();
          boolean adv = advertised.contains(pStr);
          // Peer forwards back to localDevice on p if its route was learned via localDevice
          // and it is not independently advertising p to localDevice.
          boolean fwdToLocal = !adv && bgpLearnedFromLocal.contains(p);
          peerForwardsToLocalByPrefix.put(pStr, fwdToLocal);
          peerProtocolByPrefix.put(pStr, bestProto.getOrDefault(p, adv ? "BGP" : "NONE"));
        }
      }

      Long peerRouterId = null;
      if (peerDevice != null) {
        Configuration peerConf = base.getConfigurations().get(peerDevice);
        if (peerConf != null
            && peerConf.getVrfs().containsKey(vrfName)
            && peerConf.getVrfs().get(vrfName).getBgpProcess() != null) {
          Ip rid = peerConf.getVrfs().get(vrfName).getBgpProcess().getRouterId();
          if (rid != null) {
            peerRouterId = rid.asLong();
          }
        }
      }

      Map<String, Object> b = new LinkedHashMap<>();
      b.put("localDevice", device);
      b.put("localInterface", localInterface);
      b.put("peerDevice", peerDevice != null ? peerDevice : peerIp.toString());
      b.put("peerInterface", peerInterface);
      b.put("peerIp", peerIp.toString());
      b.put("localAsn", localAsn);
      b.put("peerAsn", peerAsn);
      b.put("isIbgp", isIbgp);
      b.put("asPathDelta", isIbgp ? 0 : 1);
      if (peerRouterId != null) {
        b.put("peerRouterId", peerRouterId);
      }
      b.put("advertisedPrefixes", new ArrayList<>(new TreeSet<>(advertised)));
      b.put("peerForwardsToLocalByPrefix", peerForwardsToLocalByPrefix);
      b.put("peerProtocolByPrefix", peerProtocolByPrefix);
      bindings.add(b);
    }
    return bindings;
  }

  private static boolean isOriginatedInBgp(Configuration peerConf, Prefix prefix) {
    if (peerConf == null) {
      return false;
    }
    return Graph.getOriginatedNetworks(peerConf, org.batfish.specloom.Protocol.BGP)
        .contains(prefix);
  }

  private static String findInterfaceOwningIp(
      Configuration conf, String vrfName, Ip ip) {
    for (Interface iface : conf.getAllInterfaces(vrfName).values()) {
      ConcreteInterfaceAddress addr = iface.getConcreteAddress();
      if (addr != null && addr.getIp().equals(ip)) {
        return iface.getName();
      }
    }
    return "";
  }

  private static void exportGlobalNetwork(
      Path configsDir, Set<Prefix> prefixes, Path globalOutDir, String smtPrefix) throws Exception {
    SortedMap<String, byte[]> configBytes = new TreeMap<>();
    try (Stream<Path> files = Files.list(configsDir)) {
      List<Path> list = new ArrayList<>();
      files.filter(Files::isRegularFile).forEach(list::add);
      Collections.sort(list);
      for (Path p : list) {
        configBytes.put(p.getFileName().toString(), Files.readAllBytes(p));
      }
    }
    Set<IpWildcard> dstIps = new LinkedHashSet<>();
    for (Prefix p : prefixes) {
      dstIps.add(IpWildcard.parse(p.toString()));
    }
    TestrigText testrig = TestrigText.builder().setConfigurationBytes(configBytes).build();
    TemporaryFolder temp = new TemporaryFolder();
    temp.create();
    try {
      long t0 = System.nanoTime();
      Batfish batfish = BatfishTestUtils.getBatfishFromTestrigText(testrig, temp);
      Graph graph = new Graph(batfish, batfish.getSnapshot());
      HeaderQuestion question = new HeaderQuestion();
      question.setFullEncoding(true);
      question.setDstIps(dstIps);
      ProgrammableRepair.export(graph, question, ImmutableSet.of(), globalOutDir);
      // Copy latest 0_smt_history_enums.txt from smtPrefix scratch dir if present
      copyLatestHistoryEnums(Paths.get(smtPrefix), globalOutDir.resolve("0_smt_history_enums.txt"));
      long ms = (System.nanoTime() - t0) / 1_000_000L;
      System.out.printf(
          "[SpecLoom Global] devices=%d prefixes=%d time=%dms -> %s%n",
          configBytes.size(), dstIps.size(), ms, globalOutDir);
    } finally {
      temp.delete();
    }
  }

  private static void copyLatestHistoryEnums(Path smtScratchDir, Path destFile) throws IOException {
    if (!Files.isDirectory(smtScratchDir)) {
      return;
    }
    Path latest = null;
    try (Stream<Path> dirs = Files.list(smtScratchDir)) {
      List<Path> list = new ArrayList<>();
      dirs.filter(Files::isDirectory).forEach(list::add);
      Collections.sort(list);
      for (Path d : list) {
        Path cand = d.resolve("0_smt_history_enums.txt");
        if (Files.isRegularFile(cand)) {
          latest = cand;
        }
      }
    }
    if (latest != null) {
      Files.copy(latest, destFile, java.nio.file.StandardCopyOption.REPLACE_EXISTING);
    }
  }

  private static String findLocalInterfaceForPeer(
      Configuration localConf, String vrfName, Ip peerIp) {
    for (Interface iface : localConf.getAllInterfaces(vrfName).values()) {
      ConcreteInterfaceAddress addr = iface.getConcreteAddress();
      if (addr != null && addr.getPrefix().containsIp(peerIp)) {
        return iface.getName();
      }
    }
    return "";
  }

  private static String findPeerDevice(
      Map<Ip, Set<String>> ipOwners, Ip peerIp, String localDevice) {
    Set<String> owners = ipOwners.get(peerIp);
    if (owners == null) {
      return null;
    }
    for (String owner : owners) {
      if (!owner.equals(localDevice)) {
        return owner;
      }
    }
    return null;
  }

  private static void runCleanCoreHandoff(
      Path configsDir,
      Path specsCsv,
      Path outputDir,
      String scenarioName,
      int maxCost,
      String smtPrefix)
      throws Exception {
    long t0 = System.nanoTime();
    List<SpecPredicate> specs = SpecPredicate.loadCornettoCsv(specsCsv);
    SimulationSnapshot base = BatfishSimulationAdapter.simulateFromConfigsDir(configsDir);
    Config cfg = new Config(Math.max(12, maxCost), 80, 3, 4, 256, true, 1);
    EngineResult result = SymbolicStarLoomEngine.solvePredicates(base, specs, cfg);
    long starloomMs = (System.nanoTime() - t0) / 1_000_000L;

    System.out.printf(
        "[StarLoom CleanCore] scenario=%s solved=%s status=%s sims=%d msgs=%d time=%dms%n",
        scenarioName,
        result.isSolved(),
        result.getTerminationStatus(),
        result.getSimulationsRun(),
        result.getMessagesDispatched(),
        starloomMs);

    if (!result.isSolved() || result.getBestSolution() == null) {
      throw new IllegalStateException(
          "StarLoom CleanCore did not find a solution: status="
              + result.getTerminationStatus()
              + " diagnostics="
              + result.getDiagnostics());
    }

    SymbolicSolution sol = result.getBestSolution();
    SimulationResult sim = sol.getSimulationResult();
    System.out.printf(
        "[StarLoom CleanCore] bestCost=%s ribDiff=%d certStatus=%s certified=%s fibAcyclic=%s modifiedSlices=%s%n",
        sol.getCost(),
        sol.getConvergedRibDiffCount(),
        sol.getContracts().getStatus(),
        sol.getContracts().isFullyCertified(),
        sol.getContracts().isFibAcyclic(),
        sol.getContracts().getModifiedSlices());
    for (TransferRouteDiff d : sol.getDiffs()) {
      System.out.println("  WITNESS_DIFF: " + d);
    }

    List<Map<String, Object>> synthesisUnits = new ArrayList<>();
    Path unitsDir = outputDir.resolve("units");
    Files.createDirectories(unitsDir);
    Set<Prefix> unionPrefixes = new TreeSet<>();

    for (CertifiedContract cc : sol.getContracts().getContractsByDevice().values()) {
      if (!cc.isModified()) {
        continue;
      }
      BehaviorContract bc = cc.getBehaviorContract();
      String device = bc.getOwner();
      String vrf = bc.getVrf();
      String unitId = device + "|" + vrf;

      Set<Prefix> allTargetPrefixes = new TreeSet<>();
      allTargetPrefixes.addAll(bc.getRepairPrefixes());
      allTargetPrefixes.addAll(bc.getProtectedPrefixes());
      unionPrefixes.addAll(allTargetPrefixes);

      Map<String, Object> unit = new LinkedHashMap<>();
      unit.put("unitId", unitId);
      unit.put("mode", "SINGLE_DEVICE");
      unit.put("devices", Collections.singletonList(device));
      unit.put("contracts", Collections.singletonList(serializeCleanContract(cc)));
      unit.put(
          "peerBindings",
          buildCleanPeerBindings(device, vrf, cc, allTargetPrefixes, base, sim));
      synthesisUnits.add(unit);

      Path devUnitDir = unitsDir.resolve(device);
      exportIsolatedDeviceSlice(configsDir, device, allTargetPrefixes, devUnitDir);
      Files.write(
          devUnitDir.resolve("contract_summary.txt"),
          formatCleanContractSummary(cc).getBytes(StandardCharsets.UTF_8));
    }

    if (!unionPrefixes.isEmpty()) {
      exportGlobalNetwork(configsDir, unionPrefixes, outputDir.resolve("global"), smtPrefix);
    }

    Map<String, Object> handoff = new LinkedHashMap<>();
    handoff.put("schemaVersion", 2);
    handoff.put("engine", "starloom_clean_core");
    handoff.put("scenario", scenarioName);
    handoff.put("starloomMs", starloomMs);
    handoff.put("bestCost", sol.getCost().getSupportWeight());
    handoff.put("contractsWitnessed", sol.getContracts().isFullyCertified());
    handoff.put("dependencyGraphAcyclic", sol.getContracts().isCompositionalDischargeCertified());
    handoff.put("fibAcyclic", sol.getContracts().isFibAcyclic());
    handoff.put("synthesisUnits", synthesisUnits);
    handoff.put("uncoveredConsumerSlices", Collections.emptyList());

    ObjectMapper mapper = new ObjectMapper().enable(SerializationFeature.INDENT_OUTPUT);
    Path handoffPath = outputDir.resolve("handoff.json");
    mapper.writeValue(handoffPath.toFile(), handoff);
    System.out.printf(
        "[Handoff CleanCore] Wrote %s (%d modified pure Router-Slice unit(s))%n",
        handoffPath, synthesisUnits.size());
  }

  private static void runSliceCoreHandoff(
      Path configsDir,
      Path specsCsv,
      Path outputDir,
      String scenarioName,
      int maxCost,
      String smtPrefix,
      boolean exportAllSlices)
      throws Exception {
    long t0 = System.nanoTime();
    List<SpecPredicate> specs = SpecPredicate.loadCornettoCsv(specsCsv);
    SimulationSnapshot base = BatfishSimulationAdapter.simulateFromConfigsDir(configsDir);
    SliceResult res =
        SliceStarLoom.solvePredicates(base, specs, new SearchConfig(Math.max(6, maxCost), 4, 200));
    long starloomMs = (System.nanoTime() - t0) / 1_000_000L;

    System.out.printf(
        "[StarLoom SlicePE] scenario=%s solved=%s expansions=%d sims=%d reqs=%d offers=%d replies=%d time=%dms%n",
        scenarioName,
        res.solved,
        res.negotiation.expansions,
        res.negotiation.simulations,
        res.negotiation.requestsTrace.size(),
        res.negotiation.offersTrace.size(),
        res.negotiation.repliesTrace.size(),
        starloomMs);

    if (!res.solved || res.contracts == null || res.negotiation.solution == null) {
      throw new IllegalStateException("StarLoom SlicePE did not find a solution");
    }
    for (SliceAction act : res.negotiation.solution.plan.actions) {
      System.out.println("  SLICE_ACTION: " + act);
    }

    List<Map<String, Object>> synthesisUnits = new ArrayList<>();
    List<Map<String, Object>> allSliceUnits = new ArrayList<>();
    Path unitsDir = outputDir.resolve("units");
    Files.createDirectories(unitsDir);
    Set<Prefix> unionPrefixes = new TreeSet<>(res.network.trackedPrefixes);

    for (CertifiedContract cc : res.contracts.getContractsByDevice().values()) {
      if (!cc.isModified() && !exportAllSlices) {
        continue;
      }
      BehaviorContract bc = cc.getBehaviorContract();
      String device = bc.getOwner();
      String vrf = bc.getVrf();
      String unitId = device + "|" + vrf;

      Set<Prefix> allTargetPrefixes = new TreeSet<>();
      allTargetPrefixes.addAll(bc.getRepairPrefixes());
      allTargetPrefixes.addAll(bc.getProtectedPrefixes());
      if (exportAllSlices) {
        allTargetPrefixes.addAll(res.network.trackedPrefixes);
      }
      unionPrefixes.addAll(allTargetPrefixes);

      Map<String, Object> serializedContract = serializeCleanContract(cc);
      if (exportAllSlices) {
        // Ensure all tracked prefixes appear in protectedPrefixes for unchanged-slice Z3 audit.
        Set<String> repairSet = new TreeSet<>((List<String>) serializedContract.get("repairPrefixes"));
        Set<String> protSet = new TreeSet<>((List<String>) serializedContract.get("protectedPrefixes"));
        for (Prefix p : allTargetPrefixes) {
          if (!repairSet.contains(p.toString())) {
            protSet.add(p.toString());
          }
        }
        serializedContract.put("protectedPrefixes", new ArrayList<>(protSet));
      }

      Map<String, Object> unit = new LinkedHashMap<>();
      unit.put("unitId", unitId);
      unit.put("mode", "SINGLE_DEVICE");
      unit.put("modified", cc.isModified());
      unit.put("devices", Collections.singletonList(device));
      unit.put("contracts", Collections.singletonList(serializedContract));
      unit.put(
          "peerBindings",
          buildCleanPeerBindings(device, vrf, cc, allTargetPrefixes, base, null));
      List<RepairPartition> devPartitions =
          res.partitionsByDevice.getOrDefault(device, com.google.common.collect.ImmutableList.of());
      unit.put("repairPartitions", serializeRepairPartitions(devPartitions));
      allSliceUnits.add(unit);
      if (cc.isModified()) {
        synthesisUnits.add(unit);
        Path devUnitDir = unitsDir.resolve(device);
        exportIsolatedDeviceSlice(configsDir, device, allTargetPrefixes, devUnitDir);
        StringBuilder summary = new StringBuilder(formatCleanContractSummary(cc));
        if (!devPartitions.isEmpty()) {
          summary.append("  repairPartitions (StarLoom Component 3):\n");
          for (RepairPartition part : devPartitions) {
            summary.append("    ").append(part.formatSummary()).append('\n');
          }
        }
        Files.write(
            devUnitDir.resolve("contract_summary.txt"),
            summary.toString().getBytes(StandardCharsets.UTF_8));
      }
    }

    if (!unionPrefixes.isEmpty()) {
      exportGlobalNetwork(configsDir, unionPrefixes, outputDir.resolve("global"), smtPrefix);
    }

    Map<String, Object> handoff = new LinkedHashMap<>();
    handoff.put("schemaVersion", 2);
    handoff.put("engine", "starloom_slice_pe");
    handoff.put("scenario", scenarioName);
    handoff.put("starloomMs", starloomMs);
    handoff.put("bestCost", res.negotiation.solution.plan.totalCost());
    handoff.put("contractsWitnessed", res.contracts.isFullyCertified());
    handoff.put("dependencyGraphAcyclic", res.contracts.isCompositionalDischargeCertified());
    handoff.put("fibAcyclic", res.contracts.isFibAcyclic());
    handoff.put("synthesisUnits", synthesisUnits);
    if (exportAllSlices) {
      handoff.put("allSliceUnits", allSliceUnits);
    }
    handoff.put("uncoveredConsumerSlices", Collections.emptyList());

    ObjectMapper mapper = new ObjectMapper().enable(SerializationFeature.INDENT_OUTPUT);
    Path handoffPath = outputDir.resolve("handoff.json");
    mapper.writeValue(handoffPath.toFile(), handoff);
    System.out.printf(
        "[Handoff SlicePE] Wrote %s (%d modified unit(s), %d total slice unit(s))%n",
        handoffPath, synthesisUnits.size(), allSliceUnits.size());
  }

  private static List<Map<String, Object>> serializeRepairPartitions(
      List<RepairPartition> partitions) {
    List<Map<String, Object>> out = new ArrayList<>();
    for (RepairPartition part : partitions) {
      Map<String, Object> m = new LinkedHashMap<>();
      m.put("partitionId", part.partitionId);
      m.put("device", part.device);
      m.put("hasRepair", part.hasRepair);
      List<String> rp = new ArrayList<>();
      for (Prefix p : part.repairPrefixes) {
        rp.add(p.toString());
      }
      List<String> pp = new ArrayList<>();
      for (Prefix p : part.protectedPrefixes) {
        pp.add(p.toString());
      }
      List<String> ap = new ArrayList<>();
      for (Prefix p : part.allPrefixes) {
        ap.add(p.toString());
      }
      m.put("repairPrefixes", rp);
      m.put("protectedPrefixes", pp);
      m.put("allPrefixes", ap);
      m.put("activeEdges", new ArrayList<>(part.activeEdges));
      m.put("affectedEdges", new ArrayList<>(part.affectedEdges));
      List<Map<String, String>> objs = new ArrayList<>();
      for (PartitionObject obj : part.objects) {
        Map<String, String> om = new LinkedHashMap<>();
        om.put("device", obj.device);
        om.put("kind", obj.kind);
        om.put("name", obj.name);
        objs.add(om);
      }
      List<Map<String, String>> affObjs = new ArrayList<>();
      for (PartitionObject obj : part.affectedEdgeObjects) {
        Map<String, String> om = new LinkedHashMap<>();
        om.put("device", obj.device);
        om.put("kind", obj.kind);
        om.put("name", obj.name);
        affObjs.add(om);
      }
      List<Map<String, String>> shared = new ArrayList<>();
      for (PartitionObject obj : part.sharedObjects) {
        Map<String, String> om = new LinkedHashMap<>();
        om.put("device", obj.device);
        om.put("kind", obj.kind);
        om.put("name", obj.name);
        shared.add(om);
      }
      m.put("objects", objs);
      m.put("affectedEdgeObjects", affObjs);
      m.put("sharedObjects", shared);
      out.add(m);
    }
    return out;
  }

  private static Map<String, Object> serializeCleanContract(CertifiedContract cc) {
    BehaviorContract bc = cc.getBehaviorContract();
    Map<String, Object> out = new LinkedHashMap<>();
    out.put("device", bc.getOwner());
    out.put("vrf", bc.getVrf());
    // Pure Router-Slice contract: leave repairedObjects empty so SpecLoom discovers and evaluates
    // ALL repairable configuration objects inside Slice(R) without artificial object lock-in!
    out.put("repairedObjects", Collections.emptyList());
    out.put("affectedEdges", new ArrayList<>(bc.getAffectedEdges()));

    Set<Prefix> repairSet = new TreeSet<>(bc.getRepairPrefixes());
    List<String> repairPrefixes = new ArrayList<>();
    for (Prefix p : repairSet) {
      repairPrefixes.add(p.toString());
    }
    out.put("repairPrefixes", repairPrefixes);

    List<String> protectedPrefixes = new ArrayList<>();
    for (Prefix p : bc.getProtectedPrefixes()) {
      if (!repairSet.contains(p)) {
        protectedPrefixes.add(p.toString());
      }
    }
    out.put("protectedPrefixes", protectedPrefixes);

    List<Map<String, Object>> assumptions = new ArrayList<>();
    for (AffineConstraint a : bc.getAssumptions()) {
      assumptions.add(serializeAffineConstraint(a));
    }
    out.put("assumptions", assumptions);

    List<Map<String, Object>> guarantees = new ArrayList<>();
    for (AffineConstraint g : bc.getGuarantees()) {
      guarantees.add(serializeAffineConstraint(g));
    }
    out.put("guarantees", guarantees);

    List<Map<String, Object>> ecmpTies = new ArrayList<>();
    int ecmpIdx = 0;
    for (Map.Entry<Prefix, com.google.common.collect.ImmutableList<RouteCase>> e :
        bc.getGuaranteedRouteCases().entrySet()) {
      if (e.getValue().size() >= 2) {
        ecmpIdx++;
        List<String> nextHops = new ArrayList<>();
        for (RouteCase rc : e.getValue()) {
          if (rc.getViaPeer() != null) {
            nextHops.add(rc.getViaPeer());
          }
        }
        Map<String, String> sharedSyms = new LinkedHashMap<>();
        sharedSyms.put("asPathLen", "L_" + ecmpIdx);
        sharedSyms.put("localPref", "P_" + ecmpIdx);
        sharedSyms.put("med", "M_" + ecmpIdx);
        Map<String, Object> tie = new LinkedHashMap<>();
        tie.put("prefix", e.getKey().toString());
        tie.put("nextHops", nextHops);
        tie.put("sharedSymbols", sharedSyms);
        tie.put("independentFields", Collections.singletonList("communities"));
        ecmpTies.add(tie);
      }
    }
    out.put("ecmpTies", ecmpTies);
    return out;
  }

  private static Map<String, Object> serializeAffineConstraint(AffineConstraint c) {
    Map<String, Object> out = new LinkedHashMap<>();
    out.put("lhs", serializeObservationRef(c.getLhs()));
    out.put("op", c.getOp().name());
    out.put("rhs", serializeAffineValue(c.getRhs()));
    return out;
  }

  private static Map<String, Object> serializeObservationRef(ObservationRef ref) {
    Map<String, Object> out = new LinkedHashMap<>();
    out.put("vrf", "default");
    out.put("device", ref.getOwner());
    out.put("stage", ref.getStage().name());
    out.put("prefix", ref.getPrefix().toString());
    out.put("field", ref.getField().name());
    out.put("qualifier", ref.getQualifier());
    return out;
  }

  private static Map<String, Object> serializeAffineValue(Value val) {
    Map<String, Object> out = new LinkedHashMap<>();
    out.put("kind", val.getKind().name());
    switch (val.getKind()) {
      case BOOLEAN:
        out.put("value", val.getBoolValue());
        break;
      case LONG:
        out.put("value", val.getLongValue());
        break;
      case COMMUNITY:
        out.put("value", val.getCommunityValue().matchString());
        break;
      case COMMUNITY_SET:
        List<String> comms = new ArrayList<>();
        for (org.batfish.datamodel.bgp.community.StandardCommunity c : val.getCommunitySet()) {
          comms.add(c.matchString());
        }
        out.put("values", comms);
        break;
      case STRING_SET:
        out.put("values", new ArrayList<>(val.getStringSet()));
        break;
      case RELATIVE_REF:
        out.put("refPoint", serializeObservationRef(val.getRefObs()));
        out.put("offset", val.getOffset());
        break;
      default:
        throw new IllegalArgumentException("Unsupported Affine Value kind: " + val.getKind());
    }
    return out;
  }

  private static List<Map<String, Object>> buildCleanPeerBindings(
      String device,
      String vrfName,
      CertifiedContract cc,
      Set<Prefix> allPrefixes,
      SimulationSnapshot base,
      SimulationResult sim) {
    Configuration localConf = base.getConfigurations().get(device);
    if (localConf == null) {
      return Collections.emptyList();
    }
    Vrf vrf = localConf.getVrfs().get(vrfName);
    BgpProcess bgp = vrf != null ? vrf.getBgpProcess() : null;
    if (bgp == null) {
      return Collections.emptyList();
    }

    // Index certified 1-hop PeerBoundaryAssumptions by (peer, prefix).
    Map<String, Map<Prefix, PeerBoundaryAssumption>> pbaByPeer = new TreeMap<>();
    for (PeerBoundaryAssumption pba : cc.getBehaviorContract().getPeerBoundaryAssumptions()) {
      pbaByPeer.computeIfAbsent(pba.getPeer(), k -> new TreeMap<>()).put(pba.getPrefix(), pba);
    }

    Map<Ip, Set<String>> ipOwners = base.getIpOwners();
    List<Map<String, Object>> bindings = new ArrayList<>();
    for (BgpActivePeerConfig peer : bgp.getActiveNeighbors().values()) {
      Ip peerIp = peer.getPeerAddress();
      if (peerIp == null) {
        continue;
      }
      String localInterface = findLocalInterfaceForPeer(localConf, vrfName, peerIp);
      String peerDevice = findPeerDevice(ipOwners, peerIp, device);
      String peerInterface = "";
      if (peerDevice != null) {
        Configuration peerConf = base.getConfigurations().get(peerDevice);
        if (peerConf != null) {
          peerInterface = findInterfaceOwningIp(peerConf, vrfName, peerIp);
        }
      }
      long localAsn = peer.getLocalAs() != null ? peer.getLocalAs() : 0L;
      long peerAsn =
          peer.getRemoteAsns().enumerate().isEmpty()
              ? 0L
              : peer.getRemoteAsns().enumerate().iterator().next();
      boolean isIbgp = localAsn != 0L && localAsn == peerAsn;

      Set<String> advertised = new TreeSet<>();
      Map<String, Boolean> peerForwardsToLocalByPrefix = new LinkedHashMap<>();
      Map<String, String> peerProtocolByPrefix = new LinkedHashMap<>();

      Map<Prefix, PeerBoundaryAssumption> pbaMap =
          peerDevice == null
              ? Collections.emptyMap()
              : pbaByPeer.getOrDefault(peerDevice, Collections.emptyMap());

      for (Prefix p : allPrefixes) {
        String pStr = p.toString();
        PeerBoundaryAssumption pba = pbaMap.get(p);
        boolean adv = pba != null && pba.getRole() == PeerBoundaryAssumption.Role.UPSTREAM_ADVERTISES;
        boolean fwdToLocal = pba != null && pba.isPeerForwardsToLocal();
        if (adv) {
          advertised.add(pStr);
        }
        peerForwardsToLocalByPrefix.put(pStr, fwdToLocal);

        String protoStr = "NONE";
        if (adv && peerDevice != null) {
          ConvergedRoute peerRib =
              sim != null
                  ? sim.getMainRib().getOrDefault(p, Collections.emptyMap()).get(peerDevice)
                  : null;
          if (peerRib != null) {
            if (peerRib.protocol == RoutingProtocol.CONNECTED) {
              protoStr = "CONNECTED";
            } else if (peerRib.protocol == RoutingProtocol.STATIC) {
              protoStr = "STATIC";
            } else if (peerRib.protocol == RoutingProtocol.OSPF) {
              protoStr = "OSPF";
            } else if (peerRib.protocol == RoutingProtocol.ISIS_L1
                || peerRib.protocol == RoutingProtocol.ISIS_L2) {
              protoStr = "ISIS";
            } else {
              protoStr = "BGP";
            }
          } else {
            protoStr = "BGP";
          }
        }
        peerProtocolByPrefix.put(pStr, protoStr);
      }

      Long peerRouterId = null;
      if (peerDevice != null) {
        Configuration peerConf = base.getConfigurations().get(peerDevice);
        if (peerConf != null
            && peerConf.getVrfs().containsKey(vrfName)
            && peerConf.getVrfs().get(vrfName).getBgpProcess() != null) {
          Ip rid = peerConf.getVrfs().get(vrfName).getBgpProcess().getRouterId();
          if (rid != null) {
            peerRouterId = rid.asLong();
          }
        }
      }

      Map<String, Object> b = new LinkedHashMap<>();
      b.put("localDevice", device);
      b.put("localInterface", localInterface);
      b.put("peerDevice", peerDevice != null ? peerDevice : peerIp.toString());
      b.put("peerInterface", peerInterface);
      b.put("peerIp", peerIp.toString());
      b.put("localAsn", localAsn);
      b.put("peerAsn", peerAsn);
      b.put("isIbgp", isIbgp);
      b.put("asPathDelta", isIbgp ? 0 : 1);
      if (peerRouterId != null) {
        b.put("peerRouterId", peerRouterId);
      }
      b.put("advertisedPrefixes", new ArrayList<>(advertised));
      b.put("peerForwardsToLocalByPrefix", peerForwardsToLocalByPrefix);
      b.put("peerProtocolByPrefix", peerProtocolByPrefix);
      bindings.add(b);
    }
    return bindings;
  }

  private static String formatCleanContractSummary(CertifiedContract cc) {
    BehaviorContract bc = cc.getBehaviorContract();
    StringBuilder sb = new StringBuilder();
    sb.append("BehaviorContract(")
        .append(bc.getOwner())
        .append(") [")
        .append(cc.getStatus())
        .append(bc.isModified() ? ", MODIFIED" : ", UNCHANGED")
        .append("]\n");
    if (!bc.getAffectedEdges().isEmpty()) {
      sb.append("  affectedEdges (hint): ").append(bc.getAffectedEdges()).append('\n');
    }
    sb.append("  repairPrefixes: ").append(bc.getRepairPrefixes()).append('\n');
    sb.append("  protectedPrefixes: ").append(bc.getProtectedPrefixes()).append('\n');
    sb.append("  assume (A_R) — relational & policy constraints:\n");
    for (AffineConstraint a : bc.getAssumptions()) {
      sb.append("    ").append(a).append('\n');
    }
    sb.append("  assume (A_R) — complete 1-hop peer boundary:\n");
    for (PeerBoundaryAssumption pba : bc.getPeerBoundaryAssumptions()) {
      sb.append("    peer=")
          .append(pba.getPeer())
          .append(" prefix=")
          .append(pba.getPrefix())
          .append(" role=")
          .append(pba.getRole())
          .append(" CF(")
          .append(pba.getPeer())
          .append("->")
          .append(bc.getOwner())
          .append(")=")
          .append(pba.isPeerForwardsToLocal());
      if (!pba.getPeerRouteCases().isEmpty()) {
        sb.append(" cases=");
        for (int i = 0; i < pba.getPeerRouteCases().size(); i++) {
          if (i > 0) {
            sb.append(" OR ");
          }
          sb.append(pba.getPeerRouteCases().get(i));
        }
      }
      sb.append('\n');
    }
    sb.append("  guarantee (G_R) — multipath best-route cases:\n");
    int ecmpIdx = 0;
    for (Map.Entry<Prefix, com.google.common.collect.ImmutableList<RouteCase>> e :
        bc.getGuaranteedRouteCases().entrySet()) {
      sb.append("    ").append(bc.getOwner()).append(".best[").append(e.getKey()).append("]: ");
      if (e.getValue().isEmpty()) {
        sb.append("ABSENT (present == false)");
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
      }
      sb.append('\n');
    }
    sb.append("  guarantee (G_R) — flat transfer & forwarding constraints:\n");
    for (AffineConstraint g : bc.getGuarantees()) {
      sb.append("    ").append(g).append('\n');
    }
    return sb.toString();
  }

  private static void exportIsolatedDeviceSlice(
      Path configsDir, String device, Set<Prefix> targetPrefixes, Path unitOutDir) throws Exception {
    SortedMap<String, byte[]> configBytes = new TreeMap<>();
    try (Stream<Path> files = Files.list(configsDir)) {
      List<Path> list = new ArrayList<>();
      files.filter(Files::isRegularFile).forEach(list::add);
      Collections.sort(list);
      for (Path p : list) {
        String fname = p.getFileName().toString();
        String baseName = fname.endsWith(".cfg") ? fname.substring(0, fname.length() - 4) : fname;
        if (baseName.equalsIgnoreCase(device)) {
          configBytes.put(fname, Files.readAllBytes(p));
        }
      }
    }
    if (configBytes.isEmpty()) {
      throw new IllegalArgumentException(
          "Could not find config file for device '" + device + "' in " + configsDir);
    }
    Set<IpWildcard> dstIps = new LinkedHashSet<>();
    for (Prefix p : targetPrefixes) {
      dstIps.add(IpWildcard.parse(p.toString()));
    }
    TestrigText testrig = TestrigText.builder().setConfigurationBytes(configBytes).build();
    TemporaryFolder temp = new TemporaryFolder();
    temp.create();
    try {
      long t0 = System.nanoTime();
      Batfish batfish = BatfishTestUtils.getBatfishFromTestrigText(testrig, temp);
      Graph graph = new Graph(batfish, batfish.getSnapshot());
      HeaderQuestion question = new HeaderQuestion();
      question.setFullEncoding(true);
      question.setDstIps(dstIps);
      ProgrammableRepair.export(graph, question, ImmutableSet.of(), unitOutDir);
      long ms = (System.nanoTime() - t0) / 1_000_000L;
      System.out.printf(
          "[SpecLoom Slice] device=%s prefixes=%d time=%dms -> %s%n",
          device, dstIps.size(), ms, unitOutDir);
    } finally {
      temp.delete();
    }
  }

  /**
   * Fail-closed coverage check: reports any downstream consumer slice affected by a modified
   * shared export object that was not exported as a synthesis unit.
   */
  private static List<String> findUncoveredConsumerSlices(
      RepairSolution sol,
      PolicySliceInspector baseInspector,
      PolicySliceInspector repairedInspector,
      Set<String> exportedUnitKeys) {
    Set<String> uncovered = new TreeSet<>();
    for (DeviceContract contract : sol.getContracts().values()) {
      if (!contract.isModified()) {
        continue;
      }
      for (String raw : contract.getRepairedObjects()) {
        String obj = raw.replace(':', '|');
        Set<String> slices = new TreeSet<>(baseInspector.getAffectedConsumerSlicesForConfig(obj));
        if (repairedInspector != null) {
          slices.addAll(repairedInspector.getAffectedConsumerSlicesForConfig(obj));
        }
        for (String sl : slices) {
          if (!exportedUnitKeys.contains(sl)) {
            uncovered.add(sl + " (via " + obj + ")");
          }
        }
      }
    }
    return new ArrayList<>(uncovered);
  }
}
