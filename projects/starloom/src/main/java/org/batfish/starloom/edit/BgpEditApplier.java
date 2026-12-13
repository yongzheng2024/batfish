package org.batfish.starloom.edit;

import static com.google.common.base.Preconditions.checkArgument;

import com.google.common.collect.ImmutableList;
import java.util.ArrayList;
import java.util.Collections;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Locale;
import java.util.Map;
import java.util.Set;
import java.util.SortedMap;
import java.util.SortedSet;
import java.util.TreeSet;
import javax.annotation.Nonnull;
import javax.annotation.Nullable;
import org.batfish.datamodel.BgpActivePeerConfig;
import org.batfish.datamodel.BgpProcess;
import org.batfish.datamodel.ConcreteInterfaceAddress;
import org.batfish.datamodel.Configuration;
import org.batfish.datamodel.Edge;
import org.batfish.datamodel.Interface;
import org.batfish.datamodel.Ip;
import org.batfish.datamodel.Names;
import org.batfish.datamodel.OriginType;
import org.batfish.datamodel.Prefix;
import org.batfish.datamodel.PrefixRange;
import org.batfish.datamodel.PrefixSpace;
import org.batfish.datamodel.RoutingProtocol;
import org.batfish.datamodel.Topology;
import org.batfish.datamodel.Vrf;
import org.batfish.datamodel.bgp.AddressFamilyCapabilities;
import org.batfish.datamodel.bgp.Ipv4UnicastAddressFamily;
import org.batfish.datamodel.routing_policy.RoutingPolicy;
import org.batfish.datamodel.routing_policy.expr.BooleanExpr;
import org.batfish.datamodel.routing_policy.expr.BooleanExprs;
import org.batfish.datamodel.routing_policy.expr.CallExpr;
import org.batfish.datamodel.routing_policy.expr.Conjunction;
import org.batfish.datamodel.routing_policy.expr.DestinationNetwork;
import org.batfish.datamodel.routing_policy.expr.Disjunction;
import org.batfish.datamodel.routing_policy.expr.ExplicitPrefixSet;
import org.batfish.datamodel.routing_policy.expr.LiteralOrigin;
import org.batfish.datamodel.routing_policy.expr.MatchPrefixSet;
import org.batfish.datamodel.routing_policy.expr.MatchProtocol;
import org.batfish.datamodel.routing_policy.expr.Not;
import org.batfish.datamodel.routing_policy.expr.SelfNextHop;
import org.batfish.datamodel.routing_policy.expr.WithEnvironmentExpr;
import org.batfish.datamodel.routing_policy.statement.If;
import org.batfish.datamodel.routing_policy.statement.SetNextHop;
import org.batfish.datamodel.routing_policy.statement.SetOrigin;
import org.batfish.datamodel.routing_policy.statement.Statement;
import org.batfish.datamodel.routing_policy.statement.Statements;
import org.batfish.starloom.model.StarLoomEdit;
import org.batfish.starloom.sim.BatfishSimulationAdapter;

/**
 * {@link EditApplier} for {@link StarLoomEdit.Domain#BGP}: eBGP and iBGP peer creation, BGP network
 * origination, and peer import/export routing policy attachment and detachment.
 */
public final class BgpEditApplier implements EditApplier {

  @Override
  @Nonnull
  public StarLoomEdit.Domain getDomain() {
    return StarLoomEdit.Domain.BGP;
  }

  @Override
  public boolean supports(@Nonnull StarLoomEdit.Kind kind) {
    return kind.getDomain() == StarLoomEdit.Domain.BGP;
  }

  @Override
  public void apply(
      @Nonnull SortedMap<String, Configuration> configs,
      @Nonnull Topology layer3Topology,
      @Nonnull StarLoomEdit edit) {
    Map<String, String> p = edit.getParams();
    switch (edit.getKind()) {
      case ADD_EBGP_PEER:
        applyAddEbgpPeer(configs, layer3Topology, edit.getDevice(), p.get("peerDevice"));
        break;
      case ADD_IBGP_PEER:
        applyAddIbgpPeer(
            configs,
            edit.getDevice(),
            p.get("peerDevice"),
            Boolean.parseBoolean(p.getOrDefault("nextHopSelf", "false")));
        break;
      case ADD_BGP_NETWORK:
        Configuration cfg = configs.get(edit.getDevice());
        checkArgument(cfg != null, "Unknown device: %s", edit.getDevice());
        applyAddBgpNetwork(cfg, Prefix.parse(p.get("prefix")));
        break;
      case ATTACH_PEER_POLICY:
        applyAttachPeerPolicy(
            configs,
            edit.getDevice(),
            p.getOrDefault("vrf", Configuration.DEFAULT_VRF_NAME),
            p.get("peerDevice"),
            p.get("direction"),
            p.get("routeMap"));
        break;
      case DETACH_PEER_POLICY:
        applyDetachPeerPolicy(
            configs,
            edit.getDevice(),
            p.getOrDefault("vrf", Configuration.DEFAULT_VRF_NAME),
            p.get("peerDevice"),
            p.get("direction"));
        break;
      default:
        throw new IllegalArgumentException("Unsupported BGP edit kind: " + edit.getKind());
    }
  }

  /**
   * Adds a BGP {@code network <prefix>} origination on {@code config} (Cisco IOS semantics).
   * Updates {@code bgpProcess.originationSpace}, {@code ~BGP_COMMON_EXPORT_POLICY:default~}, and
   * {@code bgpProcess.redistributionPolicy}.
   */
  private static void applyAddBgpNetwork(Configuration config, Prefix prefix) {
    Vrf vrf = config.getDefaultVrf();
    BgpProcess bgp = vrf.getBgpProcess();
    checkArgument(bgp != null, "No BGP process on %s", config.getHostname());

    PrefixSpace space = bgp.getOriginationSpace();
    space.addPrefix(prefix);

    BooleanExpr networkCondition = buildIosNetworkCondition(prefix);

    String commonExportName = Names.generatedBgpCommonExportPolicyName(vrf.getName());
    RoutingPolicy commonExport = config.getRoutingPolicies().get(commonExportName);
    if (commonExport != null) {
      appendNetworkOriginCondition(commonExport, networkCondition);
    }

    String redistName = bgp.getRedistributionPolicy();
    RoutingPolicy redist = redistName == null ? null : config.getRoutingPolicies().get(redistName);
    if (redist == null) {
      String generatedRedist = String.format("~BGP_REDISTRIBUTION~%s~", vrf.getName());
      redist =
          RoutingPolicy.builder()
              .setName(generatedRedist)
              .setOwner(config)
              .setStatements(
                  new ArrayList<>(
                      Collections.singletonList(
                          new If(
                              "Redistribute routes into BGP",
                              new Disjunction(
                                  new ArrayList<>(Collections.singletonList(networkCondition))),
                              ImmutableList.of(Statements.ExitAccept.toStaticStatement()),
                              ImmutableList.of(Statements.ExitReject.toStaticStatement())))))
              .build();
      config.getRoutingPolicies().put(generatedRedist, redist);
      bgp.setRedistributionPolicy(generatedRedist);
    } else {
      appendNetworkOriginCondition(redist, networkCondition);
    }
  }

  private static BooleanExpr buildIosNetworkCondition(Prefix prefix) {
    WithEnvironmentExpr we = new WithEnvironmentExpr();
    we.setExpr(BooleanExprs.TRUE);
    we.setPreStatements(
        ImmutableList.of(Statements.SetWriteIntermediateBgpAttributes.toStaticStatement()));
    we.setPostStatements(
        ImmutableList.of(Statements.UnsetWriteIntermediateBgpAttributes.toStaticStatement()));
    we.setPostTrueStatements(
        ImmutableList.of(
            Statements.SetReadIntermediateBgpAttributes.toStaticStatement(),
            new SetOrigin(new LiteralOrigin(OriginType.IGP, null))));
    return new Conjunction(
        ImmutableList.of(
            new MatchPrefixSet(
                DestinationNetwork.instance(),
                new ExplicitPrefixSet(new PrefixSpace(PrefixRange.fromPrefix(prefix)))),
            new Not(
                new MatchProtocol(
                    RoutingProtocol.BGP, RoutingProtocol.IBGP, RoutingProtocol.AGGREGATE)),
            we));
  }

  private static void appendNetworkOriginCondition(RoutingPolicy policy, BooleanExpr networkCond) {
    List<Statement> stmts = new ArrayList<>(policy.getStatements());
    for (int i = stmts.size() - 1; i >= 0; i--) {
      Statement s = stmts.get(i);
      if (s instanceof If) {
        If ifStmt = (If) s;
        if (acceptsInTrueBranch(ifStmt.getTrueStatements())) {
          BooleanExpr guard = ifStmt.getGuard();
          List<BooleanExpr> disjuncts = new ArrayList<>();
          if (guard instanceof Disjunction) {
            disjuncts.addAll(((Disjunction) guard).getDisjuncts());
          } else if (!BooleanExprs.FALSE.equals(guard)) {
            disjuncts.add(guard);
          }
          disjuncts.add(networkCond);
          ifStmt.setGuard(new Disjunction(disjuncts));
          policy.setStatements(stmts);
          return;
        }
      }
    }
    // Policy had no accepting If branch (e.g., simplified empty redistribution policy
    // [ExitReject]).
    If clause =
        new If(
            "Redistribute routes into BGP",
            new Disjunction(new ArrayList<>(Collections.singletonList(networkCond))),
            ImmutableList.of(Statements.ExitAccept.toStaticStatement()),
            ImmutableList.of(Statements.ExitReject.toStaticStatement()));
    int insertAt = stmts.size();
    for (int i = 0; i < stmts.size(); i++) {
      Statement s = stmts.get(i);
      if (s.equals(Statements.ExitReject.toStaticStatement())
          || s.equals(Statements.ReturnFalse.toStaticStatement())
          || s.equals(Statements.ReturnLocalDefaultAction.toStaticStatement())) {
        insertAt = i;
        break;
      }
    }
    stmts.add(insertAt, clause);
    policy.setStatements(stmts);
  }

  private static boolean acceptsInTrueBranch(List<Statement> stmts) {
    for (Statement s : stmts) {
      if (s.equals(Statements.ExitAccept.toStaticStatement())
          || s.equals(Statements.ReturnTrue.toStaticStatement())) {
        return true;
      }
    }
    return false;
  }

  /** Adds a bidirectional eBGP active peer session across an existing L3 link. */
  private static void applyAddEbgpPeer(
      SortedMap<String, Configuration> configs,
      Topology layer3Topology,
      String devAName,
      String devBName) {
    checkArgument(
        !devAName.equals(devBName), "Cannot create eBGP peer from %s to itself", devAName);
    Configuration devA = configs.get(devAName);
    Configuration devB = configs.get(devBName);
    checkArgument(devA != null && devB != null, "Missing device: %s / %s", devAName, devBName);

    Edge link = findL3Edge(layer3Topology, devAName, devBName);
    checkArgument(link != null, "No physical L3 link between %s and %s", devAName, devBName);

    Interface ifaceA = devA.getAllInterfaces().get(link.getInt1());
    Interface ifaceB = devB.getAllInterfaces().get(link.getInt2());
    checkArgument(
        ifaceA != null
            && ifaceB != null
            && ifaceA.getConcreteAddress() != null
            && ifaceB.getConcreteAddress() != null,
        "Missing concrete interface IPs on L3 link %s <-> %s",
        devAName,
        devBName);

    Ip ipA = ifaceA.getConcreteAddress().getIp();
    Ip ipB = ifaceB.getConcreteAddress().getIp();
    long asnA = inferDeviceAsn(devA);
    long asnB = inferDeviceAsn(devB);
    checkArgument(
        asnA != asnB,
        "eBGP peer requires distinct ASNs, got AS %s on both %s and %s",
        asnA,
        devAName,
        devBName);

    createActivePeer(devA, ipA, ipB, asnA, asnB, false);
    createActivePeer(devB, ipB, ipA, asnB, asnA, false);
  }

  /** Adds a bidirectional iBGP active peer session between two same-AS devices. */
  private static void applyAddIbgpPeer(
      SortedMap<String, Configuration> configs,
      String devAName,
      String devBName,
      boolean nextHopSelf) {
    checkArgument(
        !devAName.equals(devBName), "Cannot create iBGP peer from %s to itself", devAName);
    Configuration devA = configs.get(devAName);
    Configuration devB = configs.get(devBName);
    checkArgument(devA != null && devB != null, "Missing device: %s / %s", devAName, devBName);

    long asnA = inferDeviceAsn(devA);
    long asnB = inferDeviceAsn(devB);
    checkArgument(asnA == asnB, "iBGP peer requires identical ASNs, got %s vs %s", asnA, asnB);

    Ip ipA = selectIbgpSourceIp(devA);
    Ip ipB = selectIbgpSourceIp(devB);
    checkArgument(
        ipA != null && ipB != null,
        "No loopback or active IP available for iBGP peering between %s and %s",
        devAName,
        devBName);

    createActivePeer(devA, ipA, ipB, asnA, asnB, nextHopSelf);
    createActivePeer(devB, ipB, ipA, asnB, asnA, nextHopSelf);
  }

  private static void createActivePeer(
      Configuration localCfg,
      Ip localIp,
      Ip remoteIp,
      long localAsn,
      long remoteAsn,
      boolean nextHopSelf) {
    Vrf vrf = localCfg.getDefaultVrf();
    BgpProcess bgp = vrf.getBgpProcess();
    checkArgument(bgp != null, "No BGP process on %s", localCfg.getHostname());

    Prefix peerPrefix = Prefix.create(remoteIp, Prefix.MAX_PREFIX_LENGTH);
    if (bgp.getActiveNeighbors().containsKey(peerPrefix)) {
      return;
    }

    String commonExport = Names.generatedBgpCommonExportPolicyName(vrf.getName());
    String peerExportName =
        Names.generatedBgpPeerExportPolicyName(vrf.getName(), peerPrefix.toString());
    List<Statement> acceptStmts = new ArrayList<>();
    if (nextHopSelf) {
      acceptStmts.add(new SetNextHop(SelfNextHop.getInstance()));
    }
    acceptStmts.add(Statements.ExitAccept.toStaticStatement());

    List<Statement> exportStmts = new ArrayList<>();
    if (localCfg.getRoutingPolicies().containsKey(commonExport)) {
      exportStmts.add(
          new If(
              new CallExpr(commonExport),
              acceptStmts,
              Collections.singletonList(Statements.ExitReject.toStaticStatement())));
    } else {
      exportStmts.addAll(acceptStmts);
    }
    RoutingPolicy peerExport =
        RoutingPolicy.builder()
            .setName(peerExportName)
            .setOwner(localCfg)
            .setStatements(exportStmts)
            .build();
    localCfg.getRoutingPolicies().put(peerExportName, peerExport);

    Ipv4UnicastAddressFamily ipv4Af =
        Ipv4UnicastAddressFamily.builder()
            .setAddressFamilyCapabilities(
                AddressFamilyCapabilities.builder()
                    .setSendCommunity(true)
                    .setSendExtendedCommunity(true)
                    .build())
            .setExportPolicy(peerExportName)
            .build();

    BgpActivePeerConfig peer =
        BgpActivePeerConfig.builder()
            .setLocalIp(localIp)
            .setLocalAs(localAsn)
            .setRemoteAs(remoteAsn)
            .setPeerAddress(remoteIp)
            .setIpv4UnicastAddressFamily(ipv4Af)
            .build();

    bgp.getActiveNeighbors().put(peerPrefix, peer);
  }

  private static void applyAttachPeerPolicy(
      SortedMap<String, Configuration> configs,
      String deviceName,
      String vrfName,
      String peerDeviceName,
      String direction,
      String routeMapName) {
    Configuration localCfg = configs.get(deviceName);
    Configuration peerCfg = configs.get(peerDeviceName);
    checkArgument(
        localCfg != null && peerCfg != null, "Missing device: %s / %s", deviceName, peerDeviceName);
    checkArgument(
        localCfg.getRoutingPolicies().containsKey(routeMapName),
        "Route-map %s not found on %s",
        routeMapName,
        deviceName);

    Vrf vrf = localCfg.getVrfs().get(vrfName);
    checkArgument(vrf != null, "VRF %s not found on %s", vrfName, deviceName);
    BgpProcess bgp = vrf.getBgpProcess();
    checkArgument(bgp != null, "No BGP process on %s VRF %s", deviceName, vrfName);
    Prefix peerPrefix = findActivePeerPrefix(bgp, peerCfg, vrfName);
    checkArgument(
        peerPrefix != null,
        "No active BGP peer from %s to %s in VRF %s",
        deviceName,
        peerDeviceName,
        vrfName);

    BgpActivePeerConfig peer = bgp.getActiveNeighbors().get(peerPrefix);
    Ipv4UnicastAddressFamily af = peer.getIpv4UnicastAddressFamily();
    checkArgument(af != null, "No IPv4 unicast AF on peer %s -> %s", deviceName, peerDeviceName);

    String dir = direction.toLowerCase(Locale.ROOT);
    if ("out".equals(dir) || "export".equals(dir)) {
      String exportPolicyName = af.getExportPolicy();
      RoutingPolicy wrapper =
          exportPolicyName == null ? null : localCfg.getRoutingPolicies().get(exportPolicyName);
      SortedSet<String> newExportSources = new TreeSet<>(Collections.singletonList(routeMapName));
      if (wrapper != null && exportPolicyName.startsWith("~")) {
        String commonExport = Names.generatedBgpCommonExportPolicyName(vrfName);
        BooleanExpr guard =
            localCfg.getRoutingPolicies().containsKey(commonExport)
                ? new Conjunction(
                    ImmutableList.of(new CallExpr(commonExport), new CallExpr(routeMapName)))
                : new CallExpr(routeMapName);
        updateExportWrapperStatements(wrapper, guard);
        af.setExportPolicySources(newExportSources);
      } else {
        rebuildPeerWithPolicies(
            bgp,
            peerPrefix,
            peer,
            af.getImportPolicy(),
            af.getImportPolicySources(),
            routeMapName,
            newExportSources);
      }
    } else if ("in".equals(dir) || "import".equals(dir)) {
      rebuildPeerWithPolicies(
          bgp,
          peerPrefix,
          peer,
          routeMapName,
          new TreeSet<>(Collections.singletonList(routeMapName)),
          af.getExportPolicy(),
          af.getExportPolicySources());
    } else {
      throw new IllegalArgumentException("Unsupported direction: " + direction);
    }
  }

  private static void applyDetachPeerPolicy(
      SortedMap<String, Configuration> configs,
      String deviceName,
      String vrfName,
      String peerDeviceName,
      String direction) {
    Configuration localCfg = configs.get(deviceName);
    Configuration peerCfg = configs.get(peerDeviceName);
    checkArgument(
        localCfg != null && peerCfg != null, "Missing device: %s / %s", deviceName, peerDeviceName);

    Vrf vrf = localCfg.getVrfs().get(vrfName);
    checkArgument(vrf != null, "VRF %s not found on %s", vrfName, deviceName);
    BgpProcess bgp = vrf.getBgpProcess();
    checkArgument(bgp != null, "No BGP process on %s VRF %s", deviceName, vrfName);
    Prefix peerPrefix = findActivePeerPrefix(bgp, peerCfg, vrfName);
    checkArgument(
        peerPrefix != null,
        "No active BGP peer from %s to %s in VRF %s",
        deviceName,
        peerDeviceName,
        vrfName);

    BgpActivePeerConfig peer = bgp.getActiveNeighbors().get(peerPrefix);
    Ipv4UnicastAddressFamily af = peer.getIpv4UnicastAddressFamily();
    checkArgument(af != null, "No IPv4 unicast AF on peer %s -> %s", deviceName, peerDeviceName);

    String dir = direction.toLowerCase(Locale.ROOT);
    if ("out".equals(dir) || "export".equals(dir)) {
      String exportPolicyName = af.getExportPolicy();
      RoutingPolicy wrapper =
          exportPolicyName == null ? null : localCfg.getRoutingPolicies().get(exportPolicyName);
      if (wrapper != null && exportPolicyName.startsWith("~")) {
        String commonExport = Names.generatedBgpCommonExportPolicyName(vrfName);
        BooleanExpr guard =
            localCfg.getRoutingPolicies().containsKey(commonExport)
                ? new CallExpr(commonExport)
                : null;
        updateExportWrapperStatements(wrapper, guard);
        af.setExportPolicySources(Collections.emptySortedSet());
      } else {
        rebuildPeerWithPolicies(
            bgp,
            peerPrefix,
            peer,
            af.getImportPolicy(),
            af.getImportPolicySources(),
            null,
            Collections.emptySortedSet());
      }
    } else if ("in".equals(dir) || "import".equals(dir)) {
      rebuildPeerWithPolicies(
          bgp,
          peerPrefix,
          peer,
          null,
          Collections.emptySortedSet(),
          af.getExportPolicy(),
          af.getExportPolicySources());
    } else {
      throw new IllegalArgumentException("Unsupported direction: " + direction);
    }
  }

  private static void updateExportWrapperStatements(
      RoutingPolicy wrapper, @Nullable BooleanExpr regularExportGuard) {
    List<Statement> preservedPrefix = new ArrayList<>();
    List<Statement> branchSetNextHop = new ArrayList<>();
    for (Statement stmt : wrapper.getStatements()) {
      if (isRegularExportStatement(stmt)) {
        collectSetNextHopStatements(Collections.singletonList(stmt), branchSetNextHop);
      } else {
        preservedPrefix.add(stmt);
      }
    }
    List<Statement> acceptStmts = new ArrayList<>(branchSetNextHop);
    acceptStmts.add(Statements.ExitAccept.toStaticStatement());

    List<Statement> updated = new ArrayList<>(preservedPrefix);
    if (regularExportGuard != null) {
      updated.add(
          new If(
              regularExportGuard,
              acceptStmts,
              Collections.singletonList(Statements.ExitReject.toStaticStatement())));
    } else {
      updated.addAll(acceptStmts);
    }
    wrapper.setStatements(updated);
  }

  private static boolean isRegularExportStatement(Statement stmt) {
    if (stmt.equals(Statements.ExitAccept.toStaticStatement())
        || stmt.equals(Statements.ExitReject.toStaticStatement())
        || stmt.equals(Statements.ReturnTrue.toStaticStatement())
        || stmt.equals(Statements.ReturnFalse.toStaticStatement())) {
      return true;
    }
    if (stmt instanceof If) {
      If ifStmt = (If) stmt;
      return !isDefaultOriginateGuard(ifStmt.getGuard());
    }
    return false;
  }

  private static boolean isDefaultOriginateGuard(BooleanExpr guard) {
    if (guard instanceof CallExpr) {
      String called = ((CallExpr) guard).getCalledPolicyName();
      return called.startsWith("~") && called.contains("DEFAULT_ROUTE");
    }
    if (guard instanceof Conjunction) {
      for (BooleanExpr child : ((Conjunction) guard).getConjuncts()) {
        if (isDefaultOriginateGuard(child)) {
          return true;
        }
      }
    }
    return false;
  }

  private static void rebuildPeerWithPolicies(
      BgpProcess bgp,
      Prefix peerPrefix,
      BgpActivePeerConfig peer,
      @Nullable String importPolicy,
      SortedSet<String> importPolicySources,
      @Nullable String exportPolicy,
      SortedSet<String> exportPolicySources) {
    Ipv4UnicastAddressFamily af = peer.getIpv4UnicastAddressFamily();
    Ipv4UnicastAddressFamily newAf =
        Ipv4UnicastAddressFamily.builder()
            .setAddressFamilyCapabilities(af.getAddressFamilyCapabilities())
            .setImportPolicy(importPolicy)
            .setImportPolicySources(importPolicySources)
            .setExportPolicy(exportPolicy)
            .setExportPolicySources(exportPolicySources)
            .setRouteReflectorClient(af.getRouteReflectorClient())
            .build();
    BgpActivePeerConfig updatedPeer =
        BgpActivePeerConfig.builder()
            .setAppliedRibGroup(peer.getAppliedRibGroup())
            .setAuthenticationSettings(peer.getAuthenticationSettings())
            .setClusterId(peer.getClusterId())
            .setConfederation(peer.getConfederationAsn())
            .setDefaultMetric(peer.getDefaultMetric())
            .setDescription(peer.getDescription())
            .setEbgpMultihop(peer.getEbgpMultihop())
            .setEnforceFirstAs(peer.getEnforceFirstAs())
            .setEvpnAddressFamily(peer.getEvpnAddressFamily())
            .setGeneratedRoutes(peer.getGeneratedRoutes())
            .setGroup(peer.getGroup())
            .setLocalIp(peer.getLocalIp())
            .setLocalAs(peer.getLocalAs())
            .setRemoteAsns(peer.getRemoteAsns())
            .setPeerAddress(peer.getPeerAddress())
            .setIpv4UnicastAddressFamily(newAf)
            .build();
    bgp.getActiveNeighbors().put(peerPrefix, updatedPeer);
  }

  private static void collectSetNextHopStatements(List<Statement> stmts, List<Statement> out) {
    for (Statement s : stmts) {
      if (s instanceof SetNextHop) {
        out.add(s);
      } else if (s instanceof If) {
        collectSetNextHopStatements(((If) s).getTrueStatements(), out);
      }
    }
  }

  /** Deletes a bidirectional BGP peer session between two devices on a cloned configuration map. */
  public static SortedMap<String, Configuration> removeBgpPeer(
      SortedMap<String, Configuration> baseConfigs, String devAName, String devBName) {
    SortedMap<String, Configuration> configs =
        BatfishConfigEditor.cloneMutableConfigurations(baseConfigs);
    removeOneDirection(configs.get(devAName), configs.get(devBName));
    removeOneDirection(configs.get(devBName), configs.get(devAName));
    return configs;
  }

  private static void removeOneDirection(
      @Nullable Configuration localCfg, @Nullable Configuration peerCfg) {
    if (localCfg == null || peerCfg == null) {
      return;
    }
    BgpProcess bgp = localCfg.getDefaultVrf().getBgpProcess();
    if (bgp == null) {
      return;
    }
    Prefix peerPrefix = findActivePeerPrefix(bgp, peerCfg, localCfg.getDefaultVrf().getName());
    if (peerPrefix != null) {
      bgp.getActiveNeighbors().remove(peerPrefix);
    }
  }

  @Nullable
  private static Edge findL3Edge(Topology topology, String devA, String devB) {
    for (Edge e : topology.getEdges()) {
      if (e.getNode1().equals(devA) && e.getNode2().equals(devB)) {
        return e;
      }
    }
    return null;
  }

  @Nullable
  private static Ip selectIbgpSourceIp(Configuration config) {
    Ip fallback = null;
    for (Interface iface : config.getAllInterfaces(config.getDefaultVrf().getName()).values()) {
      if (!iface.getActive() || iface.getConcreteAddress() == null) {
        continue;
      }
      Ip ip = iface.getConcreteAddress().getIp();
      if (iface.getName().toLowerCase(Locale.ROOT).startsWith("loopback")) {
        return ip;
      }
      if (fallback == null) {
        fallback = ip;
      }
    }
    return fallback;
  }

  private static long inferDeviceAsn(Configuration config) {
    Vrf vrf = config.getDefaultVrf();
    BgpProcess bgp = vrf.getBgpProcess();
    checkArgument(bgp != null, "No BGP process on %s", config.getHostname());
    for (BgpActivePeerConfig peer : bgp.getActiveNeighbors().values()) {
      if (peer.getLocalAs() != null) {
        return peer.getLocalAs();
      }
    }
    Long storedAsn = BatfishSimulationAdapter.getStoredBgpAsn(config, vrf.getName());
    if (storedAsn != null) {
      return storedAsn;
    }
    throw new IllegalArgumentException("Cannot infer local ASN on " + config.getHostname());
  }

  @Nullable
  private static Prefix findActivePeerPrefix(
      BgpProcess bgp, Configuration peerCfg, String vrfName) {
    Set<Ip> vrfPeerIps = new LinkedHashSet<>();
    for (Interface iface : peerCfg.getAllInterfaces(vrfName).values()) {
      for (ConcreteInterfaceAddress addr : iface.getAllConcreteAddresses()) {
        vrfPeerIps.add(addr.getIp());
      }
    }
    for (Map.Entry<Prefix, BgpActivePeerConfig> e : bgp.getActiveNeighbors().entrySet()) {
      if (vrfPeerIps.contains(e.getValue().getPeerAddress())) {
        return e.getKey();
      }
    }
    Set<Ip> allPeerIps = new LinkedHashSet<>();
    for (Interface iface : peerCfg.getAllInterfaces().values()) {
      for (ConcreteInterfaceAddress addr : iface.getAllConcreteAddresses()) {
        allPeerIps.add(addr.getIp());
      }
    }
    for (Map.Entry<Prefix, BgpActivePeerConfig> e : bgp.getActiveNeighbors().entrySet()) {
      if (allPeerIps.contains(e.getValue().getPeerAddress())) {
        return e.getKey();
      }
    }
    return null;
  }
}
