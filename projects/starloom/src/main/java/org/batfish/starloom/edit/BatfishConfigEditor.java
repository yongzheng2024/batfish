package org.batfish.starloom.edit;

import static com.google.common.base.Preconditions.checkArgument;

import com.google.common.collect.ImmutableList;
import java.util.EnumMap;
import java.util.HashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.SortedMap;
import java.util.TreeMap;
import java.util.TreeSet;
import javax.annotation.Nonnull;
import org.apache.commons.lang3.SerializationUtils;
import org.batfish.datamodel.Configuration;
import org.batfish.datamodel.Edge;
import org.batfish.datamodel.Topology;
import org.batfish.datamodel.Vrf;
import org.batfish.starloom.model.StarLoomEdit;

/**
 * Extensible, immutable dispatcher that applies normalized {@link StarLoomEdit} sequences onto
 * deep-cloned Batfish vendor-independent {@link Configuration} maps by delegating each edit to the
 * {@link EditApplier} registered for its {@link StarLoomEdit.Domain}.
 */
public final class BatfishConfigEditor {

  private static final BatfishConfigEditor DEFAULT_INSTANCE = createDefault();

  @Nonnull private final Map<StarLoomEdit.Domain, EditApplier> _appliers;

  public BatfishConfigEditor(@Nonnull List<EditApplier> appliers) {
    Map<StarLoomEdit.Domain, EditApplier> byDomain = new EnumMap<>(StarLoomEdit.Domain.class);
    for (EditApplier applier : appliers) {
      byDomain.put(applier.getDomain(), applier);
    }
    _appliers = byDomain;
  }

  /**
   * Creates an editor registered with all built-in domain appliers (BGP, IGP, STATIC, POLICY, ACL).
   */
  @Nonnull
  public static BatfishConfigEditor createDefault() {
    return new BatfishConfigEditor(
        ImmutableList.of(
            new BgpEditApplier(),
            new IgpEditApplier(),
            new StaticEditApplier(),
            new PolicyEditApplier(),
            new AclEditApplier()));
  }

  /** Returns the shared default editor containing all built-in domain appliers. */
  @Nonnull
  public static BatfishConfigEditor defaultEditor() {
    return DEFAULT_INSTANCE;
  }

  /**
   * Applies {@code edits} onto a freshly deep-cloned configuration map using the default editor.
   */
  @Nonnull
  public static SortedMap<String, Configuration> applyEdits(
      @Nonnull SortedMap<String, Configuration> baseConfigs,
      @Nonnull Topology layer3Topology,
      @Nonnull List<StarLoomEdit> edits) {
    return DEFAULT_INSTANCE.apply(baseConfigs, layer3Topology, edits);
  }

  /**
   * Validates that {@code edits} are structurally applicable against {@code baseConfigs} using the
   * exact same domain {@link EditApplier} rules as {@link #applyEdits}, cloning only the touched
   * devices so validation stays sub-millisecond even on large topologies.
   */
  public static boolean validateEdits(
      @Nonnull SortedMap<String, Configuration> baseConfigs,
      @Nonnull Topology layer3Topology,
      @Nonnull List<StarLoomEdit> edits) {
    if (edits.isEmpty()) {
      return true;
    }
    Set<String> neededDevices = collectTouchedDevices(layer3Topology, edits);
    SortedMap<String, Configuration> subset = new TreeMap<>();
    for (String dev : neededDevices) {
      Configuration cfg = baseConfigs.get(dev);
      if (cfg != null) {
        subset.put(dev, cloneMutableConfiguration(cfg));
      }
    }
    try {
      DEFAULT_INSTANCE.applyOnMutable(subset, layer3Topology, edits);
      return true;
    } catch (IllegalArgumentException | IllegalStateException | NullPointerException e) {
      return false;
    }
  }

  /**
   * Applies {@code edits} by deep-cloning only the devices touched by {@code edits} while sharing
   * unmodified {@link Configuration} instances from {@code baseConfigs}. Safe for read-only
   * inspection and symbolic overlay expansion.
   */
  @Nonnull
  public static SortedMap<String, Configuration> applyEditsSelective(
      @Nonnull SortedMap<String, Configuration> baseConfigs,
      @Nonnull Topology layer3Topology,
      @Nonnull List<StarLoomEdit> edits) {
    if (edits.isEmpty()) {
      return new TreeMap<>(baseConfigs);
    }
    Set<String> touched = collectTouchedDevices(layer3Topology, edits);
    SortedMap<String, Configuration> configs = new TreeMap<>();
    for (Map.Entry<String, Configuration> entry : baseConfigs.entrySet()) {
      if (touched.contains(entry.getKey())) {
        configs.put(entry.getKey(), cloneMutableConfiguration(entry.getValue()));
      } else {
        configs.put(entry.getKey(), entry.getValue());
      }
    }
    DEFAULT_INSTANCE.applyOnMutable(configs, layer3Topology, edits);
    return configs;
  }

  private static Set<String> collectTouchedDevices(
      Topology layer3Topology, List<StarLoomEdit> edits) {
    Set<String> neededDevices = new HashSet<>();
    for (StarLoomEdit edit : edits) {
      neededDevices.add(edit.getDevice());
      String peer = edit.getParams().get("peerDevice");
      if (peer != null && !peer.trim().isEmpty()) {
        neededDevices.add(peer.trim());
      }
      if (edit.getKind() == StarLoomEdit.Kind.SET_OSPF_PASSIVE) {
        for (Edge edge : layer3Topology.getEdges()) {
          if (edit.getDevice().equals(edge.getNode1())) {
            neededDevices.add(edge.getNode2());
          } else if (edit.getDevice().equals(edge.getNode2())) {
            neededDevices.add(edge.getNode1());
          }
        }
      }
    }
    return neededDevices;
  }

  /**
   * Deep-clones {@code baseConfigs} with mutable policy/filter/route containers, normalizes {@code
   * edits} into 4-phase dependency order, and dispatches each edit to its domain {@link
   * EditApplier}.
   */
  @Nonnull
  public SortedMap<String, Configuration> apply(
      @Nonnull SortedMap<String, Configuration> baseConfigs,
      @Nonnull Topology layer3Topology,
      @Nonnull List<StarLoomEdit> edits) {
    SortedMap<String, Configuration> configs = cloneMutableConfigurations(baseConfigs);
    applyOnMutable(configs, layer3Topology, edits);
    return configs;
  }

  private void applyOnMutable(
      SortedMap<String, Configuration> configs,
      Topology layer3Topology,
      List<StarLoomEdit> edits) {
    for (StarLoomEdit edit : StarLoomEdit.normalize(edits)) {
      EditApplier applier = _appliers.get(edit.getDomain());
      checkArgument(
          applier != null && applier.supports(edit.getKind()),
          "No EditApplier registered for domain %s / kind %s",
          edit.getDomain(),
          edit.getKind());
      applier.apply(configs, layer3Topology, edit);
    }
  }

  /** Deep-clones configurations and re-wraps frozen Batfish maps/sets as mutable copies. */
  @Nonnull
  public static SortedMap<String, Configuration> cloneMutableConfigurations(
      @Nonnull SortedMap<String, Configuration> baseConfigs) {
    SortedMap<String, Configuration> configs = new TreeMap<>();
    for (Map.Entry<String, Configuration> entry : baseConfigs.entrySet()) {
      configs.put(entry.getKey(), cloneMutableConfiguration(entry.getValue()));
    }
    return configs;
  }

  @Nonnull
  private static Configuration cloneMutableConfiguration(Configuration base) {
    Configuration cloned = SerializationUtils.clone(base);
    cloned.setRoutingPolicies(new TreeMap<>(cloned.getRoutingPolicies()));
    cloned.setRouteFilterLists(new TreeMap<>(cloned.getRouteFilterLists()));
    cloned.setCommunityLists(new TreeMap<>(cloned.getCommunityLists()));
    cloned.setIpAccessLists(new TreeMap<>(cloned.getIpAccessLists()));
    cloned.setIpSpaceMetadata(new TreeMap<>(cloned.getIpSpaceMetadata()));
    for (Vrf vrf : cloned.getVrfs().values()) {
      vrf.setStaticRoutes(new TreeSet<>(vrf.getStaticRoutes()));
      if (vrf.getBgpProcess() != null) {
        vrf.getBgpProcess().setNeighbors(new TreeMap<>(vrf.getBgpProcess().getActiveNeighbors()));
      }
    }
    return cloned;
  }
}
