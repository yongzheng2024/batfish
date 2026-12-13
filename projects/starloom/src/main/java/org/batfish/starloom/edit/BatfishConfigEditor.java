package org.batfish.starloom.edit;

import static com.google.common.base.Preconditions.checkArgument;

import com.google.common.collect.ImmutableList;
import java.util.EnumMap;
import java.util.List;
import java.util.Map;
import java.util.SortedMap;
import java.util.TreeMap;
import java.util.TreeSet;
import javax.annotation.Nonnull;
import org.apache.commons.lang3.SerializationUtils;
import org.batfish.datamodel.Configuration;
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
    for (StarLoomEdit edit : StarLoomEdit.normalize(edits)) {
      EditApplier applier = _appliers.get(edit.getDomain());
      checkArgument(
          applier != null && applier.supports(edit.getKind()),
          "No EditApplier registered for domain %s / kind %s",
          edit.getDomain(),
          edit.getKind());
      applier.apply(configs, layer3Topology, edit);
    }
    return configs;
  }

  /** Deep-clones configurations and re-wraps frozen Batfish maps/sets as mutable copies. */
  @Nonnull
  public static SortedMap<String, Configuration> cloneMutableConfigurations(
      @Nonnull SortedMap<String, Configuration> baseConfigs) {
    SortedMap<String, Configuration> configs = new TreeMap<>();
    for (Map.Entry<String, Configuration> entry : baseConfigs.entrySet()) {
      Configuration cloned = SerializationUtils.clone(entry.getValue());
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
      configs.put(entry.getKey(), cloned);
    }
    return configs;
  }
}
