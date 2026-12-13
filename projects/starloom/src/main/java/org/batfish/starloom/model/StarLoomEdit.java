package org.batfish.starloom.model;

import static java.util.Objects.requireNonNull;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableSortedMap;
import java.util.ArrayList;
import java.util.Comparator;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Objects;
import java.util.TreeMap;
import javax.annotation.Nonnull;

/**
 * Protocol-agnostic immutable configuration edit on Batfish vendor-independent {@link
 * org.batfish.datamodel.Configuration} objects.
 *
 * <p>Edits are classified by configuration {@link Domain} and ordered into four orthogonal
 * dependency phases ({@link Phase#STRUCTURAL_CREATE} -&gt; {@link Phase#OBJECT_CREATE} -&gt; {@link
 * Phase#POLICY_ATTACH} -&gt; {@link Phase#POLICY_CONTENT}) so arbitrary combinations of missing
 * entities, newly created named objects, policy attachments, and rule edits apply deterministically
 * regardless of discovery order.
 */
public final class StarLoomEdit {

  /** Configuration subsystem owning an edit. */
  public enum Domain {
    BGP,
    IGP,
    STATIC,
    POLICY,
    ACL
  }

  /** Strict dependency phase governing deterministic edit application order. */
  public enum Phase {
    /** Phase 0: protocol sessions, route originations, static routes, IGP metrics/links. */
    STRUCTURAL_CREATE(0),
    /** Phase 1: creating new named policy or filter objects (prefix/community lists, RMs, ACLs). */
    OBJECT_CREATE(1),
    /** Phase 2: attaching or detaching named policies/ACLs on peers, processes, or interfaces. */
    POLICY_ATTACH(2),
    /** Phase 3: editing clauses, match entries, object references, and route attributes. */
    POLICY_CONTENT(3);

    private final int _order;

    Phase(int order) {
      _order = order;
    }

    public int getOrder() {
      return _order;
    }
  }

  /** Orthogonal atomic edit kinds across routing protocols, policies, and ACLs. */
  public enum Kind {
    // Phase 0: structural creations & control-plane entity updates
    ADD_EBGP_PEER(Domain.BGP, Phase.STRUCTURAL_CREATE, 6),
    ADD_IBGP_PEER(Domain.BGP, Phase.STRUCTURAL_CREATE, 6),
    ADD_BGP_NETWORK(Domain.BGP, Phase.STRUCTURAL_CREATE, 4),
    ADD_STATIC_ROUTE(Domain.STATIC, Phase.STRUCTURAL_CREATE, 4),
    DELETE_STATIC_ROUTE(Domain.STATIC, Phase.STRUCTURAL_CREATE, 2),
    SET_OSPF_COST(Domain.IGP, Phase.STRUCTURAL_CREATE, 2),
    SET_OSPF_PASSIVE(Domain.IGP, Phase.STRUCTURAL_CREATE, 2),
    SET_ISIS_METRIC(Domain.IGP, Phase.STRUCTURAL_CREATE, 2),

    // Phase 1: named policy / filter object creation
    CREATE_PREFIX_LIST(Domain.POLICY, Phase.OBJECT_CREATE, 3),
    CREATE_COMMUNITY_LIST(Domain.POLICY, Phase.OBJECT_CREATE, 3),
    CREATE_ROUTE_MAP(Domain.POLICY, Phase.OBJECT_CREATE, 3),
    CREATE_ACL(Domain.ACL, Phase.OBJECT_CREATE, 3),

    // Phase 2: policy / filter attachment and detachment
    ATTACH_PEER_POLICY(Domain.BGP, Phase.POLICY_ATTACH, 2),
    DETACH_PEER_POLICY(Domain.BGP, Phase.POLICY_ATTACH, 2),
    ATTACH_INTERFACE_ACL(Domain.ACL, Phase.POLICY_ATTACH, 2),
    DETACH_INTERFACE_ACL(Domain.ACL, Phase.POLICY_ATTACH, 2),

    // Phase 3: policy & ACL content, references, and route attributes
    ADD_PREFIX_LIST_ENTRY(Domain.POLICY, Phase.POLICY_CONTENT, 2),
    ADD_COMMUNITY_LIST_ENTRY(Domain.POLICY, Phase.POLICY_CONTENT, 2),
    ADD_RM_CLAUSE(Domain.POLICY, Phase.POLICY_CONTENT, 2),
    DELETE_RM_CLAUSE(Domain.POLICY, Phase.POLICY_CONTENT, 2),
    FLIP_RM_CLAUSE(Domain.POLICY, Phase.POLICY_CONTENT, 2),
    REBIND_RM_OBJECT(Domain.POLICY, Phase.POLICY_CONTENT, 2),
    SET_RM_ATTRIBUTE(Domain.POLICY, Phase.POLICY_CONTENT, 1),
    ADD_ACL_LINE(Domain.ACL, Phase.POLICY_CONTENT, 2),
    DELETE_ACL_LINE(Domain.ACL, Phase.POLICY_CONTENT, 2),
    FLIP_ACL_LINE(Domain.ACL, Phase.POLICY_CONTENT, 2);

    @Nonnull private final Domain _domain;
    @Nonnull private final Phase _phase;
    private final int _defaultCost;

    Kind(@Nonnull Domain domain, @Nonnull Phase phase, int defaultCost) {
      _domain = domain;
      _phase = phase;
      _defaultCost = defaultCost;
    }

    @Nonnull
    public Domain getDomain() {
      return _domain;
    }

    @Nonnull
    public Phase getPhase() {
      return _phase;
    }

    public int getPhaseOrder() {
      return _phase.getOrder();
    }

    public int getDefaultCost() {
      return _defaultCost;
    }
  }

  public static final Comparator<StarLoomEdit> APPLICATION_ORDER =
      Comparator.comparingInt((StarLoomEdit e) -> e.getKind().getPhaseOrder())
          .thenComparing(StarLoomEdit::getDevice)
          .thenComparing(e -> e.getKind().getDomain().name())
          .thenComparing(StarLoomEdit::getTargetObject)
          .thenComparing(e -> e.getKind().name())
          .thenComparing(e -> e.getParams().toString());

  @Nonnull private final Kind _kind;
  @Nonnull private final String _device;
  @Nonnull private final String _targetObject;
  private final int _cost;
  @Nonnull private final Map<String, String> _params;
  @Nonnull private final String _description;

  public StarLoomEdit(
      @Nonnull Kind kind,
      @Nonnull String device,
      @Nonnull String targetObject,
      int cost,
      @Nonnull Map<String, String> params,
      @Nonnull String description) {
    _kind = requireNonNull(kind, "kind");
    _device = requireNonNull(device, "device");
    _targetObject = requireNonNull(targetObject, "targetObject");
    _cost = cost;
    _params = ImmutableSortedMap.copyOf(params);
    _description = requireNonNull(description, "description");
  }

  public StarLoomEdit(
      @Nonnull Kind kind,
      @Nonnull String device,
      @Nonnull String targetObject,
      @Nonnull Map<String, String> params,
      @Nonnull String description) {
    this(kind, device, targetObject, kind.getDefaultCost(), params, description);
  }

  @Nonnull
  public Kind getKind() {
    return _kind;
  }

  @Nonnull
  public Domain getDomain() {
    return _kind.getDomain();
  }

  @Nonnull
  public Phase getPhase() {
    return _kind.getPhase();
  }

  @Nonnull
  public String getDevice() {
    return _device;
  }

  @Nonnull
  public String getTargetObject() {
    return _targetObject;
  }

  public int getCost() {
    return _cost;
  }

  @Nonnull
  public Map<String, String> getParams() {
    return _params;
  }

  @Nonnull
  public String getDescription() {
    return _description;
  }

  public String canonicalKey() {
    if ((_kind == Kind.ADD_EBGP_PEER || _kind == Kind.ADD_IBGP_PEER)
        && _params.containsKey("peerDevice")) {
      String peer = _params.get("peerDevice");
      String first = _device.compareTo(peer) <= 0 ? _device : peer;
      String second = _device.compareTo(peer) <= 0 ? peer : _device;
      Map<String, String> rest = new TreeMap<>(_params);
      rest.remove("peerDevice");
      return _kind.name() + "|" + first + "<->" + second + "|" + rest;
    }
    return _kind.name() + "|" + _device + "|" + _targetObject + "|" + _params;
  }

  /** Deduplicates edits by canonical key and sorts in deterministic 4-phase application order. */
  public static List<StarLoomEdit> normalize(List<StarLoomEdit> edits) {
    Map<String, StarLoomEdit> byKey = new LinkedHashMap<>();
    for (StarLoomEdit edit : edits) {
      byKey.put(edit.canonicalKey(), edit);
    }
    List<StarLoomEdit> result = new ArrayList<>(byKey.values());
    result.sort(APPLICATION_ORDER);
    return ImmutableList.copyOf(result);
  }

  public static int totalCost(List<StarLoomEdit> edits) {
    int sum = 0;
    for (StarLoomEdit e : normalize(edits)) {
      sum += e.getCost();
    }
    return sum;
  }

  public static String bundleKey(List<StarLoomEdit> edits) {
    StringBuilder sb = new StringBuilder();
    for (StarLoomEdit e : normalize(edits)) {
      sb.append(e.canonicalKey()).append(";;");
    }
    return sb.toString();
  }

  @Override
  public String toString() {
    return _description + " (cost " + _cost + ")";
  }

  @Override
  public boolean equals(Object o) {
    if (this == o) {
      return true;
    }
    if (!(o instanceof StarLoomEdit)) {
      return false;
    }
    StarLoomEdit that = (StarLoomEdit) o;
    return _cost == that._cost
        && _kind == that._kind
        && _device.equals(that._device)
        && _targetObject.equals(that._targetObject)
        && _params.equals(that._params);
  }

  @Override
  public int hashCode() {
    return Objects.hash(_kind, _device, _targetObject, _cost, _params);
  }
}
