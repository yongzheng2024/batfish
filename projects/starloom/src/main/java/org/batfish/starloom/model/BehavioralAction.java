package org.batfish.starloom.model;

import static java.util.Objects.requireNonNull;

import java.util.ArrayList;
import java.util.Collections;
import java.util.List;
import java.util.Objects;
import javax.annotation.Nonnull;
import javax.annotation.Nullable;

/**
 * Protocol-level abstract behavioral action emitted by Pillar 1 (Distributed Reactive Analysis) on
 * localized configuration targets.
 *
 * <p>Decouples modular repair decomposition ({@link
 * org.batfish.starloom.reactive.SimulationBackend.SimulationMode#SELECTIVE_SYMBOLIC} -&gt; SpecLoom
 * synthesis) from fine-grained vendor CLI syntax micro-variants by classifying each localized edit
 * into its canonical protocol-level behavior and target object footprint.
 */
public final class BehavioralAction implements Comparable<BehavioralAction> {

  /** Canonical protocol-level behavioral categories across BGP, IGP, Static, and ACL domains. */
  public enum ActionKind {
    ALLOW_ROUTE,
    BLOCK_ROUTE,
    TUNE_ROUTE_PREFERENCE,
    ORIGINATE_PREFIX,
    ADD_BGP_SESSION,
    TUNE_IGP_LINK,
    STATIC_ROUTE_CHANGE,
    ACL_DATA_PLANE_CHANGE,
    SPLIT_SHARED_POLICY
  }

  @Nonnull private final ActionKind _kind;
  @Nonnull private final String _device;
  @Nonnull private final String _targetObject;
  @Nullable private final String _qualifier;

  public BehavioralAction(
      @Nonnull ActionKind kind,
      @Nonnull String device,
      @Nonnull String targetObject,
      @Nullable String qualifier) {
    _kind = requireNonNull(kind, "kind");
    _device = requireNonNull(device, "device");
    _targetObject = requireNonNull(targetObject, "targetObject");
    _qualifier = qualifier;
  }

  /**
   * Classifies a {@link StarLoomEdit} into its canonical protocol-level {@link BehavioralAction}.
   */
  @Nonnull
  public static BehavioralAction fromEdit(@Nonnull StarLoomEdit edit) {
    requireNonNull(edit, "edit");
    String dev = edit.getDevice();
    String target = edit.getTargetObject();
    switch (edit.getKind()) {
      case ADD_BGP_NETWORK:
        return new BehavioralAction(
            ActionKind.ORIGINATE_PREFIX, dev, target, edit.getParams().get("prefix"));
      case ADD_EBGP_PEER:
      case ADD_IBGP_PEER:
        return new BehavioralAction(
            ActionKind.ADD_BGP_SESSION, dev, target, edit.getParams().get("peerDevice"));
      case CREATE_ROUTE_MAP:
      case ATTACH_PEER_POLICY:
      case DETACH_PEER_POLICY:
        return new BehavioralAction(
            ActionKind.SPLIT_SHARED_POLICY, dev, target, edit.getParams().get("peerDevice"));
      case SET_RM_ATTRIBUTE:
        return new BehavioralAction(
            ActionKind.TUNE_ROUTE_PREFERENCE,
            dev,
            target,
            edit.getParams().getOrDefault("seq", "")
                + ":"
                + edit.getParams().getOrDefault("attribute", ""));
      case DELETE_RM_CLAUSE:
      case FLIP_RM_CLAUSE:
      case REBIND_RM_OBJECT:
        return new BehavioralAction(
            ActionKind.ALLOW_ROUTE, dev, target, edit.getParams().get("seq"));
      case ADD_RM_CLAUSE:
        boolean isDeny = "DENY".equalsIgnoreCase(edit.getParams().get("action"));
        return new BehavioralAction(
            isDeny ? ActionKind.BLOCK_ROUTE : ActionKind.ALLOW_ROUTE,
            dev,
            target,
            edit.getParams().get("seq"));
      case ADD_PREFIX_LIST_ENTRY:
      case CREATE_PREFIX_LIST:
      case ADD_COMMUNITY_LIST_ENTRY:
      case CREATE_COMMUNITY_LIST:
        boolean denyEntry = "DENY".equalsIgnoreCase(edit.getParams().get("action"));
        return new BehavioralAction(
            denyEntry ? ActionKind.BLOCK_ROUTE : ActionKind.ALLOW_ROUTE,
            dev,
            target,
            edit.getParams().get("prefix"));
      case SET_OSPF_COST:
      case SET_OSPF_PASSIVE:
      case SET_ISIS_METRIC:
        return new BehavioralAction(
            ActionKind.TUNE_IGP_LINK, dev, target, edit.getKind().name());
      case ADD_STATIC_ROUTE:
      case DELETE_STATIC_ROUTE:
        return new BehavioralAction(
            ActionKind.STATIC_ROUTE_CHANGE, dev, target, edit.getParams().get("prefix"));
      case ADD_ACL_LINE:
      case DELETE_ACL_LINE:
      case FLIP_ACL_LINE:
      case CREATE_ACL:
      case ATTACH_INTERFACE_ACL:
      case DETACH_INTERFACE_ACL:
        return new BehavioralAction(
            ActionKind.ACL_DATA_PLANE_CHANGE, dev, target, edit.getParams().get("lineIndex"));
      default:
        return new BehavioralAction(ActionKind.TUNE_ROUTE_PREFERENCE, dev, target, null);
    }
  }

  /** Builds a canonical sorted behavioral signature for an edit bundle. */
  @Nonnull
  public static String signatureForBundle(@Nonnull List<StarLoomEdit> edits) {
    List<String> parts = new ArrayList<>(edits.size());
    for (StarLoomEdit e : edits) {
      parts.add(fromEdit(e).canonicalKey());
    }
    Collections.sort(parts);
    return String.join("+", parts);
  }

  @Nonnull
  public ActionKind getKind() {
    return _kind;
  }

  @Nonnull
  public String getDevice() {
    return _device;
  }

  @Nonnull
  public String getTargetObject() {
    return _targetObject;
  }

  @Nullable
  public String getQualifier() {
    return _qualifier;
  }

  @Nonnull
  public String canonicalKey() {
    return _kind.name()
        + "|"
        + _device
        + "|"
        + _targetObject
        + (_qualifier == null ? "" : "|" + _qualifier);
  }

  @Override
  public int compareTo(@Nonnull BehavioralAction other) {
    return canonicalKey().compareTo(other.canonicalKey());
  }

  @Override
  public boolean equals(Object o) {
    if (this == o) {
      return true;
    }
    if (!(o instanceof BehavioralAction)) {
      return false;
    }
    BehavioralAction that = (BehavioralAction) o;
    return _kind == that._kind
        && _device.equals(that._device)
        && _targetObject.equals(that._targetObject)
        && Objects.equals(_qualifier, that._qualifier);
  }

  @Override
  public int hashCode() {
    return Objects.hash(_kind, _device, _targetObject, _qualifier);
  }

  @Override
  public String toString() {
    return canonicalKey();
  }
}
