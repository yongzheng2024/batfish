package org.batfish.minesweeper;

import javax.annotation.Nullable;
import org.batfish.common.BatfishException;
import org.batfish.datamodel.RoutingProtocol;

/**
 * Class representing the routing protocols supported. The Protocol wraps the type enum in order to
 * allow us to define a deterministic hashcode() for testing purposes.
 *
 * @author Ryan Beckett
 */
public class Protocol {

  enum Type {
    BEST,
    OSPF,
    BGP,
    CONNECTED,
    STATIC,
    ISIS_L1,
    ISIS_L2,
    ISIS_EL1,
    ISIS_EL2
  }

  private Type _type;

  private Protocol(Type t) {
    _type = t;
  }

  public static final Protocol BGP = new Protocol(Type.BGP);

  public static final Protocol OSPF = new Protocol(Type.OSPF);

  public static final Protocol STATIC = new Protocol(Type.STATIC);

  public static final Protocol CONNECTED = new Protocol(Type.CONNECTED);

  public static final Protocol ISIS_L1 = new Protocol(Type.ISIS_L1);

  public static final Protocol ISIS_L2 = new Protocol(Type.ISIS_L2);

  public static final Protocol ISIS_EL1 = new Protocol(Type.ISIS_EL1);

  public static final Protocol ISIS_EL2 = new Protocol(Type.ISIS_EL2);

  public static final Protocol BEST = new Protocol(Type.BEST);

  @Nullable
  public static Protocol fromRoutingProtocol(RoutingProtocol p) {
    switch (p) {
      case CONNECTED:
        return Protocol.CONNECTED;
      case STATIC:
        return Protocol.STATIC;
      case BGP:
      case IBGP:
        return Protocol.BGP;
      case OSPF:
        return Protocol.OSPF;
      case ISIS_EL1:
        return Protocol.ISIS_EL1;
      case ISIS_EL2:
        return Protocol.ISIS_EL2;
      case ISIS_L1:
        return Protocol.ISIS_L1;
      case ISIS_L2:
        return Protocol.ISIS_L2;
      default:
        return null;
    }
  }

  public static RoutingProtocol toRoutingProtocol(Protocol p) {
    switch (p._type) {
      case BGP:
        return RoutingProtocol.BGP;
      case OSPF:
        return RoutingProtocol.OSPF;
      case ISIS_EL1:
        return RoutingProtocol.ISIS_EL1;
      case ISIS_EL2:
        return RoutingProtocol.ISIS_EL2;
      case ISIS_L1:
        return RoutingProtocol.ISIS_L1;
      case ISIS_L2:
        return RoutingProtocol.ISIS_L2;
      case CONNECTED:
        return RoutingProtocol.CONNECTED;
      case STATIC:
        return RoutingProtocol.STATIC;
      default:
        throw new BatfishException("Error[toRoutingProtocol]: " + p.name());
    }
  }

  public boolean isBgp() {
    return _type == Type.BGP;
  }

  public boolean isOspf() {
    return _type == Type.OSPF;
  }

  public boolean isIsis() {
    return _type == Type.ISIS_L1
        || _type == Type.ISIS_L2
        || _type == Type.ISIS_EL1
        || _type == Type.ISIS_EL2;
  }

  public boolean isIsisL1() {
    return _type == Type.ISIS_L1 || _type == Type.ISIS_EL1;
  }

  public boolean isIsisExternal() {
    return _type == Type.ISIS_EL1 || _type == Type.ISIS_EL2;
  }

  public boolean isConnected() {
    return _type == Type.CONNECTED;
  }

  public boolean isStatic() {
    return _type == Type.STATIC;
  }

  public boolean isBest() {
    return _type == Type.BEST;
  }

  public String name() {
    return _type.toString();
  }

  @Override
  public boolean equals(Object o) {
    if (this == o) {
      return true;
    }
    if (o == null || getClass() != o.getClass()) {
      return false;
    }

    Protocol protocol = (Protocol) o;

    return _type == protocol._type;
  }

  @Override
  public int hashCode() {
    return _type != null ? _type.ordinal() : 0;
  }
}
