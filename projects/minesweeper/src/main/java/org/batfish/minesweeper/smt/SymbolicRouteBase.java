package org.batfish.minesweeper.smt;

import com.microsoft.z3.ArithExpr;
import com.microsoft.z3.BitVecExpr;
import com.microsoft.z3.BoolExpr;
import com.microsoft.z3.Context;
import com.microsoft.z3.Expr;
import java.util.ArrayList;
import java.util.List;
import java.util.Map;
import javax.annotation.Nullable;
import org.batfish.minesweeper.CommunityVar;
import org.batfish.minesweeper.Protocol;

/**
 * Base type for a symbolic record of control plane message attributes. Attributes are specialized
 * based on the protocol, and which optimizations are applicable to the network.
 *
 * <p>Community membership may be encoded either as a map of per-community {@link BoolExpr} ({@link
 * SymbolicRoute}) or as a single bit-vector ({@link SymbolicRouteBV}).
 *
 * @author Ryan Beckett
 */
public abstract class SymbolicRouteBase {

  protected String _name;

  protected Protocol _proto;

  protected EncoderSlice _enc;
  // configure _isUsed to false via call ... (only two parameters constructor method)
  // configure _isUsed to true via call ... (more than two parameters constructor method)
  protected boolean _isUsed;

  protected boolean _isEnv;

  protected boolean _isBest;

  protected boolean _isBestOverall;

  protected boolean _isExport;

  protected BoolExpr _permitted;

  protected ArithExpr _prefixLength;

  protected ArithExpr _adminDist;

  // A record holds one selected route. Share one integer across mutually exclusive protocol
  // variants, including OVERALL_BEST. Keep the serialized "_metric" name for existing consumers.
  // This is storage only. Selection and transfer use the typed views below.
  private final ArithExpr _metricSlot;
  private final BgpAttributes _bgp;
  private final OspfAttributes _ospf;

  private static final class BgpAttributes {
    ArithExpr asPathLength;
    BitVecExpr asPathMembers;
    BitVecExpr firstAs;
    ArithExpr med;
    ArithExpr localPref;
    BoolExpr internal;
    ArithExpr nextHopIgpCost;
    ArithExpr routerId;
    SymbolicOriginatorId clientId;
    SymbolicBgpState state;

    BgpAttributes() {}

    BgpAttributes(BgpAttributes source) {
      asPathLength = source.asPathLength;
      asPathMembers = source.asPathMembers;
      firstAs = source.firstAs;
      med = source.med;
      localPref = source.localPref;
      internal = source.internal;
      nextHopIgpCost = source.nextHopIgpCost;
      routerId = source.routerId;
      clientId = source.clientId;
      state = source.state == null ? null : new SymbolicBgpState(source.state);
    }
  }

  private static final class OspfAttributes {
    ArithExpr cost;
    SymbolicEnum<Long> area;
    SymbolicOspfType type;

    OspfAttributes() {}

    OspfAttributes(OspfAttributes source) {
      cost = source.cost;
      area = source.area;
      type = source.type == null ? null : new SymbolicOspfType(source.type);
    }
  }

  protected SymbolicEnum<Protocol> _protocolHistory;

  SymbolicRouteBase(String name, Protocol proto) {
    _name = name;
    _proto = proto;
    _enc = null;
    _isUsed = false;
    _isBest = false;
    _isBestOverall = false;
    _isEnv = false;
    _isExport = false;
    _metricSlot = null;
    _bgp = new BgpAttributes();
    _ospf = new OspfAttributes();
  }

  /*
   * Copy constructor fragment: shared fields only. Subclasses copy community state separately.
   */
  SymbolicRouteBase(SymbolicRouteBase other) {
    _name = other._name;
    _proto = other._proto;
    _enc = other._enc;
    _isUsed = other._isUsed;
    _isBest = other._isBest;
    _isBestOverall = other._isBestOverall;
    _isEnv = other._isEnv;
    _isExport = other._isExport;
    _prefixLength = other._prefixLength;
    _metricSlot = other._metricSlot;
    _adminDist = other._adminDist;
    _bgp = new BgpAttributes(other._bgp);
    _ospf = new OspfAttributes(other._ospf);
    _permitted = other._permitted;
    _protocolHistory = other._protocolHistory;
  }

  SymbolicRouteBase(
      EncoderSlice slice,
      String name,
      String router,
      Protocol proto,
      Optimizations opts,
      @Nullable SymbolicEnum<Protocol> h,
      boolean isAbstract) {
    _name = name;
    _proto = proto;
    _enc = slice;
    _isUsed = true;
    _isExport = _name.contains("EXPORT");
    _isEnv = _name.contains("_ENV-");
    _isBest = _name.contains("_BEST");
    _isBestOverall = (_isBest && _name.contains("_OVERALL"));

    @SuppressWarnings("PMD.CloseResource")
    Context ctx = slice.getCtx();

    _protocolHistory = h;
    _bgp = new BgpAttributes();
    _ospf = new OspfAttributes();
    List<Protocol> protocols = slice.getProtocols().get(router);
    boolean usesBgp = proto.isBgp() || (proto.isBest() && protocols.contains(Protocol.BGP));
    boolean usesOspf = proto.isOspf() || (proto.isBest() && protocols.contains(Protocol.OSPF));
    boolean modelAd =
        proto.isStatic()
            || (!proto.isConnected()
                && !_isEnv
                && ((_isBestOverall
                        && (protocols.size() > 1 || protocols.contains(Protocol.STATIC)))
                    || opts.getKeepAdminDist()));

    _prefixLength = ctx.mkIntConst(name + "_prefixLength");
    _permitted = ctx.mkBoolConst(name + "_permitted");
    _adminDist = modelAd ? ctx.mkIntConst(name + "_adminDist") : null;
    _metricSlot = proto.isConnected() ? null : ctx.mkIntConst(name + "_metric");
    initCommunities(slice, name, router, proto, opts, ctx, usesBgp);

    if (usesBgp) {
      _bgp.asPathLength = projectMetric(Protocol.BGP);
      // Only decision points and external inputs need independent AS path variables.
      // TransferSSA supplies the derived expressions on import and export records.
      if (_isBest || _isEnv) {
        AsPathLayout layout = slice.getEncoder().getAsPathLayout();
        _bgp.asPathMembers = ctx.mkBVConst(name + "_asPathMembers", layout.width());
        if (layout.trackFirst()) {
          _bgp.firstAs = ctx.mkBVConst(name + "_firstAs", 32);
        }
      }
      if (opts.getKeepMed()) {
        _bgp.med = ctx.mkIntConst(name + "_med");
      }
      if (slice.isMainSlice() && !_isEnv && opts.getKeepLocalPref()) {
        _bgp.localPref = ctx.mkIntConst(name + "_localPref");
      }
      boolean modelInternal = slice.isMainSlice() && opts.getNeedBgpInternal().contains(router);
      if (modelInternal) {
        _bgp.internal = ctx.mkBoolConst(name + "_bgpInternal");
      }
      if ((_isBest && modelInternal) || (isAbstract && !_isExport)) {
        _bgp.nextHopIgpCost = ctx.mkIntConst(name + "_igpMetric");
      }
      if (_isBest && slice.isMainSlice() && opts.getNeedRouterId().contains(router)) {
        _bgp.routerId = ctx.mkIntConst(name + "_routerID");
      }
      if (slice.isMainSlice() && slice.getEncoder().modelsIbgp()) {
        _bgp.state =
            new SymbolicBgpState(
                ctx, name, slice.getEncoder().getClusterWidth(), slice.getAllVariables());
      }
      if (opts.getNeedOriginatorIds()) {
        _bgp.clientId = new SymbolicOriginatorId(slice, name + "_clientId");
      }
    }
    if (usesOspf) {
      _ospf.cost = projectMetric(Protocol.OSPF);
      if (opts.getKeepOspfType()) {
        _ospf.type = new SymbolicOspfType(slice, name + "_ospfType");
      }
      if (_isBest) {
        List<Long> areaIds = new ArrayList<>(slice.getGraph().getAreaIds().get(router));
        if (areaIds.size() > 1) {
          _ospf.area = new SymbolicEnum<>(slice, areaIds, name + "_ospfArea");
        }
      }
    }
    addExprs(slice);
  }

  /** Subclasses allocate community variables (bool map vs bit-vector). */
  protected abstract void initCommunities(
      EncoderSlice slice,
      String name,
      String router,
      Protocol proto,
      Optimizations opts,
      Context ctx,
      boolean usesBgp);

  protected final void addExprs(EncoderSlice enc) {
    Map<String, Expr> all = enc.getAllVariables();

    all.put(_permitted.toString(), _permitted);
    if (_adminDist != null) {
      all.put(_adminDist.toString(), _adminDist);
    }
    if (_bgp.med != null) {
      all.put(_bgp.med.toString(), _bgp.med);
    }
    if (_bgp.localPref != null) {
      all.put(_bgp.localPref.toString(), _bgp.localPref);
    }
    if (_metricSlot != null) {
      all.put(_metricSlot.toString(), _metricSlot);
    }
    if (_prefixLength != null) {
      all.put(_prefixLength.toString(), _prefixLength);
    }
    if (_bgp.routerId != null) {
      all.put(_bgp.routerId.toString(), _bgp.routerId);
    }
    if (_bgp.internal != null) {
      all.put(_bgp.internal.toString(), _bgp.internal);
    }
    if (_ospf.area != null) {
      all.put(_ospf.area.getBitVec().toString(), _ospf.area.getBitVec());
    }
    if (_ospf.type != null) {
      all.put(_ospf.type.getBitVec().toString(), _ospf.type.getBitVec());
    }
    if (_bgp.clientId != null) {
      all.put(_bgp.clientId.getBitVec().toString(), _bgp.clientId.getBitVec());
    }
    if (_bgp.nextHopIgpCost != null) {
      all.put(_bgp.nextHopIgpCost.toString(), _bgp.nextHopIgpCost);
    }
    if (_bgp.asPathMembers != null) {
      all.put(_bgp.asPathMembers.toString(), _bgp.asPathMembers);
    }
    if (_bgp.firstAs != null) {
      all.put(_bgp.firstAs.toString(), _bgp.firstAs);
    }
    addCommunityExprs(all);
  }

  protected abstract void addCommunityExprs(Map<String, Expr> all);

  SymbolicBgpState getBgpState() {
    return _bgp.state;
  }

  boolean getIsUsed() {
    return _isUsed;
  }

  String getName() {
    return _name;
  }

  boolean isBest() {
    return _isBest;
  }

  boolean isEnv() {
    return _isEnv;
  }

  BoolExpr getPermitted() {
    return _permitted;
  }

  public void setPermitted(BoolExpr permitted) {
    _permitted = permitted;
  }

  BoolExpr isProtocol(Protocol protocol) {
    return _protocolHistory == null
        ? _enc.mkBool(protocol.equals(_proto))
        : _protocolHistory.checkIfValue(protocol);
  }

  // Do not let a source protocol's cost become an AS hop count (or vice versa) on redistribution.
  private ArithExpr projectMetric(Protocol protocol) {
    BoolExpr active = isProtocol(protocol);
    if (active.isTrue()) {
      return _metricSlot;
    }
    return active.isFalse() ? _enc.mkInt(0) : _enc.mkIf(active, _metricSlot, _enc.mkInt(0));
  }

  /** Raw record storage for binding, bounds and serialization only. */
  ArithExpr getMetricSlot() {
    return _metricSlot;
  }

  /** Batfish Main RIB compares MED for BGP and the native route cost otherwise. */
  ArithExpr getRibMetric() {
    return metricWithBgpValue(_bgp.med);
  }

  /** Redistribution copies the native metric. Existing BGP routes reset MED only on eBGP. */
  ArithExpr getExportMed(boolean external) {
    return metricWithBgpValue(external ? _enc.mkInt(0) : _bgp.med);
  }

  private ArithExpr metricWithBgpValue(ArithExpr bgpValue) {
    if (_bgp.med == null) {
      return _metricSlot == null ? _enc.mkInt(0) : _metricSlot;
    }
    if (_protocolHistory == null || _protocolHistory.getBitVec() == null) {
      return bgpValue;
    }
    return _enc.mkIf(isProtocol(Protocol.BGP), bgpValue, _metricSlot);
  }

  BitVecExpr getAsPathMembers() {
    return _bgp.asPathMembers;
  }

  void setAsPathMembers(BitVecExpr members) {
    _bgp.asPathMembers = members;
  }

  BitVecExpr getFirstAs() {
    return _bgp.firstAs;
  }

  void setFirstAs(BitVecExpr firstAs) {
    _bgp.firstAs = firstAs;
  }

  ArithExpr getAsPathLength() {
    return _bgp.asPathLength;
  }

  void setAsPathLength(ArithExpr length) {
    _bgp.asPathLength = length;
  }

  ArithExpr getOspfCost() {
    return _ospf.cost;
  }

  void setOspfCost(ArithExpr cost) {
    _ospf.cost = cost;
  }

  ArithExpr getStaticMetric() {
    return projectMetric(Protocol.STATIC);
  }

  ArithExpr getIsisMetric() {
    if (_protocolHistory == null) {
      return _proto.isIsis() ? _metricSlot : _enc.mkInt(0);
    }
    BoolExpr isis =
        _enc.mkOr(
            _protocolHistory.checkIfValue(Protocol.ISIS_L1),
            _protocolHistory.checkIfValue(Protocol.ISIS_EL1),
            _protocolHistory.checkIfValue(Protocol.ISIS_L2),
            _protocolHistory.checkIfValue(Protocol.ISIS_EL2));
    return _enc.mkIf(isis, _metricSlot, _enc.mkInt(0));
  }

  ArithExpr getLocalPref() {
    return _bgp.localPref;
  }

  public void setLocalPref(ArithExpr localPref) {
    _bgp.localPref = localPref;
  }

  ArithExpr getAdminDist() {
    return _adminDist;
  }

  public void setAdminDist(ArithExpr adminDist) {
    _adminDist = adminDist;
  }

  ArithExpr getMed() {
    return _bgp.med;
  }

  public void setMed(ArithExpr med) {
    _bgp.med = med;
  }

  ArithExpr getRouterId() {
    return _bgp.routerId;
  }

  ArithExpr getPrefixLength() {
    return _prefixLength;
  }

  public void setPrefixLength(ArithExpr prefixLength) {
    _prefixLength = prefixLength;
  }

  SymbolicEnum<Long> getOspfArea() {
    return _ospf.area;
  }

  public void setOspfArea(SymbolicEnum<Long> ospfArea) {
    _ospf.area = ospfArea;
  }

  SymbolicOspfType getOspfType() {
    return _ospf.type;
  }

  public void setOspfType(SymbolicOspfType ospfType) {
    _ospf.type = ospfType;
  }

  /** Bool-encoded routes only; see {@link SymbolicRoute} or use {@link SymbolicRoute#cast}. */
  public abstract Map<CommunityVar, BoolExpr> getCommunities();

  public abstract void setCommunities(Map<CommunityVar, BoolExpr> communities);

  SymbolicEnum<Protocol> getProtocolHistory() {
    return _protocolHistory;
  }

  public SymbolicOriginatorId getClientId() {
    return _bgp.clientId;
  }

  public void setClientId(SymbolicOriginatorId clientId) {
    _bgp.clientId = clientId;
  }

  BoolExpr getBgpInternal() {
    return _bgp.internal;
  }

  public void setBgpInternal(BoolExpr bgpInternal) {
    _bgp.internal = bgpInternal;
  }

  public ArithExpr getNextHopIgpCost() {
    return _bgp.nextHopIgpCost;
  }

  public void setNextHopIgpCost(ArithExpr igpMetric) {
    _bgp.nextHopIgpCost = igpMetric;
  }

  Protocol getProto() {
    return _proto;
  }

  @Override
  public boolean equals(Object o) {
    if (this == o) {
      return true;
    }
    if (o == null || getClass() != o.getClass()) {
      return false;
    }

    SymbolicRouteBase that = (SymbolicRouteBase) o;

    return _name.equals(that._name);
  }

  @Override
  public int hashCode() {
    return _name.hashCode();
  }

  public abstract SymbolicRouteBase copy();
}
