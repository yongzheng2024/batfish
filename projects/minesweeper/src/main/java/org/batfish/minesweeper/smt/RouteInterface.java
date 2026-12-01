package org.batfish.minesweeper.smt;

import static java.util.Objects.requireNonNull;

import com.microsoft.z3.ArithExpr;
import com.microsoft.z3.BitVecExpr;
import com.microsoft.z3.BoolExpr;
import javax.annotation.Nullable;

/**
 * Read-only snapshot of the common route attributes at a native transfer boundary.
 *
 * <p>Expressions are borrowed from an existing record: construction allocates no SMT variables and
 * adds no constraints. An absent attribute stays absent; it is neither a free variable nor an
 * implicit zero. Auxiliary protocol metadata remains on the native records. This view alone is not
 * a complete signature for an arbitrary routing-policy function.
 *
 * <p>The destination IP is the encoding's packet query, not an advertised network address. Together
 * with prefix length it supplies the existing prefix-matching context; no /24 mask is assumed.
 * Attributes describe a route only when permitted is true. In particular, values attached to a
 * rejected output must not be interpreted as a returned route.
 */
final class RouteInterface {
  private final String _recordName;
  private final BitVecExpr _destinationIp;
  private final BoolExpr _permitted;
  private final ArithExpr _prefixLength;
  @Nullable private final ArithExpr _metric;
  @Nullable private final ArithExpr _med;
  @Nullable private final ArithExpr _localPref;
  @Nullable private final BitVecExpr _communities;
  @Nullable private final ArithExpr _adminDist;

  RouteInterface(SymbolicRouteBV route, BitVecExpr destinationIp) {
    _recordName = route.getName();
    _destinationIp = requireNonNull(destinationIp);
    _permitted = requireNonNull(route.getPermitted());
    _prefixLength = requireNonNull(route.getPrefixLength());
    _metric = route.getMetric();
    _med = route.getMed();
    _localPref = route.getLocalPref();
    _communities = route.getCommunitiesBitVec();
    _adminDist = route.getAdminDist();
  }

  String getRecordName() {
    return _recordName;
  }

  BitVecExpr getDestinationIp() {
    return _destinationIp;
  }

  BoolExpr getPermitted() {
    return _permitted;
  }

  ArithExpr getPrefixLength() {
    return _prefixLength;
  }

  /** AS-path length for a BGP record; the native metric for other protocols. */
  @Nullable
  ArithExpr getMetric() {
    return _metric;
  }

  @Nullable
  ArithExpr getMed() {
    return _med;
  }

  @Nullable
  ArithExpr getLocalPref() {
    return _localPref;
  }

  /** Uses the owning graph's community index; null means no bit-vector was allocated. */
  @Nullable
  BitVecExpr getCommunities() {
    return _communities;
  }

  /** Local selection metadata, not an attribute advertised over an eBGP session. */
  @Nullable
  ArithExpr getAdminDist() {
    return _adminDist;
  }
}
