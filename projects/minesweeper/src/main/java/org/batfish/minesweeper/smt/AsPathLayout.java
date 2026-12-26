package org.batfish.minesweeper.smt;

import com.microsoft.z3.ArithExpr;
import com.microsoft.z3.BitVecExpr;
import com.microsoft.z3.BitVecNum;
import com.microsoft.z3.BoolExpr;
import com.microsoft.z3.Context;
import com.microsoft.z3.Model;
import java.io.PrintWriter;
import java.math.BigInteger;
import java.util.ArrayList;
import java.util.List;
import java.util.Map;
import java.util.TreeMap;
import java.util.TreeSet;
import org.batfish.datamodel.AsPath;
import org.batfish.datamodel.AsSet;
import org.batfish.datamodel.BgpActivePeerConfig;
import org.batfish.datamodel.bgp.AddressFamilyCapabilities;
import org.batfish.datamodel.bgp.AllowRemoteAsOutMode;
import org.batfish.minesweeper.Graph;
import org.batfish.minesweeper.GraphEdge;

/**
 * One bit per AS that can be queried by a modeled session. Repetitions contribute to length
 * independently. Only EXCEPT_FIRST requires an ordered attribute (the leading AS of an
 * AS_SEQUENCE). This abstraction cannot answer arbitrary AS path regexes or represent confederation
 * segments.
 */
final class AsPathLayout {
  private final Map<Long, Integer> _indexes = new TreeMap<>();
  private final boolean _trackFirst;

  AsPathLayout(Graph graph) {
    TreeSet<Long> ases = new TreeSet<>();
    boolean trackFirst = false;
    for (BgpActivePeerConfig peer : graph.getIbgpNeighbors().values()) {
      ases.add(peer.getLocalAs());
    }
    for (Map.Entry<GraphEdge, BgpActivePeerConfig> entry : graph.getEbgpNeighbors().entrySet()) {
      BgpActivePeerConfig peer = entry.getValue();
      ases.add(peer.getLocalAs());
      if (peer.getIpv4UnicastAddressFamily() == null) {
        continue;
      }
      AllowRemoteAsOutMode mode = capabilities(peer).getAllowRemoteAsOut();
      if (mode != AllowRemoteAsOutMode.ALWAYS) {
        ases.add(remoteAs(graph, entry.getKey()));
      }
      trackFirst |= mode == AllowRemoteAsOutMode.EXCEPT_FIRST;
    }
    ases.forEach(asn -> _indexes.put(asn, _indexes.size()));
    _trackFirst = trackFirst;
  }

  private static AddressFamilyCapabilities capabilities(BgpActivePeerConfig peer) {
    return peer.getIpv4UnicastAddressFamily().getAddressFamilyCapabilities();
  }

  static long remoteAs(Graph graph, GraphEdge edge) {
    BgpActivePeerConfig local = graph.findBgpNeighbor(edge);
    if (local.getRemoteAsns().isSingleton()) {
      return local.getRemoteAsns().singletonValue();
    }
    GraphEdge reverse = graph.getOtherEnd().get(edge);
    BgpActivePeerConfig remote = reverse == null ? null : graph.findBgpNeighbor(reverse);
    if (remote == null || !local.getRemoteAsns().contains(remote.getLocalAs())) {
      throw new IllegalArgumentException("Cannot resolve remote AS for " + edge);
    }
    return remote.getLocalAs();
  }

  int width() {
    return Math.max(1, _indexes.size());
  }

  boolean trackFirst() {
    return _trackFirst;
  }

  void writeIndexes(PrintWriter writer) {
    writer.println(width());
    _indexes.forEach((asn, bit) -> writer.println(asn + ": " + bit));
  }

  BitVecExpr prepend(Context ctx, BitVecExpr members, long asn) {
    Integer bit = _indexes.get(asn);
    if (bit == null) {
      return members; // A literal prepend that no session checks.
    }
    return ctx.mkBVOR(members, ctx.mkBV(BigInteger.ONE.shiftLeft(bit).toString(), width()));
  }

  BoolExpr absent(Context ctx, BitVecExpr members, long asn) {
    int bit = _indexes.get(asn);
    return ctx.mkEq(ctx.mkExtract(bit, bit, members), ctx.mkBV(0, 1));
  }

  /** Every symbolic external input must have at least one realizable AS_SEQUENCE. */
  BoolExpr validInput(Context ctx, ArithExpr length, BitVecExpr members, BitVecExpr first) {
    ArithExpr slots = ctx.mkInt(0);
    BoolExpr valid = ctx.mkTrue();
    BoolExpr knownFirst = ctx.mkFalse();
    for (long asn : _indexes.keySet()) {
      BoolExpr missing = absent(ctx, members, asn);
      slots = ctx.mkAdd(slots, (ArithExpr) ctx.mkITE(missing, ctx.mkInt(0), ctx.mkInt(1)));
      if (first != null) {
        BoolExpr leading = ctx.mkEq(first, ctx.mkBV(asn, 32));
        knownFirst = ctx.mkOr(knownFirst, leading);
        valid = ctx.mkAnd(valid, ctx.mkImplies(leading, ctx.mkNot(missing)));
      }
    }
    if (first != null) {
      BoolExpr empty = ctx.mkEq(length, ctx.mkInt(0));
      valid = ctx.mkAnd(valid, ctx.mkEq(empty, ctx.mkEq(first, ctx.mkBV(0, 32))));
      // A leading ASN outside the tracked set consumes another position.
      slots =
          ctx.mkAdd(
              slots,
              (ArithExpr) ctx.mkITE(ctx.mkOr(empty, knownFirst), ctx.mkInt(0), ctx.mkInt(1)));
    }
    return ctx.mkAnd(valid, ctx.mkLe(slots, length));
  }

  /** Produce one witness, not the original ordering, for an external counterexample. */
  AsPath witness(Model model, SymbolicRouteBV input, int length) {
    BigInteger bits = ((BitVecNum) model.evaluate(input.getAsPathMembers(), true)).getBigInteger();
    List<AsSet> path = new ArrayList<>();
    long first = 0;
    if (input.getFirstAs() != null && length > 0) {
      first = ((BitVecNum) model.evaluate(input.getFirstAs(), true)).getBigInteger().longValue();
      path.add(AsSet.of(first));
    }
    for (Map.Entry<Long, Integer> entry : _indexes.entrySet()) {
      if (entry.getKey() != first && bits.testBit(entry.getValue())) {
        path.add(AsSet.of(entry.getKey()));
      }
    }
    long other = 1;
    while (_indexes.containsKey(other)) {
      other++;
    }
    while (path.size() < length) {
      path.add(path.isEmpty() ? AsSet.of(other) : path.get(0));
    }
    return AsPath.of(path);
  }

  // Batfish checks the received path before the import policy on both kinds of session.
  BoolExpr importAllowed(Context ctx, BgpActivePeerConfig peer, SymbolicRouteBV advertisement) {
    return capabilities(peer).getAllowLocalAsIn()
        ? ctx.mkTrue()
        : absent(ctx, advertisement.getAsPathMembers(), peer.getLocalAs());
  }

  // Called before the export policy and before the automatic eBGP prepend.
  BoolExpr exportAllowed(Context ctx, Graph graph, GraphEdge edge, SymbolicRouteBV route) {
    switch (capabilities(graph.findBgpNeighbor(edge)).getAllowRemoteAsOut()) {
      case ALWAYS:
        return ctx.mkTrue();
      case NEVER:
        return absent(ctx, route.getAsPathMembers(), remoteAs(graph, edge));
      case EXCEPT_FIRST:
        return ctx.mkNot(ctx.mkEq(route.getFirstAs(), ctx.mkBV(remoteAs(graph, edge), 32)));
      default:
        throw new IllegalStateException("Unexpected allow-remote-as-out mode");
    }
  }
}
