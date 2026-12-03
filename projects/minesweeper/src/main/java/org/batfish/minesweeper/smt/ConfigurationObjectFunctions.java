package org.batfish.minesweeper.smt;

import static com.google.common.base.Preconditions.checkArgument;
import static java.util.Objects.requireNonNull;

import com.google.common.collect.ImmutableList;
import com.google.common.collect.ImmutableMap;
import com.microsoft.z3.ArithExpr;
import com.microsoft.z3.BitVecExpr;
import com.microsoft.z3.BoolExpr;
import com.microsoft.z3.Constructor;
import com.microsoft.z3.Context;
import com.microsoft.z3.DatatypeSort;
import com.microsoft.z3.Expr;
import com.microsoft.z3.FuncDecl;
import com.microsoft.z3.IntExpr;
import com.microsoft.z3.Sort;
import java.nio.charset.StandardCharsets;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import javax.annotation.Nullable;

/**
 * Function interfaces for device-local configuration objects in one repair problem.
 *
 * <p>This explicitly constructed registry allocates functions, not scalar input/output aliases or
 * solver assertions. It does not enable repair in the native encoder. Callers own activation,
 * native bindings, legal domains, and protocol processing. All slices of one repair problem must
 * use the same registry and community dictionary; different configuration snapshots must use
 * separate solver contexts until an explicit snapshot namespace is implemented.
 *
 * <p>The route-map schema covers the bounded eBGP repair observation family, not every native
 * routing-policy expression. In particular, protocol history and policy call/default context are
 * not represented. A compiler integration must audit targets before using this interface.
 */
final class ConfigurationObjectFunctions {
  enum Kind {
    PREFIX_LIST("prefix_list"),
    COMMUNITY_LIST("community_list"),
    ROUTE_MAP("route_map");

    private final String _symbol;

    Kind(String symbol) {
      _symbol = symbol;
    }
  }

  /** Identity is configuration metadata, never inferred by splitting an SMT name. */
  static final class ObjectId {
    private final String _device;
    private final Kind _kind;
    private final String _name;

    ObjectId(String device, Kind kind, String name) {
      checkArgument(!requireNonNull(device).isEmpty(), "Device identity must not be empty");
      checkArgument(!requireNonNull(name).isEmpty(), "Configuration name must not be empty");
      _device = device;
      _kind = requireNonNull(kind);
      _name = name;
    }

    String getDevice() {
      return _device;
    }

    Kind getKind() {
      return _kind;
    }

    String getName() {
      return _name;
    }

    String getFunctionName() {
      return "Function_" + escape(_device, false) + "_" + _kind._symbol + "_" + escape(_name, true);
    }

    @Override
    public boolean equals(Object other) {
      if (!(other instanceof ObjectId)) {
        return false;
      }
      ObjectId that = (ObjectId) other;
      return _device.equals(that._device) && _kind == that._kind && _name.equals(that._name);
    }

    @Override
    public int hashCode() {
      return java.util.Objects.hash(_device, _kind, _name);
    }
  }

  private final Context _ctx;
  private final Map<ObjectId, FuncDecl> _functions = new LinkedHashMap<>();
  private final Map<Integer, DatatypeSort> _results = new LinkedHashMap<>();
  private final Map<ObjectId, BoolExpr> _enabled = new LinkedHashMap<>();

  BoolExpr request(ObjectId id) {
    return _enabled.computeIfAbsent(
        id,
        key ->
            _ctx.mkBoolConst("Enabled_" + key.getFunctionName().substring("Function_".length())));
  }

  @Nullable
  BoolExpr getEnabled(ObjectId id) {
    return _enabled.get(id);
  }

  Map<ObjectId, BoolExpr> getModes() {
    return ImmutableMap.copyOf(_enabled);
  }

  BoolExpr nativeModes() {
    return _ctx.mkAnd(_enabled.values().stream().map(_ctx::mkNot).toArray(BoolExpr[]::new));
  }

  void validateRequestedObjects() {
    for (ObjectId id : _enabled.keySet()) {
      checkArgument(
          _functions.containsKey(id),
          "Requested object has no supported encoded call: %s",
          id.getFunctionName());
    }
  }

  ConfigurationObjectFunctions(Context ctx) {
    _ctx = requireNonNull(ctx);
  }

  Map<ObjectId, FuncDecl> getDeclarations() {
    return ImmutableMap.copyOf(_functions);
  }

  private static String escape(String text, boolean allowUnderscore) {
    StringBuilder result = new StringBuilder();
    for (byte b : text.getBytes(StandardCharsets.UTF_8)) {
      int c = b & 255;
      if ((c >= 'a' && c <= 'z')
          || (c >= 'A' && c <= 'Z')
          || (c >= '0' && c <= '9')
          || c == '-'
          || c == '.'
          || (allowUnderscore && c == '_')) {
        result.append((char) c);
      } else {
        result
            .append('%')
            .append("0123456789ABCDEF".charAt(c >>> 4))
            .append("0123456789ABCDEF".charAt(c & 15));
      }
    }
    return result.toString();
  }

  private FuncDecl declare(ObjectId id, Expr[] inputs, Sort result) {
    Sort[] domain = Arrays.stream(inputs).map(Expr::getSort).toArray(Sort[]::new);
    FuncDecl existing = _functions.get(id);
    if (existing != null) {
      checkArgument(
          Arrays.equals(existing.getDomain(), domain) && existing.getRange().equals(result),
          "Incompatible schemas for %s",
          id.getFunctionName());
      return existing;
    }
    FuncDecl function = _ctx.mkFuncDecl(id.getFunctionName(), domain, result);
    _functions.put(id, function);
    return function;
  }

  /** Caller retains native 0 <= length <= 32 constraints; no fresh prefix variable. */
  BitVecExpr canonicalPrefix(BitVecExpr destination, ArithExpr length) {
    checkArgument(
        destination.getSortSize() == 32 && length instanceof IntExpr,
        "Expected an IPv4 destination and integer prefix length");
    return _ctx.mkBVAND(
        destination,
        _ctx.mkBVSHL(
            _ctx.mkBV(-1, 32),
            _ctx.mkBVSub(_ctx.mkBV(32, 32), _ctx.mkInt2BV(32, (IntExpr) length))));
  }

  BoolExpr prefixList(String device, String name, BitVecExpr destination, ArithExpr length) {
    Expr[] inputs = {canonicalPrefix(destination, length), length};
    return (BoolExpr)
        declare(new ObjectId(device, Kind.PREFIX_LIST, name), inputs, _ctx.getBoolSort())
            .apply(inputs);
  }

  BoolExpr communityList(String device, String name, @Nullable BitVecExpr communities) {
    checkArgument(
        communities != null,
        "A community-list interface requires the native community dictionary/BitVec");
    Expr[] inputs = {communities};
    return (BoolExpr)
        declare(new ObjectId(device, Kind.COMMUNITY_LIST, name), inputs, _ctx.getBoolSort())
            .apply(inputs);
  }

  private static Expr integer(@Nullable ArithExpr value, String field) {
    checkArgument(value instanceof IntExpr, "Missing or non-integer policy field: %s", field);
    return value;
  }

  private static Expr[] attributes(RouteInterface route) {
    List<Expr> fields =
        new ArrayList<>(
            ImmutableList.of(
                integer(route.getMetric(), "AS-path length"),
                integer(route.getMed(), "MED"),
                integer(route.getLocalPref(), "local preference")));
    if (route.getCommunities() != null) {
      fields.add(route.getCommunities());
    }
    return fields.toArray(new Expr[0]);
  }

  private DatatypeSort resultSort(int communityWidth) {
    return _results.computeIfAbsent(
        communityWidth,
        width -> {
          String name = "PolicyResult_" + (width == 0 ? "no_communities" : "communities_" + width);
          List<String> fields =
              new ArrayList<>(
                  ImmutableList.of(
                      name + "_asPathLength", name + "_med", name + "_localPreference"));
          List<Sort> sorts =
              new ArrayList<>(
                  ImmutableList.of(_ctx.getIntSort(), _ctx.getIntSort(), _ctx.getIntSort()));
          if (width != 0) {
            fields.add(name + "_communities");
            sorts.add(_ctx.mkBitVecSort(width));
          }
          Constructor reject =
              _ctx.mkConstructor(
                  name + "_reject", name + "_isReject", new String[0], new Sort[0], new int[0]);
          Constructor accept =
              _ctx.mkConstructor(
                  name + "_accept",
                  name + "_isAccept",
                  fields.toArray(new String[0]),
                  sorts.toArray(new Sort[0]),
                  new int[sorts.size()]);
          return _ctx.mkDatatypeSort(name, new Constructor[] {reject, accept});
        });
  }

  RouteMapApplication routeMap(String device, String name, RouteInterface preparedInput) {
    Expr[] fields = attributes(preparedInput);
    List<Expr> inputs = new ArrayList<>();
    inputs.add(canonicalPrefix(preparedInput.getDestinationIp(), preparedInput.getPrefixLength()));
    inputs.add(preparedInput.getPrefixLength());
    inputs.addAll(Arrays.asList(fields));
    int width =
        preparedInput.getCommunities() == null ? 0 : preparedInput.getCommunities().getSortSize();
    DatatypeSort result = resultSort(width);
    FuncDecl function =
        declare(new ObjectId(device, Kind.ROUTE_MAP, name), inputs.toArray(new Expr[0]), result);
    return new RouteMapApplication(function.apply(inputs.toArray(new Expr[0])), result, width);
  }

  /** A result expression, not an additional route record or globally declared SMT variable. */
  final class RouteMapApplication {
    private final Expr _value;
    private final DatatypeSort _sort;
    private final int _communityWidth;

    private RouteMapApplication(Expr value, DatatypeSort sort, int communityWidth) {
      _value = value;
      _sort = sort;
      _communityWidth = communityWidth;
    }

    Expr getValue() {
      return _value;
    }

    BoolExpr getAccepted() {
      return (BoolExpr) _sort.getRecognizers()[1].apply(_value);
    }

    ArithExpr getMetric() {
      return (ArithExpr) _sort.getAccessors()[1][0].apply(_value);
    }

    ArithExpr getMed() {
      return (ArithExpr) _sort.getAccessors()[1][1].apply(_value);
    }

    ArithExpr getLocalPref() {
      return (ArithExpr) _sort.getAccessors()[1][2].apply(_value);
    }

    @Nullable
    BitVecExpr getCommunities() {
      return _communityWidth == 0 ? null : (BitVecExpr) _sort.getAccessors()[1][3].apply(_value);
    }

    /**
     * Binds a native POLICY result, before output validity and availability processing. Owned
     * native SSA definitions must accompany this constraint. The caller supplies the
     * activation/native-mode guard. This method neither asserts it nor copies the result fields.
     */
    BoolExpr bindNativeResult(RouteInterface policyResult, BoolExpr active) {
      int width =
          policyResult.getCommunities() == null ? 0 : policyResult.getCommunities().getSortSize();
      checkArgument(
          width == _communityWidth, "Native policy result has an incompatible community schema");
      Expr accepted = _sort.getConstructors()[1].apply(attributes(policyResult));
      Expr rejected = _sort.getConstructors()[0].apply();
      return _ctx.mkImplies(
          active, _ctx.mkEq(_value, _ctx.mkITE(policyResult.getPermitted(), accepted, rejected)));
    }
  }
}
