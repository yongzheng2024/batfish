package org.batfish.specloom.smt;

import static com.google.common.base.Preconditions.checkArgument;
import static java.util.Objects.requireNonNull;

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
import java.util.HashSet;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.function.Function;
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

    String getObjectSuffix() {
      return escape(_device, false) + "_" + _kind._symbol + "_" + escape(_name, true);
    }

    String getFunctionName() {
      return "Function_" + getObjectSuffix();
    }

    String getNativeName() {
      return "Native_" + getObjectSuffix();
    }

    String getActiveName() {
      return "Active_" + getObjectSuffix();
    }

    String getEnabledName() {
      return "Enabled_" + getObjectSuffix();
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
  private final Map<ObjectId, FuncDecl> _activeFunctions = new LinkedHashMap<>();
  private final Map<FuncDecl, ObjectId> _activeByDecl = new LinkedHashMap<>();
  private DatatypeSort _routeResult;
  private int _communityWidth;
  private final Map<ObjectId, BoolExpr> _enabled = new LinkedHashMap<>();
  private boolean _repairAll;

  static final class Definition {
    final ObjectId id;
    final Expr[] parameters;
    final Sort range;
    final Expr body;

    Definition(ObjectId id, Expr[] parameters, Sort range, Expr body) {
      this.id = id;
      this.parameters = parameters.clone();
      this.range = range;
      this.body = body;
    }
  }

  private final Map<ObjectId, Definition> _definitions = new LinkedHashMap<>();
  private final Set<ObjectId> _compiling = new HashSet<>();

  Map<ObjectId, Definition> getDefinitions() {
    return ImmutableMap.copyOf(_definitions);
  }

  Map<ObjectId, FuncDecl> getActiveDeclarations() {
    return ImmutableMap.copyOf(_activeFunctions);
  }

  @Nullable
  ObjectId getObjectIdForActive(FuncDecl declaration) {
    return _activeByDecl.get(declaration);
  }

  boolean isRepairable(ObjectId id) {
    return _enabled.containsKey(id);
  }

  BoolExpr mode(ObjectId id) {
    return _enabled.getOrDefault(id, _ctx.mkFalse());
  }

  /** Allocate one mode when each supported object is first defined, including dependencies. */
  void enableAll() {
    checkArgument(_definitions.isEmpty(), "Select repair modes before defining objects");
    _repairAll = true;
  }

  /**
   * Compile a native body once as a quantifier-free parameterized template. Nested calls to child
   * objects inside the compiled body target their {@code Active_*} dispatch macros, so parent and
   * child repair modes compose without {@code forall}.
   */
  void defineNative(
      ObjectId id,
      Sort[] domain,
      Sort range,
      String[] names,
      Set<Expr> configurationConstants,
      Function<Expr[], Expr> compiler) {
    if (_definitions.containsKey(id)) {
      return;
    }
    checkArgument(_compiling.add(id), "Recursive object definition: %s", id.getFunctionName());
    try {
      Expr[] parameters = new Expr[domain.length];
      for (int i = 0; i < domain.length; i++) {
        parameters[i] = _ctx.mkConst(names[i], domain[i]);
      }
      declare(id, parameters, range);
      declareActive(id, parameters, range);
      // Preserve the compiler's first encoding; simplification belongs to the solving view.
      Expr body = compiler.apply(parameters);
      checkArgument(
          body.getSort().equals(range), "Wrong native result sort: %s", id.getFunctionName());
      Set<Expr> allowed = new HashSet<>(configurationConstants);
      allowed.addAll(Arrays.asList(parameters));
      checkClosedBody(body, allowed, new HashSet<>());
      if (_repairAll) {
        request(id);
      }
      _definitions.put(id, new Definition(id, parameters, range, body));
    } finally {
      _compiling.remove(id);
    }
  }

  private FuncDecl declareActive(ObjectId id, Expr[] inputs, Sort result) {
    Sort[] domain = Arrays.stream(inputs).map(Expr::getSort).toArray(Sort[]::new);
    FuncDecl existing = _activeFunctions.get(id);
    if (existing != null) {
      checkArgument(
          Arrays.equals(existing.getDomain(), domain) && existing.getRange().equals(result),
          "Incompatible active schemas for %s",
          id.getActiveName());
      return existing;
    }
    FuncDecl active = _ctx.mkFuncDecl(id.getActiveName(), domain, result);
    _activeFunctions.put(id, active);
    _activeByDecl.put(active, id);
    return active;
  }

  /** Expand all {@code Active_*} placeholders into quantifier-free Z3 ASTs. */
  Expr expandActive(Expr expression) {
    Map<ObjectId, Expr> expandedNativeBodies = new LinkedHashMap<>();
    Map<Expr, Expr> memo = new LinkedHashMap<>();
    return expandActiveRec(expression, expandedNativeBodies, memo);
  }

  /** Expand all {@code Active_*} placeholders across assertions with shared memoization. */
  BoolExpr[] expandActive(BoolExpr[] assertions) {
    Map<ObjectId, Expr> expandedNativeBodies = new LinkedHashMap<>();
    Map<Expr, Expr> memo = new LinkedHashMap<>();
    BoolExpr[] result = new BoolExpr[assertions.length];
    for (int i = 0; i < assertions.length; i++) {
      result[i] = (BoolExpr) expandActiveRec(assertions[i], expandedNativeBodies, memo);
    }
    return result;
  }

  private Expr getExpandedNativeBody(ObjectId id, Map<ObjectId, Expr> expandedNativeBodies) {
    Expr cached = expandedNativeBodies.get(id);
    if (cached != null) {
      return cached;
    }
    Definition definition =
        requireNonNull(_definitions.get(id), "Missing native definition: " + id);
    Expr expanded = expandActiveRec(definition.body, expandedNativeBodies, new LinkedHashMap<>());
    expandedNativeBodies.put(id, expanded);
    return expanded;
  }

  private Expr expandActiveRec(
      Expr expression, Map<ObjectId, Expr> expandedNativeBodies, Map<Expr, Expr> memo) {
    Expr cached = memo.get(expression);
    if (cached != null) {
      return cached;
    }
    Expr result = expression;
    if (expression.isApp()) {
      Expr[] args = expression.getArgs();
      Expr[] rewritten = new Expr[args.length];
      boolean changed = false;
      for (int i = 0; i < args.length; i++) {
        rewritten[i] = expandActiveRec(args[i], expandedNativeBodies, memo);
        if (rewritten[i] != args[i]) {
          changed = true;
        }
      }
      ObjectId activeId = _activeByDecl.get(expression.getFuncDecl());
      if (activeId != null) {
        Definition definition = _definitions.get(activeId);
        Expr expandedBody = getExpandedNativeBody(activeId, expandedNativeBodies);
        Expr nativeInstance = expandedBody.substitute(definition.parameters, rewritten);
        BoolExpr enabled = _enabled.get(activeId);
        if (enabled != null) {
          Expr openCall = _functions.get(activeId).apply(rewritten);
          result = _ctx.mkITE(enabled, openCall, nativeInstance);
        } else {
          result = nativeInstance;
        }
      } else if (changed) {
        result = expression.update(rewritten);
      }
    }
    memo.put(expression, result);
    return result;
  }

  /** Return defined object IDs in dependency-first topological order (children before parents). */
  List<ObjectId> getTopologicalDefinitionIds() {
    List<ObjectId> order = new ArrayList<>();
    Set<ObjectId> visited = new HashSet<>();
    for (ObjectId id : _definitions.keySet()) {
      visitDefinitionDependencies(id, visited, order);
    }
    return order;
  }

  private void visitDefinitionDependencies(
      ObjectId id, Set<ObjectId> visited, List<ObjectId> order) {
    if (!visited.add(id)) {
      return;
    }
    Definition definition = _definitions.get(id);
    if (definition != null) {
      Set<ObjectId> deps = new java.util.LinkedHashSet<>();
      collectActiveDependencies(definition.body, new HashSet<>(), deps);
      for (ObjectId dep : deps) {
        visitDefinitionDependencies(dep, visited, order);
      }
      order.add(id);
    }
  }

  private void collectActiveDependencies(Expr expression, Set<Expr> seen, Set<ObjectId> deps) {
    if (!seen.add(expression)) {
      return;
    }
    if (expression.isApp()) {
      ObjectId target = _activeByDecl.get(expression.getFuncDecl());
      if (target != null) {
        deps.add(target);
      }
      for (Expr child : expression.getArgs()) {
        collectActiveDependencies(child, seen, deps);
      }
    }
  }

  String formatNativeDefineFun(ObjectId id) {
    Definition def = requireNonNull(_definitions.get(id), "Missing native definition: " + id);
    StringBuilder sb = new StringBuilder();
    sb.append("(define-fun ")
        .append(id.getNativeName())
        .append(" (")
        .append(formatParameterDecls(def.parameters))
        .append(") ")
        .append(def.range.toString())
        .append("\n  ")
        .append(def.body.toString())
        .append(")");
    return sb.toString();
  }

  String formatActiveDefineFun(ObjectId id) {
    Definition def = requireNonNull(_definitions.get(id), "Missing native definition: " + id);
    String paramCalls = formatParameterNames(def.parameters);
    String nativeCall = "(" + id.getNativeName() + " " + paramCalls + ")";
    StringBuilder sb = new StringBuilder();
    sb.append("(define-fun ")
        .append(id.getActiveName())
        .append(" (")
        .append(formatParameterDecls(def.parameters))
        .append(") ")
        .append(def.range.toString())
        .append("\n  ");
    BoolExpr enabled = _enabled.get(id);
    if (enabled != null) {
      sb.append("(ite ")
          .append(enabled.toString())
          .append("\n       (")
          .append(id.getFunctionName())
          .append(" ")
          .append(paramCalls)
          .append(")\n       ")
          .append(nativeCall)
          .append(")");
    } else {
      sb.append(nativeCall);
    }
    sb.append(")");
    return sb.toString();
  }

  private static String formatParameterDecls(Expr[] parameters) {
    StringBuilder sb = new StringBuilder();
    for (int i = 0; i < parameters.length; i++) {
      if (i > 0) {
        sb.append(" ");
      }
      sb.append("(")
          .append(parameters[i].toString())
          .append(" ")
          .append(parameters[i].getSort().toString())
          .append(")");
    }
    return sb.toString();
  }

  private static String formatParameterNames(Expr[] parameters) {
    StringBuilder sb = new StringBuilder();
    for (int i = 0; i < parameters.length; i++) {
      if (i > 0) {
        sb.append(" ");
      }
      sb.append(parameters[i].toString());
    }
    return sb.toString();
  }

  private void checkClosedBody(Expr expression, Set<Expr> allowed, Set<Expr> seen) {
    if (!seen.add(expression)) {
      return;
    }
    if (expression.isConst()
        && !expression.isNumeral()
        && !expression.equals(_ctx.mkTrue())
        && !expression.equals(_ctx.mkFalse())
        && !allowed.contains(expression)) {
      checkArgument(
          _routeResult != null && expression.equals(_routeResult.getConstructors()[0].apply()),
          "Object body captures non-parameter state: %s",
          expression);
    }
    for (Expr child : expression.getArgs()) {
      checkClosedBody(child, allowed, seen);
    }
  }

  Sort routeResultSort(int communityWidth) {
    return resultSort(communityWidth);
  }

  Expr routeResult(RouteInterface route) {
    DatatypeSort sort = resultSort(route.getCommunities().getSortSize());
    return _ctx.mkITE(
        route.getPermitted(),
        sort.getConstructors()[1].apply(attributes(route)),
        sort.getConstructors()[0].apply());
  }

  BoolExpr request(ObjectId id) {
    checkArgument(!_definitions.containsKey(id), "Select repair modes before defining objects");
    return _enabled.computeIfAbsent(id, key -> _ctx.mkBoolConst(key.getEnabledName()));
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

  /** Borrow the native matching coordinates; do not construct another prefix representation. */
  private Expr[] prefixInputs(BitVecExpr destination, ArithExpr length) {
    checkArgument(
        destination.getSortSize() == 32 && length instanceof IntExpr,
        "Expected an IPv4 destination and integer prefix length");
    return new Expr[] {destination, length};
  }

  private FuncDecl callableDecl(ObjectId id, Expr[] inputs, Sort result) {
    declare(id, inputs, result);
    if (_definitions.containsKey(id)) {
      return declareActive(id, inputs, result);
    }
    return _functions.get(id);
  }

  BoolExpr prefixList(String device, String name, BitVecExpr destination, ArithExpr length) {
    Expr[] inputs = prefixInputs(destination, length);
    ObjectId id = new ObjectId(device, Kind.PREFIX_LIST, name);
    return (BoolExpr) callableDecl(id, inputs, _ctx.getBoolSort()).apply(inputs);
  }

  BoolExpr communityList(String device, String name, @Nullable BitVecExpr communities) {
    checkArgument(
        communities != null,
        "A community-list interface requires the native community dictionary/BitVec");
    Expr[] inputs = {communities};
    ObjectId id = new ObjectId(device, Kind.COMMUNITY_LIST, name);
    return (BoolExpr) callableDecl(id, inputs, _ctx.getBoolSort()).apply(inputs);
  }

  private static Expr integer(@Nullable ArithExpr value, String field) {
    checkArgument(value instanceof IntExpr, "Missing or non-integer policy field: %s", field);
    return value;
  }

  private static Expr[] attributes(RouteInterface route) {
    checkArgument(route.getCommunities() != null, "A route-map requires the full community field");
    return new Expr[] {
      integer(route.getMetric(), "AS-path length"),
      integer(route.getMed(), "MED"),
      integer(route.getLocalPref(), "local preference"),
      route.getCommunities()
    };
  }

  private DatatypeSort resultSort(int communityWidth) {
    checkArgument(communityWidth > 0, "A route-map requires a nonempty community schema");
    if (_routeResult != null) {
      checkArgument(
          _communityWidth == communityWidth,
          "All route-map objects in one context must share the community schema");
      return _routeResult;
    }
    _communityWidth = communityWidth;
    Constructor reject =
        _ctx.mkConstructor(
            "Reject_route", "isReject_route", new String[0], new Sort[0], new int[0]);
    Constructor accept =
        _ctx.mkConstructor(
            "Accept_route",
            "isAccept_route",
            new String[] {"asPathLength", "med", "localPreference", "communities"},
            new Sort[] {
              _ctx.getIntSort(),
              _ctx.getIntSort(),
              _ctx.getIntSort(),
              _ctx.mkBitVecSort(communityWidth)
            },
            new int[4]);
    _routeResult = _ctx.mkDatatypeSort("Result_route", new Constructor[] {reject, accept});
    return _routeResult;
  }

  RouteMapApplication routeMap(String device, String name, RouteInterface preparedInput) {
    Expr[] fields = attributes(preparedInput);
    List<Expr> inputs = new ArrayList<>();
    inputs.addAll(
        Arrays.asList(
            prefixInputs(preparedInput.getDestinationIp(), preparedInput.getPrefixLength())));
    inputs.addAll(Arrays.asList(fields));
    Expr[] args = inputs.toArray(new Expr[0]);
    int width = preparedInput.getCommunities().getSortSize();
    DatatypeSort result = resultSort(width);
    ObjectId id = new ObjectId(device, Kind.ROUTE_MAP, name);
    FuncDecl function = callableDecl(id, args, result);
    return new RouteMapApplication(function.apply(args), result, width);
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

    BitVecExpr getCommunities() {
      return (BitVecExpr) _sort.getAccessors()[1][3].apply(_value);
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
