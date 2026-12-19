"""Eliminate closed, total acyclic native object definitions before finite extraction.

This accepts compiler-owned equations forall args. F(args) = body, with an optional
object-owned mode guard. It does not perform general quantified-UF elimination.
Definitions are checked against the actual asserted network and reconstructed by
substitution; open object interpretations remain untouched.
"""
import z3
from speclens.utils.functional_subspec import walk, scalars, Inconclusive


def is_macro_schema(objects):
    """Return True if metadata uses quantifier-free Native_*/Active_* define-fun macros."""
    return bool(objects) and any(
        'activeDefinition' in obj
        or obj.get('definition', '').lstrip().startswith('(define-fun ')
        for obj in objects.values()
    )


class NativeObjects:
    def __init__(self, base, objects, functions, expression, configuration_constants=()):
        self.base = base
        self.objects = objects
        self.functions = functions
        self.is_macro = is_macro_schema(objects)
        self.flags = {name: expression(obj['enabled']) for name, obj in objects.items()
                      if obj.get('repairable', False)}
        for flag in self.flags.values():
            if not (z3.is_const(flag) and z3.is_bool(flag)
                    and flag.decl().kind() == z3.Z3_OP_UNINTERPRETED):
                raise ValueError('Object mode must be a Boolean variable')
        if self.is_macro:
            if any(z3.is_quantifier(n) for n in walk(base)):
                raise ValueError('Macro-mode network encoding must be quantifier-free')
            for name, obj in objects.items():
                if not obj.get('repairable', False) and obj.get('enabled') != 'false':
                    raise ValueError('A non-repairable object must be closed: ' + name)
                defn = obj.get('activeDefinition', obj.get('definition', ''))
                if not defn.lstrip().startswith('(define-fun '):
                    raise ValueError('Expected define-fun macro definition for: ' + name)
            self.definitions = {}
            self.bodies = {}
            self.dependencies = {}
            self.network = base
            self._cache = {}
            return
        allowed = {expression(text) for text in configuration_constants}
        assertions, pending = [], [base]
        while pending:
            term = pending.pop()
            if z3.is_and(term):
                pending.extend(term.children())
            else:
                assertions.append(term)
        self.definitions = {}
        self.bodies = {}
        for name, obj in objects.items():
            if 'definition' not in obj:
                raise ValueError('Missing native implementation definition: ' + name)
            definition = expression(obj['definition'])
            if not any(z3.eq(definition, assertion) for assertion in assertions):
                raise ValueError('Native definition is not asserted in the network: ' + name)
            quantifier = definition
            if name in self.flags:
                if not (z3.is_implies(definition)
                        and z3.eq(definition.arg(0), z3.Not(self.flags[name]))):
                    raise ValueError('Native definition must use only its object mode guard')
                quantifier = definition.arg(1)
            elif obj['enabled'] != 'false':
                raise ValueError('A non-repairable object must be closed')
            function = functions[name]
            if not (z3.is_quantifier(quantifier) and quantifier.is_forall()
                    and quantifier.num_vars() == function.arity()):
                raise ValueError('Expected a total native function definition')
            equality = quantifier.body()
            if not z3.is_eq(equality):
                raise ValueError('Native definition must be an equality')
            left, body = equality.children()
            if not z3.is_app(left) or left.decl() != function:
                raise ValueError('Native definition has a different function identity')
            n = function.arity()
            for i, argument in enumerate(left.children()):
                if not (z3.is_var(argument) and z3.get_var_index(argument) == n - 1 - i
                        and quantifier.var_sort(i) == function.domain(i)):
                    raise ValueError('Native definition must bind every formal argument in order')
            if body.sort() != function.range() or any(z3.is_quantifier(x) for x in walk(body)):
                raise ValueError('Native implementation is not a quantifier-free expression')
            if not scalars(body) <= allowed:
                raise ValueError('Native object captures state outside configuration constants')
            # substitute_funs expects argument0 at Var(0); SMT forall stores it at Var(n-1).
            self.bodies[function] = z3.substitute_vars(body, *[
                z3.Var(n - 1 - j, function.domain(n - 1 - j)) for j in range(n)])
            self.definitions[function] = definition
        self.dependencies = {
            f: {x.decl() for x in walk(body) if z3.is_app(x) and x.num_args()
                and x.decl().kind() == z3.Z3_OP_UNINTERPRETED}
            for f, body in self.bodies.items()}
        seen, active = set(), set()

        def audit(f):
            if f in active:
                raise ValueError('Cyclic native object definitions')
            if f in seen:
                return
            active.add(f)
            for dep in self.dependencies[f]:
                if dep not in self.bodies:
                    raise ValueError('Unregistered native object dependency')
                audit(dep)
            active.remove(f); seen.add(f)
        for f in self.bodies:
            audit(f)
        self.network = z3.And(*[a for a in assertions
                                if not any(z3.eq(a, d) for d in self.definitions.values())])
        self._cache = {}

    def prepare(self, modes):
        if set(modes) != set(self.flags) or any(type(v) is not bool for v in modes.values()):
            raise ValueError('Explicit Boolean mode required for every repairable object')
        key = tuple(sorted(modes.items()))
        if key in self._cache:
            return self._cache[key]
        bindings = [(flag, z3.BoolVal(modes[name])) for name, flag in self.flags.items()]
        if self.is_macro:
            self._cache[key] = (bindings, [])
            return bindings, []
        closed = {f for name, f in self.functions.items() if not modes.get(name, False)}
        resolved = {}

        def resolve(f):
            if f in resolved:
                return resolved[f]
            body = self.bodies[f]
            replacements = [(dep, resolve(dep)) for dep in self.dependencies[f] if dep in closed]
            resolved[f] = z3.substitute_funs(body, *replacements) if replacements else body
            return resolved[f]
        for f in closed:
            resolve(f)
        replacements = list(resolved.items())
        # Construct the full interpretation of every removed closed object, including all
        # input points not called by this network. Its defining axiom must become true.
        for f in closed:
            definition = z3.substitute(self.definitions[f], *bindings) if bindings else self.definitions[f]
            witness = z3.simplify(z3.substitute_funs(definition, *replacements))
            if not z3.is_true(witness):
                raise Inconclusive('Native function extension witness did not discharge its definition')
        self._cache[key] = (bindings, replacements)
        return bindings, replacements

    def normalize(self, formula, modes):
        bindings, replacements = self.prepare(modes)
        result = z3.substitute(formula, *bindings) if bindings else formula
        result = z3.substitute_funs(result, *replacements) if replacements else result
        result = z3.simplify(result)
        if any(z3.is_quantifier(node) for node in walk(result)):
            raise ValueError('Unsupported quantifier remains after native definition elimination')
        if self.is_macro:
            closed = {f for name, f in self.functions.items() if not modes.get(name, False)}
            leaked = {
                str(node.decl().name())
                for node in walk(result)
                if z3.is_app(node) and node.num_args() and node.decl() in closed
            }
            if leaked:
                raise ValueError('Closed object functions remained after macro folding: ' + ', '.join(sorted(leaked)))
        return result

    def network_for(self, modes):
        return self.normalize(self.network, modes)
