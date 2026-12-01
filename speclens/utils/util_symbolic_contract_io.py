"""Load an explicit module manifest against a native slice and typed RIB interface."""

from pathlib import Path

import z3

from utils.util_smt import (
    extract_smt_declarations,
    parse_smt2_sexpr,
    tokenize_smt2_sexpr,
)
from utils.util_symbolic_contract import (
    ContractError,
    SharedCall,
    SymbolicProblem,
    variables,
)


def _sort(tree):
    if tree == "Bool":
        return z3.BoolSort()
    if tree == "Int":
        return z3.IntSort()
    if isinstance(tree, list) and len(tree) == 3 and tree[:2] == ["_", "BitVec"]:
        return z3.BitVecSort(int(tree[2]))
    raise ContractError(f"Unsupported scalar sort: {tree}")


def _parse(text):
    tree = parse_smt2_sexpr(tokenize_smt2_sexpr(text))
    if tree is None:
        raise ContractError(f"Malformed SMT expression: {text}")
    return tree


def load_problem(native_path: Path, interface, manifest):
    """Manifest defines module ownership/observations, never changes the RIB goal.

    `environment` is a trusted scope assumption (e.g. zero failures), not candidate
    output. Candidate generation must not change this manifest or the input RIB.
    Only trusted, explicitly named programmable mode flags can be opened. The
    name convention is validated; this file does not discover the Java registry.
    """
    text = native_path.read_text()
    allowed = {
        "router",
        "network",
        "aliases",
        "keep",
        "choices",
        "calls",
        "open_flags",
        "candidate",
        "environment",
    }
    if set(manifest) - allowed:
        raise ContractError(
            f"Unknown manifest fields: {sorted(set(manifest) - allowed)}"
        )
    declarations = {}
    for declaration in extract_smt_declarations(text.splitlines()):
        tree = _parse(declaration)
        if len(tree) != 4 or tree[0] != "declare-fun" or tree[2] != []:
            raise ContractError("Native interface requires scalar declarations")
        name = tree[1].strip("|")
        declarations[name] = z3.Const(name, _sort(tree[3]))
    native_names = set(declarations)

    def symbol(name):
        name = name.strip("|")
        if name not in declarations:
            raise ContractError(f"Unknown interface variable: {name}")
        return declarations[name]

    def expression(text, sort=None):
        sort = z3.BoolSort() if sort is None else sort
        result = z3.FreshConst(sort, "parsed_expression")
        decls = {**declarations, str(result): result}
        parsed = z3.parse_smt2_string(f"(assert (= |{result}| {text}))", decls=decls)
        return parsed[0].arg(1)

    aliases = manifest.get("aliases", {})
    for name, definition in aliases.items():
        if name.strip("|") in declarations:
            raise ContractError("Alias collides with a native variable")
        sort_tree = _parse(definition["sort"])
        declarations[name.strip("|")] = z3.Const(name.strip("|"), _sort(sort_tree))
    alias_values = {
        name.strip("|"): expression(definition["expression"], symbol(name).sort())
        for name, definition in aliases.items()
    }
    expanded, visiting = {}, set()

    def expand_alias(name):
        if name in visiting:
            raise ContractError("Cyclic observation aliases")
        if name not in expanded:
            visiting.add(name)
            replacements = [
                (v, expand_alias(str(v)))
                for v in variables(alias_values[name])
                if str(v) in alias_values
            ]
            expanded[name] = z3.substitute(alias_values[name], *replacements)
            visiting.remove(name)
        return expanded[name]

    alias_constraints = [symbol(name) == expand_alias(name) for name in alias_values]
    original = list(z3.parse_smt2_string(text))
    assertions = list(original)
    removed = {}
    opened = set()
    for name in manifest.get("open_flags", []):
        flag = symbol(name)
        if name.strip("|") in opened:
            raise ContractError("Duplicate programmable mode flag")
        opened.add(name.strip("|"))
        if (
            name.strip("|") not in native_names
            or not name.strip("|").endswith("_programmable_enabled")
            or not z3.is_bool(flag)
        ):
            raise ContractError(
                "Only registered programmable-enabled flags may be opened"
            )
        remaining = [a for a in assertions if not z3.simplify(a).eq(z3.Not(flag))]
        removed[name] = len(assertions) - len(remaining)
        assertions = [*remaining, flag]

    domain = expression(interface.domain.expression)
    assumptions = z3.And(*[expression(c.expression) for c in interface.assumptions])
    guarantee = z3.And(*[expression(c.expression) for c in interface.guarantees])
    environment = expression(manifest.get("environment", "true"))
    choices = tuple(symbol(name) for name in manifest.get("choices", []))
    calls = []
    for call in manifest["calls"]:
        inputs = tuple(
            expression(item["expression"], _sort(_parse(item["sort"])))
            for item in call["inputs"]
        )
        calls.append(
            SharedCall(
                call["object"],
                inputs,
                tuple(symbol(name) for name in call["outputs"]),
                call.get("accept_index"),
                expression(call.get("active", "true")),
            )
        )
    repair_names = {str(v) for v in choices} | {
        str(v) for call in calls for v in call.outputs
    }
    if repair_names - native_names:
        raise ContractError(
            "Repair choices and outputs must be native coordinates, not aliases"
        )
    if any(
        {str(v) for v in variables(value)} & repair_names for value in expanded.values()
    ):
        raise ContractError(
            "Observation aliases must not depend on repair outputs or choices"
        )
    keep = tuple(symbol(name) for name in manifest["keep"])
    problem = SymbolicProblem(
        z3.And(*assertions, *alias_constraints),
        guarantee,
        keep,
        z3.And(domain, assumptions, environment),
        choices,
        tuple(calls),
    )
    candidate = None
    if "candidate" in manifest:
        candidate = {
            symbol(name): expression(value, symbol(name).sort())
            for name, value in manifest["candidate"].items()
        }
    return (
        problem,
        candidate,
        {
            "opened_flags_removed_assertions": removed,
            "native_assertions": len(original),
            "native_variables": len(variables(z3.And(*original))),
        },
    )
