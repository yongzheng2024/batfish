"""Algebraic compaction candidates; callers must certify whole-formula equivalence."""

import z3


def _constant_equality(expr):
    if not z3.is_eq(expr):
        return None
    a, b = expr.children()
    if z3.is_bv_value(a) and not z3.is_bv_value(b):
        a, b = b, a
    if z3.is_bv(a) and z3.is_bv_value(b) and not z3.is_bv_value(a):
        return a, b.as_long()
    return None


def _compress_values(term, values):
    """An aligned power-of-two stride run is an exact bounded masked set.

    Unlike replacing listed /24 network addresses with a broad CIDR alone, the
    low-bit test preserves the discrete addresses and does not admit host bits.
    """
    values = sorted(set(values))
    output, index = [], 0
    while index < len(values):
        end = index + 1
        step = values[end] - values[index] if end < len(values) else 0
        if step > 0 and step & (step - 1) == 0:
            while end < len(values) and values[end] - values[end - 1] == step:
                end += 1
        if end - index >= 3:
            start, last = values[index], values[end - 1]
            clauses = [z3.UGE(term, start), z3.ULE(term, last)]
            if step != 1:
                clauses.append((term & (step - 1)) == (start & (step - 1)))
            output.append(z3.And(*clauses))
            index = end
        else:
            output.append(term == values[index])
            index += 1
    return output


def compact_boolean(expression):
    """Factor common conjunctions/guard obligations and compress explicit BV sets."""
    memo = {}

    def visit(node):
        if node.get_id() in memo:
            return memo[node.get_id()]
        if z3.is_quantifier(node):
            return node  # Quantified formulas are not this pass's input language.
        children = [visit(c) for c in node.children()]
        result = node.decl()(*children) if children else node
        if z3.is_and(result):
            plain, groups = [], {}
            for item in result.children():
                if z3.is_implies(item):
                    guard, body = item.children()
                    groups.setdefault(body.get_id(), (body, []))[1].append(guard)
                else:
                    plain.append(item)
            result = z3.And(
                *plain,
                *[z3.Implies(z3.Or(*guards), body) for body, guards in groups.values()]
            )
        if z3.is_or(result):
            plain, values = [], {}
            for item in result.children():
                pair = _constant_equality(item)
                if pair is None:
                    plain.append(item)
                else:
                    term, value = pair
                    values.setdefault(term.get_id(), (term, []))[1].append(value)
            result = z3.Or(
                *plain,
                *[
                    part
                    for term, members in values.values()
                    for part in _compress_values(term, members)
                ]
            )
            arms = [
                list(arm.children()) if z3.is_and(arm) else [arm]
                for arm in result.children()
            ]
            if len(arms) > 1:
                common = set.intersection(
                    *[{part.get_id() for part in arm} for arm in arms]
                )
                if common:
                    shared = [part for part in arms[0] if part.get_id() in common]
                    result = z3.And(
                        *shared,
                        z3.Or(
                            *[
                                z3.And(
                                    *[
                                        part
                                        for part in arm
                                        if part.get_id() not in common
                                    ]
                                )
                                for arm in arms
                            ]
                        )
                    )
        memo[node.get_id()] = result
        return result

    return z3.simplify(visit(expression))
