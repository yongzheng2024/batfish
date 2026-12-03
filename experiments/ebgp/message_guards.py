"""Canonical Boolean guards for correlated route messages, not a network model solver.

Reduced ordered decision diagrams share equivalent message conditions. No global
intent conjunction, SMT encoding, or solver backend is constructed. All operations
have explicit resource limits; variable ordering is discovery order.
"""


class WorkLimit(RuntimeError):
    pass


class Guards:
    def __init__(self, limit=200000):
        self.nodes = [None, None]
        self.unique = {}
        self.keys, self.order = [], {}
        self.memo, self.inverse = {}, {0: 1, 1: 0}
        self.limit = limit

    def make(self, variable, low, high):
        if low == high:
            return low
        triple = variable, low, high
        if triple not in self.unique:
            if len(self.nodes) >= self.limit:
                raise WorkLimit('guard node budget exhausted')
            self.unique[triple] = len(self.nodes)
            self.nodes.append(triple)
        return self.unique[triple]

    def var(self, key):
        if key not in self.order:
            self.order[key] = len(self.keys)
            self.keys.append(key)
        return self.make(self.order[key], 0, 1)

    def negate(self, guard):
        if guard not in self.inverse:
            variable, low, high = self.nodes[guard]
            inverse = self.make(variable, self.negate(low), self.negate(high))
            self.inverse[guard], self.inverse[inverse] = inverse, guard
        return self.inverse[guard]

    def binary(self, kind, left, right):
        if left > right:
            left, right = right, left
        if kind == 'and':
            if left == 0 or right == 0: return 0
            if left == 1: return right
        elif kind == 'or':
            if left == 1 or right == 1: return 1
            if left == 0: return right
        else:
            raise ValueError(kind)
        if left == right: return left
        key = kind, left, right
        if key not in self.memo:
            a, b = self.nodes[left], self.nodes[right]
            variable = min(a[0], b[0])
            al, ah = a[1:] if a[0] == variable else (left, left)
            bl, bh = b[1:] if b[0] == variable else (right, right)
            self.memo[key] = self.make(variable, self.binary(kind, al, bl), self.binary(kind, ah, bh))
            if len(self.memo) > 4*self.limit:
                raise WorkLimit('guard operation cache budget exhausted')
        return self.memo[key]

    def combine(self, kind, *guards):
        result = 1 if kind == 'and' else 0
        for guard in guards:
            result = self.binary(kind, result, guard)
        return result

    def value(self, guard, assignment):
        while guard > 1:
            variable, low, high = self.nodes[guard]
            guard = high if assignment[self.keys[variable]] else low
        return bool(guard)

    def restrict(self, guard, assignment):
        cache = {}
        def visit(current):
            if current < 2: return current
            if current not in cache:
                variable, low, high = self.nodes[current]
                key = self.keys[variable]
                cache[current] = (visit(high if assignment[key] else low) if key in assignment else
                                  self.make(variable, visit(low), visit(high)))
            return cache[current]
        return visit(guard)

    def support(self, guard):
        seen, keys, work = set(), set(), [guard]
        while work:
            current = work.pop()
            if current < 2 or current in seen: continue
            seen.add(current)
            variable, low, high = self.nodes[current]
            keys.add(self.keys[variable]); work.extend([low, high])
        return keys
