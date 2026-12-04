"""Guard-correlated AS-path positions, avoiding expansion of whole path combinations.

A message has one length and one attribute tuple. Each AS position maps possible
ASNs to guards under the SAME function assignment; positions are never Cartesianized.
This abstraction supports length comparison and ASN membership only. New path-reading
policies must extend the interface or reject the input, not silently drop information.
"""
from dataclasses import dataclass
from predicate_flow import require


@dataclass(frozen=True)
class PathMessage:
    guard: int
    slots: tuple = ()


class Paths:
    def __init__(self, guards):
        self.guards = guards

    def mask(self, message, guard):
        condition = self.guards.combine('and', message.guard, guard)
        slots = tuple(tuple((asn, g) for asn, term in slot
                            if (g := self.guards.combine('and', term, condition))) for slot in message.slots)
        return PathMessage(condition, slots)

    def prepend(self, message, asn, guard):
        restricted = self.mask(message, guard)
        return PathMessage(restricted.guard, (((asn, restricted.guard),),)+restricted.slots)

    def merge(self, old, new):
        if old is None: return new
        assert len(old.slots) == len(new.slots)
        slots = []
        for left, right in zip(old.slots, new.slots):
            require(all(a == b or self.guards.combine('and', ga, gb) == 0
                        for a, ga in left for b, gb in right),
                    'Concurrent distinct AS paths in one projected route shape require a set-valued path boundary')
            merged = dict(left)
            for asn, guard in right:
                merged[asn] = self.guards.combine('or', merged.get(asn, 0), guard)
            slots.append(tuple(sorted(merged.items())))
        return PathMessage(self.guards.combine('or', old.guard, new.guard), tuple(slots))

    def contains(self, message, asn):
        return self.guards.combine('or', *(dict(slot).get(asn, 0) for slot in message.slots))

    def withdrawn(self, old, new):
        if new is None: return old.guard != 0
        changed = self.guards.combine('and', old.guard, self.guards.negate(new.guard))
        if len(old.slots) != len(new.slots): return old.guard != 0
        for left, right in zip(old.slots, new.slots):
            right = dict(right)
            for asn, guard in left:
                changed = self.guards.combine('or', changed,
                    self.guards.combine('and', guard, self.guards.negate(right.get(asn, 0))))
        return changed != 0

    def concrete(self, message, assignment):
        if not self.guards.value(message.guard, assignment): return None
        path = []
        for slot in message.slots:
            active = [asn for asn, guard in slot if self.guards.value(guard, assignment)]
            assert len(active) == 1, 'Conditional AS positions lost their correlation'
            path.append(active[0])
        return tuple(path)
