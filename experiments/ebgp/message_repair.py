"""Bounded object-witness negotiation over conditions produced by message simulation.

This is domain-specific search, not search-free synthesis: choices can be exponential.
Intents sharing any configurable object form a component (different inputs to one
object are coupled by implementation). Components are searched independently; local
implementation conflicts are retained as nogoods. No global intent formula is built.
"""
from collections import defaultdict

from message_guards import WorkLimit
from predicate_flow import local_literal_conflict


def negotiate(flow, rows, budget=20000):
    guards = flow.terms
    stats = dict(work=0, components=0, decisions_tried=0, backtracks=0,
                 local_checks=0, learned_conflicts=0, nogood_hits=0)
    events, nogoods = [], defaultdict(list)

    def tick():
        stats['work'] += 1
        if stats['work'] > budget:
            raise WorkLimit('object witness search budget exhausted')

    def event(kind, **details):
        if len(events) < 128: events.append(dict(kind=kind, **details))

    grouped = {}
    for row in rows:
        guard = row['term'] if row['desired'] else guards.negate(row['term'])
        grouped.setdefault(guard, []).append(row['id'])
    obligations = []
    for guard, identifiers in grouped.items():
        if guard == 0:
            return dict(status='EXHAUSTED_FINITE_CHOICES', reason='Fixed behavior contradicts intent',
                        intents=identifiers, stats=stats)
        if guard == 1: continue
        support = guards.support(guard)
        objects = {(flow.cells[k]['device'], flow.cells[k]['name']) for k in support}
        obligations.append(dict(guard=guard, intents=identifiers, support=support, objects=objects))

    # Connected components through shared OBJECTS, not just shared Boolean cells.
    parent = list(range(len(obligations)))
    def root(i):
        while parent[i] != i:
            parent[i] = parent[parent[i]]; i = parent[i]
        return i
    owner = {}
    for i, row in enumerate(obligations):
        for obj in sorted(row['objects']):
            if obj in owner: parent[root(i)] = root(owner[obj])
            owner[obj] = i
    components = defaultdict(list)
    for i, row in enumerate(obligations): components[root(i)].append(row)
    stats['components'] = len(components)

    def allowed(decisions, key):
        tick()
        cell = flow.cells[key]
        obj = cell['device'], cell['name']
        for conflict in nogoods[obj]:
            if all(decisions.get(k) == v for k, v in conflict):
                stats['nogood_hits'] += 1
                return False
        stats['local_checks'] += 1
        conflict = local_literal_conflict(flow, decisions, obj)
        if conflict is None: return True
        core = frozenset([(conflict['positive_cell'], True)] + [(k, False) for k in conflict['negative_cells']])
        if core not in nogoods[obj]:
            nogoods[obj].append(core); stats['learned_conflicts'] += 1
            event('local_implementation_conflict', object=[cell['device'], cell['name']],
                  requirements=sorted(core))
        return False

    def witnesses(guard, decisions):
        """Lazily choose one sufficient boundary witness for ONE intent guard."""
        tick()
        if guard == 0: return
        if guard == 1:
            yield decisions
            return
        variable, low, high = guards.nodes[guard]
        key = guards.keys[variable]
        if key in decisions:
            yield from witnesses(high if decisions[key] else low, decisions)
            return
        native = flow.cells[key]['native']
        for value in [native, not native]:
            child = high if value else low
            if child == 0: continue
            proposal = decisions | {key: value}
            stats['decisions_tried'] += 1
            if allowed(proposal, key):
                yield from witnesses(child, proposal)

    def solve(pending, decisions):
        tick()
        remaining = []
        for row in pending:
            guard = guards.restrict(row['guard'], decisions)
            if guard == 0:
                event('intent_conflict', intents=row['intents'])
                return None
            if guard != 1: remaining.append(row)
        if not remaining: return decisions
        selected, rest = remaining[0], remaining[1:]
        for candidate in witnesses(selected['guard'], decisions):
            answer = solve(rest, candidate)
            if answer is not None: return answer
            stats['backtracks'] += 1
            event('reselect_witness', intents=selected['intents'])
        return None

    combined = {}
    try:
        for component in components.values():
            answer = solve(component, {})
            if answer is None:
                return dict(status='EXHAUSTED_FINITE_CHOICES', stats=stats, events=events,
                            intents=[i for row in component for i in row['intents']],
                            reason='Witness alternatives exhausted in this fixed simulation and literal implementation language')
            combined.update(answer)
    except (WorkLimit, RecursionError) as error:
        return dict(status='UNKNOWN_SEARCH_BUDGET', reason=str(error), stats=stats, events=events)
    # Every unspecified function value remains free; implementations cannot invalidate these witnesses.
    assert all(guards.restrict(guard, combined) == 1 for guard in grouped)
    return dict(status='FUNCTIONAL_REQUIREMENTS_DERIVED', decisions=combined, stats=stats, events=events,
                distinct_obligations=len(grouped))
