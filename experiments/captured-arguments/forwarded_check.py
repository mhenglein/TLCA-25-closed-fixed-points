"""Test the actual carrier rule and a model of the ordered frame hypotheses."""
from collections import Counter
from itertools import combinations, product
import json

from directed_check import I, O, DUP, advance, ap, lam, raw, sites
from trace import I as identity, K, OMEGA, Machine, app, expose, lam as fn, replace


def coded(f, t):
    def gate(x):
        return ap("h", t, x)

    def guard(x):
        if x[0] == "v":
            return gate(x)
        return gate((x[0], *(guard(y) for y in x[1:])))

    return lam("d h", gate(ap(guard(f), ap("d", "d", "h"))))


def unfold():
    k = lam("a m", "m")
    examples = [
        lam("x", I), I, O, DUP, lam("x", ap("x", "x", O)),
        lam("x", ap(lam("y", "y"), ap("x", ap("x", O)))),
        lam("x b", ap("b", lam("c d", ap("x", "c", "d", "b")))),
        lam("x", ap(lam("a b", "a"), "x", ap("x", O))),
    ]
    tests = []
    for f, t in product(examples, [I, DUP, O, ap(O, O, I)]):
        d = coded(f, t)
        assert len(sites(d)) == (1 + len(list(raw(f)))) * len(sites(t))
        x = ap(d, d, k)
        r = advance(x, {(0,)})[0]
        r = advance(r, {()})[0]
        for binder in (k, I):
            selected = {a for a, u in raw(r) if u[0] == "@" and u[1] == binder}
            assert len(selected) == 1 + len(list(raw(f)))
            r = advance(r, selected)[0]
        assert r == ap(f, x)
        tests.append(len(list(raw(d))))
    return dict(examples=len(tests), largest_half=max(tests), rounds=4)


# A constant F supplies a closed P. Several identical occurrences on the
# head trajectory can all share the very same lower frame carrying the end.
def prefix(t):
    def gate(x):
        return app("guard", t, x)
    # F = λz.λv.v
    return fn("d guard", gate(app(gate(fn("z", gate(fn("v", gate("v"))))),
                                  app("d", "d", "guard"))))


def crossing(rounds, copies, t):
    d = prefix(t)
    receiver = identity
    for _ in range(rounds):
        for _ in range(copies):
            # A duplicate from x occurs in a component of the prefix.
            # It is beta-erased there and used via the lower frame.
            receiver = app(d, d, app(fn("trash", K), "x"), receiver)
        receiver = fn("x", app(receiver, "x"))
    term = app(receiver, "end")
    actual = Machine(term)
    todo, records = [], []
    for event, height, key, frame in actual.events:
        assert len(todo) == height
        if event == "push":
            todo.append(frame)
        if event == "pop":
            if key == "d":
                assert height == 4
                records.append(tuple(f.push for f in todo))
            assert todo.pop() is frame
    assert len(records) == rounds * copies
    assert len({r[1] for r in records}) == len(records)
    assert tuple(Counter(r[0] for r in records).values()) == (copies,) * rounds

    # Independent full substitution run. Recolour the copies in P and the
    # remaining two operands differently at each selected event.
    stack, colors = [], 0
    while not isinstance(term, str):
        if term[0] == "A":
            stack.append(term[2])
            term = term[1]
        else:
            if term[1] == "d":
                ambient, next_op, k, right = stack
                assert ambient == "end" and k == app(fn("trash", K), "end")
                p = app(term, right, k)
                assert expose(replace(p, "end", "Z"))[0][0] == "L"
                written = app(replace(p, "end", "Z"),
                              replace(next_op, "end", "seed"),
                              replace(ambient, "end", "X"))
                assert expose(written) == ("X", [])
                colors += 1
            term = replace(term[2], term[1], stack.pop())
    assert term == "end" and not stack and colors == len(records)
    return colors


def gate_tests():
    assert expose(app(fn("r", fn("q", "r")), "X", identity)) == ("X", [])
    # Losing an operand at one copy never justifies recolouring a shared field.
    assert expose(app(fn("x", app(fn("b", "x"), "x")), "Z")) == ("Z", [])
    n = [crossing(j, k, t)
         for t in (identity, OMEGA, app(OMEGA, OMEGA))
         for j in range(1, 6) for k in range(1, 7)]
    return dict(terms=len(n), recoloured_states=sum(n), max_shared=6,
                insufficient_binder_only=True)

def orders(limit):
    maps = 0
    splits = 0
    no_gap = None
    for n in range(1, limit + 1):
        for r in range(n + 1):
            groups = list(combinations(range(n), r))
            for src, dst in product(groups, repeat=2):
                maps += 1
                neigh = [set() for _ in range(n)]
                for a, b in zip(src, dst):
                    neigh[a].add(b)
                    neigh[b].add(a)
                paths = []
                for i, ns in enumerate(neigh):
                    assert len({x for x in ns if x <= i}) <= 1
                    assert len({x for x in ns if x >= i}) <= 1
                    if i in ns:
                        assert ns == {i}
                    u = min({i} | ns)
                    paths.append([i] if u == i else [i] + paths[u])
                for x, y in combinations(range(n), 2):
                    if len(paths[x]) < 2 or len(paths[y]) < 2:
                        continue
                    meet = set(paths[x]) & set(paths[y])
                    # A first move in either orbit has to land in a low band.
                    # Therefore a strict overlap forces a forbidden low pop.
                    if meet:
                        assert x in paths[y] and paths[y][1] >= x
                        if paths[y][1] != x and no_gap is None:
                            no_gap = dict(src=src, dst=dst, parents=(x, y),
                                          low=paths[y][1], paths=(paths[x], paths[y]))
                    else:
                        splits += 1
    assert no_gap
    return dict(orders=maps, disjoint_moving_pairs=splits, gap_needed=no_gap)


def grid(bands, k):
    # A signed digit array. Larger digits mean earlier visits.
    # Coordinate 0 is the highest band, and also the innermost slot.
    columns = list(product(range(k, -k-1, -1), repeat=bands))
    records = [tuple(reversed(v)) for v in columns]
    position = {v: i for i, v in enumerate(records)}
    zero = (0,) * bands

    def level(v):
        return max((i for i, a in enumerate(v) if a), default=-1)

    def frame(v, r):
        return (r, v[r:])

    def pop(f):
        r, suffix = f
        return max(r, level((0,)*r + suffix))

    def owner(v):
        r = level(v)
        return frame(v, r)

    windows = {}
    old, peak, clock, seen = [], [], 0, {}
    for v in records:
        new = [frame(v, r) for r in reversed(range(bands))]
        while old and old[-1] not in new:
            f = old.pop()
            windows[f] = (seen[f], clock)
            clock += 1
        assert new[:len(old)] == old
        for f in new[len(old):]:
            assert f not in seen
            old.append(f)
            seen[f] = clock
            clock += 1
        peak.append(clock)
        clock += 1
    while old:
        f = old.pop()
        windows[f] = (seen[f], clock)
        clock += 1
    before = records[:position[zero]]
    actual = {owner(v) for v in before}
    assert len(actual) == bands*k
    last = -1
    for a, b in sorted(windows[f] for f in actual):
        assert last < a < b
        last = b
    for v in before:
        active = {frame(v, r) for r in range(bands)} & actual
        assert active == {owner(v)}
        a, b = windows[owner(v)]
        assert a < peak[position[v]] < b < peak[position[zero]]

    # Include all frame endpoints, even fixed frames spanning an entire row.
    # Verify strict order in a common trace, both directions at every high site,
    # and the first move into the correct band. No term realization is assumed.
    comparisons = 0
    for j in range(bands):
        trans = {}
        for i, v in enumerate(records):
            if level(v) > j:
                trans[peak[i]] = peak[i]
            elif v[j] < k:
                u = (*v[:j], v[j]+1, *v[j+1:])
                trans[peak[i]] = peak[position[u]]
                if level(v) < j:
                    assert level(u) == j
                for r in range(bands):
                    a, b = frame(v, r), frame(u, r)
                    for x, y in zip(windows[a], windows[b]):
                        assert trans.setdefault(x, y) == y
        for f, times in windows.items():
            if pop(f) > j:
                for z in times:
                    assert trans.setdefault(z, z) == z
        image = [trans[i] for i in sorted(trans)]
        assert image == sorted(set(image))
        inv = {y: x for x, y in trans.items()}
        for v in records:
            if level(v) < j:
                t = peak[position[v]]
                assert trans[t] < t < inv[t]
        tags = {y: pop(f) for f, (_, y) in windows.items()}
        for f, (x, y) in windows.items():
            if pop(f) < j:
                assert tags[trans[y]] == tags[inv[y]] == j
                assert trans[x] < x < inv[x]
        comparisons += len(trans)

    # Count actual visits in the nonnegative subarray separately.
    nonnegative = [v for v in before if min(v) >= 0]
    assert len(nonnegative) == (k+1)**bands - 1
    for start in range(bands):
        for stop in range(start+1, bands+1):
            cells = [v for v in nonnegative if level(v) < stop and not any(v[:start])]
            count = Counter(owner(v) for v in cells)
            m = (k+1)**(stop-start-1)
            assert max(count.values()) <= m
            assert len(cells) == (k+1)**(stop-start)-1
            assert len(actual) + (m-1)*k*(stop-start) >= len(cells)
    return dict(bands=bands, shifts=k, ordinary_positions=len(nonnegative),
                marked_intervals=len(actual), max_shared=max(Counter(
                    owner(v) for v in nonnegative).values()), matches=comparisons)


if __name__ == "__main__":
    print(json.dumps(dict(unfolding=unfold(), closed_prefix=gate_tests(),
                          orbit=orders(8), arrays=[grid(*p) for p in
                          [(1, 5), (2, 6), (3, 4), (4, 3), (5, 2), (8, 1)]]),
                     indent=2, sort_keys=True))
