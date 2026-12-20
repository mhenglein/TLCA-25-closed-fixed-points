"""Check placement of a unary function above nodes of a conversion.
Two computations are compared. One transports integer labels, the other
actually rewrites the term under a fresh free variable, represented by -1.
"""
from collections import Counter
from itertools import combinations_with_replacement
from replay import app, at, children, controls, nodes, origins, step, trace


def project(X, F, script, rhs):
    initial = app(F, X) if rhs else X
    arm = trace(initial, script)
    charges = {p: Counter() for p in nodes(initial)}
    for p in nodes(X):
        charges[((1,) if rhs else ()) + p] = Counter({p: 1})
    stops = []
    for num, redex in enumerate(script):
        stops.append(charges[redex+(0,)])
        new = {}
        for q, positions in origins(arm[num], redex, arm[num+1]):
            value = Counter()
            # A wrapper on x wraps the WHOLE copy at x, once only.
            # The mask test instead needs the bit from x at all descendants.
            if len(positions) == 2 and positions[1] != redex+(1,):
                positions = positions[1:]
            for pos in positions:
                value.update(charges[pos])
            if q == redex:
                value.update(charges[redex])
            new[q] = value
        charges = new
    return stops, charges


def constraints(F, X, left, right):
    s, a = project(X, F, left, False)
    t, b = project(X, F, right, True)
    assert a.keys() == b.keys()
    rows = s + t
    for p in a:
        row = Counter(a[p])
        row.subtract(b[p])
        rows.append(row)
    return [{p: k for p, k in r.items() if k} for r in rows if any(r.values())]


def wrap(term, positions, p=()):
    if not isinstance(term, int):
        term = tuple(wrap(x, positions, p+(i,)) for i, x in enumerate(term))
    for _ in range(positions[p]):
        term = app(-1, term)
    return term


def replay(term, script):
    for redex in script:
        path = ()
        for bit in redex + (None,):
            obj = at(term, path)
            while len(children(obj)) == 2 and obj[0] == -1:
                path += (1,)
                obj = obj[1]
            if bit is not None:
                path += (bit,)
        if len(children(obj[0])) != 1:
            return None
        term = step(term, path)
    return term


def forced_zero(rows):
    # Repeatedly use the elementary necessary test that a nonnegative
    # combination cannot be zero with a positive term. No completeness claim.
    out = set()
    while True:
        before = len(out)
        for r in rows:
            signs = {k > 0 for p, k in r.items() if p not in out}
            if len(signs) == 1:
                out.update(r)
        if before == len(out):
            return out


def check_projection(X, F, script, rhs):
    # Compare each column of the linear projection with actual rewriting
    # even when the two arms would later agree by cancellation of errors.
    stops, endpoints = project(X, F, script, rhs)
    arm = trace(app(F, X) if rhs else X, script)
    for p in nodes(X):
        y = wrap(X, Counter({p: 1}))
        got = replay(app(F, y) if rhs else y, script)
        expected = None if any(v[p] for v in stops) else wrap(
            arm[-1], {q: v[p] for q, v in endpoints.items()})
        assert expected == got, (rhs, p)


def verify(name, F, X, left, right):
    check_projection(X, F, left, False)
    check_projection(X, F, right, True)
    rows = constraints(F, X, left, right)
    zeros = forced_zero(rows)
    valid = tested = mixed = 0
    for k in range(1, 4):
        for positions in combinations_with_replacement(nodes(X), k):
            vec = Counter(positions)
            ok = all(sum(r.get(p, 0)*v for p, v in vec.items()) == 0 for r in rows)
            y = wrap(X, vec)
            l, r = replay(y, left), replay(app(F, y), right)
            assert ok == (l is not None and l == r), (name, vec)
            tested += 1
            if ok:
                assert not set(vec) & zeros
                valid += 1
                if len(vec) > 1:
                    mixed += 1
    if name in ("constant", "bare"):
        assert not valid and len(zeros) == len(list(nodes(X)))
    if name == "swap":
        for pair in (((0, 0, 1, 0, 0), (0, 1)),
                     ((0, 0, 1), (0, 0, 1, 1), (0, 1), (0, 1))):
            assert all(sum(r.get(p, 0) for p in pair) == 0 for r in rows)
            y = wrap(X, Counter(pair))
            res = replay(y, left)
            assert res is not None and res == replay(app(F, y), right)
            assert all(any(r.get(p, 0) for r in rows) for p in pair)
    if name.startswith("tagged"):
        assert all(not r.get((1,), 0) for r in rows)
    print(f"{name:17} {len(zeros):4} {tested:6} {valid:5} {mixed:5}")
    return tested


if __name__ == "__main__":
    print("example           zero  tests valid joint")
    print("placements", sum(verify(*case) for case in controls()))
