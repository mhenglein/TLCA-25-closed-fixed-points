"""Direct checks of §§12–13. One worker, Python 3.12.

The ordinary closures of the proof and all head contractions are checked
using de Bruijn indices and also fresh named substitution. Failure to meet
a finite budget is UNKNOWN. No general equality search is performed.
"""
from collections import Counter
from itertools import product

from charges import constraints, forced_zero
from one_history import I, K, beta, change, omega, spine, stats
from readers import is_app, is_lam
from replay import app, at, horn, lam, nodes, origins
from towers import bind

x, y, z, d, p, k, r, s, u, w, h = range(-1, -12, -1)
A = bind(w, z, app(z, app(w, I)))
B = bind(r, s, spine(r, I, s))
counts = Counter()


def head(t):
    pos = ()
    while is_app(t):
        if is_lam(t[0]):
            return pos
        pos, t = pos+(0,), t[0]
    return None


def expose(t, target=None, limit=700):
    for _ in range(limit):
        if t == target:
            return t
        pos = head(t)
        if pos is None:
            return t
        t = beta(t, pos)
    raise AssertionError("UNKNOWN at head limit")


def all_pairs(m, n):
    return list(product(range(m), range(n)))


def selector(n, i):
    t = n-i-1
    for _ in range(n):
        t = lam(t)
    return t


def payload(m, n, edges, rule="ordinary", writes=None):
    g = tuple(-20-i for i in range(m))
    b = tuple(-40-j for j in range(n))
    matrix = all_pairs(m, n)
    out = k
    for i, j in matrix:
        if (i, j) not in edges:
            out = spine(b[j], g[i], out)
    for i, j in matrix:
        if (i, j) in edges:
            out = app(spine(b[j], g[i], I), out)
    body = bind(*g, *b, k, out)
    if rule == "ordinary":
        return spine(body, *([A]*m), *([B]*n))
    if rule == "common":
        # A single implementation with an unused nonnormal field.
        dec = [bind(s, u, spine(s, K, u))]*m
        enc = [bind(h, s, spine(s, h, omega))]*n
    else:
        assert rule == "table"
        dec = [bind(s, u, spine(s, selector(m, i), u)) for i in range(m)]
        enc = []
        for j in range(n):
            codes = [app(I, h) if (i, j) in edges
                     else app(bind(x, y, writes[i, j]), h) for i in range(m)]
            enc.append(bind(h, s, spine(s, *codes)))
    As = [bind(w, z, app(z, spine(dec[i], w, I))) for i in range(m)]
    Bs = [bind(r, s, spine(r, app(enc[j], I), s)) for j in range(n)]
    return spine(body, *As, *Bs)


def source(P, q, end=omega, require_last=False):
    eraser = I
    for _ in range(q if not require_last else 0):
        eraser = lam(eraser)
    update = spine(p, eraser, p)
    D = bind(d, p, spine(d, d, update, end))
    return bind(x, app(x, end)), spine(D, D, P)


def markers(m, n):
    result = {}
    for i in range(m):
        result[(1,)+(0,)*(m+n-1-i)+(1, 0, 0, 1)] = ("app", i)
    for j in range(n):
        result[(1,)+(0,)*(n-1-j)+(1, 0, 0, 0, 1)] = ("lam", j)
    return result


def join(m, n, edges, end=omega, require_last=False):
    q = m*n-len(edges)
    P = payload(m, n, edges)
    F, X = source(P, q, end, require_last)
    start = markers(m, n)
    assert len(start) == m+n
    assert all(at(X, a0) == (app(1, I) if kind == "app" else I)
               for a0, (kind, _) in start.items())
    path, current, marks = [], X, start
    seen = []
    for _ in range(200):
        if current == app(X, end):
            break
        if len(path) < 2:
            redex = head(current)
        else:
            pos = head(at(current, (0, 1)))
            assert pos is not None
            redex = (0, 1)+pos
        assert redex is not None
        path.append(redex)
        call = marks.get(redex)
        fn = marks.get(redex+(0,))
        assert (call is None) == (fn is None)
        if call is not None:
            assert call[0] == "app" and fn[0] == "lam"
            seen.append((call[1], fn[1]))
        after = beta(current, redex)
        marks = {pos: marks[src[-1]]
                 for pos, src in origins(current, redex, after) if src[-1] in marks}
        current = after
    else:
        raise AssertionError("UNKNOWN within 200 steps")
    assert current == beta(app(F, X), ())
    assert marks == {(0,)+pos: val for pos, val in start.items()}
    target = set(all_pairs(m, n) if require_last else edges)
    assert set(seen) == target and len(seen) == len(target)
    positions = set(nodes(X))
    assert forced_zero(constraints(F, X, path, [()])) == positions
    counts["sites forced zero"] += len(positions)
    counts["marked contractions"] += len(seen)
    counts["complete joins"] += 1
    return len(positions), len(path), len(seen)


def table_test(m, n, edges):
    # Read the actual tuple with free and closed entries. A loop in a
    # discarded field must be harmless, even before choosing an output.
    holes = [ij for ij in all_pairs(m, n) if ij not in edges]
    q = len(holes)
    values = {ij: -60-l for l, ij in enumerate(holes)}
    for mode in ("ordinary", "common", "table"):
        label = payload(m, n, edges, mode, values)
        for l, ij in enumerate(holes):
            shown = expose(app(label, selector(q, l)))
            assert shown == (values[ij] if mode == "table" else I)
            counts["tuple projections"] += 1
        if mode == "table":
            label = change(label, {v0: omega for v0 in values.values()})
        F, X = source(label, q)
        t = beta(beta(X, (0,)), ())
        for _ in range(700):
            if t == app(X, omega):
                break
            pos = head(at(t, (0, 1)))
            assert pos is not None
            t = beta(t, (0, 1)+pos)
        else:
            raise AssertionError("UNKNOWN within 700 steps")
        assert t == beta(app(F, X), ())
        counts["translated joins"] += 1


def full_test(m, n):
    matrix = all_pairs(m, n)
    for mask in product((0, 1), repeat=len(matrix)):
        keep = {pair for pair, bit in zip(matrix, mask) if bit}
        if len(keep) == m*n:
            continue
        if {i for i, _ in keep} != set(range(m)):
            continue
        if {j for _, j in keep} != set(range(n)):
            continue
        join(m, n, keep)
        counts["graphs %sx%s" % (m, n)] += 1


def controls():
    F = lam(lam(app(app(1, I), app(1, 0))))
    X = lam(app(I, 0))
    path = [(), (0, 0), (0, 0), (0,), (0,)]
    term = app(F, X)
    for index, pos in enumerate(path):
        if index == 2:
            assert at(term, pos) == app(I, I)
        term = beta(term, pos)
    assert term == X and X[0] == app(I, 0)
    assert set(nodes(X)) == forced_zero(constraints(F, X, [], path))
    assert horn(F, X, [], path) == set(nodes(X))
    edges = {(0, 0), (0, 1), (1, 0)}
    assert join(2, 2, edges, I) == (101, 34, 3)
    assert join(2, 2, edges) == (115, 34, 3)
    assert join(2, 2, edges, require_last=True)[2] == 4
    # Each side of the rejection test has its own finite reduction check.
    # The proof that the later orbit never repeats uses rigidity in §13.3.
    bad = app(omega, I)
    P = payload(2, 2, edges, "table", {(1, 1): bind(x, bad)})
    assert expose(spine(P, I, P), target=bad) == bad
    seen = set()
    for _ in range(7):
        assert bad not in seen and bad != omega
        seen.add(bad)
        bad = spine(bad, I, bad)
    assert len(seen) == 7
    table_test(2, 2, edges)
    table_test(2, 2, {(0, 0), (1, 1)})
    table_test(2, 3, {(0, 0), (1, 0), (1, 1), (1, 2)})
    table_test(3, 3, {(0, 0), (1, 0), (1, 1), (2, 1), (2, 2)})


if __name__ == "__main__":
    controls()
    for sizes in [(2, 2), (2, 3), (3, 2), (3, 3)]:
        full_test(*sizes)
    print(dict(sorted(counts.items())), dict(stats))
