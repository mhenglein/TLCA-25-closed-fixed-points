"""One-state test of (473). Use python3.12 -B, no packages.

These are finite beta paths and bounded displays, not a decision for
arbitrary inputs. An exhausted bound would be UNKNOWN.
"""
from collections import Counter
from pathlib import Path
from runpy import run_path

from cuts import I, O, D, app, lam, redexes
from recurrent import count, fire, pack, pi
from replay import at, shift

trace = run_path(str(Path(__file__).resolve().parents[1] / "splitting-heads/trace.py"))
early = trace["early"]
K, E = pi(2, 0), lam(2, I)
checks = Counter()


def head(t, p, n):
    for _ in range(n):
        pos = p
        while len(at(t, pos+(0,))) == 2:
            pos += (0,)
        t = fire(t, pos)
    return t


def cells(xs, t):
    for x in reversed(xs):
        t = pack(x, t)
    return t


def orbit(xs):
    a = (cells([shift(x, 1) for x in xs], (0, 0)),)
    y = (a, a)
    assert fire(y, ()) == cells(xs, y)
    return y


def entry(i):
    return (0, 1)*i + (0, 0, 1)


def update(u, t, d):
    p = (t, K)
    return cells([u, app(p, p, I), u, app(d, I, E)], t)


def driver(u, g):
    return lam(2, (shift(g, 2), app(0, update(shift(u, 2), 1, 0), 0)))


def shorten(t, prefix=()):
    # Left label uses the projection of a single displayed pair.
    for p in ((0, 0), (0, 1)):
        t = head(t, prefix+entry(1)+p, 3)
    # Right label uses d I E -> g (E V E) -> g I.
    p = prefix+entry(3)
    t = head(t, p, 2)
    return head(t, p+(1,), 2)


def expose(u, g, t, w, k):
    b = driver(u, g)
    q = app(b, t, b)
    raw = head(q, (), 2)
    assert raw == (g, app(b, update(u, t, b), b))
    # Positions of the projections are below the first tail.
    prefix = (1, 0, 1)
    v = fire(raw, prefix+entry(1)+(0, 0, 0))
    v = fire(v, prefix+entry(1)+(0, 1, 0))
    v = shorten(v, prefix)
    assert v == (g, app(b, cells(w, t), b))
    if k == 4:
        assert fire((g, q), prefix) == v
    else:
        assert k == 2 and w[:2] == w[2:]
        assert fire(fire((g, q), prefix), prefix+(0, 1)*2) == v
    checks["coded_returns"] += 1


def examples():
    # Normality is on the open V. Its two binders are exposed separately.
    assert not list(redexes(lam(2, update(D, 1, 0))))
    assert not list(redexes(lam(3, update(2, 1, 0))))
    # In the open check 0 denotes the free u, not the pair binder.
    for u in (0, D, E, I, O):
        g = (u, u)
        w = [u, (g, I)] * 2
        t = orbit(w[:2])
        expose(u, g, t, w, 2)
        assert early(t, 2, 0) == 0
        assert early(t, 4, 4) is None
        checks["short"] += 1
    assert head(app(E, E, 0), (), 2) == I
    for g in (0, I, O, (O, O), E, (I, O)):
        w = [D, (O, I), D, (g, I)]
        t = orbit(w)
        expose(D, g, t, w, 4)
        assert early(t, 4, 0) == 0
        assert early(t, 2, 4) is None
        checks["long"] += 1
    assert fire((I, I), ()) == I
    for letter in ((O, I), app(O, O, I)):
        assert all(fire(letter, p) == letter for p in redexes(letter))
    assert len({I, (O, I), app(O, O, I)}) == 3


def phases():
    for k in (2, 4, 8):
        pattern = [D, (O, I)]*(k//2)
        for i in range(10):
            t = cells((pattern*6)[:i], orbit(pattern))
            assert early(t, k, i) == i
            assert early(fire(t, (0, 1)*i), k, i+k) == i+k
            checks["phases"] += 1
    for period in range(1, 33):
        n = period*4
        for k in range(1, n+1):
            if n % k:
                continue
            for last in ("a", "b"):
                word = ["d", "a", "d", last]*period
                permitted = all(word[i] == word[(i+k) % n] for i in range(n))
                assert permitted == (k % 4 == 0 or (last == "a" and k % 2 == 0))
                checks["rotations"] += 1


T = lam(2, app(0, 1, I))
H = lam(2, (0, lam(2, (0, lam(2, (0, K))))))


def anchor(u):
    r = (0, I)
    z = app(r, K, (r, K), I)
    return (cells([shift(u, 1), z, app(0, T, H, shift(u, 1)), z], (0, 0)),)


def top(t, p=(), budget=200):
    for _ in range(budget):
        s, q = at(t, p), p
        while isinstance(s, tuple) and len(s) == 2:
            if isinstance(s[0], tuple) and len(s[0]) == 1:
                t = fire(t, q)
                break
            q, s = q+(0,), s[0]
        else:
            return t
    raise AssertionError("UNKNOWN head bound")


def field(q, i):
    return app(q, q, *([pi(2, 1)]*i), K)


def sensitive(q, i, p):
    # A missing demanded subterm has a fresh free head in the computation.
    from replay import graft
    masked = graft(q, p, shift(0, sum(len(at(q, p[:j])) == 1 for j in range(len(p)))))
    v = top(field(masked, i))
    if i == 0 and v in ((1,), ((1, 0),), ((0, 1),)):
        # Masks strictly inside delta survive in its binder body.
        return True
    while isinstance(v, tuple) and len(v) == 2:
        v = v[0]
    return v == 0


def probe():
    from replay import nodes
    # T, H and the two occurrences of r I K use only normal syntax.
    q = anchor(D)
    assert not list(redexes(q))
    assert top(field(q, 0)) == D and top(field(q, 2)) == D
    for i in (0, 2, 3):
        base = (0,)+entry(i)
        ignored = set()
        if i == 2:
            # Final argument of r T H delta, last operand in T.
            ignored = {(1,), (0, 0, 1, 0, 0, 1)}
        for p in nodes(at(q, base)):
            if any(p[:len(a)] == a for a in ignored):
                continue
            assert sensitive(q, 0 if i == 0 else 2, base+p), (i, p)
            checks["demanded"] += 1
    # The arbitrary hole inside T need not terminate.
    from replay import graft
    for hole in (O, (O, O), I, D):
        h = graft(q, (0,)+entry(2)+(0, 0, 1, 0, 0, 1), hole)
        assert top(field(h, 2)) == D
        checks["loose"] += 1
    for u in (0, D, (O,), E, I, O):
        q = anchor(u)
        g = (u, u)
        t = (q, q)
        assert early(t, 4, 0) == 0
        # After opening q q compute all four letters under their binders.
        w = [u, (g, I)] * 2
        opened = fire(t, ())
        for i in (1, 3):
            for a in ((0, 0), (0, 1)):
                opened = head(opened, entry(i)+a, 4)
        # Work only to the argument of the identity, even with divergent u.
        opened = head(opened, entry(2), 24)
        assert opened == cells(w, t)
        b = driver(u, g)
        v = head(app(b, t, b), (), 2)
        p = (1, 0, 1)
        for a in ((0, 0), (0, 1)):
            v = head(v, p+entry(1)+a, 4)
        v = head(head(v, p+entry(3), 2), p+entry(3)+(1,), 2)
        assert v == (g, app(b, opened, b))
        checks["probe"] += 1


if __name__ == "__main__":
    examples()
    phases()
    probe()
    print(dict(sorted(checks.items())), count["named"])
