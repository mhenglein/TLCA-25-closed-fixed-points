"""Finite common targets for notes/resolution/prescribed.md.

Python 3.12 without -O. No reduction inside a label. Check both the
literal common target and the origin of each dynamic visit.
"""
from collections import Counter
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from walk_words import contract, kind, positions, run

I = (0,)
D = ((0, 0),)
O = (D, D)


def label(m, i):
    v = i
    for _ in range(m):
        v = (v,)
    return (O, v)


def pair(m, j, y, a=0):
    """The parameter y is already wrapped by the external binder a."""
    if j == m - 1:
        return y
    # F = lambda f y z. f f (a Pj) (B_{j+1}(y) z)
    operand = pair(m, j + 1, 1, a + 3)
    front = (((((2, 2), (a + 3, label(m, j))), (operand, 0)),),)
    front = (front,)
    # G = lambda g. B_{j+1}(a P_{j+1}) (g g)
    right = pair(m, j + 1, (a + 1, label(m, j + 1)), a + 1)
    back = ((right, (0, 0)),)
    return (((front, front), y), (back, back))


def wrap(m, t):
    return (pair(m, 0, (0, t)),)


def openings(m, i):
    pref = "0"
    out = []
    for j in range(m - 1):
        for r in (("00", "0", "") if i > j else ("1",)):
            out.append(pref + r)
        pref += "10"
    return out


def steps(t, rs):
    for r in rs:
        z = t
        for c in r:
            z = z[int(c)]
        assert kind(z) == "a" and kind(z[0]) == "l"
        t = contract(t, r)
    return t


def fill(t, new):
    if t == "x":
        return new
    return tuple(fill(u, new) for u in t) if isinstance(t, tuple) else t


def prefix(k, t):
    for _ in range(k):
        t = (I, t)
    return t


def test(m, n, shifts, counts):
    assert len(shifts) == m and min(shifts) == 0
    source_n = n + max(shifts)
    source = prefix(source_n, wrap(m, 'x'))
    fixed = steps(wrap(m, label(m, 0)), openings(m, 0))
    dest = prefix(n, fixed)
    rw = run(source)
    target = run(dest)
    assert len(target) == n * 3 + 1
    sites, images = [], []
    for i, d in enumerate(shifts):
        rs = [""] * d + ["1" * n] * (max(shifts) - d)
        rs.extend("1" * n + p for p in openings(m, i))
        val = label(m, i)
        endpoint = steps(source, rs)
        assert steps(fill(source, val), rs) == fill(endpoint, val) == dest
        site, = (r for r, u in positions(endpoint) if u == "x")
        assert site == "1" * n + "0" + "10" * i + ("011" if i < m - 1 else "1")
        sites.append(site)
        # Recompute after each contraction, carrying forward the old visits.
        x = source
        ev = rw
        ids = list(range(len(ev)))
        for r in rs:
            y = contract(x, r)
            new = run(y)
            assert run(x, target=new, deleted=r) == ev
            ids = [ids[k] for k, e in enumerate(ev)
                   if e.address != r and (e.owner < 0 or ev[e.owner].address != r)]
            assert len(ids) == len(new)
            x, ev = y, new
        assert ev == target
        assert ids == [j + 3 * d for j in range(n * 3)] + [3 * source_n]
        images.append(ids)
    assert all(not a.startswith(b) for a in sites for b in sites if a != b)
    assert len(set(sites)) == m
    assert {len(set(z)) for z in zip(*[x[:-1] for x in images])} == {len(set(shifts))}
    assert len(set(x[-1] for x in images)) == 1
    counts['common targets'] += 1
    counts['beta paths'] += m
    counts['event lifts'] += m * len(target)
    return images


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("assertions required")
    counts = Counter()
    for m in range(3, 6):
        for n in (1, 2, 4, 10, 25):
            for ds in ([0] * (m - 1) + [1], list(range(m))):
                lifts = test(m, n, ds, counts)
                if m == 3 and n == 4:
                    print(m, n, ds, [row[::3] for row in lifts])
    print("PASS", dict(counts))
