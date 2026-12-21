"""§§264–268. Exact finite controls for two paths and open zero fills.

Exhaust the indicated finite reduction graphs, not arbitrary terms.
Numerical tables test just the displayed algebraic assumptions.
"""
from collections import Counter
from functools import cache
from itertools import product, permutations

from cuts import I, O, app, lam, redexes
from replay import at, graft, shift
from two_hit import beta, tests as replayed

stats = Counter()


def prefix(u, v):
    return v[:len(u)] == u


def forks():
    paths = []
    for n in range(1, 5):
        for addr in product((0, 1), repeat=n):
            for mask in product((0, 1), repeat=n-1):
                paths.append([()] + [addr[:j] for j in range(1, n)
                                     if mask[j-1]] + [addr])
    for a, b in permutations(paths, 2):
        if prefix(a[-1], b[-1]) or prefix(b[-1], a[-1]):
            continue
        i = max(k for k, p in enumerate(a) if prefix(p, b[-1]))
        j = max(k for k, p in enumerate(b) if prefix(p, a[-1]))
        left, right = a[i+1], b[j+1]
        assert not prefix(left, right) and not prefix(right, left)
        for u in (left, right):
            for v in (a[i], b[j]):
                assert prefix(v, u) and u != v
        assert prefix(a[i], b[j]) or prefix(b[j], a[i])
        stats["forks"] += 1
        stats["same_position"] += (a[i] == b[j])
        stats["different_depth"] += (i != j)


def sites(t, name=0, p=(), depth=0):
    if isinstance(t, int):
        if t == name+depth:
            yield p, depth
        return
    for i, sub in enumerate(t):
        yield from sites(sub, name, p+(i,), depth+(len(t) == 1))


@cache
def reducts(t):
    todo, seen = [t], {t}
    while todo:
        current = todo.pop()
        for p in redexes(current):
            u = beta(current, p)
            if u not in seen:
                todo.append(u)
                seen.add(u)
                assert len(seen) < 5000, "UNKNOWN beyond finite graph bound"
    return frozenset(seen)


def required(t):
    for p, d in sites(t):
        fresh = graft(t, p, d+1)
        if all(any(sites(v, 1)) for v in reducts(fresh)):
            yield p, d


def follow(t):
    # The body uses its free input twice after contraction. Only
    # one use remains necessary, and it is subsequently applied.
    return (O, (lam(1, (shift(t, 1), I)), (t, I)))


def fill(t, term):
    for p, d in sites(t):
        t = graft(t, p, shift(term, d))
    return t


def projection():
    # A finite beta graph with stutters and a reducible open child.
    for u in (0, (O, 0), (I, (O, 0)), follow(0)):
        open_top = follow(0)
        opened = reducts(open_top)
        inner = reducts(u)
        assert not any(len(v) == 1 for v in inner if isinstance(v, tuple))
        lifted = set()
        for t in opened:
            slots = list(sites(t))
            for fillings in product(inner, repeat=len(slots)):
                out = t
                for (p, d), v in zip(slots, fillings):
                    out = graft(out, p, shift(v, d))
                lifted.add(out)
        assert lifted == reducts(follow(u))
        stats["projected"] += len(lifted)
        for r in lifted:
            found = list(required(r))
            assert len(found) == 1
            q, depth = found[0]
            inserted = graft(r, q, depth+1)
            assert reducts(inserted) & reducts(fill(r, 1))
            stats["one_needed"] += 1
            stats["with_copies"] += int(len(list(sites(r))) > 1)

    # A nonzero child can create a redex absent on the open side.
    fn = lam(1, (1, 0))
    outer = (0, I)
    assert beta(fill(outer, fn), ()) not in {
        fill(m, v) for m in reducts(outer) for v in reducts(fn)}
    assert len(list(required((O, (0, 0))))) == 2
    assert not list(required(app(lam(1, O), 0)))
    # Zero status matters for the stabilizer. eta(z) is a binder.
    assert reducts(follow(fn)) & reducts(follow(0))
    assert not (reducts(fn) & reducts(0))
    assert reducts(follow(lam(1, (O, 0)))) & reducts(follow(O))
    assert not (reducts(lam(1, (O, 0))) & reducts(O))
    for arg in (O, (O, I), (I, O), (I, (O, I)), (O, O), follow(O)):
        assert bool(reducts(follow(arg)) & reducts(follow(O))) == (
            O in reducts(arg))
        stats["fibre"] += 1


def tables():
    # u = 0, y = 1. List C,D fixing u, with CD = F and F y = y.
    # Inspect (730). These are endomaps of finite sets, not lambda models.
    for n in (2, 3, 4):
        rows = [(0,) + a for a in product(range(n), repeat=n-1)]
        for c, d in product(rows, repeat=2):
            f = tuple(c[x] for x in d)
            if f[1] != 1:
                continue
            powers = [tuple(range(n))]
            for _ in range(5):
                powers.append(tuple(f[x] for x in powers[-1]))
            unique = f.count(1) == 1
            for i, j in product(range(5), repeat=2):
                if tuple(powers[j][x] for x in c) != powers[i]:
                    continue
                assert tuple(powers[i][x] for x in d) == powers[j+1]
                assert powers[i][d[1]] == 1 == powers[j][c[1]]
                if unique:
                    assert d[1] == 1 == c[1]
                stats["shift_laws"] += 1
                stats["unique_y"] += unique
                stats["unequal_shift"] += (i != j)
                stats["spurious"] += (d[1] != 1)
    assert all(stats[k] for k in ("unequal_shift", "spurious", "unique_y"))


if __name__ == "__main__":
    forks()
    projection()
    tables()
    stats["dual_steps"] = replayed["steps"]
    print(dict(sorted(stats.items())))
