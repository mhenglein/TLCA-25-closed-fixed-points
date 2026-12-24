"""Look for leaking slots and changed leaf counts. No infinite verdict."""
from collections import Counter, deque
from itertools import product
from beta import app, lam, lift, steps
from orbits import apply, closed, omega
from readers import example, head, roll
from visible import expose, masks


def node(d, u, xs):
    # The tuple binder is fresh even for open leaves and decorations.
    return apply(d, d, (apply(0, *(lift(v, 1) for v in (u, *xs))),))


def count(t, d, v, tags, m, depth=0):
    if isinstance(t, int):
        return Counter({t-depth: 1}) if t >= depth else None
    if t == v:
        return Counter()
    if t in tags:
        return Counter({"tag"+str(tags.index(t)): 1})
    if not (app(t) and t[0] == (d, d) and lam(t[1])):
        return None
    op = t[1][0]
    c = Counter()
    for _ in range(m):
        if not app(op):
            return None
        z = count(op[1], d, v, tags, m, depth+1)
        if z is None:
            return None
        c += z
        op = op[0]
    if app(op) and op[0] == 0:
        return c


def audit(t, allowed):
    # Enumerate possible sites of closed nonnormal copies OUTSIDE decorations.
    if isinstance(t, int):
        return 0
    score = 0
    if app(t) and closed(t) and any(steps(t)) and t not in allowed:
        u = t
        for _ in range(5):
            if lam(u):
                break
            u = head(u)
        assert lam(u)
        score = 1
    return score + sum(audit(x, allowed) for x in t)


def check():
    damaged = set(masks(omega)) - {omega}
    for n in range(1, 5):
        for t in damaged:
            expose(apply(t, *([1]*n)))
    print(4*len(damaged), "damaged Ω heads with 1–4 operands")
    tested = stops = hits = scans = 0
    for m in (2, 3):
        d, q, j, v, tags = example(m)
        for t, n in [(v, 3)] + [(s, 5) for s in tags]:
            # Try the normal-tuple ambiguity BEFORE all binders are consumed.
            for i in range(n):
                a = roll(t, i)
                assert a[0] != (d, d)
                if n-i == 3 and n == 5:
                    assert a[0][1] == j != d
                stops += 1
        for xs in product([0, 1, v, *tags], repeat=m):
            t = node(d, 1, xs)
            c = count(t, d, v, tags, m)
            # Close both variables for the named reference reducer.
            u = ((t,),)
            for path in [(), ()] + [(1,)]*(m+2):
                u = head(u, (0, 0) + path)
            u = u[0][0]
            assert u == node(d, 1, xs[1:]+xs[:1])
            assert count(u, d, v, tags, m) == c
            tested += 1
        a = node(d, 0, [v]*m)
        b = node(d, 1, [v]*m)
        assert a != b and count(a, d, v, tags, m) == count(b, d, v, tags, m)
        # Negative control. Counting inside decorations is unsound.
        lost = node(d, (((0,),), 0), [v]*m)
        assert any(t == node(d, (0,), [v]*m) for _, t in steps(lost))
        sub = node(d, 0, [v] + tags[:m-1])
        top = node(d, 1, [sub]+tags[1:m])
        scans += audit(top, {top, sub, v, *tags})
        # Mixed interleavings, including reductions under the state binder.
        start = node(d, omega, [tags[0], 0] + [v]*(m-2))
        want = count(start, d, v, tags, m)
        todo = deque([(start, 0)])
        seen = {start}
        while todo:
            u, n = todo.popleft()
            c = count(u, d, v, tags, m)
            if c is not None:
                assert c == want
                hits += 1
            if n < 7:
                for _, w in steps(u):
                    if w not in seen:
                        seen.add(w)
                        todo.append((w, n+1))
        print("arity", m, "states through 7 steps", len(seen))
    print(tested, "open rotations,", stops, "pending stops,", scans,
          "proper prefix checks,", hits, "finished states")
    print("Beyond the tested cases UNKNOWN")


if __name__ == "__main__":
    check()
