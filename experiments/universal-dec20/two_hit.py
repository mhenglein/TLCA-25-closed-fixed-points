"""§§241–244. Check labelled calls, markers and raw block joins.

Fixed finite schedules replace the bounded program test. Trace endpoints
without a free return witness only prefixes. The join tests use one step
at a time, independently by de Bruijn and named substitution.
"""
from collections import Counter
from itertools import product

from cuts import named_step, D as DELTA, O, I as ID
from replay import at, nodes, step
from single_hit import I, NIL, ap, build, call, driver, expect, lam, wh

tests = Counter()


def pad(t):
    if isinstance(t, str):
        return t
    if len(t) == 3:
        if t[1] == "read":
            t = lam("read", ap(t[2], "#held"))
        if t[1] == "l":
            t = lam("l unusedLabel", t[2])
        return lam("dummy " + t[1], pad(t[2]))
    return ap(pad(t[0]), I, pad(t[1]))


def read_nat(record, proj):
    t = ap("r", I, pad(lam("b k rest z", proj)))
    env = {"r": record}
    # Applications of a padded Scott numeral to the two observers.
    for i in range(32):
        h, args = wh(t, env, [("#s", {}), (I, {}), ("#z", {}), (I, {})])
        if h == "#z":
            assert not args
            return i
        assert h == "#s" and len(args) == 2 and args[1][0] == I
        t, env = args[0]
    raise RuntimeError("UNKNOWN at padded numeral bound")


def observe(t, cap):
    # No sharing. An observation symbol stands for the atomic held value.
    rows, stack, env = [], [], {}
    t = pad(t)
    for count in range(1_500_000):
        if isinstance(t, str):
            if t not in env:
                assert t == "#y" and not stack, (t, len(stack))
                tests["free"] += 1
                return rows, True
            t, env = env[t]
        elif len(t) == 3:
            assert stack
            arg = stack.pop()
            if not stack and arg[0] != pad(I):
                stage = read_nat(arg, "k")
                mode = read_nat(arg, "b")
                read = ap("r", I, pad(lam("b k rest z", "z")))
                assert wh(read, {"r": arg}, []) == ("#held", [])
                tests["held"] += 1
                assert count - start + 1 >= 6
                rows.append((mode, stage))
                if not mode and stage == cap:
                    tests["prefix_UNKNOWN"] += 1
                    return rows, False
            env = env | {t[1]: arg}
            t = t[2]
        else:
            if not stack:
                start = count
            stack.append((t[1], env))
            t = t[0]
    raise RuntimeError("UNKNOWN at call bound")


def controller():
    cap = 7
    for ev in ({}, {3: 1, 4: 2, 6: 3}, {4: 3, 5: 1, 6: 2},
               {2: 1, 4: 2}, {5: 2}, {3: 0, 4: 1, 5: 2}):
        d = driver(ev, cap)
        assert observe(call(d, NIL, NIL, NIL), cap) == expect(ev, cap)
        for n in range(1, 4):
            t, _ = build(d, ev, n)
            assert observe(t, cap) == expect(ev, cap, n)


def index(t, ctx=()):
    if isinstance(t, str):
        if t.startswith("#"):
            return len(ctx)+int(t[1:])
        return ctx.index(t)
    if len(t) == 3:
        return (index(t[2], (t[1],)+ctx),)
    return index(t[0], ctx), index(t[1], ctx)


def beta(t, p):
    s = step(t, p)
    assert named_step(t, p) == s
    tests["steps"] += 1
    return s


def head(t, k, prefix=()):
    for _ in range(k):
        p = prefix
        while len(at(t, p)[0]) != 1:
            p += (0,)
        t = beta(t, p)
    return t


def blocks():
    # Keep index and prints as unreduced expressions. The label tester
    # here is an inert symbol, so the two head blocks must work literally.
    p, e, b = "p", ap("#1", "p"), ap("#2", "p", "#3")
    sn = ap("#4", "p")
    f = lam("f g p v w", ap("f", "f", "g", p, ap("#0", e),
                            ap("f", "f", "g", sn, "v", ap("g", "f", "g", sn), "w")))
    g = lam("f g p", ap("f", "f", "g", sn, ap("#0", b),
                        ap("g", "f", "g", sn), ap("g", "f", "g", p)))
    base, tail = ap(f, f, g), ap(g, f, g)
    i = "#5"
    for _ in range(8):
        def row(m):
            return index(ap(base, i, ap("#0", m), ap(tail, i)))
        left = row(ap("#2", i, "#3"))
        right = row(ap("#1", i))
        a = head(left, 5)
        b1 = head(right, 3, (1,))
        assert a == b1
        assert head(left, 4)[0] != head(right, 3)[0]
        tests["links"] += 1
        i = ap("#4", i)


def redexes(t):
    for p in nodes(t):
        v = at(t, p)
        if isinstance(v, tuple) and len(v) == 2:
            f = v[0]
            if isinstance(f, tuple) and len(f) == 1:
                yield p


def marks(t):
    if isinstance(t, int):
        return []
    if len(t) == 2 and t[0] == O:
        return [t[1]]
    assert t != DELTA
    return sum((marks(c) for c in t), [])


def marker_cases():
    # A nested marker in the label must not count as a second outer one.
    U = (O, ID)
    x = (ID, U)
    seen = set()
    symbol = "#0"
    templates = [symbol, lam("a", "a"), lam("f", ap("f", "f")),
                 lam("g h", ap("h", "g", "h")), lam("z", symbol)]
    for f, a in product(templates, repeat=2):
        t = index(pad(ap(f, a)))
        def fill(u, depth=0):
            if isinstance(u, int):
                return (O, x) if u == depth else u
            return tuple(fill(z, depth+(len(u) == 1)) for z in u)
        level = {fill(t)}
        for _ in range(5):
            more = set()
            for u in level - seen:
                seen.add(u)
                found = marks(u)
                assert all(w in (x, U) for w in found)
                tests["marked" if found else "erased"] += 1
                if len(found) > 1:
                    tests["copied"] += 1
                for p in redexes(u):
                    more.add(beta(u, p))
            level = more
    assert tests["marked"] and tests["copied"] and tests["erased"]
    # Without padding two unmarked halves already synthesize a false atom.
    fake = index(ap(lam("z", ap("z", "z")), lam("z", ap("z", "z")), I))
    assert fake == (O, ID) and marks(fake) == [ID]
    tests["fake"] += 1
    # A singleton Ω tag could be a held marker. Doubling prevents this
    # via the inner zero against a binder, including for a reducible q.
    for q in (ID, O, (ID, ID)):
        tag = (O, (O, q))
        assert marks(tag) == [(O, q)]
        for p in redexes(tag):
            assert marks(beta(tag, p))[0][0] == O
            tests["double"] += 1


def word_model():
    """Free prefixes, plus a forced fixed label for each approval mask.

    Prefixing an infinite periodic word can have a nonperiodic beginning.
    Work on exact finite representations of these eventually periodic strings.
    """
    from itertools import combinations_with_replacement
    words = [w for k in range(4) for w in product(range(2), repeat=k)]

    def run(w, mask):
        t = ()
        for key in reversed(w):
            if t or not mask >> key & 1:
                t = (key,)+t
        return t

    def periodic(u, v, w):
        # The two strings have period len(w) after both finite prefixes.
        n = max(len(u), len(v)) + len(w)
        return (u+w*n)[:n] == (v+w*n)[:n]

    def smaller(u, v):
        while u and v and u[0] == v[0]:
            u, v = u[1:], v[1:]
        return u, v

    eqs = list(combinations_with_replacement(words, 2))
    hits = {p: {m for m in range(4) if run(p[0], m) == run(p[1], m)} for p in eqs}
    cycles = {p: {w for w in words[1:] if periodic(*p, w)} for p in eqs}
    for a, b in combinations_with_replacement(eqs, 2):
        c, d = smaller(*a), smaller(*b)
        keys = set(c[0]+c[1]+d[0]+d[1])
        actual = hits[a] & hits[b]
        assert actual == {m for m in range(4) if all(m >> k & 1 for k in keys)}
        raw = set(a[0]+a[1]+b[0]+b[1])
        if actual != {m for m in range(4) if all(m >> k & 1 for k in raw)}:
            tests["must_cancel"] += 1
        disagreement = all(c) or all(d)
        w, v = c[0]+c[1], d[0]+d[1]
        conflict = w+v != v+w
        assert bool(cycles[a] & cycles[b]) == (not disagreement and not conflict)
        tests["branch" if disagreement else "period" if conflict else "compatible"] += 1
    assert tests["must_cancel"]


if __name__ == "__main__":
    controller()
    blocks()
    marker_cases()
    word_model()
    print(dict(sorted(tests.items())))
