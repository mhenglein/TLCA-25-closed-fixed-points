"""§76. Test the terminal x by labelling the two actual reduction paths.

Run with python3 -B. Free f is 0 and x is 1. No search conclusions.
Group labels are words, interpreted later, including at negative scales.
"""
from fractions import Fraction
from itertools import count
from collections import Counter
from check import ap, i, ident, lam, parse, sub
from box_words import number, plain, words, lift
from power_paths import apply_many

stats = Counter()


def inv(w):
    return tuple(-s for s in reversed(w))


def product(*ww):
    stack = []
    for w in ww:
        for a in w:
            if stack and stack[-1] == -a:
                stack.pop()
            else:
                stack.append(a)
    return tuple(stack)


def left(p, t):
    w, a = t
    return product(p, w), a if isinstance(a, int) else tuple(left(p, c) for c in a)


def plug(t, a, b, n=0):
    w, u = t
    if isinstance(u, int):
        if u == n:
            return left(product(w, inv(b)), lift(a, n))
        return w, u-(u > n)
    return w, tuple(plug(c, a, b, n+lam(u)) for c in u)


def step(t, path):
    w, u = t
    if path:
        return w, tuple(step(c, path[1:]) if path[0] == j else c for j, c in enumerate(u))
    (b, (body,)), a = u
    v = plug(body, a, b)
    assert plain(v) == sub(plain(body), plain(a))
    stats["ordinary comparisons"] += 1
    return v


def kind(x):
    return 0 if isinstance(x, int) else len(x)


def develop(t, steps):
    ends = {}

    def record(x, init=False):
        w, v = x
        assert w[-1] > 0
        if init:
            ends[w[-1]] = kind(v)
        assert ends[w[-1]] == kind(v)
        if not isinstance(v, int):
            for y in v:
                record(y, init)

    record(t, True)
    for p in steps:
        t = step(t, p)
        record(t)
        keys = sorted(words(t))
        for x, y in zip(keys, keys[1:]):
            assert y[:len(x)] != x
        stats["prefix checks"] += 1
    return t


def at(t, p):
    for j in p:
        t = t[1][j]
    return t[0][0]


def rel(t, n=0, stack=(), p=(), lefts=0):
    # Term path, index (-1 bound), relative label, r and l.
    w, v = t
    if isinstance(v, int):
        if v < len(stack):
            b, d, ell = stack[v]
            yield p, -1, product(w, inv(b)), n-d-1, lefts-ell
        else:
            yield p, v-len(stack), w, n, lefts
    elif lam(v):
        yield from rel(v[0], n, ((w, n, lefts-1),)+stack, p+(0,), lefts-1)
    else:
        for i, c in enumerate(v):
            yield from rel(c, n+i, stack, p+(i,), lefts+1-i)


def undress(u, t, d, k=0):
    w, a = u
    if isinstance(a, int) and a == k+1:
        for _ in range(d):
            h, t = t[1]
            assert plain(h) == k
        assert t[1] == a
        return t
    b, v = t
    if isinstance(a, int):
        assert a == v
        return t
    assert len(v) == len(a)
    return b, tuple(undress(x, y, d, k+lam(a)) for x, y in zip(a, v))


examples = []


def peak(t, g, h, d):
    l, r = develop(t, g), develop(t, h)
    for _ in range(d):
        a, l = l[1]
        assert plain(a) == 0
    r = undress(l, r, d)
    assert plain(l) == plain(r)
    eq, ell = [], []
    for (p, x, w, b, il), (q, y, v, a, ir) in zip(rel(l), rel(r)):
        assert (p, x, b, il) == (q, y, a, ir)
        if x == 1 or x == -1:
            eq.append((x, w, v, b))
            ell.append(il)
    examples.append((eq, ell, d))
    stats["peaks"] += 1
    return eq


def aff(w, m):
    a, b = 1, 0
    for j in w:
        c, d = m.get(abs(j), (1, 0))
        if j < 0:
            c, d = Fraction(1, c), Fraction(-d, c)
        a, b = a*c, a*d+b
    return a, b


def diffs(eq, m):
    for x, w, v, b in eq:
        s, g = aff(w, m)
        t, h = aff(v, m)
        assert s == t == 1
        yield x, g-h, b


def flat(eq):
    # Every translation-only reading gives zero difference.
    for _, w, v, _ in eq:
        assert all(w.count(j)-w.count(-j) == v.count(j)-v.count(-j)
                   for j in set(w+v))
    assert any(x < 0 and b > 0 for x, _, _, b in eq)
    stats["inconclusive translation tests"] += 1


def shared():
    b = parse("λf r t.f (r r (f t))")[0]
    template = parse("λx f r.r r (r r x)")[0][0]
    t = number((template, b), count(1))
    eq = peak(t, [(), (0,), ()], [(), (1, 0), (1,)], 1)
    flat(eq)
    first = at(t, (0, 0, 0, 0))
    use = at(t, (1, 0, 0, 1, 1, 1))
    second = at(t, (0, 0, 0, 1))
    m = {first: (-1, 0), second: (-1, 0), use: (1, -1)}
    p = list(diffs(eq, m))
    assert [z for x, z, _ in p if x == 1] == [2]
    assert [z for x, z, _ in p if x < 0 and z] == []
    # Unlabelled independent check along eight emissions.
    a = ap(b, b, 1)
    t0 = sub(template[0], b)
    for k in range(8):
        assert t0 == ap(b, b, apply_many(0, k, a))
        t0 = (sub(b[0], b), t0[1])
        t0 = sub(t0[0][0], t0[1])
        assert t0[0] == 0
        t0 = t0[1]
        stats["shared emissions"] += 1


def finite(m, d):
    # H(y) -> f^d (I y) -> f^d y, with a positive-depth use of y.
    body = "z"
    for _ in range(d):
        body = f"f ({body})"
    a = parse(f"λf y.(λz.{body}) ({ident} y)")[0]
    t = number(((apply_many(0, m, 2),), a), count(1))

    def expand(p):
        return [p, p, p+(1,)*d]

    steps = [()]
    eq = peak(t, steps+expand(()), steps+expand((1,)*(m-1)), d)
    flat(eq)
    act = {at(t, (0, 0)+(1,)*j+(0,)): (j+1, 0) for j in range(m)}
    for _, x, w, r, _ in rel(t[1][1]):
        if x < 0:
            assert len(w) == 2
            act[w[0]] = (1, r)
    y = list(diffs(eq, act))
    assert all(z == b for x, z, b in y if x < 0)
    assert [b-z+d for x, z, b in y if x == 1] == [m*d]
    # Check a normalizing computation with both orderings.
    start = sub(plain(t)[0][0], a)
    end = apply_many(0, m*d, 1)
    from check import step as ordinary
    for _ in range(m):
        start = ordinary(ordinary(start))
        for _ in range(d):
            assert start[0] == 0
            start = start[1]
        start = ordinary(start)
    assert start == 1
    inside = [p for j in reversed(range(m)) for p in expand((1,)*j)]
    assert plain(develop(t, steps+inside)) == end
    stats["exact bounds"] += 1


def guard():
    # E x -> E (f x), erased when a call advances. Compare each x separately.
    z = "(λs v.s s (f v))"
    b = parse(f"λx f r t.(λu.f (r r (f t))) ({z} {z} x)")[0][0]
    template = parse("λx f r.r r (r r x)")[0][0]
    t = number((template, b), count(1))
    p = (0, 0, 1)
    g = [(), (0,), (), ()]
    h = [(), (1, 0), (1,), (1,)]
    for loc in [(0, 0), (0, 1), (1, 1, 0, 0), (1, 1, 0, 1)]:
        h.extend((loc+p+(0,), loc+p))
    eq = peak(t, g, h, 1)
    first = at(t, (0, 0, 0, 0))
    second = at(t, (0, 0, 0, 1))
    use = at(t, (1, 0, 0, 0, 0, 1, 1, 1))
    m = {first: (-1, 0), second: (-1, 0), use: (1, -1)}
    # Reflection is legal on the bound uses, and on the primary terminal.
    vs = [aff(w, m)[0] for x, w, _, _ in eq if x == 1]
    assert vs == [-1, -1, 1, 1, 1]
    limited = [r for r in eq if r[0] < 0] + [eq[-1]]
    assert list(diffs(limited, m))[-1] == (1, 2, 3)
    assert all(d == 0 for _, d, _ in list(diffs(limited, m))[:-1])
    ends = [at(t, (1,)+p+j+(0, 0, 1, 1)) for j in [(0, 0), (0, 1)]]
    readings = list(diffs(eq, {j: (1, -1) for j in ends}))
    assert [d for x, d, _ in readings if x == 1] == [1, 1, 1, 1, 0]
    assert all(not d for x, d, _ in readings if x < 0)
    stats["separate origins"] += len(vs)

def overlap():
    terms = ["(λu.u) ((λv.v) x)",
             "(λu.λw.u (w u)) ((λv.v) x)",
             "(λu.(λr.r (r u)) u) (λt.t)"]
    for s in terms:
        t = number(parse("λx."+s)[0], count(1))
        if s == terms[2]:
            l = [(), ()]
            r = [(0, 0), ()]
        else:
            l = [(), ()] if s == terms[0] else [(), (0, 0), (0, 1, 1)]
            r = [(1,), ()]
        assert develop(t, l) == develop(t, r)
        stats["overlap squares"] += 1


if __name__ == "__main__":
    overlap()
    shared()
    guard()
    for m in (2, 3, 5, 11):
        for d in (1, 2, 4, 7):
            finite(m, d)
    print(dict(stats))
