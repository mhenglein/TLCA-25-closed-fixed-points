"""§§254–263. Finite reductions and separate algebraic controls.

The decoder uses two small closed operators. The list prints use a fixed
pair per test, not the recursive enumeration in (716). A finite path tests
an identity at that path. No failed search here would decide inequality.
"""
from collections import Counter
from itertools import product

from cuts import D, I, O, app, lam, redexes
from one_state import cells, orbit
from replay import at, graft, nodes
from two_hit import beta, head, tests as replayed

stats = Counter()
J = lam(2, (1, 0))
R = lam(2, app(0, J, 1))
RR = lam(2, (0, lam(2, app(1, J, 3))))
core = lam(2, (0, (1, 1)))
s = orbit([D, (O, I)])


def numeral(n):
    v = 0
    for _ in range(n):
        v = (1, v)
    return lam(2, v)


def pair(u, v):
    return lam(1, app(0, u, v))


def check_state():
    t = s
    for i in range(7):
        assert t == cells([D, (O, I)]*i, s)
        assert [p for p in nodes(t) if at(t, p) == s] == [(0, 1)*2*i]
        for p in redexes(t):
            r = at(t, p)
            assert r in (O, s)
            if r == O:
                assert beta(t, p) == t
                stats["stutters"] += 1
        t = beta(t, (0, 1)*2*i)
        stats["unrolls"] += 1
    assert len({pair(numeral(i), t) for i in range(9)}) == 9


def guard(t, var):
    if isinstance(t, int):
        return t
    if len(t) == 1:
        return (guard(t[0], var+1),)
    return app(var, guard(t[0], var), guard(t[1], var))


def restore(t, src, p, k=2):
    if isinstance(src, int):
        return t
    if len(src) == 1:
        return restore(t, src[0], p+(0,), k)
    t = restore(t, src[0], p+(0, 1), k)
    t = restore(t, src[1], p+(1,), k)
    return head(t, k, p)


def calls(f):
    q = (guard(f, 0),)
    assert not list(redexes(q))

    def v(t):
        return lam(3, (0, app(2, 2, t, R, q)))

    def seed(a, b, t):
        return app(v(a), v(b), t, R, q)

    def label(t):
        return lam(1, app(0, q, t))

    def w(t):
        return lam(2, (0, app(1, 1, RR, label(t))))

    def x(a, b, t):
        return app(w(a), w(b), RR, label(t))

    def decode(t, prefix=()):
        t = beta(t, prefix+(0,))
        t = restore(t, f, prefix+(0,))
        assert at(t, prefix+(0,)) == f
        return t

    def packet(a, b, h):
        # The unused W of (705) is instantiated by a normal constant.
        def half(t, r):
            aux = lam(1, (1, app(3, 3, I, R, q)))
            return lam(3, app(1, aux, app(1, I, I, r, t, D)))
        return app(half(a, (core, core)), half(b, h), I)

    tags = (I, O, pair(numeral(1), s), x(D, D, D))
    for i, a in enumerate(tags):
        b, t = tags[(i+1) % 4], tags[(i+2) % 4]
        for c, n, args in ((seed, 5, (t, R, q)), (x, 7, (RR, label(t)))):
            src = c(a, b, t)
            partial = c(b, b, a)
            assert decode(head(src, n)) == (f, partial)
            assert decode(head(partial, n)) == (f, c(b, b, b))
            box = lam(2, (0, s)) if c is seed else lam(1, (0, s))
            assert decode(head(app(box, *args), n-1)) == (f, s)
            stats["mixed_decodes"] += 1

        h = beta((core, core), ())
        term = packet(a, b, h)
        new = app(term[0][1], term[0][1], I, R, q)
        assert head(head(term, 2), 2, (0,)) == lam(1, (0, new))
        box = lam(1, (0, O))
        assert decode(head(app(box, R, q), 3)) == (f, O)
        stats["core_moves"] += 1


def block(k, front, back, changed):
    # A literal front and back expansion at the same level. The
    # free forest letter is 0. No work on the old argument is needed.
    def succ(t):
        return lam(2, (1, app(t+2, 1, 0)))

    def expr(t, v):
        if isinstance(v, int):
            return v
        if len(v) == 1:
            return (expr(t+1, v[0]),)
        return app(t, I, I, expr(t, v[0]), expr(t, v[1]))

    x, y = succ(2), succ(0)
    f = lam(5, app(4, 4, 3, 2, (5, expr(2, front)),
                   app(4, 4, 3, x, 1, app(3, 4, 3, x), 0)))
    g = lam(3, app(2, 2, 1, y, (3, expr(0, back)), app(1, 2, 1, y),
                   app(1, 2, 1, 0)))
    assert not list(redexes(f)) and not list(redexes(g))
    n = numeral(k)
    ff, gg = app(f, f, g), app(g, f, g)
    tail = (gg, n)

    def root(m):
        return app(ff, n, (0, m), tail)

    def finish(v, src, p):
        v = restore(v, src, p, k+3)
        for tag in ((1, 0, 0, 0, 1), (1, 0, 1, 1)):
            v = head(v, 2, tag+(0, 0, 1))
            assert at(v, tag) == numeral(k+1)
        return v

    site = (0, 1, 1)
    left = finish(head(root(back), 5), front, site)
    assert at(left, site) == front
    right = finish(head(root(changed), 3, (1,)), back, (1, 0, 0, 1, 1))
    assert graft(left, site, changed) == right
    assert left != right
    stats["front_vs_back"] += 1


def phases():
    # Normal forms for the model with the sole relations
    # H_j(U)=U and H_l ... H_1(Y)=Y. Not an equality oracle.
    for size in range(2, 10):
        cycle = tuple(range(size, 0, -1))

        def put(i, word):
            if word is None:
                return None
            value = (i,) + word
            return value[:-size] if value[-size:] == cycle else value

        def apply(lo, hi, word):
            for i in range(lo, hi+1):
                word = put(i, word)
            return word

        values = [apply(1, i, ()) for i in range(1, size+1)]
        assert len(set(values)) == size and values[-1] == ()
        assert apply(1, size, None) is None
        for i, v in enumerate(values, 1):
            assert apply(i+1, size, v) == ()
            assert apply(i+1, size, None) is None
            assert (apply(1, size, v) == v) == (i == size)
            assert not v or v[0] != size
            stats["phase_recovery"] += 1
        for mask in product((False, True), repeat=size):
            # One selected new field at each of the successive levels.
            # The old field and all omitted prints are in the block.
            data = [(j, apply(1, j-1, ())) if mark else (j, None)
                    for j, mark in enumerate(mask, 1)]
            score = sum(int(t is not None) for _, t in data)
            assert score == sum(mask)
            if score == 1:
                a, b = next((a, b) for a, b in data if b is not None)
                assert put(a, b) == values[a-1]
                stats["single_changes"] += 1
            if score > 1:
                stats["outside_score"] += 1


def powers():
    # Check that every periodic point of a map lies in every power
    # image, including a proper cycle. Contrast transient image hits.
    for n in range(1, 5):
        d = range(n)
        for tab in product(d, repeat=n):
            curr, per = list(d), set()
            for _ in range(n):
                curr = [tab[i] for i in curr]
                per.update(i for i, v in enumerate(curr) if i == v)
            assert per == set(curr)
            curr = list(d)
            for _ in range(n+1):
                curr = [tab[i] for i in curr]
                assert per <= set(curr)
                stats["power_images"] += 1
                stats["transient"] += int(bool(set(curr)-per))


if __name__ == "__main__":
    check_state()
    for example in (I, lam(1, (O, 0))):
        calls(example)
    for k in range(3):
        block(k, pair(D, s), pair(I, O), pair(D, (O, O)))
    phases()
    powers()
    stats["dual_steps"] = replayed["steps"]
    print(dict(sorted(stats.items())))
