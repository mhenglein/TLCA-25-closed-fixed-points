"""Bounded checks for §§148–152. Negative search results would be UNKNOWN.

Unary tuples bind, applications are binary, -1 is the extra bottom.
Named replay uses a fresh free variable for this symbol before compression.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement, product

from cuts import I, O, app, lam, named_step, redexes
from frames import K
from replay import at, nodes, origins, shift, step

bot = -1
count = Counter()


def compress(t):
    if isinstance(t, int):
        return t
    if len(t) == 1:
        return (compress(t[0]),)
    f = compress(t[0])
    return bot if f == bot else (f, compress(t[1]))


def code(t, d=0, back=False):
    # These tests use < 90 free variables.
    if isinstance(t, int):
        if back:
            return bot if t == d + 90 else t
        return d + 90 if t == bot else t
    return tuple(code(c, d+(len(t) == 1), back) for c in t)


def fire(t, p):
    u = step(t, p)
    assert u == code(named_step(code(t), p), back=True)
    count["named"] += 1
    return u


def project(t, p):
    u = t
    for i in p:
        if u == bot:
            return t
        u = u[i]
    return t if u == bot else compress(step(t, p))


def follow(t, ps):
    for p in ps:
        t = project(t, p)
    return t


def full(t):
    # No new redexes. Descendants first.
    return sorted(redexes(t), key=len, reverse=True)


def masks(t, cap=None):
    if cap is not None and cap < 1:
        return
    yield bot
    if isinstance(t, int):
        if t != bot:
            yield t
        return
    if cap is not None and cap < len(t)+1:
        return
    subcap = None if cap is None else cap-len(t)
    for a in product(*(masks(c, subcap) for c in t)):
        if len(a) == 1 or a[0] != bot:
            if cap is None or sum(1 for _ in nodes(a)) <= cap:
                yield a


def meet(t, u):
    if bot in (t, u):
        return bot
    if isinstance(t, int):
        assert t == u
        return t
    assert len(t) == len(u)
    return tuple(meet(a, b) for a, b in zip(t, u))


def masked(t, hidden, p=()):
    if p in hidden:
        return bot
    if isinstance(t, int):
        return t
    return tuple(masked(c, hidden, p+(i,)) for i, c in enumerate(t))


@lru_cache(None)
def terms(size, k):
    if size == 1:
        return tuple(range(k))
    return (tuple((t,) for t in terms(size-1, k+1)) +
            tuple((a, b) for i in range(1, size-1)
                  for a in terms(i, k) for b in terms(size-1-i, k)))


def small():
    for n in range(1, 7):
        for t in terms(n, 2):
            count["terms"] += 1
            ms = list(masks(t))
            for a in ms:
                assert follow(a, full(t)) == follow(a, full(a))
                count["developments"] += 1
            for p in redexes(t):
                u = fire(t, p)
                trace = list(origins(t, p, u))
                after = {}
                for a in ms:
                    lost = {v for v in nodes(a) if at(a, v) == bot}
                    gone = {q for q, src in trace if lost.intersection(src)}
                    if p in lost or p + (0,) in lost:
                        gone.add(p)
                    after[a] = project(a, p)
                    assert after[a] == compress(masked(u, gone))
                    if p in set(redexes(a)):
                        assert after[a] == compress(fire(a, p))
                    count["gates"] += 1
                for a, b in combinations_with_replacement(ms, 2):
                    assert meet(after[a], after[b]) == after[meet(a, b)]
                    count["meets"] += 1


def check_path(t, ps, u):
    for p in ps:
        t = fire(t, p)
    assert t == u


def decide(b, y, path, cycle):
    """Return the first open exponent or None under explicit certificates."""
    assert cycle[:len(full(y))] == full(y)
    check_path((b, y), path, y)
    check_path(y, cycle, y)
    h = sum(isinstance(at(y, p), int) or len(at(y, p)) == 1 for p in nodes(y))
    a = bot
    for k in range(1, h+1):
        old, a = a, follow(compress((b, a)), path)
        assert meet(old, a) == old
        seen = set()
        c = a
        while c not in seen:
            if c == y:
                count["constant"] += 1
                count["late"] += int(a != y)
                return k
            seen.add(c)
            c = follow(c, cycle)
        if old == a:
            break
    assert follow(compress((b, a)), path) == a
    count["persistent"] += 1
    return None


def pack(*args):
    return (app(0, *(shift(t, 1) for t in args)),)


def pi(n, i):
    return lam(n, n-1-i)


def path_to(t, u, cap=180):
    ps = []
    for _ in range(cap):
        if t == u:
            return ps
        p = next((p for p in redexes(t) if at(t, p) != at(step(t, p), p)), None)
        if p is None:
            break
        ps.append(p)
        t = step(t, p)
    raise AssertionError("no path within cap, UNKNOWN")


def delayed():
    # Y contains D D I. A single return can leave the final slot cut,
    # even though an extra complete development loop restores all of Y.
    d = lam(2, app(1, 1, I))
    y = pack(I, app(d, d, I))
    b = (pack(I, app(d, d, (0, pi(2, 0)))),)
    place = (0, 1)
    loop = full(y) + [place]
    path = [()] + [place+(1,)] + [place+(1, 0), place+(1,)]
    assert follow((b, bot), path) == pack(I, app(d, d, bot))
    assert decide(b, y, path, loop) == 1
    check_path((b, 0), [(), place+(0,), place], y)


def nested():
    # Coordinate j+1 reads j under a fresh zero. Only the first coordinate
    # has no incoming dependence. Direct open endpoints give the same time.
    for n in range(1, 8):
        vs = [I]
        for _ in range(1, n):
            vs.append((O, vs[-1]))
        y = pack(*vs)
        b = (pack(I, *((O, (0, pi(n, i))) for i in range(n-1))),)
        path = path_to((b, y), y)
        assert decide(b, y, path, full(y)) == n
        # One block already hides everything in the compressed reading.
        c = (pack(I, *(bot for _ in range(n-1))),)
        assert follow((c, bot), path) == follow((c, y), path)
        source = 0
        for k in range(1, n+1):
            expected = vs[:k]
            for j in range(k, n):
                v = (0, pi(n, j-k))
                for _ in range(k):
                    v = O, v
                expected.append(v)
            target = pack(*expected)
            p = path_to((b, source), target)
            check_path((b, source), p, target)
            assert (target == y) == (k == n)
            source = target
            count["nested"] += 1


def cycles():
    j = lam(3, app(2, 2, 0, 1))
    turn = [(0, 0), (0,), ()]
    for left, right in ((I, bot), (bot, I), (bot, bot), (I, K), (K, I)):
        y = app(j, j, left, right)
        other = app(j, j, right, left)
        check_path(y, turn, other)
        check_path(other, turn, y)
        count["turns"] += 2
    empty = app(j, j, bot, bot)
    for a in masks(empty):
        assert I not in (at(a, p) for p in nodes(a))
        count["empty_masks"] += 1
    # An open local variable occurs under a rotating head, §153.
    rot = (app(j, j, 0, I),)
    loop = [(0,)+p for p in turn*2]
    assert decide(I, rot, [()], loop) is None
    assert decide((rot,), rot, [()], loop) == 1
    # H1 and H2 of §153, with the first field V = rot.
    x = pack(rot, (O, rot))
    p = (0, 1, 1)
    y1 = (pack(rot, (O, (0, pi(2, 0)))),)
    ending = turn[1:] + turn
    loop1 = full(x) + [v+(0,)+u for v in [(0, 0, 1), p] for u in ending]
    assert decide(y1, x, [(), p, p+(0,), p], loop1) == 2
    z = pack(rot, pack(O, I))
    right = pi(2, 1)
    y2 = (pack(rot, pack(O, app(0, right, right))),)
    p = (0, 1, 0, 1)
    loop2 = full(z) + [(0, 0, 1, 0)+u for u in ending]
    path = [(), p+(0,), p+(0, 0), p+(0,), p, p+(0,), p]
    assert decide(y2, z, path, loop2) is None
    open_z = pack(rot, pack(0, 1))
    open_y2 = (pack(rot, pack(1, app(0, right, right))),)
    check_path((open_y2, open_z), path, open_z)
    # Genuine period two, and the fixed diagonal remains.
    swap = (pack((0, pi(2, 1)), (0, pi(2, 0))),)
    square = ((swap, (swap, 0)),)
    y, v = pack(I, K), pack(K, I)
    assert y != v and not list(redexes(y)) and not list(redexes(v))
    for a, z in ((y, v), (v, y), (pack(0, 0), pack(0, 0))):
        check_path((swap, a), path_to((swap, a), z), z)
    assert decide(square, y, path_to((square, y), y), []) is None


def long_zero():
    for l in range(2, 10):
        d = lam(l+1, app(l, l, *(I,)*l))
        z = app(d, d, *(I,)*l)
        loop = [(0,)*n for n in range(l, -1, -1)]
        assert full(z) == loop[:1]
        check_path(z, loop, z)
        t = z
        for p in loop:
            for a in masks(t, l-1):
                assert sum(1 for _ in nodes(a)) < l
                # Every such pruning is affine, so each contraction
                # strictly decreases size.
                while (q := next(redexes(a), None)) is not None:
                    u = compress(fire(a, q))
                    assert len(list(nodes(u))) < len(list(nodes(a)))
                    a = u
                assert a == bot
                count["small_zero"] += 1
            t = fire(t, p)


if __name__ == "__main__":
    small()
    delayed()
    nested()
    cycles()
    long_zero()
    print(dict(sorted(count.items())))
