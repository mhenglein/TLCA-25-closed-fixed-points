"""Finite controls for §§29–30. Negative indices are fixed free names.

Every β step is checked with a named substitution after reindexing.
Divergence is never inferred from an exhausted bound.
"""
from collections import Counter
from itertools import product

from cuts import I, O, app, lam, named_step, redexes, terms
from replay import at, nodes, step

stats = Counter()
K = lam(2, 1)
P, Z = -1, -2


def level(t, d=0):
    if isinstance(t, int):
        return d-1-t if t < 0 else t
    return tuple(level(x, d+(len(t) == 1)) for x in t)


def beta(t, pos):
    u = step(t, pos)
    assert level(u) == named_step(level(t), pos)
    stats["beta"] += 1
    return u


def fill(t, src, arg):
    if isinstance(t, int):
        return arg if t == src else t
    return tuple(fill(x, src, arg) for x in t)


def normal(t, limit=300):
    for _ in range(limit):
        p = next(redexes(t), None)
        if p is None:
            return t
        t = beta(t, p)
    raise RuntimeError("UNKNOWN: normalization bound")


def power(g, n, x):
    for _ in range(n):
        x = app(g, x)
    return x


def count(t, x):
    return sum(at(t, p) == x for p in nodes(t))


def spine(t):
    args = []
    while isinstance(t, tuple) and len(t) == 2:
        args.append(t[1])
        t = t[0]
    return t, args[::-1]


def heads(t):
    while isinstance(t, tuple) and len(t) == 1:
        t = t[0]
    h, args = spine(t)
    assert isinstance(h, int)
    if h < 0:
        return 0
    return 1+sum(map(heads, args))


def gate(s):
    m = s-1
    assert m > 0
    return lam(m+1, app(m, I, *range(m-1, 0, -1)))


def build(a, s):
    """A separate family at each pair of counts."""
    if a == 0:
        if s == 1:
            return lam(1, P)
        return lam(2, app(P, app(0, app(1, app(gate(s), 0)))))
    k = a-1
    n = k + bool(s)
    if not n:
        return lam(1, I)

    def field(i, bump):
        u = 1+bump
        return app(u+1, u, lam(n, n-i if i else n+u))

    out = [field(i, 0) for i in range(k)]
    if s:
        tail = 0 if s == 1 else app(0, app(field(n, 1), app(gate(s), 0)))
        out.append(lam(1, app(P, field(k, 1), tail)))
    return lam(3, app(0, *out))


def sharpness():
    for a, s in product(range(5), repeat=2):
        n = a+s
        if not n:
            continue
        g = build(a, s)
        x = normal(power(g, n, Z))
        assert (heads(x), count(x, P), count(x, Z)) == (a, s, 0)
        assert normal(app(g, x)) == x
        # Use closed constant inputs. Each distinct normal form stays
        # distinct at Ω, whose only contraction leaves it unchanged.
        arity = 2 if a else 1
        old = [normal(power(g, n-1, lam(arity, v))) for v in (I, K)]
        closed = [fill(b, P, O) for b in [*old, x]]
        assert closed[0] != closed[1]
        for b in closed:
            assert all(at(b, p) == O for p in redexes(b))
        assert all(normal(app(g, b)) == x for b in old)
        stats["sharp"] += 1
        stats["mixed"] += bool(a and s)


BOX = -99


def box(t):
    return isinstance(t, tuple) and len(t) == 3 and t[0] == BOX


def read(t, new=False):
    if isinstance(t, int):
        return t
    if box(t):
        return read(t[1+new], new)
    return tuple(read(x, new) for x in t)


def decorate(t, height, d=0):
    if isinstance(t, int):
        if t != d:
            return t
        old = lam(height, app(P, app(I, 0 if height+d else I)))
        # Use the nearest enclosing binder if there is one.
        new = app(I, 0 if d else Z)
        return BOX, old, new
    return tuple(decorate(x, height, d+(len(t) == 1)) for x in t)


def marked(t, pos):
    if box(t):
        stats["internal"] += 1
        return (BOX, step(read(t), pos), read(t, True)), False
    if pos:
        i = pos[0]
        u, fired = marked(t[i], pos[1:])
        return t[:i]+(u,)+t[i+1:], fired
    if box(t[0]):
        stats["absorbed"] += 1
        stats["with_marked_arg"] += bool(count(read(t[1]), P))
        return (BOX, step(read(t), ()), read(t, True)), False
    # The boxed constructor has three fields, so the ordinary binary /
    # unary shift & substitution recurse through its readings together.
    return step(t, ()), True


def replay(t, depth):
    before, after = read(t), read(t, True)
    if not count(before, P):
        assert not count(t, BOX) and before == after
        stats["closed_ends"] += 1
        return
    if not depth:
        stats["prefixes"] += 1
        return
    for p in redexes(before):
        rem, fired = marked(t, p)
        assert read(rem) == beta(before, p)
        assert read(rem, True) == (beta(after, p) if fired else after)
        if fired:
            stats["exterior"] += 1
        replay(rem, depth-1)


def substitutions():
    for n in range(1, 8):
        for t, h in product(terms(n, 1), range(3)):
            marked_t = decorate(t, h)
            if count(read(marked_t), P):
                replay(marked_t, 3)
                stats["starts"] += 1
    # A local head can release its argument. Erasing P does not then
    # justify replacing the enclosing binder.
    assert normal(app(lam(1, app(0, P)), app(K, I))) == I
    assert normal(app(app(K, K), app(K, I))) == K
    for h in range(1, 4):
        # Absorptions inside a redex discarded later.
        mark = decorate(0, h)
        t = app(lam(1, I), app(mark, mark, mark))
        replay(t, 4)


def ancestors(par, i):
    path = []
    while par[i] >= 0:
        i = par[i]
        path.append(i)
    return path


def projections():
    # Enumerate ordered forests of slot heads, plus a partial map
    # (constant or copied source per target). On a possible β transfer
    # a surviving buried variable remains under its outermost head.
    for n in range(5):
        for par in product(*(range(-1, i) for i in range(n))):
            anc = [ancestors(par, i) for i in range(n)]
            for rule in product(range(-1, n), repeat=n):
                a = tuple(range(n))
                for _ in range(n):
                    a = tuple(-1 if j == -1 else rule[j] for j in a)
                cycle = {i for i in a if i >= 0}
                hidden = bool(cycle) and all(anc[i] for i in cycle)
                def passes(mapping):
                    return all(j < 0 or not anc[j] or
                               any(mapping[b] == anc[j][-1] for b in anc[i])
                               for i, j in enumerate(mapping))

                # Checking only the outermost ancestor in ONE step
                # loses the intermediate ancestors. Use the long iterate.
                stats["hidden_if_one_step"] += hidden and passes(rule)
                if par == (-1, 0, 1) and rule == (-1, 0, 2):
                    assert hidden and passes(rule) and not passes(a)
                if passes(a):
                    assert not hidden
                    stats["passing_at_n"] += 1
                    stats["cyclic"] += bool(cycle)
                stats["all_rules"] += 1
                stats["hidden_if_unchecked"] += hidden
    assert stats["hidden_if_one_step"]


def truncate(t, d=0):
    if isinstance(t, int):
        return t if t < d else P-(t-d)
    return tuple(truncate(c, d+(len(t) == 1)) for c in t)


def view(t, depth=3, fuel=30):
    """Use literal Ω or an earlier head state with extra pending operands."""
    if not depth:
        return {}
    seen = set()
    for _ in range(fuel):
        # All earlier steps still precede inspection of any added operands.
        earlier = t
        while True:
            if earlier in seen:
                stats["repeated_head" if earlier == t else "growing_spine"] += 1
                return {}
            if isinstance(earlier, int) or len(earlier) == 1:
                break
            earlier = earlier[0]
        seen.add(t)
        if isinstance(t, tuple) and len(t) == 1:
            head, args = ("lambda",), list(t)
            break
        u, args = spine(t)
        if isinstance(u, int):
            head = ("var", u, len(args))
            break
        if u == O[0] and args and args[0] == O[1]:
            return {}
        t = beta(t, (0,)*(len(args)-1))
    else:
        raise TimeoutError
    out = {(): head}
    for i, arg in enumerate(args):
        for p, v in view(arg, depth-1, fuel).items():
            out[(i,)+p] = v
    return out


def meet():
    options = I, K, app(O, I), lam(1, O), lam(1, app(0, 0))
    for n in range(1, 9):
        for e in terms(n, 2):
            t = truncate(e)
            if not count(t, P) or not count(t, Z):
                continue
            stats["two_names"] += 1
            try:
                lo = view(fill(fill(t, P, O), Z, O))
                l = [view(fill(fill(t, P, O), Z, v)) for v in options]
                r = [view(fill(fill(t, P, v), Z, O)) for v in options]
            except TimeoutError:
                stats["meet_UNKNOWN"] += 1
                continue
            for x, y in product(l, r):
                assert {p: h for p, h in x.items() if y.get(p) == h
                        and all(x[p[:i]] == y[p[:i]] for i in range(len(p)))} == lo
                stats["meets"] += 1
                stats["both_strict"] += lo != x and lo != y


if __name__ == "__main__":
    meet()
    sharpness()
    substitutions()
    projections()
    print(dict(sorted(stats.items())))
