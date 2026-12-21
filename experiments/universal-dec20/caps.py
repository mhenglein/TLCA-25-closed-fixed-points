"""Finite checks for §§159–160. Limited searches would be UNKNOWN.

The first check enumerates raw parallel steps as subsets of redexes.
The second compares the graphs with the action on all literal prunings.
"""
from collections import Counter
from itertools import product

from cuts import I, app, lam
from recurrent import (bot, check_path, compress, follow, full, masks, meet,
                       pack, path_to, pi, terms)
from replay import at, graft, nodes, step

stats = Counter()


def choices(t):
    return sorted((p for p in nodes(t)
                   if isinstance(q := at(t, p), tuple) and len(q) == 2
                   and (q[0] == bot or
                        (isinstance(q[0], tuple) and len(q[0]) == 1))),
                  key=len, reverse=True)


def rounds(t):
    ps = choices(t)
    for bits in product((False, True), repeat=len(ps)):
        u, path = t, []
        for p, use in zip(ps, bits):
            if use:
                if at(u, p)[0] == bot:
                    u = graft(u, p, bot)
                else:
                    u = step(u, p)
                    path.append(p)
        yield u, path


def triangle():
    for n in range(1, 8):
        for raw in terms(n, 2):
            # Two free symbols. Replace the first by bottom.
            def replace(t, d=0):
                if isinstance(t, int):
                    return bot if t == d else t
                return tuple(replace(x, d+(len(t) == 1)) for x in t)
            t = replace(raw)
            rs = list(rounds(t))
            dest, ps = rs[-1]
            for a in masks(compress(t)):
                stats["pairs"] += 1
                target = follow(a, full(a))
                assert follow(a, ps) == target
                for u, path in rs:
                    b = follow(a, path)
                    assert any(v == dest and follow(b, qs) == target
                               for v, qs in rounds(u))
                    stats["rounds"] += 1


def bits(k):
    return {p for p in nodes(k) if at(k, p) != bot and
            (isinstance(at(k, p), int) or len(at(k, p)) == 1)}


def graph(k, f):
    all_bits = bits(k)
    edges = {p: all_bits - bits(f(compress(graft(k, p, bot)))) for p in all_bits}

    def move(xs):
        return set().union(*(edges[p] for p in xs))
    for a in masks(k):
        assert move(all_bits - bits(a)) == all_bits - bits(f(a))
        stats["mask_checks"] += 1
    return move


def test(b, k, v, path, loop, expected):
    check_path((b, k), path, v)
    assert meet(k, compress(v)) == k
    assert loop[:len(full(k))] == full(k)
    check_path(k, loop, k)

    def transfer(a):
        return meet(k, follow((b, a), path))

    def advance(a):
        return follow(a, loop)

    d, c = graph(k, transfer), graph(k, advance)
    missing, a = bits(k), bot
    h = len(missing)
    first = None
    for j in range(h+1):
        gap, q = missing, a
        for _ in range(h):
            gap, q = c(gap), advance(q)
        assert bool(gap) == (q != k)
        if not gap and first is None:
            first = j
            stats["late"] += int(a != k)
        if j == h:
            assert transfer(a) == a
        missing, a = d(missing), transfer(a)
    assert first == expected, (first, expected)
    stats["negative" if first is None else "positive"] += 1


def controls():
    k = pack(bot, I)
    v = pack(I, I)
    for arg, ans in ((I, 1), ((0, pi(2, 1)), None)):
        b = (pack(I, arg),)
        test(b, k, v, path_to((b, k), v), [], ans)
    # Strict exposure. A slot in a recurrent part is restored only
    # after a full development at the first successful exponent.
    d = lam(2, app(1, 1, I))
    # The third field supplies I to the second one.
    k = pack(bot, app(d, d, I), I)
    v = pack(I, app(d, d, I), I)
    b = (pack(I, app(d, d, (0, pi(3, 2))), I),)
    p = (0, 0, 1)
    path = [()] + [p+(1,)+(0,)*r for r in (0, 2, 1, 0)]
    test(b, k, v, path, full(k)+[p], 1)
    # Shift on n retained fields with a strictly filled extra field.
    # A self-loop at the first retained field blocks erasure.
    for n in range(1, 6):
        k, v = pack(bot, *([I]*n)), pack(*([I]*(n+1)))
        for start, expected in ((I, n), ((0, pi(n+1, 1)), None)):
            b = (pack(I, start, *((0, pi(n+1, i)) for i in range(1, n))),)
            test(b, k, v, path_to((b, k), v), [], expected)
    test((I,), bot, I, [()], [], 0)
    # Upper endpoint of the exponent interval, a = m = j = 1.
    k = pack(I, bot)
    b = (pack(I, (0, pi(2, 0))),)
    v = pack(I, I)
    test(b, k, v, path_to((b, k), v), [], 1)
    first = pack(I, (0, pi(2, 0)))
    check_path((b, 0), [()], first)
    assert not full(first)
    check_path((b, (b, 0)), path_to((b, (b, 0)), v), v)


if __name__ == "__main__":
    triangle()
    controls()
    print(dict(sorted(stats.items())))
