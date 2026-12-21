"""Small term checks for §205. Budget failures are UNKNOWN.

The first machine reads ordinary head displays, stopping at literal Ω.
The second compares query and stack traces with a bounded observation
depth, including permanent arguments at literal Ω. No general test of
permanence, equality or divergence is used.
"""
from collections import Counter
from itertools import product

from argument_row import header
from cuts import D, I, O, app, lam
from omega_row import K, R
from positive_row import shared
from replay import shift
from schedule import syntax, update
from self_row import A

stats = Counter()


def ordinary(t):
    out = {}
    fuel = 2_000_000

    def go(t, env, depth, addr):
        nonlocal fuel
        stack = []
        start = depth
        while t != O:
            fuel -= 1
            if fuel < 0:
                raise RuntimeError("UNKNOWN: ordinary head limit")
            if isinstance(t, int):
                if t < 0:
                    out[addr] = depth-start, t, len(stack)
                    for i, (q, f) in enumerate(reversed(stack)):
                        go(q, f, depth, addr+(i,))
                    break
                t, env = env[t]
            elif len(t) == 1:
                if not stack:
                    depth += 1
                    arg = -depth, ()
                else:
                    arg = stack.pop()
                env = (arg,)+env
                t = t[0]
            else:
                stack.append((t[1], env))
                t = t[0]
    go(t, (), 0, ())
    return out


def count_normal(t):
    # One variable occurrence for each complete head in a normal form.
    if isinstance(t, int):
        return 1
    return sum(map(count_normal, t))


def tags():
    for d in range(1, 5):
        for bits in product(range(2), repeat=d):
            h = update(bits, (I,))
            start, end = [syntax(bits, (i,)+(0,)*(d-1)) for i in (1, 0)]
            top = header(end, O)
            a, b = O, header(start, O)
            old = {}
            repeated = False
            for j in range(1, d+3):
                a, b = (h, a), (h, b)
                current = ordinary(a)
                assert old.items() <= current.items() <= ordinary(b).items()
                if repeated:
                    assert current == old
                repeated = current == old
                old = current
                stats["powers"] += 1
                if j == d:
                    assert ordinary(b) == ordinary(top)
                    assert len(ordinary(b)) == 2+count_normal(A)+count_normal(end)
                    stats["tags"] += 1
            assert repeated
    box = lam(2, (0, 1))
    u, w = O, O
    for j in range(21):
        # Equality at d = L need not be stabilization.
        assert len(ordinary(u)) == j and ordinary((box, u)) != ordinary(u)
        # Stabilization alone, without coupling the inputs, does not
        # freeze the permanently pending argument.
        assert ordinary(w) == {} and w != (O, w)
        stats["boundary"] += 1
        u, w = (box, u), (O, w)


def sharp():
    # §206.4. B(t) binds k and uses k t. R_i is t applied to one
    # closed operand, with that operand built up from λu.I.
    tail = (I,)
    final = I
    for d in range(1, 13):
        h = (I,) if d == 1 else lam(2, (0, (1, tail)))
        trace = []
        z = 0
        for j in range(d+1):
            if j == 0:
                u = O
            else:
                u = h, u
                z = h, z
            top = ordinary(u)
            assert len(top) == j
            trace.append(top)
            stats["sharp_rows"] += 1
        assert trace[-2] != trace[-1] == ordinary(final)
        assert shared((z,)) == (final,)
        assert shared((h, final)) == final
        stats["sharp"] += 1
        final = (0, shift(final, 1)),
        if d > 1:
            tail = lam(2, (0, (1, tail)))


def walk(t, depth=4, limit=120):
    # -1 is the special free input. Other free heads are external names.
    def go(t, env, depth, fresh):
        stack = []
        trace = []
        for _ in range(limit):
            if t == O or isinstance(t, int) and t < 0:
                trace.append(("bottom" if t == O else t, len(stack)))
                children = tuple(go(x, e, depth-1, fresh)
                                 for x, e in reversed(stack)) if depth else ()
                return tuple(trace), children
            if isinstance(t, int):
                trace.append("lookup")
                t, env = env[t]
            elif len(t) == 1:
                if not stack:
                    trace.append("display")
                    child = go(t[0], ((fresh, ()),)+env, depth-1, fresh-1) if depth else ()
                    return tuple(trace), child
                trace.append("pop")
                env = (stack.pop(),)+env
                t = t[0]
            else:
                trace.append("push")
                stack.append((t[1], env))
                t = t[0]
        stats["prefix"] += 1
        return tuple(trace), "prefix only"
    return go(t, (), depth, -30)


def trials():
    j = lam(2, (1, 0))
    r = lam(2, app(0, j, 1))
    # The guards for λw.Ω occur inside both halves as well.
    c = (app(1, 0, 0),)
    for q in ((I,), (K,), (R,), lam(2, app(1, c, c)),
              lam(3, app(2, 0, 1)), ((-1,),)):

        def half(t):
            return lam(3, (0, app(2, 2, shift(t, 3), r, q)))

        def seed(s, t):
            return half(s), half(t)

        def contexts(z):
            return (z, (z, -1), app(z, I, I), app(z, I, K, -1),
                    (O, z), app(O, z, -1), app(-2, z, z),
                    ((z,), -1), (D, z), (z, (z, z)))

        base = tuple(map(walk, contexts(seed(I, I))))
        labels = (I, O, -1, (-1, -2), 0, seed(-1, -1), (O, seed(0, 0)))
        for s, t in product(labels, repeat=2):
            # Any local 0 is bound by the surrounding display.
            if s in (0, labels[-1]) or t in (0, labels[-1]):
                anchors = tuple(map(walk, contexts((seed(I, I),))))
                actual = tuple(map(walk, contexts((seed(s, t),))))
            else:
                anchors, actual = base, tuple(map(walk, contexts(seed(s, t))))
            assert actual == anchors
            stats["traces"] += len(actual)
            stats["capped_pairs"] += sum("prefix only" in repr(z) for z in actual)
    bad = lam(2, 0)
    assert walk(app(bad, bad, -1)) != walk(app(bad, bad, I))
    stats["adverse"] += 1


if __name__ == "__main__":
    tags()
    sharp()
    trials()
    print(dict(sorted(stats.items())))
