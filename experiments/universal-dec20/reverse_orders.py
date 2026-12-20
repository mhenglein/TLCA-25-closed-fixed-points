"""Checks for §§55–58. One β step is checked with two substitutions.

The call tests use a rigid free name for R. They check the controller and
last argument up to the exposed R. They do not test list links or give a
decision procedure for the classes in (183) or (187).
"""
from itertools import product
from math import gcd

from field_cycle import bind, pack, pi
from hidden_periods import advance, iterate, other, weak
from zero_power import I, K, O, app, beta, fill, normal, stats

R, D, X, Z, A = range(-45, -40)


def eta(t):
    return bind(Z, app(t, Z))


def halves():
    assert normal(eta(D)) != D
    for update in X, app(X, I), app(X, I, I), I:
        special = bind(D, bind(X, app(R, app(D, eta(D), update))))
        plain = bind(D, bind(X, app(R, app(D, D, update))))
        assert normal(special) != normal(plain)
        for h in range(6):
            t = iterate(eta, h, special)
            for _ in range(h):
                t = beta(t, (0,))
            assert t == special
            stats["pad_under_binder"] += 1
        for i, j, s in product(range(4), range(3), (A, O, app(I, K))):
            head = iterate(eta, i, special)
            arg = iterate(eta, j, special)
            call = app(head, arg, s)
            # The function child may already have consumed both halves.
            for _ in range(i+1):
                assert call[1] == s
                call = advance(call)
                stats["pads_pending"] += 1
            assert call[1] == s
            target = app(R, app(arg, eta(arg), fill(update, X, s)))
            assert advance(call) == target
            stats["pads_next"] += 1


def half(k, m, word, guarded):
    # Unroll the two finite loops of §57.3. Projections remain unevaluated
    # at the time of the return, including in the operator position.
    names = tuple(-1-i for i in range(k+m))
    if guarded:
        stack = pack(*names)
        args = [app(stack, pi(k+m, i)) for i in range(k+m)]
    else:
        args = names
    tail = [app(args[k+i], args[i % k]) for i in range(m)]
    nxt = app(*(args[i] for i in word), *tail)
    if guarded:
        nxt = app(pack(I, nxt), other)
    t = app(R, nxt)
    for v in reversed(names):
        if guarded:
            t = app(pack(I, t), other)
        t = bind(v, t)
    return t


def calls():
    for k, m in product(range(1, 4), range(3)):
        for word in product(range(k), repeat=k+1):
            p = half(k, m, word, False)
            args = tuple(-11-i for i in range(m))
            call = app(*([p]*(k+1)), *args)
            target = app(R, app(*([p]*(k+1)),
                                *(app(t, p) for t in args)))
            assert iterate(advance, k+m, call) == target
            stats["spines"] += 1
            stats["no_state"] += not m
            if k+m >= 2:
                # Fill all but two positions. Once a free controller is
                # selected as head, it is applied to P or to a variable.
                state = [p]*(k+m-2) + [D, X]
                ctrls = state[:k]
                seen = set()
                while tuple(ctrls) not in seen:
                    seen.add(tuple(ctrls))
                    head, *ctrls = [ctrls[i] for i in word]
                    if head == p:
                        continue
                    assert head in (D, X)
                    assert ctrls[0] in (p, D, X)
                    assert normal(ctrls[0]) != normal(eta(head))
                    stats["variable_exit"] += 1
                    break
                else:
                    stats["recurrent"] += 1
            if k > 2:
                continue  # larger cases use the direct calls above
            g = half(k, m, word, True)
            assert normal(g) == normal(p)
            source = app(*([g]*(k+1)), *args)
            a = weak(source)
            assert a[0] == R
            b = weak(a[1])
            assert b[0] == R
            def keep_half(t):
                if t == g:
                    return A
                if isinstance(t, int):
                    return t
                return tuple(keep_half(c) for c in t)

            for steps, result in enumerate((a, b), 1):
                marked = normal(keep_half(result[1]))
                assert marked == app(*([A]*(k+1)),
                                     *(app(x, *([A]*steps)) for x in args))
                stats["guarded_returns"] += 1


def diagrams():
    for n in range(1, 5):
        points = range(n)
        for f in product(points, repeat=n):
            # Time-labelled states form an eventually periodic sequence.
            def orbit(x, r):
                states = set()
                t = 0
                while (x, t) not in states:
                    states.add((x, t))
                    x, t = f[x], (t+1) % r
                return states

            def period(x):
                visits = {}
                while x not in visits:
                    visits[x] = len(visits)
                    x = f[x]
                return len(visits)-visits[x]

            for r in range(1, 7):
                # Independent computation: least equivalence containing
                # x ~ f^r(x). These are undirected graph components.
                links = [(x, iterate(f.__getitem__, r, x)) for x in points]
                part = list(points)
                for x, y in links:
                    a, b = part[x], part[y]
                    part = [a if u == b else u for u in part]
                cycles = {x: orbit(x, r) for x in points}
                for x, y in product(points, repeat=2):
                    same = bool(cycles[x] & cycles[y])
                    assert same == (part[x] == part[y])
                    if same:
                        assert part[f[x]] == part[f[y]]
                    stats["residues"] += 1
                for x in points:
                    t = x
                    hits = []
                    for d in range(1, r+1):
                        t = f[t]
                        diff = any((u, (i+d) % r) in cycles[x]
                                   for u, i in cycles[x])
                        assert diff == (part[t] == part[x])
                        if diff:
                            hits.append(d)
                        stats["power"] += 1
                    assert hits[0] == gcd(r, period(x))
                    if f[x] != x and 1 in hits and r > 1:
                        stats["collapsed_nonfixed"] += 1
                    if r == 2 and period(x) == 3:
                        assert hits[0] == 1
                        stats["coprime"] += 1


if __name__ == "__main__":
    halves()
    calls()
    diagrams()
    print(dict(sorted(stats.items())))
