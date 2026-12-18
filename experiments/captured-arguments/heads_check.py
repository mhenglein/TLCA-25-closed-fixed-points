"""Pure beta controls for nested cuts, transport and the finite-depth bound."""
from collections import Counter
import json

from background_check import (I, OMEGA, ap, counts, inst, isapp,
                              islam, lam, steps, walk)
from sites_check import free, insert


def piece(t):
    # Mark only closed or open bottom bodies of this particular test.
    # The second Omega keeps the private constructor and state intact.
    return (isapp(t) and t[0] == OMEGA and isapp(t[1])
            and t[1][0] == ap(OMEGA, TAG))


TAG = lam("a b c d e f", "c")
BOTTOM = lam("s", ap(OMEGA, ap(OMEGA, TAG, "s")))
DUMMY = lam("s", OMEGA)


def replay(t):
    if piece(t):
        return OMEGA
    if isinstance(t, tuple):
        return tuple(map(replay, t))
    return t


def distances(t, depth=0):
    if piece(t):
        yield depth
    if isinstance(t, tuple):
        for i, u in enumerate(t):
            yield from distances(u, depth+i)


def neutral(t):
    while isapp(t):
        t = t[0]
    return not islam(t)


def inert(t):
    while t != OMEGA and isapp(t):
        t = t[0]
    return t == OMEGA


def shape(t):
    # Maximal closed inert prefixes are compressed. Rank counts only
    # right edges below inert heads. Inputs are normal modulo Omega.
    if inert(t) and not free(t):
        return "*", 0
    if isapp(t):
        assert inert(t) or neutral(t)
        l, i = shape(t[0])
        r, j = shape(t[1])
        return (l, r), max(i, j+int(inert(t)))
    if islam(t):
        u, h = shape(t[0])
        return (u,), h
    return t, 0


def normal(t):
    return all(u == t for u in steps(t))


def depth_tests():
    c = Counter()
    y = ap("Y", "s")
    forms = [
        ap(I, ap(OMEGA, y)),
        ap(lam("x", ap(OMEGA, "x", "x")), y),
        ap(OMEGA, ap(lam("u", OMEGA), y)),
        ap(OMEGA, ap("Y", y)),
        ap(OMEGA, lam("u", ap("u", ap("Y", ap("u", "s"))))),
        ap(OMEGA, ap(lam("x", ap("x", "s")), "Y")),
        ap(OMEGA, "Y"),
    ]
    least = {}
    for i, form in enumerate(forms):
        u, v = BOTTOM, DUMMY
        for n in range(3 if i in (1, 3) else 4):
            for w in ("z", I):
                a, b = ap(u, w), ap(v, w)
                if w == "z":
                    a, b = lam("z", a), lam("z", b)
                images, _ = walk(b, lambda _: None)
                def check(t):
                    p = replay(t)
                    assert p in images
                    ds = list(distances(t))
                    if ds:
                        d = min(ds)
                        assert d >= n
                        least[n] = min(least.get(n, d), d)
                        c["marked"] += 1
                        c["max_marks"] = max(c["max_marks"], len(ds))
                    else:
                        c["erased"] += 1
                    if normal(t):
                        target, q = shape(t)
                        if q <= n:
                            assert normal(p) and (target, q) == shape(p)
                            c["exact"] += 1
                        else:
                            c["above"] += 1
                            if (target, q) != shape(p):
                                c["changed"] += 1
                # Keep a hard limit separate from mathematical termination.
                states, edges = walk(a, check, cap=180000)
                c["starts"] += 1
                c["states"] += len(states)
                c["edges"] += edges
            u = lam("s", insert(form, {"Y": u}))
            v = lam("s", insert(form, {"Y": v}))
    assert least == {i: i for i in range(4)}
    return dict(c, least_by_power=[least[i] for i in range(4)])


def contract(t):
    if t == OMEGA or not isinstance(t, tuple):
        return None
    if isapp(t) and islam(t[0]):
        return inst(t[0][0], t[1])
    for i, x in enumerate(t):
        y = contract(x)
        if y is not None:
            return (*t[:i], y, *t[i+1:])
    return None


def finish(t, budget=2000):
    # Leftmost outermost outside literal Omega, including under lambdas.
    for i in range(budget+1):
        v = contract(t)
        if v is None:
            assert normal(t)
            return t, i
        t = v
    raise AssertionError("no endpoint in budget")


def selectors(k):
    xs = ["x"+str(i) for i in range(k)]
    return [lam(" ".join(xs), x) for x in xs]


def lower():
    table = []
    for k in range(1, 6):
        ps = selectors(k)
        hs = lam("f", ap("f", *(ap("s", p) for p in ps[1:]), lam("x", I)))
        row = lam("s", ap(OMEGA, ap("s", ps[0], ap("Y", hs))))
        def power(z, n):
            for _ in range(n):
                z = insert(row, {"Y": z})
            return z
        small, j = finish(power(DUMMY, k-1))
        final, d = finish(power("x", k+1))
        assert not free(final)
        assert finish(insert(row, {"Y": final}))[0] == final
        assert shape(small)[1] == k-1 and shape(final)[1] == k
        for endpoint, size, suffix in ((small, k-1, OMEGA), (final, k, ap(OMEGA, I))):
            for p in reversed(ps[:size]):
                suffix = ap(OMEGA, ap("s", p, suffix))
            assert endpoint == lam("s", suffix)
        for m in range(1, 7):
            # Compute the m-register orbit, keeping a single reduced
            # expression per coordinate. Each register is an actual term.
            def runs(v, r):
                for _ in range(r):
                    v = v[1:]+[finish(insert(row, {"Y": v[0]}))[0]]
                return v
            assert runs([DUMMY]*m, m*(k-1)) == [small]*m
            assert runs(["x"+str(i) for i in range(m)], m*(k+1)) == [final]*m
        table.append([k, shape(small)[1], shape(final)[1], j, d])
    return table


def lift():
    # The visible argument at c0 fires the supplied test K, hiding
    # the local state and an entire additional call to X I.
    k = lam("x y", "x")
    template = lam("s", ap("c0", ap("s", k, "c1"),
                            lam("v", ap("c2", ap("v", "c3")))))
    p = lam("s", ap("Y0", "s", ap("s", k, ap("Y1", "s")),
                    lam("v", ap("Y2", "s", "v", ap("v", ap("Y3", "s", "v"))))))
    def call(t):
        return ap("X", lam("i b", ap("i", I, ap(t, ap("X", I)))))
    u = call("s")
    v = call(ap("v", "s"))
    f = lam("s", ap(u, ap("s", k, u), lam("v", ap(v, ap("v", v)))))
    def read(t, x):
        return finish(insert(t, {"X": x}))[0]
    e = read(u, template)
    assert e == read(v, template) and e == ap("c0", I, lam("v", ap("c2", ap("v", "c3"))))
    h, g = read(u, p), read(v, p)
    assert h != g
    us = [e, h, g]
    cy = {"c"+str(i): e for i in range(4)}
    yy = {"Y0": lam("s", h), "Y1": lam("s", h),
          "Y2": lam("s v", g), "Y3": lam("s v", g)}
    for x, rhs in [(template, insert(template, cy)), (p, insert(p, yy))]:
        left = read(f, x)
        assert left == finish(rhs)[0]
        us.append(left)
    ky = {"Y"+str(i): lam("s" if i < 2 else "s v", "c"+str(i)) for i in range(4)}
    for i in range(4):
        assert finish(insert(yy["Y"+str(i)], ky))[0] == lam("s" if i < 2 else "s v", e)
    return list(map(counts, us))


if __name__ == "__main__":
    print(json.dumps({"depth": depth_tests(), "shift_registers": lower(),
                      "transport_sizes": lift()}, indent=2, sort_keys=True))
