"""Check retained patterns, a nested transport, and a protected bare input."""
from collections import Counter
from functools import lru_cache
from itertools import product
import json

from background_check import (I, OMEGA, ap, complete, counts, isapp,
                              islam, lam, steps, walk)
from primitive_check import parts
from sites_check import insert


K = lam("x y", "x")
HOLE = "?"
PATTERNS = (ap("s", K), ap("s", K, I),
            ap("s", lam("v", ap("v", HOLE))),
            ap("s", lam("v", ap("v", HOLE)), "y"))


def matches(t, pat):
    if pat == HOLE:
        return grammar(t)
    if not isinstance(pat, tuple):
        return t == pat
    return (isinstance(t, tuple) and len(t) == len(pat)
            and all(matches(a, b) for a, b in zip(t, pat)))


@lru_cache(maxsize=24000)
def grammar(t):
    if not isinstance(t, tuple):
        return t not in ("s", "y")
    return all(map(grammar, t)) or any(matches(t, pat) for pat in PATTERNS)


def saturated(t, req, n=0):
    if isapp(t):
        return saturated(t[0], req, n+1) and saturated(t[1], req)
    if islam(t):
        return saturated(t[0], req)
    return n >= req.get(t, 0)


@lru_cache(None)
def terms(n, depth):
    if n == 1:
        return ("s", "y", "u", *range(depth))
    out = [(u,) for u in terms(n-1, depth+1)]
    for i in range(1, n-1):
        out.extend(product(terms(i, depth), terms(n-1-i, depth)))
    return tuple(out)


def pad(t, n):
    xs = ["r"+str(i) for i in range(n)]
    return lam(" ".join(xs), ap(t, *xs))


def normalize(t, bound=15):
    for i in range(bound+1):
        if not steps(t):
            return t, i
        if i < bound:
            t = complete(t)
    raise AssertionError("no normal endpoint certified in the budget")


def small():
    c = Counter()
    for n in range(1, 8):
        for t in terms(n, 0):
            c["terms"] += 1
            for i, j in product(range(3), repeat=2):
                req = {"s": i, "y": j}
                yes = saturated(t, req)
                if yes:
                    for u in steps(t):
                        assert saturated(u, req)
                        c["preserved_steps"] += 1
                if not steps(t):
                    v = insert(t, {x: pad(x, d) for x, d in req.items()})
                    assert saturated(v, req)
                    assert (normalize(v)[0] == t) == yes
                    c["normal_tests"] += 1
    return c


def overlaps():
    c = Counter()
    for p in PATTERNS:
        for q in PATTERNS:
            x = insert(p, {HOLE: ap(I, ap(0, "a"))})
            y = insert(q, {HOLE: ap(I, x)})
            for t in (ap(lam("v", I), y), ap(lam("v", ap("r", "v", "v")), y),
                      lam("a", ap(lam("x", ap("a", y, "x")), x))):
                def check(u):
                    assert grammar(u)
                states, edges = walk(t, check)
                c["starts"] += 1
                c["states"] += len(states)
                c["edges"] += edges
    assert grammar(ap("s", K, I))
    assert not grammar(ap("s", I))
    assert not grammar(ap("s", lam("v", ap("v", "y"))))
    return c


def retained(s):
    return lam("b", ap(s, lam("v", ap("v", ap("b", "v")))))


def item(u):
    return ap(u, lam("h", I))


def arg(x, s):
    return lam("v", ap("v", item(retained(s)), ap(x, s)))


def bmap(x):
    return lam("s", ap(x, arg(x, "s")))


def image(c):
    return lam("s", ap(c, retained("s")))


def grow(c):
    r = item("u")
    return lam("u", ap(c, lam("t", ap(r, ap("t", r), ap(c, "u")))))


def family(p, z):
    return lam("s", ap(z, retained("s"), lam("k", ap(p, ap("k", "s")))))


def lifting(p, z):
    r = item("u")
    a = lam("t", ap(r, ap("t", r), ap(z, "u", "b")))
    d = arg(family(p, z), "s")
    hidden = lam("k", ap("b", lam("s", ap("k", d))))
    return lam("u b", ap(z, a, hidden))


def transport():
    # Free equation at c, then at Z,p. No extensionality.
    out = []
    for x, y in ((bmap(image("c")), image(grow("c"))),
                 (bmap(family("p", "Z")), family("p", lifting("p", "Z")))):
        v, i = normalize(x)
        w, j = normalize(y)
        assert v == w
        out.append([i, j, counts(v)])
    # Visible code has consumed a binder supplied at D. Its use of the
    # whole argument X in the visible and hidden records is necessary.
    assert grammar(normalize(ap(bmap(image("c")), "s"))[0])
    return out


def forest(payload):
    # Literal normal generators. At each index the list ends are I and K.
    # The external payload is open, under a bound marker head a.
    nxt = lam("u v", ap("u", ap("t", "u", "v")))
    f = ap("f", "f", "g")
    g = ap("g", "f", "g")
    src = lam("f g t y z", ap(f, "t", ap("a", I),
                               ap(f, nxt, "y", ap(g, nxt), "z")))
    tail = lam("f g t", ap(f, nxt, ap("a", K), ap(g, nxt), ap(g, "t")))
    zero = lam("u v", "v")
    return lam("a", ap(src, src, tail, zero, ap("a", payload),
                       ap(tail, src, tail, zero)))


def diagnostic():
    c = Counter()
    body = ap("z", "s")
    for _ in range(3):
        # The preceding body has already been applied to the free state.
        body = ap(OMEGA, forest(ap(OMEGA, pad("s", 1), body)))

        def check(u):
            assert not saturated(u, {"s": 1})
            assert any(w == ap("z", "s") for _, w in parts(u))
        states, edges = walk(body, check, bound=5)
        c["states"] += len(states)
        c["edges"] += edges
        h = body
        for _ in range(4):
            h = complete(h)
            check(h)
            c["full_rounds"] += 1
    for t in ("s", I, K, ap(lam("x", ap("x", I)), K),
              ap(lam("x", lam("y", ap("x", "y"))), "s"), OMEGA):
        ts, _ = walk(t, lambda _: None)
        vs, _ = walk(pad(t, 1), lambda _: None)
        for v in vs:
            assert v in ts or any(w in ts for _, w in parts(v))
            c["one_argument_endpoints"] += 1
    return c


def main():
    print(json.dumps({"saturation": small(), "patterns": overlaps(),
                      "transport_rounds_and_nodes": transport(),
                      "diagnostic": diagnostic()}, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
