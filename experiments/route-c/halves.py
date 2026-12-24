"""Finite attacks on the word algorithm and pending-argument test."""
from itertools import product
from beta import parse, app, lam
from inert import contract


def refine(s):
    return s.replace("v", "hvv").replace("w", "hww")


def normalize(word, n):
    def letter(i):
        if i < 0:
            return "h"
        v = "v"
        for _ in range(n - i):
            v = refine(v)
        return v
    return "".join(map(letter, word))


def compare(u, v):
    # After removing their common prefix, the words either diverge
    # at different leading h runs, or one remaining word is pure h.
    i = 0
    while i < min(len(u), len(v)) and u[i] == v[i]:
        i += 1
    x, y = u[i:], v[i:]
    if x.strip("h") and y.strip("h"):
        return None
    if not x or not y:
        return (0, x, y)
    depth = len(y) if x.strip("h") else len(x)
    for _ in range(depth):
        x, y = refine(x), refine(y)
    return depth, x, y


def cases():
    words = [p for k in range(4) for p in product(range(-1, 3), repeat=k)]
    missed = comparable = reversals = 0
    for p, q in product(words, repeat=2):
        n = max((0, *p, *q))
        u, v = normalize(p, n), normalize(q, n)
        decision = compare(u, v)
        if decision is None:
            missed += 1
            for _ in range(5):
                assert not (u.startswith(v) or v.startswith(u))
                u, v = refine(u), refine(v)
        else:
            depth, x, y = decision
            comparable += 1
            reversals += not (u.startswith(v) or v.startswith(u))
            # Check without expanding exponentially at long h runs.
            if depth <= 7:
                t, z = normalize(p, n + depth), normalize(q, n + depth)
                assert t.startswith(z) or z.startswith(t)
                assert t[len(z):] == x[len(y):] and z[len(t):] == y[len(x):]
            assert x.startswith(y) or y.startswith(x)
        assert (u + v == v + u) == (refine(u + v) == refine(v + u))
    assert missed and comparable and reversals
    assert compare("h", "v") == (1, "h", "hvv")
    print(missed, "persistent splits,", comparable, "prefix cases,", reversals,
          "early false splits")


def colours():
    words = ["".join(w) for k in range(4) for w in product("hvw", repeat=k)]
    hits = 0
    for p, q in product(words, repeat=2):
        hit = compare(p, q)
        # Compare whole words on freely constructed strings.
        # Equally long counterorders witness disjoint periodic parts.
        u, v = p, q
        for _ in range(5):
            if hit is None:
                assert not (u.startswith(v) or v.startswith(u))
            assert (u + v == v + u) == (p + q == q + p)
            u, v = refine(u), refine(v)
        hits += hit is None
    for m in range(1, 13):
        orbit = [tuple((i + j) % m for j in range(m)) for i in range(m)]
        assert len(set(orbit)) == m
        for i, t in enumerate(orbit):
            assert t[1:] + t[:1] == orbit[(i+1) % m]
    print(hits, "two-colour splits and cyclic tuples through period 12")


def head(t):
    while not lam(t):
        p, u = (), t
        while app(u) and not lam(u[0]):
            p, u = p + (0,), u[0]
        t = contract(t, p)
    return t


def literal():
    # Keep the pair binder and exact payload placement. The right
    # field is a neutral wrapper here, without the infinite classifier.
    def body(x):
        return f"(λp.p ({x} (λa b.a)) (λw.w {x}))"

    suc = "(λn z s.s n)"
    zero = "(λz s.z)"
    call = f"(d d ({suc} i))"
    half = f"(λd i.(λu w.u) (λx.{body(f'({call} ({call} x))')}) (λx.x))"
    i = zero
    for _ in range(4):
        nxt = f"({half} {half} ({suc} {i}))"
        v = parse(f"({half} {half} {i})")
        assert head(v) == parse(f"(λx.{body(f'({nxt} ({nxt} x))')})")
        i = f"({suc} {i})"
    # Check that the update of the pending argument is inside the pair.
    rotate = "(λt p.p (t (λx y.y)) (t (λx y.x)))"
    r = f"(λr t.{body(f'(r r ({rotate} t))')})"
    seed = parse(f"({r} {r} {zero})")
    assert head(seed) == parse(body(f"({r} {r} ({rotate} {zero}))"))
    print("4 stage openings and cyclic seed checked by two reducers")


if __name__ == "__main__":
    cases()
    colours()
    literal()
