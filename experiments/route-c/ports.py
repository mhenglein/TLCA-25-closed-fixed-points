"""Variable-origin prices on actual beta paths, with small two-pass code."""
from dataclasses import replace
from itertools import count, product
from random import Random

import reference
from beta import parse, steps
from rigidity import D, P, Node, at, lift, plain, put, target

# Mark is now a permanent source colour at variables, not an application flag.
def number(term, serial, price, colour):
    i = next(serial)
    if isinstance(term, int):
        return Node(term, price(i), colour(i))
    return Node(tuple(number(t, serial, price, colour) for t in term), price(i))


def subst(t, arg, charge, depth=0):
    a = t.tree
    if isinstance(a, int):
        if a == depth:
            return lift(arg, depth).plus(t.weight+t.mark*charge)
        return replace(t, tree=a-1) if a > depth else t
    return replace(t, tree=tuple(subst(x, arg, charge, depth+(len(a)==1))
                                for x in a))


def step(t, path):
    app = at(t, path)
    f, arg = app.tree
    val = subst(f.tree[0], arg, f.weight).plus(app.weight)
    out = put(t, path, val)
    # Independent capture-avoiding named contraction.
    term = plain(t)
    old, _ = reference._named(term, [], 0)
    assert plain(out) == reference._debruijn(reference._contract(old, path), [])
    return out


def normalize(t, order):
    for _ in range(60):
        moves = list(steps(plain(t)))
        if not moves:
            return t
        t = step(t, moves[order][0])
    raise AssertionError("fuel")


def residuals():
    # Include a replaced variable on the head of another substitution, copies,
    # erasure, and substitution into a redex with a free outer variable.
    for src in ("(λx.(λy.y) x) (λz.z)",
                "(λx.λh.h x x) ((λz.z) (λq.q))",
                "λz.(λx.(λy.x) (x z)) ((λv.v) z)",
                "(λx.(λy.λh.h y y) x) ((λs.s) (λa.a))"):
        t = number(parse(src), count(1), lambda i: i*i, lambda i: i+1)
        assert normalize(t, 0) == normalize(t, -1)


def opening(t, n, rng):
    raw = target(n)
    for _ in range(160):
        if plain(t) == raw:
            return t
        paths = [p for p, _ in steps(plain(t)) if plain(at(t, p)) != (D,D)]
        if not paths:
            paths = [p for p, _ in steps(plain(t))]
        p = paths[0] if rng is None else rng.choice(paths)
        t = step(t, p)
    raise AssertionError("opening fuel")


# Left and right recursive r's within one literal half D.
left = (0,0,1,1,0,0)
right = (0,0,1,1,0,1)


def score(pair, t, l, r):
    a, b = pair.tree
    return t*(t*a.weight+b.weight)+t*at(a, l).weight+at(a, r).weight


def prices():
    rng = Random(191)
    cases = 0
    for t in range(1, 5):
        for x in range(t+2):
            y = t*(1+t-x)
            init = number(P, count(1), lambda i: i*i+3, lambda i: i % 5)
            # Charge only the two selected occurrences in the RIGHT half
            # as prescribed. The left half may carry unrelated colours.
            for path, c in [(left, x), (right, y)]:
                p = (0,1)+path
                assert at(init, p).tree == 1
                init = put(init, p, replace(at(init, p), mark=c))
            v = opening(init, 1, None)
            assert opening(init, 1, rng) == v
            child = at(v, (0,1,1))
            pair = at(child, (0,))
            after = at(opening(child, 1, rng), (0,1,1,0))
            assert score(after, t, left, right) == (1+t)*score(pair, t, left, right)
            wrong = put(child, (0,0)+right, replace(at(child, (0,0)+right), mark=y+1))
            bad = at(opening(wrong, 1, None), (0,1,1,0))
            assert score(bad, t, left, right) != (1+t)*score(pair, t, left, right)
            cases += 1
    return cases


def seed():
    # A = lambda l v a. a D (a (l l v)), replacing the list by a wrapper.
    A = (((((0,D),(0,((2,2),1))),),),)
    S = ((A,A),parse("λu.u"))
    l, r = (0,0,0,1,1,0,0), (0,0,0,1,1,0,1)
    def advance(src):
        result = step(step(src, (0,)), ())
        assert plain(result) == (((0,D),(0,S)),)
        return at(result, (0,1,1))
    for s in range(1, 6):
        for index in range(1, len(list(sites(S)))+1):
            w = number(S, count(1), lambda i: int(i == index), lambda _: s)
            v = advance(w)
            assert score(at(advance(v), (0,)), s, l, r) == (
                (1+s)*score(at(v, (0,)), s, l, r))
    # t=2, x=0, y=6. The only charged sites are in the inert tags.
    init = number(S, count(1), lambda _: 1, lambda _: 0)
    for side in (0,1):
        p = (0,side,0,0,0,0,1)+right
        assert at(init,p).tree == 1
        init = put(init, p, replace(at(init,p), mark=6))
    out = advance(init)
    assert plain(out) == S
    assert max(at(out, p).weight for p in sites(S)) == 2 < 3


def sites(t, p=()):
    yield p
    if isinstance(t, tuple):
        for i, u in enumerate(t):
            yield from sites(u, p+(i,))


def traces():
    # Each pair (letter, previous binder) is a bracket. Read outside in.
    b, r = (), ()
    for n in range(1, 12):
        b, r = (("U", b),)+r, (("V", b),)+r
        def walk(word):
            yield ""
            for letter, inner in word:
                for suffix in walk(inner):
                    yield letter+suffix
        actual = set(walk(b))
        for k in range(n+1):
            for letters in product("UV", repeat=k):
                s = "".join(letters)
                assert (s in actual) == (k+s.count("V") <= n)


if __name__ == "__main__":
    residuals()
    traces()
    print(prices(), "port splits, 4 residual checks")
    seed()
    print("seed passes uniform factor, split maximum ratio 2 < 3")
