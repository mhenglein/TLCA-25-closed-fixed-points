"""Critical pairs and delay boundaries in §7. Failure at a bound is UNKNOWN."""
from itertools import product
from loops import chain, bind, split
from readers import I, K, X, Y, omega, E, parallel as extended
from words import parallel as pure, development
from replay import app, lam, shift, nodes, at

# No word markers (-3) occur in this script.


def half(L, j, u):
    block = chain(1, (shift(u, j+2),)+(I,)*(L-2)+(1, 0))
    return bind(app(0, block), j+2)


def call(L, a, cs, b):
    return chain(half(L, len(cs), a), cs+(half(L, L-1, b),))


def choice(L, t):
    return call(L, t, (I,)*(L-1), t)


def fire(L, a, cs, b):
    if cs:
        return call(L, a, cs[1:], b)
    args = (shift(a, 1),)+(I,)*(L-2)
    new = call(L, shift(b, 1), args, shift(b, 1))
    return lam(app(0, app(new, 0)))


def one_round():
    cases = moves = 0
    for L in range(2, 7):
        for system in ("beta", "state", "body"):
            par = pure if system == "beta" else lambda t: extended(t, system)
            tags = [I, K, app(I, 0), omega, E, choice(L, K)]
            for j in range(L):
                for u, v in product(tags, repeat=2):
                    cs = (app(I, X),)+(I,)*(j-1) if j else ()
                    original = call(L, u, cs, v)
                    answers = set()
                    for data in product(par(u), par(v), *map(par, cs)):
                        a, b, *args = data
                        answers.add(call(L, a, tuple(args), b))
                        answers.add(fire(L, a, tuple(args), b))
                    assert answers == par(original)
                    cases += 1
                    moves += len(answers)
                pure.cache_clear()
                extended.cache_clear()
    print("Pending calls", cases, "parallel successors", moves)


def count_heads(term):
    n = 0
    while isinstance(term, tuple) and len(term) == 2 and term[0] == X:
        n += 1
        term = term[1]
    return n


def controls():
    stages = 0
    for L in range(2, 11):
        raw = choice(L, I)
        possible = [call(L, I, (I,)*j, I) for j in range(L)]
        term = app(raw, X)
        for i in range(8*L+2):
            hits = [possible.index(at(term, p)) for p in nodes(term)
                    if at(term, p) in possible]
            assert hits == [L-1-i % L]
            assert count_heads(term) == max(0, (i-1)//L)
            term = development(term)
            stages += 1
        # A cut at m loses the next free head on this open example.
        for m in range(1, 8):
            core = app(Y, 0)
            for _ in range(m):
                core = app(0, core)
            result = development(app(lam(core), X))
            assert count_heads(result) == m
            assert development(result) == result
        # The other tag can sit strictly inside the carrier. A proper
        # prefix of its spine cannot be a second mark of this length.
        inner = choice(L, K)
        outer = choice(L, inner)
        assert sum(at(outer, p) == inner for p in nodes(outer)) == 2
        for j, pending in enumerate(possible):
            head, args = split(pending)
            assert len(args) == j+1
            assert all(chain(head, args[:i]) not in possible for i in range(len(args)))
    print("Delay and head checks", stages, "stages. Truncation and nesting controls passed")


if __name__ == "__main__":
    one_round()
    controls()
