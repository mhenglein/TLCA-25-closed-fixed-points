"""§82. The right proof grows a register that a pair never reads.

Two actual list sizes, no search for arbitrary equalities or printers.
All tests use the labelled rule (97) and check erasure at every step.
"""
from itertools import count

from box_words import number, plain, stats, words
from check import ap, counts, i, lam, pair, parse, step
from late_width import literal, probe, read_column, top, whsteps
from origin_cycles import at
from swap_streams import tagged


def sites(t, path=()):
    yield path
    if not isinstance(t[1], int):
        for j, u in enumerate(t[1]):
            yield from sites(u, path+(j,))


def filtered(a, d, allowed):
    allowed = set(allowed)
    while True:
        old = len(allowed)
        for x, y in zip(a, d, strict=True):
            if allowed.issuperset(x):
                allowed.update(y)
        if len(allowed) == old:
            return allowed


def expose(t):
    w = whsteps(t, 3)
    for loc in ((0, 0, 1, 0), (0, 1, 0)):
        w = whsteps(w, 1, loc)
        w = whsteps(w, 1, loc+(1,))
    return w


def walk(f, copies):
    h = step(ap(parse("λf r y.f (r r (λs.s (λj.j) y))"), f))
    b = parse("λb s.s (λj.j) (b b)")
    t = ap(b, b)
    assert step(t) == pair(i, t)
    x = ap(h, h, t)
    v = number(x, count())
    active = {s for w in words(at(v, (0,))) for s in w} | set(v[0])
    register = {s for w in words(at(v, (1,))) for s in w}
    assert active.isdisjoint(register)

    # This spelling is fixed. Expand just the register on the right.
    r = tagged(v, (1,))
    assert plain(r) == ap(h, h, pair(i, t))
    w = expose(v)
    children = literal(plain(r), w, copies)
    a = read_column(r)
    j = (1, 0, 1, 1)  # second b in the new recursive call
    second = top(at(v, (1, 1))[0])
    assert len(second) == 1 and lam(at(r, j)[1])
    alpha = top(at(r, j)[0])
    assert len(alpha) == 2 and alpha[1:] == second and alpha[0] in register
    assert alpha[0] != alpha[1]

    def cost(z):
        return sum(s in active for s in z)

    def location(u):
        return next(p for p in sites(w) if at(w, p) is u)

    places = tuple(map(location, children))
    for p in sites(w):
        if all(p[:len(q)] != q for q in places):
            assert cost(top(at(w, p)[0])) > 0
            stats["positive exterior nodes"] += 1

    for child in children:
        assert top(at(child, j)[0]) == second
        stats["impossible positive columns"] += 1
        d = read_column(child)
        assert all(cost(y) >= cost(z) for z, y in zip(a, d, strict=True))
        keep = filtered(a, d, top(w[0]))
        assert keep <= active
        live = [z for z in a if keep.issuperset(z)]
        assert live and len({s for z in live for s in z}) == len(live)
        assert all(len(z) == 1 for z in live)
        stats["tested columns"] += len(a)
        stats["retained columns"] += len(live)

    # Refill the very same host with literal Omega. The arguments to
    # successive recursive calls have more and more pair constructors.
    # The raw path never opens Omega. No fixedness of this test is used.
    om = parse("(λx.x x) (λx.x x)")
    guest = om
    root = number(ap(h, h, om), count())
    old = top(root[1][1][0])[0]
    for n in range(8):
        out = expose(root)
        assert all(z < old for z in top(out[0]))
        guest = pair(i, guest)
        children = literal(ap(h, h, guest), out, copies)
        for child in children:
            assert plain(at(child, (1,))) == guest
            p = (1,)+(0, 1)*(n+1)
            assert plain(at(child, p)) == om
            assert all(z < old for z in top(child[0]))
            stats["masked projections"] += 1
        root = children[n % 2]


if __name__ == "__main__":
    for m in (1, 2):
        walk(probe(m), m)
    assert counts["standard and diagonal probes"] == 12
    print("PASS", stats, "and 12 probes")
