"""Test the rotating operator with a tree enumerating SK programs."""
from beta import app, cone, parse, size, steps
from probe import I, OMEGA
import reference


S = parse("λx y z.x z (y z)")
K = parse("λx y.x")
E = OMEGA, K
T = parse("λt x y.t t y x")
H = T, T
D = ((((H, ((1, 1), 0)), ((1, 1), 0)),),)


def tree():
    # Stack pair λk.k a s. Command 2 pops right then left and pushes (left right).
    return parse(
        r"(\g.g g (\x.x)) (\g s k.k (s (\a b.a))"
        r" (g g (\c.c (\x y z.x z (y z)) s))"
        r" (g g (\c.c (\x y.x) s))"
        r" (g g (\c.c (((s (\a b.b)) (\a b.a)) (s (\a b.a)))"
        r"             ((s (\a b.b)) (\a b.b)))))")


def take(t, word):
    """Inspect a subterm by address. This is not a reduction of the whole tree."""
    for cmd in [*word, 3]:
        for _ in range(8):
            if not app(t):
                break
            _, t = next(steps(t))
        else:
            raise AssertionError("UNKNOWN: missing tree node")
        node = t[0]
        fields = []
        while app(node):
            fields.append(node[1])
            node = node[0]
        assert node == 0 and len(fields) == 4
        t = fields[::-1][(cmd+1) % 4]  # these fields never use the node binder
    for _ in range(500):
        edge = next(steps(t), None)
        if edge is None:
            return t
        t = edge[1]
    raise AssertionError("UNKNOWN: sample did not normalize in 500 steps")


def visible(t):
    """Collect outermost E payloads, ignoring the terms inside each one."""
    if app(t) and t[0] == E:
        yield t[1]
    elif isinstance(t, tuple):
        for child in t:
            yield from visible(child)


def test():
    l = tree()
    for word, expected in [([0], S), ([1], K), ([0,1,2,1,2], I),
                           ([1,0,2,1,2], S)]:
        assert take(l, word) == expected
    u = (D, D), (E, l)
    f = (((H, 0), u),)
    b = ((((H, ((1, 1), 0)), u),),)
    first = dict(reference.steps(u))[(0,)]
    assert dict(reference.steps(first))[()] == ((H, u), u)
    count = 0
    for n in range(1, 4):
        tag = parse("λ" + "a " * n + "t.t")
        p = (b, b), (E, tag)
        first = dict(reference.steps(p))[(0,)]
        assert dict(reference.steps(first))[()] == dict(reference.steps((f, p)))[()]
        for r in cone(p, limit=32, nodes=2*size(p)).parents:
            payloads = list(visible(r))
            assert tag in payloads
            assert all(t == tag or app(t) or app(t[0]) for t in payloads)
            assert list(steps(r)) == list(reference.steps(r))
            count += 1
    print("4 SK observations, 4 fixed-point joins and", count, "reducts checked")


if __name__ == "__main__":
    test()
