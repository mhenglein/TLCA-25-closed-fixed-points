"""Try to break the bounded-width argument. No test assumes P = S."""
from itertools import product
from algebra import head
from beta import parse, steps, size

# Literal six/four-argument blocks. Both fresh outputs and the old
# payload are I, so different cuts really can have the same endpoint.
I = "(λz.z)"
zero = f"(λh.h {I})"
s = f"(λh.t h {I})"
f = (f"(λp q a t w v.p p q a t (a {I}) "
     f"((p p q a {s} w (q p q a {s})) v))")
g = f"(λp q a t.(p p q a {s} (a {I}) (q p q a {s})) (q p q a t))"
for term in (f, g):
    assert not list(steps(parse(term)))
base = parse(f"λa.{f} {f} {g} a {zero} (a {I}) ({g} {f} {g} a {zero})")


def expand(row, front, children):
    # The nth tail operand is below n applications in the final argument.
    return head(row, 6, (0,)) if front else head(row, 4, (0, 1) + (1,) * children)


def rows():
    total = 0
    for n in range(8):
        by_cut = {}
        for bits in product((False, True), repeat=n):
            t = base
            for k, front in enumerate(bits):
                t = expand(t, front, k)
            assert by_cut.setdefault(sum(bits), t) == t
            total += 1
        assert len(set(by_cut.values())) == 1
        # Read slot 0 with each possible original location. With l fronts
        # it is the l-th front print, or the original if there are none.
        assert len(by_cut) == n + 1
    print(total, "beta paths, one endpoint per width, up to", len(by_cut), "origins")


def delayed():
    # Bounded target width does not bound head length uniformly in the source.
    for delay in (0, 1, 8, 32):
        t = base[0]
        for _ in range(delay):
            t = (parse(I), t)
        assert head((t,), delay, (0,)) == base
        sizes = [size(head((t,), delay + 6 * n, (0,))) for n in range(6)]
        assert all(a < b for a, b in zip(sizes, sizes[1:]))
    # Dropping head growth would make the stop assertion false.
    omega = parse("(λx.x x) (λx.x x)")
    assert all(head(omega, i) == omega for i in range(50))
    print("delayed installation and recurrent head controls passed")


def old_routes(tree, pos=()):
    # Every child can be the one carrying the old input. Build the
    # required choice of front counts on the selected path only.
    yield pos
    for i, child in enumerate(tree, 1):
        yield from old_routes(child, pos + (i,))


def witness(tree, pos):
    if not pos:
        return [0]
    return [pos[0]] + witness(tree[pos[0] - 1], pos[1:])


def check_waves():
    tree = ()
    for n in range(8):
        paths = list(old_routes(tree))
        assert len(paths) == len(set(paths)) == 3**n
        for pos in paths:
            t, out = tree, []
            for cut in witness(tree, pos):
                assert 0 <= cut <= len(t)
                if cut:
                    t = t[cut - 1]
                    out.append(cut)
            assert tuple(out) == pos
        def wave(t):
            return ((),) + tuple(wave(u) for u in t) + ((),)
        tree = wave(tree)
    print("old route can reach all", len(paths), "positions at wave", n)


if __name__ == "__main__":
    rows()
    delayed()
    check_waves()
