"""Test a simultaneous replacement after joining two distinct single-redex loops."""
from beta import app, cone, lam, parse, size, steps, subst
from collision import run
from patterns import E, visible

import reference


T_SRC = r"(\t w x y.t t w y x)"
T = parse(T_SRC)
R = r"(\a.a q (\h x y.l h y x) (a a))"
C = parse(fr"\q s r l u.s (\z.z) {T_SRC} {T_SRC} r u (l (\z.z) {R} {R})")
MODES = (parse("λh x y.h x y"), parse("λh x y.h y x"))
P = [(((((0, C), s), (0, 0)),),) * 2 for s in MODES]
H = (T, T), (C, C)
F = (((H, 0), P[0]),)
SWAP = [(0,)*d for d in (3, 2, 1, 0)]


def expose():
    yield from [(), (0, 0)]
    yield from [(0,)*d for d in (4, 3, 2, 1, 0, 5, 4, 3, 4)]
    yield from [(1,) + (0,)*d for d in (2, 1, 0, 1)]
    for j in (0, 1):
        for d in (2, 1, 0):
            yield (1, j, 0, 0, 1, 0, 0, 0) + (0,)*d


def decode(t):
    """Perform only weak-head contractions, stopping before T T fires."""
    for _ in range(100):
        args = []
        while app(t):
            if t == (T, T):
                assert len(args) == 3
                return args[1], args[0]
            t, a = t
            args.append(a)
        assert lam(t) and args
        t = subst(t[0], args.pop())
        while args:
            t = t, args.pop()
    raise AssertionError("UNKNOWN: decoder fuel exhausted")


def replay(t, path):
    for pos in path:
        t = dict(reference.steps(t))[pos]
    return t


def check():
    common = (H, P[0]), P[1]
    for i, source in enumerate(P):
        trace = list(expose()) + SWAP*i
        assert [p for p, _ in steps(source)] == [()]
        end, marks = run(source, trace)
        assert end == common and marks == {((0,1) if i == 0 else (1,)): 1}
    print("one-redex collision replayed in 21 and 25 steps, distinct positions")

    # Fresh variables have different indices. Closing binders allow a second
    # implementation to check every contraction, including under T's lambdas.
    pair = ((((H, 1), 0),),)
    c = cone(pair, limit=300, nodes=2*size(pair))
    for t in c.parents:
        assert set(decode(t[0][0])) == {0, 1}
        assert list(steps(t)) == list(reference.steps(t))
    print("head decoder cross-checked on", len(c.parents), "open-pair reducts")

    b = ((((H, ((1,1), 0)), P[0]),),)
    xs = []
    for n in (1, 2):
        tag = parse("λ" + "a " * n + "t.t")
        x = (b, b), (E, tag)
        assert replay(x, [(0,), ()]) == replay((F, x), [()])
        assert replay(((H, P[0]), x), SWAP) == replay((F, x), [()])
        for u in cone(x, limit=32, nodes=2*size(x)).parents:
            assert set(visible(u)) == {tag}
        xs.append(x)
    for x, y in [(xs[0], xs[0]), tuple(xs)]:
        z = (H, x), y
        assert decode(z) == (x, y)
        assert decode(replay((F, z), [()])) == (z, P[0])
    print("two fixed substitutions, equal and distinct mixtures checked")


if __name__ == "__main__":
    check()
