"""Finite path and graph controls for route-c-closed-cuts.md."""
from itertools import product

import beta
import reference
from common_cuts import bind
from feedback_rows import apply, contract

I = beta.parse("λx.x")
OMEGA = beta.parse("(λx.x x)(λx.x x)")
M = beta.parse("λx y.x")
PROBE = OMEGA, M
ZERO = OMEGA, (I, I)


def marked(t, depth=0):
    if isinstance(t, int):
        return {t-depth} if t >= depth else set()
    return set().union(*(marked(s, depth+beta.lam(t)) for s in t))


def nodes(t):
    yield t
    if isinstance(t, tuple):
        for s in t:
            yield from nodes(s)


def replay(engine, symbolic, path):
    # The symbolic term is under three additional binders for p, x and y.
    t = symbolic
    for bit in path:
        if isinstance(t, int):
            return symbolic  # internal step at a supplied zero
        t = t[bit]
    if isinstance(t, int):
        return symbolic
    assert beta.app(t) and beta.lam(t[0])
    return contract(engine, bind(symbolic, 3), (0, 0, 0)+path)[0][0][0]


def check_paths():
    # Keep one local binder. A closure is duplicated, then both probes erased.
    skeleton = beta.parse("λp x y a.(λu.p (u a) (u p)) (λv.(λw.v) (x y))")
    initial = apply(skeleton, ZERO, PROBE, PROBE)
    for _ in range(3):
        initial = next(beta.steps(initial))[1]
    symbolic = skeleton[0][0][0]
    seen, todo = set(), [(initial, symbolic)]
    moves = clean = 0
    while todo:
        t, s = todo.pop()
        if (t, s) in seen:
            continue
        seen.add((t, s))
        assert len(seen) < 5000
        if M not in nodes(t):
            assert not (marked(s) & {0, 1})
            clean += 1
        paths = list(beta.steps(t))
        assert paths == list(reference.steps(t))
        for path, target in paths:
            u = replay(beta.steps, s, path)
            assert u == replay(reference.steps, s, path)
            moves += 1
            todo.append((target, u))
    assert clean > 0 and moves > clean
    # A projection in place of the zero can erase a live leaf.
    for engine in beta.steps, reference.steps:
        t = apply(M, I, PROBE)
        t = contract(engine, t, (0,))
        assert contract(engine, t) == I
        t = apply(beta.parse("λx y.y"), I, PROBE)
        t = contract(engine, t, (0,))
        assert contract(engine, t) == PROBE
    print(len(seen), "states,", moves, "moves,", clean, "clean states")


def label(tag, x, y):
    return () if x == y else (tag, x, y)


def graphs():
    checks = 0
    # The diagonal class is (). Strict size of a nondefault tree falls
    # along some edge. Test every two-child graph through 3 vertices.
    entries = [(), "a", "b", label(0, "a", ()), label(0, (), "b")]
    for n in range(1, 4):
        for wiring in product(range(n), repeat=2*n):
            for values in product(entries, repeat=n):
                out = tuple(label(0, values[wiring[2*i]], values[wiring[2*i+1]])
                            for i in range(n))
                assert (values == out) == (values == ((),)*n)
                checks += 1
    # Simulate the first-hit instruction at every tested depth.
    for depth in range(1, 33):
        x = "outside"
        for _ in range(depth):
            x = label(0, x, ())
            assert x
        assert len({label(tag, x, ()) for tag in range(16)}) == 16
    print(checks, "finite assignments, first hits 1..32 and 16 root tags")


if __name__ == "__main__":
    check_paths()
    graphs()
