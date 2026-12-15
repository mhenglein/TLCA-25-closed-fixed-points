"""Finite controls for the head-dependence test in §22. Run with -B.

Unary tuples are binders, binary ones are applications. A length-three
tuple is a mark. The independent weak-head run stops at the first mark.
An exhausted bound on that run is explicitly inconclusive.
"""
from check import (ap, counts, fields, fst, i, ident, k, k2, normal, omega,
                   parse, snd, spine, step)
from shared_gate import active, enter, label, shared, variant, verify


def tick(t):
    return (t, None, None)


def kind(t):
    return 0 if isinstance(t, int) else len(t)


def transform(t, visit, depth=0):
    if kind(t) == 0:
        return visit(t, depth)
    if kind(t) == 3:
        return tick(transform(t[0], visit, depth))
    return tuple(transform(u, visit, depth + (len(t) == 1)) for u in t)


def lift(t, n):
    return transform(t, lambda j, depth: j+n if j >= depth else j)


def plug(t, x):
    def replace(j, depth):
        if j == depth:
            return lift(x, depth)
        return j - (j > depth)
    return transform(t, replace)


def erase(t):
    if kind(t) == 0:
        return t
    if kind(t) == 3:
        return erase(t[0])
    return tuple(map(erase, t))


def contract(t, path=()):
    # Address in the unmarked term. Ticks are transparent on this path.
    if kind(t) == 3:
        return tick(contract(t[0], path))
    if path:
        return tuple(contract(u, path[1:]) if j == path[0] else u
                     for j, u in enumerate(t))
    assert kind(t) == 2
    f, v = t
    n = 0
    while kind(f) == 3:
        f = f[0]
        n += 1
    assert kind(f) == 1
    result = plug(f[0], v)
    for _ in range(n):
        result = tick(result)
    counts["marked contractions"] += 1
    return result


def observe(t, fuel):
    # No simulation of the special contraction rule here.
    stack = []
    for _ in range(fuel):
        if kind(t) == 3:
            return "hit"
        if kind(t) == 0:
            return "head"
        if kind(t) == 1:
            if not stack:
                return "head"
            t = plug(t[0], stack.pop())
        else:
            stack.append(t[1])
            t = t[0]
    return "unknown"


def split5(t):
    args = []
    for _ in range(5):
        if kind(t) != 2:
            return None
        t, u = t
        args.append(u)
    return t, args[-1]


def clear_loop(t):
    # Direct finite predicate. No fuel test is used in the decision.
    root = split5(t)
    if root is None:
        return False
    for gen in root:
        for _ in range(5):
            if kind(gen) != 1:
                return False
            gen = gen[0]
        if split5(gen) != (4, 4):
            return False
    return True


def sites(t, depth):
    yield ()
    if depth and isinstance(t, tuple):
        for j, u in enumerate(t):
            for p in sites(u, depth-1):
                yield (j,) + p


def mark(t, path):
    if not path:
        return tick(t)
    return tuple(mark(u, path[1:]) if j == path[0] else u
                 for j, u in enumerate(t))


def tests():
    # Erasure, duplication, substitution under a binder and a marked
    # unused argument. The last example transports nested operator marks.
    for t, path, outcome in [
            (ap(i, tick(k)), (), "hit"),
            (ap(((0, 0),), tick(i)), (), "hit"),
            (ap(k, i, tick(k2)), (0,), "head"),
            (ap(((tick(1),),), i, k), (0,), "hit"),
            (ap(((1,),), tick(0), k), (0,), "hit"),
            (ap(tick(tick(k)), i, k2), (0,), "hit"),
            (ap((ap(tick(i), 0),), i), (0, 0), "hit")]:
        assert observe(t, 24) == outcome
        moved = contract(t, path)
        assert observe(moved, 24) == outcome
        counts["transport controls"] += 1
    # Dropping a mark between an application and its lambda is unsound.
    assert observe(ap(tick(i), i), 12) == "hit"
    assert observe(i, 12) == "head"
    counts["discarded mark controls"] += 1

    # One small stage, including a payload and an empty tail.
    f = parse(f"λx h.h {label(ident, 'x', fst)} {label(ident, 'x', snd)}")
    stage = enter(fields(ap(f, i))[0][0], 1)
    assert clear_loop(stage) and normal(split5(stage)[0])
    # Cover every position in the two heads, plus shallow payload sites.
    locs = set(sites(stage, 6))
    for root in ((0,)*5, (0,)*4+(1,)):
        locs.update(root+p for p in sites(split5(stage)[0], 11))
    for p in sorted(locs):
        t = mark(stage, p)
        # Compare to the first three blocks, including an extra-argument test.
        for test in (t, ap(t, k)):
            actual = observe(test, 110)
            assert actual == ("unknown" if clear_loop(t) else "hit")
        # Decorated beta step under the whole body of an abstraction.
        lifted = contract((ap(i, t),), (0,))
        assert lifted == (t,)
        counts["marked positions"] += 1
        counts["clear positions" if clear_loop(t) else "early hits"] += 1

    # An active list before opening q. Paint *all* occurrences of
    # free names by applying the substitution to their marked images.
    raw = parse(f"λr q h.{active(fst, fst)}")[0][0][0][0]
    dep = transform(raw, lambda j, d: tick(i) if j >= d else j)
    assert clear_loop(dep)
    assert observe(dep, 110) == "unknown"
    # Move the same mark to the operator of the initial identity step.
    recovered = contract(ap(tick(i), dep))
    assert erase(recovered) == erase(dep)
    assert not clear_loop(recovered) and observe(recovered, 10) == "hit"
    counts["active and protected loops"] += 2


def nested():
    """The second half is independent of the first in the outer operator."""
    side0, side1 = (shared("q", "(q d e q)", side) for side in (fst, snd))
    gate = parse(f"λd e q h.h {side0} {side1}")
    d = step(ap(variant(), i))
    om = parse(omega)
    f = parse(f"λx h.h {label(ident, 'x', fst)} {label(ident, 'x', snd)}")

    def expose(p, item):
        stages = []
        for m, reference in zip(fields(p), fields(ap(f, item))):
            actual = enter(m[0], 3)
            h, args = spine(enter(reference[0], 1))
            args[-1] = step(args[-1])
            assert actual == ap(h, *args)
            assert args[3] == (0, item)
            stages.append(actual)
            counts["nested fields"] += 1
        return stages

    for e in (d, om):
        op = enter(ap(gate, d, e), 2)
        assert normal(op) == (e == d)
        first = ap(i, d, e, i)
        second = ap(i, e, e, i)
        expose(ap(op, i), first)
        expose(first, second)
        if e == d:
            assert second == first
            expose(second, second)
        else:
            stuck = step(second)
            assert stuck == ap(om, om, i) and step(stuck) == stuck
            assert not clear_loop(om)
            counts["two-level controls"] += 1

    # Cut the SECOND use of the bound recursive parameter, not the first.
    # The malformed half still supplies two consecutive pair heads.
    for use, depth in (("first", 3), ("second", 4)):
        payload = (f"(q ({omega}) r q)" if use == "first"
                   else f"(q r ({omega}) q)")
        a, b = (shared("q", payload, side) for side in (fst, snd))
        broken = parse(f"λr q h.h {a} {b}")
        op = enter(ap(gate, d, broken), 2)
        assert not normal(op) and not normal(broken)
        start = ap(i, d, broken, i)
        again = ap(i, broken, broken, i)
        expose(ap(op, i), start)
        expose(start, again)
        if depth == 3:
            stop = ap(i, om, broken, i)
            expose(again, stop)
        else:
            penultimate = ap(i, broken, om, i)
            stop = ap(i, om, om, i)
            expose(again, penultimate)
            expose(penultimate, stop)
        stuck = step(stop)
        assert step(stuck) == stuck
        counts[f"{depth}-level controls"] += 1

    # Five nested field comparisons on the normal call itself.
    genuine = ap(i, d, d, i)
    for _ in range(5):
        expose(genuine, genuine)
    counts["five-level normal calls"] += 1


if __name__ == "__main__":
    verify()  # Same literal field and probe fixture for the changed printer.
    tests()
    nested()
    print("PASS", dict(sorted(counts.items())))
