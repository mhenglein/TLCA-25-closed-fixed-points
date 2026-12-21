"""Small attacks on bounded box projection and on the finite budget loop."""
from functools import lru_cache
from itertools import product
from random import Random

from adjacent import development
from beta import app, cone, lam, parse, steps
from check import terms


# The sole free variable k boxes an argument. Ordinary de Bruijn
# substitution renumbers it when passing into or out of binders.
def erase(t, depth=0):
    if app(t):
        if t[0] == depth:
            return erase(t[1], depth)
        return tuple(erase(u, depth) for u in t)
    if lam(t):
        return (erase(t[0], depth+1),)
    assert t < depth
    return t


def decorate(t, depth=0, repeats=1):
    if isinstance(t, int):
        items = [t]
    else:
        items = product(*(decorate(a, depth+lam(t), repeats) for a in t))
    for u in items:
        yield u
        for _ in range(repeats):
            u = (depth, u)
            yield u


def bounded(t, limit):
    for n in range(limit+1):
        if next(steps(t), None) is None:
            return n, erase(t)
        if n < limit:
            t = development(t)
    return None


@lru_cache(None)
def images(t, limit):
    return {v for u in decorate(t) if (v := bounded(u, limit)) is not None}


@lru_cache(None)
def reductions(t):
    c = cone(t, limit=2000, nodes=100)
    assert c.complete
    return set(c.parents)


def projection():
    checks = larger = repeats = 0
    for n in range(1, 10):
        for source in terms(n, 0):
            imgs = images(source, 3)
            if n <= 6:
                for u in decorate(source, repeats=2):
                    value = bounded(u, 3)
                    assert value is None or value in imgs
                    repeats += 1
            for target in reductions(source) - {source}:
                for limit, y in imgs:
                    witnesses = [z for steps_needed, z in images(target, limit)
                                 if steps_needed <= limit and z in reductions(y)]
                    assert witnesses, (source, target, limit, y)
                    larger += target not in reductions(y)
                    checks += 1
    print(checks, "box projections,", larger, "need to advance the target,",
          repeats, "repeat-box checks")
    assert larger > 0


def terminal():
    # Use the actual normal D, leaving q unsupplied. Count recursive
    # contractions separately from supplying a waiting q. Guard r sites
    # independently in each half, including the bare tag occurrence.
    j = "(λu v.u v)"
    i = "(λu.u)"
    c = "(λu v w.u w (v w))"
    k = "(λu v.u)"
    def half(bits):
        a, b, d = ["(z r)" if bit else "r" for bit in bits]
        return f"(λr q.q {j} {i} {i} {i} (q {j} {c} {k} {i} {a} ({b} {d} q)))"
    counts = [0]*5
    for bits in product((0, 1), repeat=6):
        u = parse(f"λz.{half(bits[:3])} {half(bits[3:])}")[0]
        opened = 0
        for _ in range(6):
            edge = next(steps(u), None)
            if edge is None:
                break
            pos, v = edge
            redex = u
            for ix in pos:
                redex = redex[ix]
            # Supplying the waiting q uses a variable operand.
            opened += lam(redex[1]) or app(redex[1])
            u = v
        result = opened if next(steps(u), None) is None else None
        expected = next((n for n, bit in enumerate(
            (bits[1], bits[2] or bits[4], bits[5]), 1) if bit), None)
        assert result == expected, (bits, expected, result)
        counts[expected or 4] += 1
    print("waiting D D, 1/2/3 opens or unfinished at six:", counts[1:])


def closure():
    # Each layer can reveal further work as its input changes.
    # The cap is hidden from the stopping predicate.
    rng = Random(25)
    iterations = premature = 0
    for _ in range(400):
        cap = [rng.randrange(2, 60) for _ in range(10)]
        prices = [rng.randrange(1, 200) for _ in range(800)]
        b = 1
        while True:
            width = 0
            for j in cap:
                width += min(b, j, 2 + width)
            assert width <= sum(cap)
            if max(prices[:width]) <= b:
                break
            if b > 1:
                premature += 1
            b = max(prices[:width])
        assert b <= 199
        iterations = max(iterations, b)
    assert premature > 0
    print("400 finite budget controls, largest parameter", iterations,
          "extra increases after first update", premature)


if __name__ == "__main__":
    terminal()
    closure()
    projection()
