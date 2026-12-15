"""Closed and open checks for the packet comparison in substitution-kernels."""
import json
from pathlib import Path
import runpy

root = Path(__file__).resolve().parents[2]
base = runpy.run_path(str(root / "experiments/regular-separation/probe.py"))
app, lam, I, K, O, one, need, walk, redex = (base[k] for k in (
    "app", "lam", "I", "K", "omega", "one", "need", "walk", "redex"))
lift = base["old"]["lift"]
R = lam(2, app(0, 1))


def box(u):
    return (app(0, lift(u, 1)),)


def packet(q, a, b, c):
    def v(t):
        return lam(3, app(0, app(2, 2, lift(t, 3), R, q)))
    return app(v(a), v(b), c)


def occ(t, d=0):
    if isinstance(t, int):
        return int(t == d)
    return sum(occ(u, d + (len(t) == 1)) for u in t)


def discards(t, d=0):
    if isinstance(t, int):
        return
    if redex(t) and t[1] == d and occ(t[0][0]) == 0:
        yield ()
    for i, u in enumerate(t):
        for p in discards(u, d + (len(t) == 1)):
            yield (i,) + p


def dispose(t, last):
    cost = 0
    while paths := list(discards(t)):
        t = one(t, paths[-1] if last else paths[0])
        cost += 1
    return t, cost


def read(t, value, d=0):
    if t == packet(I, d, d, d):
        return box(value)
    need(t != d, "stray label")
    if isinstance(t, int):
        return t
    return tuple(read(u, value, d + (len(t) == 1)) for u in t)


def norm_box(t, target, limit=80):
    # Stop on the chosen spelling, including when the value is Ω.
    for n in range(limit):
        if t == target:
            return n
        for p, sub in walk(t):
            if redex(sub):
                t = one(t, p)
                break
        else:
            raise AssertionError("unexpected endpoint")
    raise AssertionError("UNKNOWN at comparison cap")


def layers(depth):
    source = packet(I, 0, 0, 0)
    seen = front = {source}
    edges = removed = charges = largest = 0
    clean = set()
    for level in range(depth + 1):
        nxt = set()
        for t in front:
            stage, cost = dispose(t, False)
            need((stage, cost) == dispose(t, True), "order of discards")
            largest = max(cost, largest)
            removed += cost
            need(occ(stage) == 3, "free-label count")
            clean.add(stage)
            for value in (I, K, O):
                charges += norm_box(read(stage, value), box(value))
            if level < depth:
                for p, u in walk(t):
                    if redex(u):
                        nxt.add(one(t, p))
                        edges += 1
        front = nxt - seen
        seen = seen | nxt
    return clean, dict(states=len(seen), edges=edges, clean=len(clean),
                       discarded=removed, largest=largest, charges=charges)


def expand(t, prefix=()):
    return one(one(t, prefix + (0,)), prefix)


def inner_path():
    # box(M(a,b,c) R Q) to the enclosed M
    return (0, 1, 0, 0)


def check():
    levels, evidence = layers(9)
    # The middle label ranges over readings of the cleaned states.
    # Supply equivalent but differently reducible outer copies.
    values = [I, K, O]
    probes = comparisons = 0
    loc = inner_path()
    for value in values:
        for t in levels:
            # The middle copy has an independent history. Also use a
            # different outer key with a reducible closed program.
            u = read(t, value)
            q = app(I, I)
            target = box(value)
            a, c = app(I, target), app(K, target, K)
            mixed = packet(q, a, u, c)
            expected = box(app(packet(q, target, target, target), R, q))
            # Two seed steps on mixed labels discard the first and third.
            after = expand(expand(mixed), loc)
            standard = expand(expected, loc)
            # Check the shape, then reduce the three transported u copies.
            need(after == box(app(box(app(packet(q, u, u, u), R, q)), R, q)),
                 "wrong surviving label")
            positions = [p for p, sub in walk(after) if sub == u]
            need(len(positions) == 3, "wrong number of middle copies")
            for p in positions:
                current = u
                while current != target:
                    r = next(addr for addr, v in walk(current) if redex(v))
                    after = one(after, p + r)
                    current = one(current, r)
                    comparisons += 1
            need(after == standard, "outer readings disagree")
            probes += 1
    return dict(depth=9, inner=evidence, outer=probes, transported=comparisons)


if __name__ == "__main__":
    got = check()
    need(got == json.loads((root / "results/substitution-kernels/trace.json").read_text()),
         "output changed")
    print("PASS", got)
