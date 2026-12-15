"""Replay the changing-arguments construction with two substitution checkers."""
from itertools import product
import json
from pathlib import Path
import runpy

root = Path(__file__).resolve().parents[2]
engine = runpy.run_path(str(root / "experiments/open-speed/trace.py"))
app, lam, I, K, O, check, one, redex, walk, step, fresh, erase, develop = (
    engine[k] for k in ("app", "lam", "I", "K", "O", "check", "one", "redex",
                        "walk", "step", "fresh", "erase", "develop"))
bits = K, lam(2, 0)
D = lam(6, app(4, I))


def code(f):
    def shield(t, d):
        if isinstance(t, int):
            check(t < d, "closed operator")
            return t
        if len(t) == 1:
            return app(d, (shield(t[0], d+1),))
        return app(*(shield(v, d) for v in t))
    return (shield(f, 0),)


def half(q, label):
    # q and label are closed except when building the self-referential code.
    return (app(0, D, q, label, app(0, 0)),)


def call(q, label):
    p = half(q, label)
    return app(p, p)


def headpath(t):
    p = ()
    while not redex(t):
        check(isinstance(t, tuple) and len(t) == 2, "head redex absent")
        p, t = p + (0,), t[0]
    return p


def replay(t, n):
    for _ in range(n):
        t = one(t, headpath(t))
    return t


def ignored():
    f = lam(2, app(0, app(1, I)))
    pairs = 0
    for g in (I, K, O, f):
        q = code(g)
        a = call(q, I)
        labels = I, K, O, app(O, K), a, call(q, a)
        for l, r in product(labels, repeat=2):
            src = app(half(q, l), half(q, r))
            dst = app(q, I, call(q, r))
            check(replay(src, 8) == dst, "guard")
            pairs += 1
    return pairs


def dormant():
    # Normal code q with q I ->* A A I, where A can assemble q from its own a.
    # The occurrence of a below lambda a j x v j has index 4.
    E = lam(2, I)
    slots = (0, 1), (1,)

    def arm(label):
        p = half((app(0, 4, 4, 0),), label)
        return app(1, (1,), app(1, p, p))

    A = lam(3, app(1, E, *map(arm, bits)))
    q = (app(0, A, A, 0),)
    check(not any(redex(t) for _, t in walk(q)), "normal code")
    U = tuple(call(q, a) for a in bits)

    def B(z):
        return app(E, *(app((z,), y) for y in U))

    def expose(x):
        # 8 setup steps, 2 to A A I, 3 to supply a, j, x, then clear wrappers.
        paths, t = [], x
        for _ in range(13):
            p = headpath(t)
            paths.append(p)
            t = one(t, p)
        for p in [(0, 0)] + [s + k for s in slots for k in ((0,), (1, 0))]:
            paths.append(p)
            t = one(t, p)
        check(t == B(x), "quoted copies")
        return paths

    joint = B(I)
    joins = []
    for i, x in enumerate(U):
        core = expose(x)
        tracked = slots[i]
        erased = slots[1-i] + (0, 0)
        # Keep the original mark in the tracked arm. There we reach (lambda s.I) x.
        path = (core + [tracked] + [tracked + p for p in core + [(0,), (1,)]]
                + [erased + p for p in core + [(0,), ()]])
        t = x
        for p in path:
            t = one(t, p)
        check(t == joint, "two reductions disagree")
        check(replay(t, 2) == I, "live leaf in constant example")
        joins.append(len(path))
    # Each arm holds the entire U as the argument of a discarding abstraction.
    counts, t = [], joint
    for _ in range(4):
        counts.append(sum(u in U for _, u in walk(t)))
        t = app(E, app((I,), t), app((I,), t))
    check(counts == [2, 4, 8, 16], "buried seeds")
    return {"join_lengths": joins, "syntactic_leaves": counts, "activations_after_join": 0}


def events(t, p, expect):
    """Open a binder or follow its sole argument only in the single-chain run."""
    seen, parts = [], []
    segment = 0
    for _ in range(384):
        raw = erase(t)
        if isinstance(raw, tuple) and len(raw) == 1:
            if len(seen) == expect:
                return seen, parts
            t = t.data[0]
            segment += 1
            continue
        b, path, args = t, (), []
        while isinstance(b.data, tuple) and len(b.data) == 2:
            args.append(b.data[1])
            b = b.data[0]
            path += (0,)
        if isinstance(b.data, int):
            check(len(args) == 1, "rigid spine")
            t = args[0]
            segment += 1
            continue
        mark = len(parts)
        parts.append((segment, b.rank, len(args), sorted(b.tokens)))
        if erase(b) == p and erase(args[-1]) == p:
            seen.append(mark)
            if len(seen) == expect:
                return seen, parts
        t = step(t, path[:-1], mark)
    raise RuntimeError("UNKNOWN at head limit")


def chain():
    q = code(lam(2, app(0, app(1, I))))
    labels = I, K, O, call(q, I)
    variants = []
    for tag in labels:
        seen, history = events(fresh(call(q, tag)), half(q, tag), 13)
        for j, k in enumerate(seen):
            check(history[k] == (2 if j else 0, j, 2 if j else 1, seen[:j]),
                  "ancestry or changed stack")
        variants.append((seen, history))
    check(all(u == variants[0] for u in variants), "trace depends on tag")
    # One through four contractions of the distinguished seed under any setup.
    # Exercise actual projection of all earlier steps by full developments.
    t = fresh(call(q, I))
    original, history = variants[0]
    counts = []
    for d in range(1, 5):
        t = develop(t)
        kept = [k for k, e in enumerate(history) if e[1] >= d]
        rename = {k: i for i, k in enumerate(kept)}
        result, target = events(t, half(q, I), len(original)-d)
        check([rename[k] for k in original[d:]] == result, "retained seeds")
        expect = [(j, r, w, [rename[x] for x in parents if x in rename])
                  for k, (j, r, w, parents) in enumerate(history) if k in rename]
        check(target == expect, "rank or incoming edge after projection")
        counts.append(len(target))
    return {"event_positions": original, "labels": len(labels),
            "surviving_events": counts}


def siblings():
    # X -> lambda a.a X X. Enter both children by passing a receiver.
    q = code(lam(2, app(0, 1, 1)))
    L = lam(2, I)
    two = lam(2, app(1, lam(2, app(2, L))))
    records = []
    for tag in (I, O, call(q, I)):
        seen, trace = events(fresh(app(call(q, tag), two)), half(q, tag), 3)
        initial = seen[0]
        check([trace[i][1] for i in seen] == [0, 1, 1], "siblings as chain")
        check([trace[i][3] for i in seen] == [[], [initial], [initial]], "shared parent")
        records.append(seen)
    check(records[0] == records[1] == records[2], "sibling positions")
    return records[0]


def tests():
    return {"dormant": dormant(), "mixed_pairs": ignored(),
            "chain": chain(), "sibling_positions": siblings()}


if __name__ == "__main__":
    data = tests()
    check(data == json.loads((root / "results/changing-arguments/trace.json").read_text()),
          "fixture")
    print(json.dumps(data, sort_keys=True))
