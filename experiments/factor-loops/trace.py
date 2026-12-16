"""Two finite controls for factor loops. No decision procedure for beta."""
from collections import Counter
from itertools import product
from pathlib import Path
import json
import runpy

probe = runpy.run_path(str(Path(__file__).resolve().parents[1]
                           / "regular-separation/probe.py"))
app, lam, one, redex, walk, need, omega, bits = (
    probe[k] for k in ("app", "lam", "one", "redex", "walk", "need", "omega", "bits"))
lift, tag = (probe["old"][k] for k in ("lift", "tag"))
counts = Counter()
R = lam(3, app(2, 2, 0, 1))


def head(t, n, p=()):
    for _ in range(n):
        q = t
        for i in p:
            q = q[i]
        path = p
        while not redex(q):
            q = q[0]
            path += (0,)
        t = one(t, path)
        counts["contractions"] += 1
    return t


def unordered(x, y):
    return app(R, R, x, y)


def pair(x, y):
    return (app(0, lift(x, 1), lift(y, 1)),)


def body(labels, r, s):
    # A closed placeholder in both orientations, without classifier rules.
    return unordered(*(pair(app(omega, s, u), app(r, u)) for u in labels))


def controls():
    for x, y in product([0, 1, omega, tag(0), app(omega, tag(3)), R], repeat=2):
        t = unordered(x, y)
        need(head(t, 3) == unordered(y, x), "swap")
        # Unfold the pending body under its last binder before applying it.
        u = head(head(t, 2), 3, (0, 0))
        need(head(u, 1) == t, "pending rotation")
        counts["open_and_closed_pairs"] += 1
    for a in range(6):
        labels = [app(omega, tag(a+i)) for i in range(2)]
        g = lam(2, body(labels, 1, 0))
        w = lam(2, body(labels, app(1, 1), 0))
        curry = (app(g, app(0, 0)),)
        need(head(curry, 1, (0,)) == w, "specialized half")
        for z, r in [(g, 1), (w, app(1, 1))]:
            need(head(z, 3, (0, 0)) == lam(2, body(labels[::-1], r, 0)),
                 "inside both binders")
        for u in labels:
            x = app(w, w, u)
            opened = body(labels, app(w, w), u)
            need(head(x, 2) == opened, "solution")
            need(head(opened, 6) == opened, "second turn")
            counts["driver_openings"] += 1


def half(h):
    return lam(2, app(h, app(1, 1, 0)))


def seed(h, e):
    return app(half(h), half(h), e)


def tower(word, t):
    for h in reversed(word):
        t = app(h, t)
    return t


def probes():
    g, h = app(omega, tag(0)), app(omega, tag(1))
    for j in range(3):
        old, new = tag(j+2), tag(j+5)
        x0, x1 = seed(g, old), seed(h, new)
        for op, x in [(g, x0), (h, x1)]:
            need(head(x, 2) == app(op, x), "probe return")
        for m in range(7):
            target = tower([g]*m, x0)
            # Exact sites for guard marks, plus every possible suffix.
            sites = [p for p, z in walk(target) if z == g]
            need(len(sites) == m+2, "guard count")
            for k in range(m+1):
                suffix = tower([g]*(m-k), x0)
                need(tower([g]*k, suffix) == target, "suffix")
                for restored in product([g, h], repeat=k):
                    # Each matching h layer cancels against x1.
                    counts["marked_suffix"] += 1
                    if g not in restored:
                        y = x1
                        for depth in range(k):
                            y = head(y, 2, (1,)*depth)
                        need(y == tower(restored, x1), "surviving projection")
                        counts["projections"] += 1
                    else:
                        counts["old_guard"] += 1
            for restored in product([g, h], repeat=m+2):
                prefix, p, q = restored[:-2], restored[-2], restored[-1]
                tail = app(half(p), half(q), old)
                need(head(tail, 2) == app(p, seed(q, old)), "two halves")
                counts["unmarked_tail"] += 1
                if g in prefix or g in (p, q):
                    counts["old_guard"] += 1
                else:
                    need(seed(q, old)[1] != x1[1], "old tag retained")
                    counts["old_tag"] += 1


if __name__ == "__main__":
    controls()
    probes()
    print(json.dumps(dict(counts), sort_keys=True, indent=2))
