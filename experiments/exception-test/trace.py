"""Exact finite checks of the four uses and the two protected positions."""
from itertools import product
import json
from pathlib import Path
import runpy

root = Path(__file__).resolve().parents[2]
g = runpy.run_path(str(root / "experiments/guarded-arguments/trace.py"))
app, I, omega, free, lift, one, need = (
    g[k] for k in ("app", "I", "omega", "free", "lift", "one", "need"))
f, h, label = g["f0"], g["g0"], g["label"]
slot = (0, 0, 1, 1)  # From a literal J to the argument of its first wrapper.


def get(t, path):
    for i in path:
        t = t[i]
    return t


def check():
    total = 0

    def run(t, path):
        nonlocal total
        total += 1
        return one(t, path)

    def head(t, path, count):
        for _ in range(count):
            a, p = get(t, path), path
            while not g["redex"](a):
                need(isinstance(a, tuple) and len(a) == 2, "head unavailable")
                p, a = p + (0,), a[0]
            t = run(t, p)
        return t

    def half(l, r):
        # 1 is the free z, 0 is a. An intervention delays one occurrence via z.
        return (label(app(app(1, 0) if l else 0, app(1, 0) if r else 0)),)

    a = half(0, 0)
    bare = app(a, a)
    need(not free(bare) and run(bare, ()) == label(bare), "bare recursion")
    stops = [0] * 5
    for mask in product((0, 1), repeat=4):
        t = app(half(*mask[:2]), half(*mask[2:]))
        v = run(app((t,), I), ())
        for k, bit in enumerate(mask):
            if bit:
                v = run(v, (k // 2, 0) + slot + (k % 2,))
        need(v == bare, "all specializations hit the pending pair")
        depth = 0
        while depth < 4 and g["redex"](get(t, slot * depth)):
            t = run(t, slot * depth)
            depth += 1
        stops[depth] += 1
        current = get(t, slot * depth)
        if depth == 4:
            need(not any(mask) and current == bare, "fourth activation")
        else:
            u = current
            while isinstance(u, tuple) and len(u) == 2:
                u = u[0]
            need(u == depth, "free z on the left spine")
        if mask == (0, 0, 0, 1):
            b = half(0, 1)
            target = app(0, b, app(0, app(0, b)))
            need(t == label(label(label(target))), "third layer is sharp")
    need(stops == [0, 8, 6, 1, 1], "mask counts")

    # With the four identity parameters both literal ends are simple.
    # Expose a second slot in the literal list in either order, at level zero.
    n = app(I, I)
    m = app(I, n)

    def extra(x, y):
        xx, yy = lift(x, 1), lift(y, 1)
        return (app(f, I, app(0, yy),
                    app(f, n, app(0, xx), app(h, n), app(h, I))),)

    example = 0
    exposed = head(label(example), (0,), 8)
    need(exposed == extra(example, n), "first end at front")
    # For the second end, expand the final tail instead.
    other = head(label(example), (0, 1), 6)
    need(other == extra(m, example), "second end in tail")
    # A two-slot recursion under the first fresh wrapper. This checks
    # the substitution of the extra slot, not any infinitary list rule.
    tagged = 0
    for q in (I, omega, app(omega, I)):
        def term(v):
            return extra(v, app(omega, g["pair"](v, q)))

        w = (term(app(0, 0)),)
        need(run(app(w, w), ()) == term(app(w, w)), "same recursive argument")
        tagged += 1
    # Test why a pair is required in the parameter. A constant can discard
    # the open name in its argument when applied to an erasing combinator.
    u = (app(0, I, 1),)
    need(free(u) == {0}, "free before application")
    need(head(app(u, g["K"]), (), 3) == I and
         free(g["pair"](u, g["K"])) == {0}, "erasing label")
    return dict(masks=sum(stops), layers=stops, insertions=2,
                recursive_returns=tagged, erasure=1, contractions=total)


if __name__ == "__main__":
    result = check()
    print(json.dumps(result, sort_keys=True))
    out = root / "results/exception-test/trace.json"
    need(result == json.loads(out.read_text()), "stored result differs")
