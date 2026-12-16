"""Free argument tests at a projection and after editing a nested call."""
from collections import Counter
import json
from pathlib import Path
import runpy

root = Path(__file__).resolve().parents[2]
lib = runpy.run_path(str(root / "experiments/printed-answers/trace.py"))
app, lam, one, need, redex, walk, I, K, omega, encode, bind = (
    lib[k] for k in ("app", "lam", "one", "need", "redex", "walk", "I", "K",
                     "omega", "encode", "bind"))
counts = Counter()
snd = lam(2, 0)


def fire(t, pos):
    counts["steps"] += 1
    return one(t, pos)


def reach(t, target):
    # Outermost first, leaving identical subexpressions and Ω alone.
    def choose(u, v, p):
        if u == v or u == omega:
            return None
        if redex(u):
            return p
        if isinstance(u, tuple):
            for i, w in enumerate(u):
                same_kind = isinstance(v, tuple) and len(v) == len(u)
                step = choose(w, v[i] if same_kind else None, p + (i,))
                if step is not None:
                    return step
        return None

    for _ in range(240):
        if t == target:
            return
        pos = choose(t, target, ())
        need(pos is not None, "blocked before requested shape")
        t = fire(t, pos)
    raise AssertionError("trace limit")


def pair(x, y):
    return bind(("s",), app("s", x, y))


def test_observation():
    w = encode(bind(("d", "w"), app(omega, "w", app("d", "d", "w"))))
    y = bind(("v",), app(w, w, app("v", K)))
    x = encode(bind(("a",), pair("a", y)))
    slot = app("v", K)
    call = app("x", app("a", I), snd, pair(slot, "a"))
    field = bind(("v",), app(omega, slot, call))
    f = encode(bind(("x", "a"), pair("a", field)))
    target = encode(bind(("a",), pair("a", bind(
        ("v",), app(omega, slot, app(w, w, slot))))))
    reach(x, target)
    reach(app(f, x), target)
    reach(app(x, 0, snd), encode(y))
    counts["observation paths"] += 3
    term = "z"
    b = "b"
    for n in range(1, 10):
        term = app(f, term)
        prev, b = b, app(b, I)
        leaf = app("z", b, snd, pair(slot, prev))
        for _ in range(n):
            leaf = app(omega, slot, leaf)
        env = ("b", "z")
        reach(encode(app(term, "b", snd), env),
              encode(bind(("v",), leaf), env))
        counts["open iterates"] += 1


def code(t):
    def guard(u, n=0):
        if isinstance(u, int):
            return u
        if len(u) == 1:
            return (guard(u[0], n+1),)
        return app(n, guard(u[0], n), guard(u[1], n))

    q = (guard(t),)
    need(not any(redex(s) for _, s in walk(q)), "code not normal")
    return q


def bare(program, label):
    q, ell = code(program), lam(6, app(4, I))
    half = bind(("c",), app("c", ell, q, label, app("c", "c")))
    return app(half, half)


def to_operator(t, path, program):
    # The exact eight head steps at U, then supply I to the operator code.
    for _ in range(8):
        q, pos = t, ()
        for i in path:
            q = q[i]
        while not redex(q):
            need(isinstance(q, tuple) and len(q) == 2, "bad spine")
            q, pos = q[0], pos + (0,)
        t = fire(t, path + pos)
    t = fire(t, path + (0,))

    def restore(term, p, u):
        if isinstance(u, int):
            return term
        if len(u) == 1:
            return restore(term, p + (0,), u[0])
        term = fire(term, p + (0,))
        term = restore(term, p + (0,), u[0])
        return restore(term, p + (1,), u[1])

    return restore(t, path + (0,), program)

def test_nesting(d, tag, r):
    f = lam(2, app(1, 0))

    def label(arg):
        return bind(("k",), app("k", d, tag, *([arg] * r)))

    def wrapper(arg):
        return app(omega, bare(f, label(arg)))

    program = encode(bind(("w",), wrapper("w")))
    seed = bare(program, "b")
    start = encode(seed, ("b",))
    marked = encode(wrapper(seed), ("b",))
    t = to_operator(start, (), program)
    need(t == app(program, start), "failed to reconstruct R")
    need(fire(t, ()) == marked, "wrong inert term")
    # S is open in b. Locate all 2r copies by the rigid call shape and its code.
    holes = [(path, m) for path, m in walk(marked) if redex(m) and m[0] == m[1]
             and len(m[0][0]) == 2 and m[0][0][1] == app(0, 0)
             and m[0][0][0][0][1] == code(program)]
    need(len(holes) == 2*r, "seed multiplicity")
    t = marked
    for p, _ in holes:
        t = fire(to_operator(t, p, program), p)
    need(t == encode(wrapper(wrapper(seed)), ("b",)), "nested label")
    need(free_count(t) > 0 and free_count(app(omega, I)) == 0, "edit control")
    counts["labels restored"] += 2*r
    counts["nested calls"] += 1


def free_count(t, n=0):
    if isinstance(t, int):
        return int(t == n)
    return sum(free_count(u, n + (len(t) == 1)) for u in t)


if __name__ == "__main__":
    test_observation()
    for copies, rigid, tag in [(1, K, I), (2, I, K), (3, I, snd)]:
        test_nesting(rigid, tag, copies)
    print(json.dumps(counts, sort_keys=True, indent=2))
