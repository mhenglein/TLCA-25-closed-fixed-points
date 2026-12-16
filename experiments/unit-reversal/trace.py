"""Literal β steps, complete developments and finite gap measurements."""
from pathlib import Path
import json
import runpy

root = Path(__file__).resolve().parents[2]
lib = runpy.run_path(str(root / "experiments/argument-shift/trace.py"))
app, lam, one, need, redex, walk, I, A, encode, bind, reach, counts = (
    lib[k] for k in ("app", "lam", "one", "need", "redex", "walk",
                     "I", "omega", "encode", "bind", "reach", "counts"))
D = lam(2, app(A, app(1, 1, app(A, 0))))
R = app(D, D)
E = lam(1, app(A, app(R, app(A, 0))))


def step(t, pos):
    counts["separate contractions"] += 1
    return one(t, pos)


def develop(t):
    # Contract exactly the old redexes, children first.
    old = [p for p, s in walk(t) if redex(s)]
    for p in reversed(old):
        t = step(t, p)
    return t


def gaps(t, size):
    out = []
    while len(out) < size:
        g = 0
        while t[0] != R:
            if t[0] == A:
                t = t[1]
                g += 1
            else:
                t = step(t, ())
        out.append(g)
        t = t[1]
    return out


def late_pairs():
    j = lam(2, app(0, 0, app(0, 0, app(1, 1, 0))))
    x = app(j, j, D)
    pending = app(lam(1, app(0, 0, app(0, 0, app(j, j, 0)))), D)
    reach(x, app(R, app(R, x)))
    need(develop(x) == pending, "first development")
    need(develop(pending) == app(R, app(R, pending)), "second development")
    t = x
    samples = {}
    for n in range(1, 10):
        t = develop(t)
        found = gaps(t, 2*(n-1))[1::2]
        need(found == [2*(n-1-k) for k in range(1, n)], "late pairs")
        samples[n] = found
    counts["late pair internal gaps"] = samples


def early_pairs():
    def half(u, v):
        return lam(1, app(u, app(v, app(0, 0))))

    terms = [app(h, h) for h in (half(R, R), half(E, R), half(R, E))]
    need(step(R, ()) == E, "single row")
    for n in range(1, 8):
        terms = list(map(develop, terms))
        a, b, c = [gaps(t, 2*n) for t in terms]
        need(a == [n]+[2*n]*(2*n-1), "on time")
        need(b == [n+1]+[2*n+1]*(2*n-1), "odd openings")
        need(c == [n]+[2*n+1]*(2*n-1), "even openings")
        counts["matching prefixes"] += 1


def reading():
    w = encode(bind(("w",), app(bind(("x",), app("b", app(R, "x"))),
                                 app("w", "w"))), ("b",))
    v = encode(bind(("w",), app("b", app(R, app("w", "w")))), ("b",))
    initial = app((app(w, w),), I)
    edited = app((app(w, v),), I)
    need(step(initial, (0, 0, 1, 0)) == edited, "one edited half")
    b = lam(1, app(lam(1, app(I, app(R, 0))), app(0, 0)))
    c = lam(1, app(I, app(R, app(0, 0))))
    reach(initial, app(b, b))
    reach(edited, app(b, c))
    reach(app(b, b), app(R, app(b, b)))
    reach(app(b, c), app(R, app(c, c)))
    reach(app(c, c), app(R, app(c, c)))
    reach(lam(1, app(I, app(R, 0))), E)
    counts["storage paths"] += 6


def growing():
    def base(a):
        upd = bind(("z",), app(a, app("x", app(a, "z"))))
        return bind(("h", "x"), app("x", app("h", "h", upd)))

    b = encode(base(A))
    reach(app(b, b, R), app(R, app(b, b, E)))
    need(step(app(R, app(b, b, R)), (1, 1)) == app(R, app(b, b, E)),
         "R fixedness")
    t = encode(app(base("a"), base("a"), "r"), ("a", "r"))
    seen = []
    g = 0
    for _ in range(800):
        if t[0] in (0, 1):
            if t[0] == 0:
                g += 1
            else:
                seen.append(g)
                g = 0
            t = t[1]
            if len(seen) == 12:
                break
        else:
            p = ()
            u = t
            while not redex(u):
                u = u[0]
                p += (0,)
            t = step(t, p)
    need(seen == [0]+list(range(1, 22, 2)), "open ray")
    counts["gaps before successive r"] = seen


if __name__ == "__main__":
    reading()
    growing()
    late_pairs()
    early_pairs()
    print(json.dumps(counts, sort_keys=True, indent=2))
