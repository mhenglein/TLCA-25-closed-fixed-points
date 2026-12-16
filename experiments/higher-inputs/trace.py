"""Ordinary β traces of the higher-order tests. No conversion oracle."""
from pathlib import Path
import json
import runpy

root = Path(__file__).resolve().parents[2]
lib = runpy.run_path(str(root / "experiments/argument-shift/trace.py"))
app, lam, I, K, O, encode, bind, reach, counts = (
    lib[k] for k in ("app", "lam", "I", "K", "omega", "encode", "bind",
                     "reach", "counts"))


def iterate(g, t, n):
    for _ in range(n):
        t = g(t)
    return t


def power(f, z, n):
    return iterate(lambda u: app(f, u), z, n)


def omission():
    f, a, k, u, z, p, g = "f", "a", "k", "u", "z", "p", "g"
    nxt = bind((u,), app(f, app(a, u)))
    first = app(O, app(f, a))
    op = encode(bind(("x", f, a), app(first, app("x", nxt, a))))

    def family(r):
        return bind((f, a), app(r, f, bind((k,), app(f, app(k, a))),
                                bind((k,), app(p, app(k, f, a)))))

    # A literal program using only the supplied entries.
    h, b, v = "h", "b", "v"
    w = bind((u,), app(h, bind((v,), app(v, u))))
    e = bind((k,), app(h, bind((v,), app(v, app(k, v)))))
    c = bind((k,), app(b, bind((f, a), app(k, nxt, a))))
    step = bind((f, h, b), app(O, app(h, I), app(z, w, e, c)))
    target = bind((f, a), app(first, app(z, nxt, bind((k,), app(f, app(a, app(k, a)))),
                                           bind((k,), app(p, app(k, nxt, a))))))
    for term in (app(op, family(z)), family(step)):
        reach(encode(term, (p, z)), encode(target, (p, z)))
        counts["open factorization paths"] += 1

    probe = bind((f, a), app(O, f, bind((k,), app(f, app(k, a))), bind((k,), O)))
    obs = app(K, g)
    t = app(O, bind(("r",), g), bind((k,), g), bind((k,), O))
    reach(encode(app(op, probe, obs, a), (a, g)), encode(app(O, g, t), (a, g)))
    counts["closed probe paths"] += 1
    for n in range(1, 7):
        last = app(z, bind(("r",), g), a)
        out = iterate(lambda m: app(O, g, m), last, n)
        reach(encode(app(power(op, z, n), obs, a), (a, g, z)),
              encode(out, (a, g, z)))
        counts["omission examples"] += 1


def identity():
    op = encode(bind(("x", "f", "a"),
                     app(O, app("f", lam(1, I), "a"),
                         app("x", I, app("x", I, "a")))))

    def model(n, t):
        if n == 0:
            return app("z", I, t)
        return app(O, I, model(n-1, model(n-1, t)))

    for n in range(1, 5):
        term = app(power(op, "z", n), I, "a")
        reach(encode(term, ("a", "z")), encode(model(n, "a"), ("a", "z")))
        counts["identity examples"] += 1


def orbit():
    def q(t):
        return bind(("k",), app("k", t))

    f, a = "f", "a"
    sigma = bind(("u",), app(f, app(f, "u")))
    move = app("x", q(sigma), a, app(f, lam(1, I), a))
    op = encode(bind(("x", "q", a), app("q", bind((f, "s"), app(O, move)))))
    w = lam(1, app(O, app(0, 0)))
    seed = app(w, w)

    def solution(t):
        return encode(bind(("q", a), app("q", bind((f, "s"), t))))

    goal = solution(app(O, seed))
    for t in (solution(seed), app(op, solution(seed))):
        reach(t, goal)
        counts["fixedness paths"] += 1

    lengths = []
    for n in range(1, 7):
        term = app(power(op, lam(2, I), n), q(f), a)
        length = 2**(n-1)
        last = app(power(f, lam(1, I), length), a)
        out = bind(("s",), power(O, last, n))
        reach(encode(term, (f, a)), encode(out, (f, a)))
        lengths.append(length)
        last = app("z", q(I), a, I)
        term = app(power(op, "z", n), q(I), a)
        out = bind(("s",), power(O, last, n))
        reach(encode(term, ("z", a)), encode(out, ("z", a)))
        counts["free terminal paths"] += 1
    counts["orbit prefix lengths"] = lengths


if __name__ == "__main__":
    omission()
    identity()
    orbit()
    print(json.dumps(counts, indent=2, sort_keys=True))
