"""Test the charge calculation and literal examples, using Python 3.12."""
from collections import Counter
from pathlib import Path
import json
import runpy
import sys

base = Path(__file__).resolve().parents[2]


def lean():
    # Adapt just the parallel cost statements from WeakHead to a new clause.
    source = (base / "formal/FrontierResearch/WeakHead.lean").read_text()

    def part(a, b):
        return source[source.index(a):source.index(b)].replace("Cost", "Charge")

    return ("""import FrontierResearch.WeakHead
namespace FrontierResearch.Test
open T WeakHead
variable {A B : Type} {m n p q : T A} {i j : Nat}
class Rule where
  edit : {A : Type} → T A → T A → Prop
  rn : ∀ {A B : Type} {m n : T A}, edit m n → ∀ f : A → B, edit (ren f m) (ren f n)
  change : ∀ {A B : Type} {m n : T A}, edit m n →
    ∀ s t : A → T B, edit (sub s m) (sub t n)
  closed : ∀ {A : Type} {m n : T A}, edit m n → ∀ w : A → Nat, mass w n = 0
""" + part("inductive Cost", "theorem Cost.erase").replace(
        "inductive Charge :", "inductive Charge [Rule] :") +
        """  | edit {A : Type} {m n : T A} : Rule.edit m n → Charge m n 1
variable [Rule]
""" + part("theorem Cost.rename", "theorem Cost.subst") +
        """  | edit h => exact .edit (Rule.rn h f)
""" + part("theorem Cost.subst", "theorem Cost.contract") +
        """  | edit h =>
    rw [Rule.closed h w, Nat.add_zero]
    exact .edit (Rule.change h s t)
""" + part("theorem Cost.contract", "/-- A single weak head") +
        """#check Charge.contract
#print axioms Charge.contract
end FrontierResearch.Test
""")


if __name__ == "__main__" and sys.argv[1:] == ["--stdin"]:
    print(lean())
    raise SystemExit


trace = runpy.run_path(str(base / "experiments/regular-separation/probe.py"))
(I, J, K, omega, app, lam, need, redex, code, one) = (
    trace[k] for k in ("I", "J", "K", "omega", "app", "lam", "need", "redex", "code", "one"))
lift = trace["old"]["lift"]
counts = Counter()


def at(t, path):
    for k in path:
        t = t[k]
    return t


def put(t, path, new):
    if not path:
        return new
    i = path[0]
    return t[:i] + (put(t[i], path[1:], new),) + t[i+1:]


def run(t, n, p=()):
    for _ in range(n):
        q, u = p, at(t, p)
        while not redex(u):
            need(isinstance(u, tuple) and len(u) == 2, "head stopped")
            q, u = q+(0,), u[0]
        t = one(t, q)
        counts["beta"] += 1
    return t


R, Q = lam(2, app(0, J, 1)), code(I)
inside = (0,)*6+(1,)
seed = inside+(0,)*7


def call(z, t):
    return app(z, t, I, I, I, I, R, Q)


def half(local):
    return lam(7, app(0, call(app(6, 6), local)))


def v(t):
    return half(lift(t, 7))


def pack(t):
    return lam(6, app(0, lift(t, 6)))


def mixed():
    # I as operator. Change a nested seed before editing the outer one.
    values = (I, omega, app(v(I), v(K)), app(0, I))
    for t in values:
        u = call(app(v(t), v(t)), t)
        for s in values:
            raw = app(v(s), v(t))
            first = run(raw, 1)
            need(first == pack(call(app(v(t), v(t)), s)), "one unfolding")
            need(run(first, 6, inside) == pack(run(u, 6)), "mixed reduction")
            counts["mixed"] += 1
        changed = put(app(v(app(v(I), v(K))), v(t)),
                      (0,)+(0,)*7+(1,)+(0,)*6+(1,), pack(K))
        need(changed == app(v(pack(K)), v(t)), "nested change")
        counts["nested"] += 1

    # Scope stress. Labels may use v, any ignored binder, h or an
    # external variable. Edit the residual seed to P(K) and replay
    # the local cut equation, leaving output P(K) for F = I.
    for s in range(8):
        for t in range(8):
            raw = app(half(s), half(t))
            out = run(raw, 1)
            need(at(out, seed) == app(lift(half(t), 6), lift(half(t), 6)),
                 "whole second half")
            after = put(out, seed, pack(K))
            need(run(after, 10, inside) == pack(K), "cut")
            counts["local"] += 1


def machinery():
    # c, E, s, d, r are parameters in that order.
    c, e, s, d, r = range(5)
    a = lam(5, app(4, 2, app(5, app(6, 2)),
                   app(4, app(7, 2), 1, app(3, app(7, 2)), 0)))
    b = lam(3, app(2, app(5, 0), app(3, app(4, app(6, 0))),
                   app(1, app(5, 0)), app(1, 0)))
    w = lam(2, app(0, app(1, 1, 0)))
    theta = app(w, w)
    l_open = app(theta, lam(1, app(lift(a, 2), 0, 1)))
    g = app(theta, lam(1, app(lift(b, 1), l_open, 0)))
    l = app(theta, lam(1, app(lift(a, 1), 0, lift(g, 1))))

    def stage(i, value, tail):
        return app(l, i, app(c, value), tail)

    def item(value):
        return stage(app(s, r), value, app(g, app(s, r)))

    for value in (app(v(I), v(K)), omega, app(0, 1)):
        tail = app(g, r)
        source = stage(r, value, tail)
        target = stage(r, app(e, r), app(item(value), tail))
        need(run(source, 8) == target, "front")
        pending = run(source, 7)
        need(redex(pending) and pending[1] == tail, "pending")
        open_body = app(lift(l, 1), r+1, app(c+1, app(e+1, r+1)),
                        app(lift(item(value), 1), 0))
        need(pending[0][0] == open_body, "binder body")
        need(run(tail, 6) == app(item(app(e, app(d, r))), tail), "terminal")
        counts["blocks"] += 1


if __name__ == "__main__":
    mixed()
    machinery()
    print(json.dumps(dict(counts), indent=2, sort_keys=True))
