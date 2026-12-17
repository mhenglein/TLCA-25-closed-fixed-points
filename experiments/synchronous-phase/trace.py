"""Finite checks on literal beta terms. The list uses constant stub prints."""
from functools import cache
from itertools import product
import json
from pathlib import Path
from runpy import run_path
import sys

beta = run_path(str(Path(__file__).resolve().parents[1] / "crossing-costs/trace.py"))
var, lam, app, sub, step, at, I, pair, zero = (
    beta[k] for k in "var lam app sub step at I pair zero".split())
a, d, e, f, g, r, s, t, v, x, y, z = map(var, "adefgrstvxyz")
tags = [lam("x y", x), lam("x y", y)]
om = app(beta["omega"], beta["omega"])


@cache
def dev(u):
    if u.normal:
        return u
    if u.op == "lam":
        return lam(u.x, dev(u.y))
    if u.x.op == "lam":
        return sub(dev(u.x.y), u.x.x, dev(u.y))
    return app(dev(u.x), dev(u.y))


@cache
def parallel(u):
    if u.normal:
        return frozenset([u])
    if u.op == "lam":
        return frozenset(lam(u.x, v) for v in parallel(u.y))
    assert u.op == "app"
    out = {app(a, b) for a in parallel(u.x) for b in parallel(u.y)}
    if u.x.op == "lam":
        out.update(sub(a, u.x.x, b) for a in parallel(u.x.y) for b in parallel(u.y))
    return frozenset(out)


def steps(u, count):
    for _ in range(count):
        u = step(u)
    return u


@cache
def wrap(n):
    p = lam("r s", app(s, app(r, r)))
    return app(p, p) if not n else lam("s", app(s, wrap(n-1)))


def swap(nmax):
    def update(q):
        return pair(app(q, tags[1]), app(q, tags[0]))

    @cache
    def costs(u):
        seen = {u: 0}
        frontier = {u}
        for i in range(1, 2*nmax+1):
            frontier = {w for v in frontier for w in parallel(v)} - seen.keys()
            seen.update({w: i for w in frontier})
        return seen

    for n in range(nmax+1):
        q = pair(wrap(0), wrap(0))
        u, v = pair(wrap(n), wrap(0)), pair(wrap(0), wrap(n))
        cq, cu = update(q), update(u)
        for k in range(nmax+4):
            if k >= 3:
                assert cq is q and cu is v
            q, v, cq, cu = map(dev, [q, v, cq, cu])
        for j, k in product(range(nmax+1), repeat=2):
            l = costs(pair(wrap(n+j), wrap(j)))
            r = costs(pair(wrap(k), wrap(n+k)))
            # Both budgets of the proposed join are <= 2*nmax.
            want = max(0, n+k-j) + max(0, n+j-k)
            assert min(l[w]+r[w] for w in l.keys() & r.keys()) == want >= 2*n
    return (nmax+1)**3


def marker(i, k):
    half = lam("d", app(om, tags[i], app(d, d)))
    u = app(half, half)
    for _ in range(k):
        u = app(om, tags[i], u)
    return u


def contains(u, v):
    if u is v:
        return True
    if u.op == "var":
        return False
    return contains(u.y, v) or (u.op == "app" and contains(u.x, v))


def check_markers(cap):
    for i, k in product(range(2), range(cap)):
        u = marker(i, k)
        assert not u.free and not contains(u, app(om, tags[1-i]))
        assert parallel(u) == {u, marker(i, k+1)}
    return 2*cap


# A123 with both prints I. e guards just the two initial calls.
succ = lam("b c", app(var("b"), app(t, var("b"), var("c"))))
fg = app(f, f, g)
gf = app(g, f, g)
front = lam("f g t y z", app(fg, t, app(a, I),
                              app(fg, succ, y, app(gf, succ), z)))
back = lam("f g t", app(fg, succ, app(a, I), app(gf, succ), app(gf, t)))
assert front.normal and back.normal


def layer(u, guard=False):
    def call(q):
        return app(e, q, front, back, zero) if guard else app(q, front, back, zero)
    return lam("a", app(call(front), app(a, u), call(back)))


def delays(cap):
    for h in range(1, cap+1):
        args = [I]*h
        pars = " ".join("u"+str(i) for i in range(h))
        p, q = var("p"), var("q")
        halves = [lam(pars+" p q e t",
                      layer(app(v, *args, p, q, e, tags[1-i]), True))
                  for i, v in enumerate([q, p])]
        assert all(v.normal and not v.free for v in halves)
        phases = [app(v, *args, *halves, I, tags[i])
                  for i, v in enumerate(halves)]
        for i, v in enumerate(phases):
            for _ in range(h+1):
                assert parallel(v) == {v, step(v)}
                v = step(v)
            w = steps(v, 3)
            # Remove the two guards only, leaving the next call untouched.
            assert w is sub(layer(phases[1-i], True), "e", I)
            assert at(at(w, "dlllll", step), "drlll", step) is layer(phases[1-i])
    return 2*cap


def failure():
    # E[z] = z (lambda x y.y) needs z, but loses the old input of a label.
    def kill(u):
        return at(step(app(layer(u), tags[1])), "lr", step)
    assert kill(x) is kill(y) and not kill(x).free
    return True


LEAN = r"""import FrontierResearch.FastestPoint.Development
namespace Sync
open FrontierResearch T Directed.Budget FastestPoint.Development
variable {A : Type} {F : T A → T A} {r s c i : Nat} {q R h x y : T A}

def D : Nat → T A → T A
  | 0, z => z
  | k+1, z => dev (D k z)

theorem par (i : Nat) (p : Par x y) : Par (D i x) (D i y) := by
  induction i with
  | zero => exact p
  | succ k ih => exact finish (finish ih)

theorem mono (i : Nat) (p : Red x y) : Red (D i x) (D i y) := by
  obtain ⟨_,d⟩ := count p
  exact erase (Directed.Budget.map (D i) (par i) d)

theorem catchUp (f : ∀ {x y}, Par x y → Par (F x) (F y)) (q : T A) (i : Nat) :
    Red (F (D i q)) (D i (F q)) := by
  induction i with
  | zero => exact .refl
  | succ k ih =>
    exact .step (finish (f (all (D k q)))) (mono 1 ih)

theorem synchronize (f : ∀ {x y}, Par x y → Par (F x) (F y))
    (a : Rounds r R h) (b : Rounds s (D i q) h)
    (e : Compare c q (F q)) : Compare (r+c+s) R (F R) := by
  obtain ⟨_,u,v⟩ := e
  have u' : Compare r R (D i q) := ⟨_, a, erase b⟩
  have e' : Compare c (D i q) (F (D i q)) :=
    ⟨_, Directed.Budget.map (D i) (par i) u, (catchUp f q i).trans (mono i v)⟩
  have v' : Compare s (F (D i q)) (F R) :=
    ⟨_, Directed.Budget.map F f b, erase (Directed.Budget.map F f a)⟩
  exact (u'.right e').right v'

#print axioms synchronize
end Sync
"""


if __name__ == "__main__":
    if sys.argv[1:] == ["--stdin"]:
        print(LEAN, end="")
    else:
        assert __debug__ and not sys.argv[1:]
        print(json.dumps(dict(marker_rounds=check_markers(24), calls=delays(16),
                              offsets=swap(6), loss=failure()), indent=2))
