"""All single cuts in a closed driver on the rigid layer B x = λs.s x."""

from collections import Counter
from pathlib import Path
from runpy import run_path
import json
import sys

beta = run_path(str(Path(__file__).resolve().parents[1] / "crossing-costs" / "trace.py"))
var, lam, app, at, get, sub, step, I, K = (
    beta[key] for key in "var lam app at get sub step I L".split()
)
j, s, k, i, d, q, b, z = map(var, "j s k i d q b mask".split())
J = lam("a c", app(var("a"), var("c")))
S = lam("l r u", app(var("l"), var("u"), app(var("r"), var("u"))))
delta = lam("v", app(var("v"), var("v")))
omega = app(delta, delta)


def code(m):
    def node(x, *ys):
        for y in ys:
            x = app(j, x, y)
        return x

    layer = node(s, node(k, node(s, i)), k)  # S (K (S I)) K
    compose = node(s, node(k, s), k)
    tree = layer
    for _ in range(m-1):
        tree = node(compose, layer, tree)
    return lam("j s k i", node(s, i, i, i, node(k, i, i), tree))


def driver(m, h):
    t = lam("d q", app(q, J, I, I, I, app(q, J, S, K, I, app(d, I, d, q))))
    u = lam("b", app(*([b]*h), t))
    a = code(m)
    assert a.normal and u.normal
    return app(u, I, u, a)


def paths(q, path=""):
    yield path
    if q.op == "app":
        yield from paths(q.x, path+"l")
        yield from paths(q.y, path+"r")
    if q.op == "lam":
        yield from paths(q.y, path+"d")


def demand(t):
    # Stop only at a binder, the marked head, or a literal Ω spine.
    for _ in range(2000):
        r = t
        while r.op == "app":
            if r is omega:
                return r
            r = r.x
        if r is z:
            return z
        if t.op == "lam":
            return t
        t = step(t)
    raise AssertionError("unknown at step cap")


def count(t, n):
    for a in range(n):
        v = demand(t)
        if v is z or v is omega:
            return a
        t = app(v, I)
    return n


def normal(t):
    if t.normal:
        return t
    if t.op == "lam":
        return lam(t.x, normal(t.y))
    r = t
    while r.op == "app":
        r = r.x
    if r.op == "lam":
        return normal(step(t))
    return app(normal(t.x), normal(t.y))


def layers(m, t):
    for _ in range(m):
        t = lam("u", app(var("u"), t))
    return t


def test(m, h):
    x = driver(m, h)
    t = x
    for _ in range(h+1):
        assert sum(get(t, p).op == "app" and get(t, p).x.op == "lam"
                   for p in paths(t)) == 1
        t = step(t)
    t = step(step(t))
    assert t.y.y is x
    # Normalize the exposed context with the recursive input free.
    r = var("rec")
    assert normal(at(t, "rr", lambda _: r)) is layers(m, r)
    scores = Counter()
    for p in paths(x):
        damaged = at(x, p, lambda _: z)
        delay = count(damaged, 3*m+1)
        assert delay in range(0, 3*m+1, m)
        scores[delay//m] += 1
        if delay == 3*m:
            assert get(x, p) is d
            y = at(x, p, lambda _: app(z, d))
            assert at(sub(y, z.x, I), p, step) is x
            assert count(sub(y, z.x, omega), 3*m+1) == 3*m
    assert scores[3] == 1
    return [scores[a] for a in range(4)]


def controls():
    return {f"m={m},h={h}": test(m, h) for m in (1, 2, 3) for h in (1, 5)}


LEAN = r"""import FrontierResearch.Generator
namespace ReturnChecks
open FrontierResearch T Factor Generator
local infixl:70 " ·ₗ " => T.app
variable {A B : Type}

def tested (p : Program) : Program :=
  .node (.node (.node (.node (.node .s .i) .i) .i) (.node (.node .k .i) .i)) p

theorem allI (p : Program) : Red (fold J I I I p : Closed) I := by
  induction p with
  | leaf x => nomatch x
  | s | k | i => exact .refl
  | node l r ih jh =>
    apply Red.trans (Red.app (Red.app .refl ih) jh)
    exact .trans (.app fire .refl) (.trans fire fire)

theorem test (p : Program) : Red (dataTerm p ·ₗ J ·ₗ I ·ₗ I ·ₗ I : Closed) I := by
  apply Red.trans (Red.app (Red.app (Red.app fire .refl) .refl) .refl)
  simp only [sub, subFold, up, plug]
  apply Red.trans (Red.app (Red.app fire .refl) .refl)
  simp only [sub, subFold, up]
  apply Red.trans (Red.app fire .refl)
  simp only [sub, subFold, up]
  apply Red.trans fire
  rw [subFold]
  exact allI p

theorem forceSKI : Red (S ·ₗ I ·ₗ I ·ₗ I ·ₗ (K ·ₗ I ·ₗ I) : Closed) I := by
  have k : Red (K ·ₗ I ·ₗ I : Closed) I := .trans (.app fire .refl) fire
  have s : Red (S ·ₗ I ·ₗ I ·ₗ I : Closed) I := by
    apply Red.trans (Red.app (Red.app fire .refl) .refl)
    apply Red.trans (Red.app fire .refl)
    apply Red.trans fire
    exact .trans (.app fire fire) fire
  exact .trans (.app s k) fire

def series (a : T A) : Nat → T A
  | 0 => a
  | n+1 => series a n ·ₗ a

def controller : T A :=
  let d : T (Option (Option A)) := var (some none)
  let q : T (Option (Option A)) := var none
  lam (lam (q ·ₗ J ·ₗ I ·ₗ I ·ₗ I ·ₗ
    (q ·ₗ J ·ₗ S ·ₗ K ·ₗ I ·ₗ (d ·ₗ I ·ₗ d ·ₗ q))))

def half (h : Nat) : Closed :=
  lam (series (var none) h ·ₗ controller)

def value (h : Nat) (F : Closed) : Closed :=
  half h ·ₗ I ·ₗ half h ·ₗ dataTerm (tested (compile F))

theorem seriesRed (h : Nat) :
    Red (sub (plug I) (series (var none) h) : Closed) I := by
  induction h with
  | zero => exact .refl
  | succ n ih => exact .trans (.app ih .refl) fire

theorem forward (h : Nat) (F : Closed) :
    Red (value h F) (F ·ₗ value h F) := by
  let p := tested (compile F)
  let q : Closed := dataTerm p
  have th : Red (half h ·ₗ I) controller :=
    .trans fire (.trans (.app (seriesRed h) .refl) fire)
  have de : Red (q ·ₗ J ·ₗ S ·ₗ K ·ₗ I) F :=
    .trans (decodeRed p) (.trans (.app forceSKI (compileRed F)) fire)
  apply Red.trans (Red.app (Red.app th .refl) .refl)
  apply Red.trans (Red.app fire .refl)
  simp only [sub, plug, up]
  apply Red.trans fire
  simp only [sub, plug, cancel]
  exact .trans (.app (test p) (.app de .refl)) fire

#print axioms forward
end ReturnChecks
"""


if __name__ == "__main__":
    if sys.argv[1:] == ["--stdin"]:
        print(LEAN, end="")
    else:
        assert __debug__ and not sys.argv[1:]
        print(json.dumps(controls(), indent=2))
