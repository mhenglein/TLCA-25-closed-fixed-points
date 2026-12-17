"""Literal full developments and head steps for normal programs."""
from collections import Counter
import json
from pathlib import Path
import runpy
import sys

if __name__ == "__main__" and sys.argv[1:] == ["--stdin"]:
    print("""import FrontierResearch.FastestPoint.Development
namespace FrontierResearch.Test
open T FastestPoint.Development
set_option autoImplicit false
variable {A B : Type}

def stable : {A B : Type} → (A → T B) → T A → Prop
  | _, _, s, var x => ∀ b, s x ≠ lam b
  | _, _, _, _ => True

def safe : {A B : Type} → (A → T B) → T A → Prop
  | _, _, _, var _ => True
  | _, _, s, app m n => stable s m ∧ safe s m ∧ safe s n
  | _, _, s, lam b => safe (up s) b

theorem developUp (s : A → T B) :
    (fun x => dev (up s x)) = up (fun x => dev (s x)) := by
  funext x
  cases x with
  | none => rfl
  | some a => exact devRen (s a) some

theorem developSub (m : T A) (s : A → T B) (ok : safe s m) :
    dev (sub s m) = sub (fun x => dev (s x)) (dev m) := by
  induction m generalizing B with
  | var => rfl
  | lam b ih =>
    rw [sub,dev,ih _ ok,developUp]
    rfl
  | app a b f g =>
    rw [safe] at ok
    obtain ⟨guard,h,k⟩ := ok
    have l := f s h
    have r := g s k
    cases a with
    | var x =>
      simp only [sub,dev]
      cases e : s x with
      | var => simp only [dev,r]
      | app => simp only [dev,r]
      | lam t => exact False.elim (guard t e)
    | app =>
      simp only [sub,dev] at l ⊢
      rw [l,r]
    | lam t =>
      simp only [sub,dev] at l ⊢
      rw [r,T.lam.inj l,contractSub]
#check developSub
#print axioms developSub
end FrontierResearch.Test""")
    raise SystemExit

base = Path(__file__).resolve().parents[2]
data = runpy.run_path(str(base / "experiments/regular-separation/probe.py"))
(I, K, omega, app, lam, code, redex, need, one, walk) = (
    data[k] for k in ("I", "K", "omega", "app", "lam", "code", "redex", "need", "one", "walk"))
lift = data["old"]["lift"]
checks = Counter()


def fire(t, p):
    checks["beta"] += 1
    return one(t, p)  # replayed with both indices and fresh names


def dev(t):
    # Only the original redexes, descendants before ancestors.
    for p, a in reversed(list(walk(t))):
        if redex(a):
            t = fire(t, p)
    return t


def head(t, n, start=()):
    for _ in range(n):
        p, u = start, t
        for i in p:
            u = u[i]
        while not redex(u):
            need(isinstance(u, tuple) and len(u) == 2, "head stopped")
            p, u = p+(0,), u[0]
        t = fire(t, p)
    return t


# Local control F z -> I (lambda a. a z), with the reduced operator coded.
F = lam(1, app(I, lam(1, app(0, 1))))
Q = code(lam(2, app(0, 1)))
R = lam(2, app(0, I, 1))
L = lam(6, app(4, I))


def layer(t):
    return lam(1, app(0, lift(t, 1)))


def v(a):
    n = len(a)+2
    return lam(n, app(0, app(n-1, n-1, *(lift(t, n) for t in a), R, Q)))


def row(a, b, c):
    return app(v(a), v(b), *c, R, Q)


def bare(t):
    return lam(1, app(0, L, Q, lift(t, 1), app(0, 0)))


def half(a, clean=False):
    n = len(a)+1
    old = app(n-1, n-1, *(lift(t, n) for t in a))
    return lam(n, layer(old) if clean else app(F, old))


def cases():
    vals = (I, omega, 0, app(I, K), app(half((omega,)), half((K,))))
    for d in range(8):
        for i in range(len(vals)):
            a, b, c = [tuple(vals[(i+j+h) % len(vals)] for j in range(d))
                       for h in range(3)]
            x, y = tuple(map(dev, a)), tuple(map(dev, b))
            t = head(dev(row(a, b, c)), d+5)
            need(head(t, 1, (0,)) == layer(row(y, y, x)), "row restart")
            checks["mixed"] += 1

            h = half(y, clean=True)
            need(dev(half(b)) == h, "body wave")
            u = dev(app(half(a), half(b), *c))
            need(head(u, d) == layer(app(h, h, *x)), "inner restart")
            checks["escape"] += 1

    for s in vals:
        for t in vals:
            v2 = bare(dev(t))
            u = head(dev(app(bare(s), bare(t))), 9)
            need(head(u, 1, (0,)) == layer(app(v2, v2)), "bare restart")
            checks["bare"] += 1

    # Dropping the restart condition, §4. Restore the actual unreduced F
    # inside the half, even when t mentions an external binder.
    for t in vals:
        body = lam(2, app(2, I, app(1, 1, lift(t, 3))))
        a = app(lam(1, app(lam(1, app(0, 0, I)), body)), code(F))
        a = head(a, 1)
        goal = half((t,))
        p = (1, 0, 0, 0)
        a = fire(a, p)
        for q, u in reversed(list(walk(a[1][0][0][0]))):
            if redex(u):
                a = fire(a, p+q)
        need(head(a, 1) == app(goal, goal, I), "hidden escape")
        checks["hidden"] += 1


if __name__ == "__main__":
    cases()
    print(json.dumps(checks, sort_keys=True))
