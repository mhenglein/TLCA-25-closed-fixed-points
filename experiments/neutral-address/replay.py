"""Check all mixtures of active and disabled generators on the literal initial shape."""

import json
import sys
from itertools import product
from pathlib import Path
from runpy import run_path

LEAN = r"""
import FrontierResearch.Probes
namespace ClosedTest
open FrontierResearch T Probes Factor
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A : Type}
abbrev E (A : Type) := T (Option A)
def put (v : E A) : Option A → E A
  | none => v
  | some x => var (some x)

abbrev off : Option A → E A := put loopZero

theorem frozen {x y : E A} (p : sub off x = y) (n : normal y = true) : x = y := by
  have j : sub var x = sub off x := by
    apply normalUnchanged
    · rw [p]; exact n
    · intro v nv
      cases v with
      | none => cases nv
      | some => rfl
  rw [subId] at j
  exact j.trans p

theorem parts {w x y : E A} (p : sub off w = x ·ₗ y)
    (h : x ·ₗ y ≠ loopZero) :
    ∃ l r, w = l ·ₗ r ∧ sub off l = x ∧ sub off r = y := by
  cases w with
  | var v =>
    cases v
    · exact False.elim (h p.symm)
    · cases p
  | lam => cases p
  | app l r => exact ⟨_,_,rfl,T.app.inj p⟩

theorem last {w : E A} (p : sub off w = loopZero) :
    w = var none ∨ w = loopZero := by
  cases w with
  | var v =>
    cases v
    · exact .inl rfl
    · cases p
  | lam => cases p
  | app l r =>
    obtain ⟨a,b⟩ := T.app.inj p
    right; rw [frozen a rfl, frozen b rfl]; rfl

theorem lift {w y : E A} (p : Red (sub off w) y) :
    ∃ u, Red w u ∧ sub off u = y :=
  pullRed (s := off) (by
    intro v
    cases v with
    | none => exact .inr rfl
    | some => exact .inl ⟨_,rfl⟩) p

theorem constant {x : E A} (n : normal x = true) (p : sub off x = x) (z : E A) :
    sub (put z) x = x := by
  apply Eq.trans _ p
  apply normalUnchanged
  · rwa [p]
  · intro a n'
    cases a with
    | none => cases n'
    | some => rfl

theorem call {d q w z : E A} (dn : normal d = true) (qn : normal q = true)
    (hd : d ·ₗ d ≠ loopZero)
    (p : Red (sub off w) (d ·ₗ d ·ₗ q ·ₗ loopZero))
    (a : ¬ Red (sub (put z) w) (d ·ₗ d ·ₗ q ·ₗ loopZero)) :
    Red w (d ·ₗ d ·ₗ q ·ₗ var none) := by
  obtain ⟨u,h,i⟩ := lift p
  obtain ⟨v,t,rfl,hv,ht⟩ := parts i (by intro e; cases e)
  obtain ⟨b,c,rfl,hb,hc⟩ := parts hv (by intro e; cases e)
  obtain ⟨l,r,rfl,hl,hr⟩ := parts hb hd
  have pl := frozen hl dn
  have pr := frozen hr dn
  have pc := frozen hc qn
  subst l r c
  rcases last ht with rfl|rfl
  · exact h
  · exfalso; apply a
    have k := subRed (put z) h
    simpa only [sub, constant dn hl z, constant qn hc z,
      show sub (put z) loopZero = loopZero from rfl] using k

theorem leaf {f n i w z : E A}
    (fn : normal f = true) (nn : normal n = true) (ni : normal i = true)
    (p : Red (sub off w) (loopZero ·ₗ f ·ₗ n ·ₗ i))
    (a : ¬ Red (sub (put z) w) (loopZero ·ₗ f ·ₗ n ·ₗ i)) :
    Red w (var none ·ₗ f ·ₗ n ·ₗ i) := by
  obtain ⟨u,h,j⟩ := lift p
  obtain ⟨v,t,rfl,hv,ht⟩ := parts j (by intro e; cases e)
  obtain ⟨b,c,rfl,hb,hc⟩ := parts hv (by intro e; cases e)
  obtain ⟨l,r,rfl,hl,hr⟩ := parts hb (by intro e; cases e)
  have pr := frozen hr fn
  have pc := frozen hc nn
  have pt := frozen ht ni
  subst r c t
  rcases last hl with rfl|rfl
  · exact h
  · exfalso; apply a
    have k := subRed (put z) h
    simpa only [sub, constant fn hr z, constant nn hc z, constant ni ht z,
      show sub (put z) loopZero = loopZero from rfl] using k

#print axioms call
#print axioms leaf
end ClosedTest
"""

if sys.argv[1:] == ["--stdin"]:
    print(LEAN, end="")
    sys.exit(0)

if sys.argv[1:] or not __debug__:
    raise SystemExit("run without parameters or with --stdin, assertions enabled")

syntax = run_path(str(Path(__file__).resolve().parents[1] / "crossing-costs/trace.py"))
var, lam, app, sub, step, get, run, I, K = (
    syntax[k] for k in "var lam app sub step get run I L".split())
a, p, q, t, v, w, z, h, d = map(var, "a p q t v0 w z h d".split())
half = lam("d", app(d, d))
off = app(half, half)
back = lam("r s", var("s"))
zero = lam("h", app(h, I))
old = app(off, K)
assert step(off) is off and step(old) is old


def numeral(j):
    return lam("h", app(h, *([I] * (j + 1))))


def successor(b):
    return lam("h", app(b, h, I))


def end(b):
    return app(q, p, q, a, b)


def stage(b, y, tail):
    return app(p, p, q, a, b, app(a, y), tail)


def raw(flag):
    u = app(t, I, z, flag, t, I)
    for _ in range(10):
        u = lam("a", stage(zero, u, end(zero)))
    return u


n = successor(t)
front = lam("p q a t w v0", stage(
    t, raw(K), app(app(p, p, q, a, n, w, end(n)), v)))
terminal = lam("p q a t", app(stage(n, raw(back), end(n)), end(t)))
assert front.normal and terminal.normal and front.free == terminal.free == {"z"}


def mixed(j, controllers):
    b = numeral(j)
    f, p0, q0, g, p1, q1 = (
        sub(x, "z", y) for x, y in zip(
            (front, front, terminal, terminal, front, terminal),
            controllers, strict=True))
    return lam("a", app(f, p0, q0, a, b, app(a, old), app(g, p1, q1, a, b)))


# Prefix reductions to expose the selected operator, its position, and the
# controller flag. Each test starts over from the same literal mixture.
tests = [
    ([], "d", K, 0),
    ([("d", 6)], "d", K, 0),
    ([("d", 6)], "drlr", back, 1),
    ([], "dr", back, 0),
    ([("dr", 4)], "drl", K, 1),
    ([("dr", 4)], "drr", back, 0),
]


def expose(x, j, slot):
    actions, path, flag, inc = tests[slot]
    steps = 6 if flag is K else 4
    y = run(x, actions + [(path, steps)])
    hit = path if flag is K else path + "l"
    leaf = get(y, hit + "lrr" + "dlrr" * 10)
    b = numeral(j)
    arg = successor(b) if inc else b
    # Normalize only the guarding prefix and the address. Stop before the controller.
    assert get(leaf, "lr") is arg
    goal = app(I, get(leaf, "lllr"), flag, arg, I)
    for _ in range(2 * j + 12):
        if leaf is goal:
            break
        leaf = step(leaf)
    assert leaf is goal
    leaf = step(leaf)
    if inc:
        leaf = run(leaf, [("lrd", 1)])
    ctl = get(leaf, "lll")
    assert leaf is app(ctl, flag, numeral(j + inc), I)
    if ctl is off:
        assert step(leaf) is leaf
    return ctl


def check():
    count = passed = probes = blocked = 0
    for j, active in product([0, 2, 7, 16], [I, K, lam("s", app(var("s"), I))]):
        assert active.normal and not active.free
        for bits in product([False, True], repeat=6):
            controllers = tuple(z if b else off for b in bits)
            spelling = mixed(j, controllers)
            assert sub(spelling, "z", off) is mixed(j, [off] * 6)
            y = sub(spelling, "z", active)
            assert get(y, "dlrr") is old
            found = tuple(expose(y, j, s) for s in range(6))
            assert found == tuple(active if b else off for b in bits)
            passed += all(q is active for q in found)
            probes += len(found)
            blocked += found.count(off)
            count += 1
    assert passed * 64 == count and blocked * 2 == probes
    print(json.dumps(dict(mixtures=count, probes=probes, stalled=blocked,
                          no_disabled_exterior=passed), sort_keys=True))


check()
