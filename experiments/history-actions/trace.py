"""Two-link test on literal five- and six-step lists. Python 3.12."""
from collections import Counter
from pathlib import Path
import json
import runpy
import sys

if __name__ == "__main__" and sys.argv[1:] == ["--stdin"]:
    print("""import FrontierResearch.VisibleRecursion.Main
namespace FrontierResearch.ReturnCheck
open T Factor BohmView
open Injective (it Periodic)
local infixl:70 " ·ₗ " => T.app

def A (x r : Closed) : Closed :=
  lam (var none ·ₗ ren some (pack x) ·ₗ
    lam (ren some (ren some r) ·ₗ var (some none) ·ₗ var none))

def readA : Closed := lam (var none ·ₗ K ·ₗ I)

theorem readFirst (x r : Closed) : Beta (readA ·ₗ A x r) x := by
  apply Beta.trans Beta.root
  change Beta ((A x r ·ₗ K) ·ₗ I) x
  apply Beta.trans (Beta.app Beta.root .refl)
  rw [sub,sub,cancel]
  apply Beta.trans (Beta.app (Beta.app Beta.root .refl) .refl)
  apply Beta.trans (Beta.app (constApply (pack x) _) .refl)
  change Beta (pack x ·ₗ I) x
  apply Beta.trans Beta.root
  rw [sub,cancel]
  exact Beta.root

theorem carry {x r t : Closed} (e : Beta r t) : Beta (A x r) (A x t) :=
  .lam (.app .refl (.lam (.app (.app (weaken (weaken e some) some) .refl) .refl)))

theorem feedback {H : Closed} {p : Nat}
    (h : ∀ x : Closed, ∃ V : Closed, ∀ r : Closed,
      Beta (it H (p+1) (A x r)) (A x (V ·ₗ r))) : Infinite H := by
  have solve (x : Closed) : ∃ t, Periodic H t ∧ Beta (readA ·ₗ t) x := by
    obtain ⟨V,v⟩ := h x
    exact ⟨A x (point V),⟨p,(v _).trans (carry (pointFixed V))⟩,readFirst _ _⟩
  obtain ⟨u,a,b⟩ := solve (witness 0)
  obtain ⟨t,c,d⟩ := solve (witness 1)
  apply Classical.byContradiction
  intro hN
  have v : Reads (witness 0) (full (witness 0)) := ⟨_,.refl,fullSee rfl⟩
  have z := VisibleRecursion.Main.share hN (Tail.periodDeep a)
    (Tail.once (Tail.periodDeep c)) (Observes.beta v b.symm)
  obtain ⟨q,m,n⟩ := Observes.beta z d
  have g := (m.sound.trans (Beta.refl : Beta q q))
  rw [seeFull n] at g
  exact Nat.noConfusion (witnessDistinct _ _ g)
#print axioms feedback
theorem retains {x y : Closed} (r : Red x y) :
    ∀ a, x = lam a → ∃ b, y = lam b := by
  induction r with
  | refl => exact fun a e => ⟨a,e⟩
  | step p _ ih =>
    intro a e
    subst e
    cases p
    exact ih _ rfl

theorem missedBox (m : T Unit) (Z : Closed) (b : T (Option Empty))
    (p : Beta (sub (fun _ => omegaTerm) m) (lam b))
    (q : Beta (sub (fun _ => Z) m) omegaTerm) : False := by
  obtain ⟨_,u,v⟩ := churchRosser.mp p
  obtain ⟨_,rfl⟩ := retains v _ rfl
  obtain ⟨w,h,e⟩ := Probes.pullRed (s := fun _ : Unit => omegaTerm)
    (fun _ => .inr rfl) u
  obtain ⟨a,rfl⟩ := Probes.inertOp (s := fun _ : Unit => omegaTerm)
    (fun _ => .inr rfl) e
  have x := (Probes.subRed (fun _ => Z) h).sound.symm.trans q
  obtain ⟨_,r,s⟩ := churchRosser.mp x
  rw [omegaControl.2.1 _ s] at r
  obtain ⟨_,bad⟩ := retains r _ rfl
  cases bad

#print axioms missedBox
end FrontierResearch.ReturnCheck""")
    raise SystemExit

lib = runpy.run_path(str(Path(__file__).resolve().parents[1] /
                         "regular-separation/probe.py"))
app, lam, one, walk, redex, need = (
    lib[k] for k in ("app", "lam", "one", "walk", "redex", "need"))
I, K, omega = (lib[k] for k in ("I", "K", "omega"))
lift = lib["old"]["lift"]
delta = lam(1, app(0, 0))
counts = Counter()


def pair(x, y):
    return (app(0, lift(x, 1), lift(y, 1)),)


anchor = pair(I, I)


def succ(t):
    return lam(2, app(1, app(lift(t, 2), 1, 0)))


def gen(threaded, front):
    n = 3+threaded+2*front
    f, g, t = n-1, n-2, n-3
    cs = [n-4] if threaded else []
    guard = app(t, I, I)
    if threaded:
        data = pair(cs[0], app(guard, I))
    else:
        data = app(guard, anchor) if front else app(guard, delta, delta)
    tail = app(g, f, g, succ(t), *cs)
    if front:
        sub = app(f, f, g, succ(t), *cs, 1, tail)
        body = app(f, f, g, t, *cs, app(n, data), app(sub, 0))
    else:
        body = app(f, f, g, succ(t), *cs, app(n, data), tail,
                   app(g, f, g, t, *cs))
    b = lam(n, body)
    need(not any(redex(q) for _, q in walk(b)), "generator not normal")
    return b


def at(t, prefix):
    for i in prefix:
        t = t[i]
    return t


def check(j, payload):
    f, g = gen(j, True), gen(j, False)
    cs = [I] if j else []
    zero = lam(2, 0)
    back = anchor if j else omega

    def stage(i, x, child=None):
        tail = app(g, f, g, i, *cs)
        if child is not None:
            tail = app(child, tail)
        return app(f, f, g, i, *cs, app(0, x), tail)

    def advance(t, front, prefix=()):
        p = prefix if front else prefix+(1,)
        n = 3+j+2*front
        for i in reversed(range(n)):
            t = one(t, p+(0,)*i)
            counts[f"block_{n}"] += 1
        addr = prefix+(() if front else (1, 0))+(0, 1, 1)
        for _ in range(40):
            x = at(t, addr)
            if x == (anchor if front else back):
                return t
            choices = [s for s, q in walk(x) if redex(q)]
            need(choices, "bad guard")
            t = one(t, addr+choices[0])
            counts["guards"] += 1
        raise AssertionError("guard budget")

    def two(u, v):
        return stage(zero, u, stage(succ(zero), v))

    initial = stage(zero, payload)
    left = advance(initial, True)
    need(left == two(anchor, payload), "first axis")
    right = advance(initial, False)
    need(right == two(payload, back), "wrong child")
    mixed = two(payload, anchor)
    if j:
        need(right == mixed, "threaded second axis")
    else:
        need(right != mixed, "second link expected")
        child = (1, 0)
        a = advance(right, True, child)
        b = advance(mixed, False, child)
        need(a == b, "second axis after child link")
    counts["axes"] += 2


if __name__ == "__main__":
    for threaded in (False, True):
        for arg in (I, K, 1, anchor, omega, app(omega, K), app(I, omega)):
            check(threaded, arg)
    counts["steps"] = sum(n for k, n in counts.items() if k != "axes")
    print(json.dumps(counts, sort_keys=True, indent=2))
