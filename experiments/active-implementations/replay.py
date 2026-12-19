"""Active self-applications, a divergent idempotent and the failed wait test.

No external modules. With --stdin print the closed β lemmas for Lean.
"""
from collections import Counter
from itertools import product
import json
from pathlib import Path
import runpy
import sys


LEAN = r"""import FrontierResearch.DeedBox.Missed
import FrontierResearch.Injective

namespace FrontierResearch.UpdateTest
open T Injective
local infixl:70 " •ₗ " => T.app
set_option autoImplicit false
variable {B L T₀ H X V A U : Closed} {k r : Nat}

def op (G : Closed) (n : Nat) : Closed :=
  lam (it (ren some G) n (var none))

theorem eval (G : Closed) (n : Nat) (x : Closed) :
    Beta (op G n •ₗ x) (it G n x) := by
  apply Beta.trans Beta.root
  rw [itSub,cancel]
  exact .refl

theorem test (G : Closed) (n : Nat) (x : Closed) :
    Fixed (op G n) x ↔ Beta (it G n x) x :=
  ⟨fun h => (eval G n x).symm.trans h, fun h => (eval G n x).trans h⟩

def Law (B L T₀ : Closed) (r : Nat) :=
  ∀ x : Closed, Beta (L •ₗ x) (B •ₗ (L •ₗ it T₀ r x))

theorem walk (d : Law B L T₀ r) (n : Nat) (x : Closed) :
    Beta (L •ₗ x) (it B n (L •ₗ it T₀ (n*r) x)) := by
  induction n with
  | zero => rw [Nat.zero_mul]; exact .refl
  | succ n ih =>
    rw [Nat.succ_mul,itAdd T₀, Nat.add_comm n 1,itAdd B]
    exact ih.trans (itCongr .refl n (d _))

theorem land (d : Law B L T₀ r) (a : Fixed (op T₀ (k*r)) X) :
    Fixed (op B k) (L •ₗ X) := by
  apply (test _ _ _).mpr
  have e := (test _ _ _).mp a
  exact (itCongr .refl k (Beta.app .refl e.symm)).trans (walk d k X).symm

theorem back (d : Law B H H r) (p : 0 < k*r)
    (a : Fixed (op H (k*r)) X) : Fixed (op B k) X := by
  have e := (test _ _ _).mp a
  obtain ⟨n,h⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt p)
  have g : Beta (H •ₗ it H n X) X := by rw [h] at e; exact e
  apply (test _ _ _).mpr
  have f : Fixed (op B k) (H •ₗ it H n X) :=
    land d ((test _ _ _).mpr (by
      rw [← itAdd,Nat.add_comm,itAdd]
      exact itCongr .refl n e))
  exact ((itCongr .refl k g.symm).trans ((test _ _ _).mp f)).trans g

def onInput (L V : Closed) : Closed :=
  lam ((ren some L •ₗ var none) •ₗ (ren some V •ₗ var none))

theorem onApply (L V a : Closed) :
    Beta (onInput L V •ₗ a) ((L •ₗ a) •ₗ (V •ₗ a)) := by
  apply Beta.trans Beta.root
  simp only [sub,cancel,plug]
  exact .refl

variable {R₀ R₁ : Closed}

theorem agree (fin : ¬ Infinite (op B k))
    (d : ∀ a : Closed, Law B (L •ₗ a) (T₀ •ₗ a) r)
    (hit : ∀ a : Closed, Fixed (op (T₀ •ₗ a) (k*r)) (V •ₗ a))
    (a b : Closed) :
    Beta ((L •ₗ a) •ₗ (V •ₗ a)) ((L •ₗ b) •ₗ (V •ₗ b)) := by
  have keep : ∀ u : Closed, Fixed (op B k) (onInput L V •ₗ u) := by
    intro u
    exact DeedBox.Missed.transport (onApply L V u).symm (land (d u) (hit u))
  exact ((onApply L V a).symm.trans (DeedBox.Missed.constantFamily fin keep a b)).trans
    (onApply L V b)

theorem after (G x : Closed) (n : Nat) (p : 0 < n)
    (f : ∀ u : Closed, Beta (G •ₗ u) X) :
    Beta (it G n x) X := by
  cases n with
  | zero => exact False.elim ((Nat.lt_irrefl _) p)
  | succ => exact f _

theorem rotate (G X : Closed) (n : Nat) (a : Fixed (op G n) X) :
    Fixed (op G n) (G •ₗ X) := by
  have h := (test _ _ _).mp a
  apply (test _ _ _).mpr
  change Beta (it G n (it G 1 X)) _
  rw [← itAdd,Nat.add_comm,itAdd]
  exact .app .refl h

theorem shift {G X Y : Closed} {n : Nat} (e : Beta X Y)
    (h : Fixed (op G n) X) : Fixed (op G n) Y :=
  DeedBox.Missed.transport e h

theorem one (fin : ¬ Infinite (op B k)) (p : 0 < k*r)
    (d : ∀ a : Closed, Law B (L •ₗ a) (T₀ •ₗ a) r)
    (hit : ∀ a : Closed, Fixed (op (T₀ •ₗ a) (k*r)) (V •ₗ a))
    (ctr : ∀ u : Closed, Beta ((T₀ •ₗ R₀) •ₗ u) X)
    (same : Beta (L •ₗ R₁) (T₀ •ₗ R₁)) :
    Beta ((T₀ •ₗ R₁) •ₗ (V •ₗ R₁)) ((L •ₗ R₀) •ₗ X) := by
  have h : Beta (V •ₗ R₀) X :=
    ((test _ _ _).mp (hit R₀)).symm.trans (after _ _ _ p ctr)
  exact ((Beta.app same.symm .refl).trans (agree fin d hit R₁ R₀)).trans (.app .refl h)

theorem stable {G x : Closed} (h : Fixed G x) (n : Nat) : Beta (it G n x) x := by
  induction n with
  | zero => exact .refl
  | succ n ih => exact (Beta.app .refl ih).trans h

theorem collapse (fin : ¬ Infinite (op B k)) (p : 0 < k*r)
    (d : ∀ a : Closed, Law B (L •ₗ a) (T₀ •ₗ a) r)
    (hit : ∀ a : Closed, Fixed (op (T₀ •ₗ a) (k*r)) (V •ₗ a))
    (ctr : ∀ u : Closed, Beta ((T₀ •ₗ R₀) •ₗ u) X)
    (same : Beta (L •ₗ R₁) (T₀ •ₗ R₁)) :
    let c := (L •ₗ R₀) •ₗ X
    Beta (V •ₗ R₁) c ∧ Fixed (T₀ •ₗ R₁) c ∧ Fixed B c := by
  intro c
  have hit' : ∀ a : Closed, Fixed (op (T₀ •ₗ a) (k*r)) (onInput T₀ V •ₗ a) := by
    intro a
    exact shift (onApply _ _ _).symm (rotate _ _ _ (hit a))
  have j := one fin p d hit ctr same
  have j' := one fin p d hit' ctr same
  have f : Fixed (T₀ •ₗ R₁) c := by
    exact (Beta.app .refl (j.symm.trans (onApply _ _ _).symm)).trans j'
  have a : Beta (V •ₗ R₁) c := by
    have e := ((test _ _ _).mp (hit R₁)).symm
    obtain ⟨n,h⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt p)
    rw [h,Nat.succ_eq_add_one,Nat.add_comm n 1,itAdd] at e
    exact e.trans ((itCongr .refl n j).trans (stable f n))
  have b : Beta ((L •ₗ R₁) •ₗ c) c := (Beta.app same .refl).trans f
  have e := d R₁ c
  exact ⟨a,f,(Beta.app .refl ((Beta.app .refl (stable f r)).trans b).symm).trans
    (e.symm.trans b)⟩

theorem two {G : Closed} {s : Nat}
    (first : Law B H H r) (second : Law H G G s) (x : Closed) :
    Beta (B •ₗ (G •ₗ x)) (it G (r*s+1) x) := by
  have h := walk second r x
  let y := it G (r*s) x
  have e := first (G •ₗ it G s y)
  have l : Beta (H •ₗ (G •ₗ it G s y)) (G •ₗ y) := (second y).symm
  have w : Beta (G •ₗ x) (it H r (G •ₗ y)) := h
  have v : Beta (it H r (G •ₗ y)) (H •ₗ it H r (G •ₗ it G s y)) := by
    have v' := itCongr (.refl (m := H)) r l.symm
    change Beta _ (it H r (it H 1 _)) at v'
    rw [← itAdd, Nat.add_comm, itAdd] at v'
    exact v'
  exact (Beta.app .refl (w.trans v)).trans (e.symm.trans l)

#print axioms back
#print axioms collapse
#print axioms two
end FrontierResearch.UpdateTest
"""


def checks():
    root = Path(__file__).resolve().parents[2]
    lib = runpy.run_path(str(root / "experiments/regular-separation/probe.py"))
    app, lam, one, head, need = (lib[k] for k in ("app", "lam", "one", "head", "need"))
    tag, steps = (lib["old"][k] for k in ("tag", "steps"))
    I, K, omega = (lib[k] for k in ("I", "K", "omega"))
    counts = Counter()
    tests = (I, K, omega, app(omega, K))
    for m, base, r, t in product(range(1, 6), tests, tests, tests):
        # Under m+1 binders index m is u_1.
        d = lam(m + 1, app(base, app(0, *([app(r, m, 0)] * m), 0)))

        def active(u):
            return app(d, *([u] * m), d)

        exposed = head(active(t), m + 1)
        need(exposed == app(base, active(app(r, t, d))), "wrong recursive inputs")
        counts["updates"] += 1
        if r == K:
            # Install the true constant and the self-call, then reduce only
            # inside D. In particular a divergent base stays untouched.
            for j, rule in enumerate((lam(2, I), lam(2, app(0, *([1] * m), 0)))):
                h = lam(m + 1, app(base, app(0, *([app(rule, m, 0)] * m), 0)))
                for i in range(m):
                    pos = (0,) * m + (0, 1) + (0,) * (i + 1) + (1,)
                    h = one(one(h, pos + (0,)), pos)
                arg = I if j == 0 else app(0, *([m] * m), 0)
                want = lam(m + 1, app(base, app(0, *([arg] * m), 0)))
                need(h == want, "probe, under binders")
                counts["probe_bodies"] += 1

    d = lam(2, app(0, app(0, 1, 0), 0))

    def a(t):
        return app(d, t, d)

    def c(t):
        return app((app(0, app(0, t, 0), 0),), d)  # t closed

    z = (a(0),)
    need(one(one(z, (0, 0)), (0,)) == (a(a(0)),), "open idempotence")

    def layer(w, tail):
        for i in reversed(w):
            tail = (a, c)[i](tail)
        return tail

    # Every β edge, no head strategy, against the two-rule grammar.
    for x in (*tests, *(app(omega, t) for t in tests)):
        for length in range(1, 7):
            for w in product((0, 1), repeat=length):
                t = layer(w, x)
                allowed = Counter(layer(w[:i] + ((1,) if not b else (0, 0)) + w[i+1:], x)
                                  for i, b in enumerate(w))
                allowed.update(layer(w, y) for _, y in steps(x))
                got = Counter(one(t, p) for p, _ in steps(t))
                need(got == allowed, "unaccounted contraction")
                counts["grammar_words"] += 1
                counts["grammar_edges"] += got.total()

    # Finite controls for a false inference from two paths. Here the two
    # replies are already available. Reducing either arm is a forward path.
    for length, t in product(range(1, 5), (*tests, app(omega, tag(3)))):
        wait = lam(2, z)
        ops = (app(wait, I, I), app(wait, K, I)) * length
        u = layer((0,) * (2 * length + 1), t)

        def e(x):
            for op in reversed(ops):
                x = app(op, x)
            return x

        p = e(a(t))
        left, right = p, p
        for i in range(2 * length):
            pos = (1,) * (2 * length)
            left = one(one(left, pos + (0,)), pos)
            q = (0, 1) * i
            for s in ((0, 0), (0,), ()):
                right = one(right, q + s)
        need(left == e(u) and right == u, "two positive paths")
        counts["failed_test_pairs"] += 1

    # Verify both orientations on all small maps, with and without periods.
    n = 3
    maps = list(product(range(n), repeat=n))

    def power(h, r, x):
        for _ in range(r):
            x = h[x]
        return x

    stages = [(b, h, r) for b, h, r in product(maps, maps, range(1, 5))
              if all(b[power(h, r + 1, x)] == h[x] for x in range(n))]
    for b, h, r in stages:
        for k, x in product(range(1, 5), range(n)):
            if power(h, k * r, x) == x:
                need(power(b, k, x) == x, "period did not transfer")
                counts["periods"] += 1
        for b2, g, s in stages:
            if b2 == h:
                need(all(b[g[x]] == power(g, r*s + 1, x) for x in range(n)), "two stages")
                counts["two_stages"] += 1
    return counts


if __name__ == "__main__":
    if sys.argv[1:] == ["--stdin"]:
        print(LEAN, end="")
    elif sys.argv[1:]:
        raise SystemExit("usage: replay.py [--stdin]")
    else:
        print(json.dumps(checks(), sort_keys=True))
