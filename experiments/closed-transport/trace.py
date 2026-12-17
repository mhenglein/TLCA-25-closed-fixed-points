"""Exact de Bruijn checks of stage recovery and the cost direction."""
from collections import Counter
from itertools import product
import json
from pathlib import Path
from runpy import run_path
import sys


base = run_path(str(Path(__file__).resolve().parents[1] / "fixed-endpoint/trace.py"))
app, lam, pair, star, one, walk, redex, normal, I, K, omega = (
    base[k] for k in "app lam pair star one walk redex normal I K omega".split())
counts = Counter()
second = lam(2, 0)


def need(ok, why):
    if not ok:
        raise AssertionError(why)


def guard(t, k):
    if isinstance(t, int):
        return t
    if len(t) == 1:
        return lam(1, guard(t[0], k+1))
    return app(k, guard(t[0], k), guard(t[1], k))


def head(t):
    p, s = (), t
    while not redex(s):
        need(isinstance(s, tuple) and len(s) == 2, "no head")
        p, s = p+(0,), s[0]
    counts["head_steps"] += 1
    return one(t, p)


def strip(t, expected):
    # Use the shape of the original program to select exactly the guards.
    todo = [((), expected)]
    while todo:
        p, s = todo.pop()
        if isinstance(s, int):
            continue
        if len(s) == 2:
            t = one(t, p+(0,))
            counts["stripped"] += 1
        todo.extend((p+(i,), child) for i, child in enumerate(s))
    need(t == expected, "over-reduced result")
    return t


def stages():
    d = lam(3, app(1, I, 1, 0, 2))
    samples = I, omega, app(I, omega), app(omega, I), lam(1, app(I, 0))
    for x, y in product(samples, repeat=2):
        # Two-state test. K means fail once, second means succeed.
        result = pair(x, y)
        program = lam(3, app(1, app(0, 0, 2, second), result))
        code = lam(1, guard(program, 0))
        need(normal(d) and normal(code), "stage code")
        w = [app(d, d, code, state) for state in (K, second)]
        for k, t in enumerate(w):
            need(sum(redex(s) for _, s in walk(t)) == 1, "stage redex")
            for _ in range(3):
                t = head(t)
            need(t[0][0][0][0] == code, "code head")
            t = one(t, (0, 0, 0))
            first = strip(t[0][0][0], program)
            t = app(first, t[0][0][1], t[0][1], t[1])
            for _ in range(5):
                t = head(t)
            need(t == (w[1] if k == 0 else result), "wrong branch")
            counts["stages"] += 1
        for selector, a in ((K, x), (second, y)):
            t = app(result, selector)
            for _ in range(3):
                t = head(t)
            need(t == a, "not literal")
            counts["selected"] += 1


def serial():
    # Nonnormal, divergent first field. Only the outer pair is inspected.
    a = app(omega, app(I, app(omega, I)))
    p = pair(a, I)
    h = lam(1, app(0, lam(2, p)))
    for n in range(1, 25):
        t = p
        for _ in range(n):
            t = app(h, t)
        for _ in range(3*n+1):
            need(len(t) == 2, "early binder")
            t = star(t)
            counts["serial_developments"] += 1
        need(t == star(p), "late binder")


STDIN = r"""import FrontierResearch.Directed.Budget
open FrontierResearch FrontierResearch.T FrontierResearch.Directed.Budget

theorem idle {B : Type} {u v : T B} (h : Rounds 0 u v) : u = v := by
  cases h
  rfl

theorem together {A B : Type} {m n : T A} {s t : A → T B} {b : Nat}
    (p : Rounds b m n) (q : ∀ i, Rounds b (s i) (t i)) :
    Rounds b (sub s m) (sub t n) := by
  induction p generalizing s with
  | done =>
    have e : s = t := by
      funext i
      exact idle (q i)
    rw [e]
    exact .done
  | @more b x y z h g ih =>
    have a (i : A) : ∃ v, Par (s i) v ∧ Rounds b v (t i) := by
      have k := q i
      cases k with
      | more l r => exact ⟨_,l,r⟩
    let v := fun i => Classical.choose (a i)
    exact .more (Par.subst h (fun i => (Classical.choose_spec (a i)).1))
        (ih (s := v) (fun i => (Classical.choose_spec (a i)).2))

variable {I A : Type}

def run (L : List (I → T I)) (x : I → T A) : I → T A :=
  match L with
  | [] => x
  | f :: fs => fun i => sub (run fs x) (f i)

theorem fillRed (w : T I) {s t : I → T A} (r : ∀ j, Red (s j) (t j)) :
    Red (sub s w) (sub t w) := by
  induction w generalizing A with
  | var j => exact r j
  | app _ _ l k => exact (l r).app (k r)
  | lam _ h =>
    apply Red.lam
    apply h
    intro j
    cases j with
    | none => exact .refl
    | some j =>
      obtain ⟨_,p⟩ := count (r j)
      exact erase (FrontierResearch.Directed.Budget.map (ren some)
        (fun e => e.rename some) p)

inductive Pairwise {α : Type 1} (R : α → α → Prop) : List α → List α → Prop where
  | nil : Pairwise R [] []
  | cons {a b u v} : R a b → Pairwise R u v → Pairwise R (a::u) (b::v)

theorem blocks {X Y : I → T A} {b c : Nat}
    (ret : ∀ i, Compare b (Y i) (X i))
    (U P : List (I → T I))
    (h : Pairwise (fun (f g : I → T I) => (∀ i, Rounds c (f i) (g i)) ∧
      (∀ i, Red (Y i) (sub X (g i)))) U P) :
    ∀ i, Compare (c + U.length * b) (run U X i) (X i) := by
  have both : (∀ i, Rounds c (run U X i) (run P X i)) ∧
      (∀ i, Compare (U.length * b) (run P X i) (X i)) := by
    induction h with
    | nil =>
      constructor
      · exact fun i => pad .done (Nat.zero_le _)
      · simp only [List.length_nil,Nat.zero_mul]
        exact fun i => ⟨_,.done,.refl⟩
    | @cons f g fs gs a tail ih =>
      refine ⟨fun i => together (a.1 i) ih.1, ?_⟩
      intro i
      rw [List.length_cons, Nat.succ_mul]
      apply Compare.right _ ((ret i).left (a.2 i))
      let z := fun j => Classical.choose (ih.2 j)
      have p : ∀ j, Rounds (fs.length*b) (run gs X j) (z j) :=
        fun j => (Classical.choose_spec (ih.2 j)).1
      have q : ∀ j, Red (X j) (z j) :=
        fun j => (Classical.choose_spec (ih.2 j)).2
      refine ⟨_, together (pad (.done (m := g i)) (Nat.zero_le _)) p, ?_⟩
      exact fillRed (g i) q
  intro i
  exact (Compare.right (m := run U X i) ⟨_,both.1 i,.refl⟩ (both.2 i))

#print axioms blocks
"""


if __name__ == "__main__":
    if sys.argv[1:] == ["--stdin"]:
        print(STDIN)
    elif not sys.argv[1:]:
        stages()
        serial()
        print(json.dumps(counts, sort_keys=True))
    else:
        raise SystemExit("usage: trace.py [--stdin]")
