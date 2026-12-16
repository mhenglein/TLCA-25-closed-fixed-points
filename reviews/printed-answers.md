# Review of two classes of printed answers

16 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7784676129) · [Argument](../notes/printed-answers.md) · Base fba88bd3e729b4e35417049a70ad22dad6cc3e74 on codex/tlca-25-20261214.

**Status.** Ordinary proof of an infinite example. The distinction holds even with universal D. In that case the number of printed classes is exactly two. The count on arbitrary closed fixed points of that example is countably infinite. The original spectrum is open.

## Checks and revisions

* A first plan printed numeral arguments for just one literal call. Independent review pointed out that the same fixed equation holds on all tags and that permuting an argument can already give another family. Covering every tag repairs the first gap only. The present Y answers the second objection for the new menus. Another proposed escape used an explicit abstraction on the recursive call. The proof here needs no η step.
* The two tests are used exactly at a variable h, with nested periods by [A108](../notes/closed-choices.md). We initially considered adding a proof of fixedness at F to each odd trial. The successor q recovered from the two tests itself passes, so the menu suffices without that extra condition. For the separation direction every odd print with its actual index k has the syntax p(F). Conversion to a specialization with the same value would be insufficient to ensure a smaller endpoint. The guard only affects p.
* One incorrect test is recorded in §5. An independent check of the new order and measure confirmed the arity count after t. At the extra possible collision with N check the head of the recursive call **before** any tuple member has been supplied. In a separate check on initial stops it mattered that the marked F was literally an abstraction with a second binder, not an arbitrary program computing that abstraction. Restoring the readings of consumed arguments must allow substitutions from outside.
* The estimate at pending stages was checked separately. At arity one the old wrapper has moved under z. Comparing actual tails alone would miss it. Opening the two bodies leaves one new child with the old payload, a fresh terminal of zero score and the new root offset exactly cancelled. The compressed size decreases into these bodies since they cannot be normal by [C019](../research/claims/C019.md). The deterministic cycle at a forest never reaches a weak head normal form. The same holds for its reducts by confluence.
* The score can use the indicator of a single colour even if that is also the colour of many raw prints. Each expansion adds exactly the offset for its level. There is no computability condition on the score. The last separation argument uses no assumption of an upper bound on the fixed set. F injectivity is proved independently with β-invariant weights.

## Finite traces

Run `python3.12 -B experiments/printed-answers/trace.py | diff - results/printed-answers/check.json` at the root. [Source](../experiments/printed-answers/trace.py) and [output](../results/printed-answers/check.json). Python 3.12.4 and 3.13.13 gave identical results. No random inputs.

Each of 378 contractions is checked by de Bruijn substitution and by [independent fresh names](../experiments/fixed-descent/control.py) through the [existing driver](../experiments/regular-separation/probe.py). Use fixed sample menus with even outputs I,K as tags and the guarded Turing choice at the odd level. Check normal atoms, eight literal returns over I,K,Ω,I K and all 52 noninitial pending stops. Test each such head also after every single internal contraction, 118 cases. The two levels test (1), the pending tail and the fresh terminal with literal expanded successors. A first check miscounted the odd choice by one. Six steps stop at the F application, seven reach its first binder. These are finite forward checks only. They do not instantiate the universal enumerators or decide inequivalence.

SHA-256

```
1c03f70510886297db14587b6895ff2f92c82421b957fd85aa470a9b2366ec0f  experiments/fixed-descent/control.py
d410c4978ede2e9ac681f66f6e0c35c59d3935a39b7415149bd6c11fbe77f67b  experiments/regular-separation/probe.py
e62d7d4b390747940e8e8c83ff791a240dc4af310f1f03cf097c853c98a7231d  experiments/printed-answers/trace.py
92ffcda5264ee1b2429060122b6356eaa043350411640a011754c95ddfa5d07d  results/printed-answers/check.json
```

## Lean stdin

From the formal directory use `lake env lean --stdin` with the pinned Lean 4.33.1 and LEAN_NUM_THREADS=1. The final report for smaller gave propext, Classical.choice and Quot.sound. No full formal build.

Using the repository's [terms and substitution](../formal/FrontierResearch.lean), compress the closed abstractions selected by any predicate P. Substituting variables or such atoms cannot raise cost. In particular the contraction in §4 strictly lowers cost under the two hypotheses checked there. A first attempted proof wrongly compared the actual open terms before and after changing variable types. The repair transports atom membership to the target type. The Lean check covers this measure argument only.

```lean
import FrontierResearch
namespace FrontierResearch.Printed
open T
open scoped Classical
variable (P : T Empty → Prop) {A B : Type}

def atom (t : T A) : Prop := ∃ q, P q ∧ t = ren Empty.elim q

noncomputable def cost {A : Type} : T A → Nat
  | var _ => 1
  | app m n => cost m + cost n + 1
  | lam m => if atom P (lam m) then 1 else cost m + 1

def unitTerm (t : T A) : Prop := (∃ x, t = var x) ∨
  (∃ m, t = lam m ∧ atom P t)

theorem unitCost {t : T A} (h : unitTerm P t) : cost P t = 1 := by
  rcases h with ⟨x,rfl⟩ | ⟨m,rfl,h⟩ <;> simp_all [cost]

theorem unitUp {s : A → T B} (h : ∀ x, unitTerm P (s x)) :
    ∀ x, unitTerm P (up s x) := by
  rintro (_|x)
  · exact .inl ⟨none,rfl⟩
  · rcases h x with ⟨y,e⟩ | ⟨m,e,q,hq,h'⟩
    · exact .inl ⟨some y, by rw [up,e,ren]⟩
    · right
      refine ⟨_, by rw [up,e,ren], q, hq, ?_⟩
      rw [up,h',renRen]
      congr 1
      funext i
      exact i.elim

theorem subCost (m : T A) (s : A → T B) (h : ∀ x, unitTerm P (s x)) :
    cost P (sub s m) ≤ cost P m := by
  induction m generalizing B with
  | var x => simp [sub, cost, unitCost P (h x)]
  | app a b i j =>
    simp only [sub,cost]
    exact Nat.add_le_add (Nat.add_le_add (i s h) (j s h)) (by decide)
  | lam a i =>
    by_cases hc : atom P (lam a)
    · obtain ⟨q, hq, e⟩ := hc
      have ht : atom P (sub s (lam a)) := by
        refine ⟨q, hq, ?_⟩
        rw [e,subRen,← subId (ren Empty.elim q),subRen]
        congr 1
        funext x
        exact x.elim
      rw [sub] at ht
      simp [sub,cost,ht,show atom P (lam a) from ⟨q,hq,e⟩]
    · have ih := i (up s) (unitUp P h)
      simp only [sub, cost, if_neg hc]
      split <;> omega

theorem smaller (a : T (Option A)) (t : T A)
    (hc : ¬ atom P (lam a)) (h : unitTerm P t) :
    cost P (sub (plug t) a) < cost P (app (lam a) t) := by
  have hp : ∀ x, unitTerm P (plug t x) := by
    rintro (_|x)
    · exact h
    · exact .inl ⟨x,rfl⟩
  have := subCost P a _ hp
  simp only [cost, if_neg hc]
  omega
#print axioms smaller
end FrontierResearch.Printed
```
