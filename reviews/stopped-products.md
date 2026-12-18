# Review of the stopped product test

18 December 2026 · [Proof](../notes/stopped-products.md) · [Issue](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7845289225)

**Status.** The comparison through one arbitrary name and the finite support test are ordinary proofs. Neither separation in the stopped construction nor the full idempotent count is established. [TLCA 25](../research/problem.md) is open.

## Independent checks

One review developed the finite equation argument independently with direct joins. The extension to a single intervening term requires synchronizing readings of a common source. A second review checked the variable cut against opaque tails, unsupplied operands and a possible change of level. The width argument compares lengths only **after** isolating the common suffix. Applying it to initial lengths would overlook different numbers of back expansions.

A third review found a risk in the unguarded packet compiler. A partially assembled application could duplicate the next, expensive argument even before the next supply. The implementation in the argument uses inert builders and a final I. The reviewer checked projection after stripping, the unreleased case, exterior costs and the interface to the synchronization proof. The text now specifies guards in both print programs. The independent reader of the final comparison and bit arguments found no outstanding defect. The chain through actual names remains a gap.

## Literal example

Run at the repository root with Python 3.12.

```sh
python3.12 -B experiments/stopped-products/forks.py
```

The [script](../experiments/stopped-products/forks.py) uses E = P(1) and Q(t) = t (λw.P(1)) P(z) for §5. These programs already meet the print bound. It checks the 6-cost common target and the three targets of costs 3,0,3 by exact reductions, including the simulations under the translation. The calculation also uses a divergent self-loop under a binder. All paths use de Bruijn substitution and a separate implementation with fresh bound names. From D(1) it checks all one-step extensions down to depth six, deduplicating terms, including reductions with supplies pending. This checks a prefix of this example only. It does not infer a lower bound by search.

    {"bounded_reducts": 2011, "checked_steps": 4907, "common_cost": 6, "max_starts": 6, "three_target_costs": [3, 0, 3]}

## Focused Lean question

Does the translation in §5 really simulate all β reductions, including substitutions under binders, and give the two intervening terms for any equality? The following stdin test uses the repository's parallel reduction closure. Short forbids even a subterm headed by a variable with two arguments, enough to exclude the six-binder pattern. It does not cover the converse lower bound or the list proof.

```lean
import FrontierResearch
open FrontierResearch FrontierResearch.T
namespace TwoBridges
variable {A B : Type} {u v : T A}

def idt : T A := lam (var none)
def mark {A : Type} : T A → T A
  | var x => var x
  | app a b => app idt (app (mark a) (mark b))
  | lam a => lam (mark a)

def Short {A : Type} : T A → Prop
  | var _ => True
  | lam a => Short a
  | app a b => Short a ∧ Short b ∧ ∀ x y, a ≠ app (var x) y

theorem short (u : T A) : Short (mark u) := by
  induction u with
  | var => trivial
  | lam _ h => exact h
  | app a b h k =>
    rw [mark,Short]
    refine ⟨True.intro, ?_, by intro x y; simp only [idt, ne_eq, reduceCtorEq, not_false_eq_true]⟩
    rw [Short]
    refine ⟨h, k, ?_⟩
    intro x y
    cases a <;> simp [mark,idt]

theorem mr (a : T A) (r : A → B) :
    mark (ren r a) = ren r (mark a) := by
  induction a generalizing B with
  | var => rfl
  | lam _ h => simp only [ren,mark,h]
  | app _ _ h k => simp only [mark,ren,h,k]; rfl

theorem ms (a : T A) (s : A → T B) :
    mark (sub s a) = sub (fun x => mark (s x)) (mark a) := by
  induction a generalizing B with
  | var => rfl
  | lam _ h =>
    simp only [sub,mark,h]
    congr 2
    funext x
    cases x with
    | none => rfl
    | some z => exact mr _ _
  | app _ _ h k => simp only [mark,sub,h,k]; rfl

theorem mp (a : T (Option A)) :
    mark (sub (plug v) a) = sub (plug (mark v)) (mark a) := by
  rw [ms]
  congr 1
  funext x
  cases x <;> rfl

theorem unmark (a : T A) : Red (app idt a) a :=
  .step (Par.root (m := var none) (.refl _) (.refl _)) .refl

theorem forget (a : T A) : Red (mark a) a := by
  induction a with
  | var => exact .refl
  | lam _ h => exact .lam h
  | app a b h k => exact (unmark _).trans (h.app k)

theorem same (h : Par u v) : Red (mark u) (mark v) := by
  induction h with
  | var => exact .refl
  | lam _ a => exact .lam a
  | app _ _ a b => exact .app .refl (a.app b)
  | root _ _ a b =>
    rw [mp]
    exact (unmark _).trans ((a.lam.app b).trans
      (.step (.root (.refl _) (.refl _)) .refl))

theorem sim (h : Red u v) : Red (mark u) (mark v) := by
  induction h with
  | refl => exact .refl
  | step p _ h => exact (same p).trans h

theorem bridges (h : Beta u v) :
    ∃ l r t, Red l u ∧ Red r v ∧ Red l t ∧ Red r t ∧ Short t := by
  obtain ⟨t, a, b⟩ := churchRosser.mp h
  exact ⟨_,_,_, forget u, forget v, sim a, sim b, short t⟩

#print axioms TwoBridges.bridges
end TwoBridges
```

Run from the repository root with the pinned toolchain.

```sh
cd formal
sed -n '/^```lean$/,/^```$/p' ../reviews/stopped-products.md | sed '1d;$d' | lake env lean --stdin
```

The audit reports only the standard propext and Quot.sound dependencies for TwoBridges.bridges. No extra declarations are added to the formal library.
