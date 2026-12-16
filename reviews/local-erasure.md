# Review of the shift, the image test and simultaneous changes

16 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7782932659) · [Argument](../notes/local-erasure.md) · Base 1a77c2eed6858b2561cd71f8981d355f9ed74f82 on codex/tlca-25-20261214.

**Status.** Ordinary proofs including nonnormal points. Two local dependencies checked by Lean below. Bounded traces check individual reductions. No full formal build, new formal file or publication work. The unrestricted finite count problem stays open.

## Independent checks and corrections

* The original proposed uniform bound on finite erasure depths already fails by [Open payloads §2](../notes/open-payloads.md#2-all-finite-erasure-depths). The change to the exact shift asks for equalities between successive observations and simultaneous control of their values, with a single input retained. The §1–2 review checked cancellation on **whole fields** at any r and the shift with both arguments free. S must take one state as its last argument for the pending case. The independent counter matters even with infinitely many fields since the first coordinate of L can be lost.
* For §§3–4 a separate review checked replay of the two substitutions when old sites occur under binders and t has arbitrary reductions. The local name in Ω ⟨a,t⟩ must still be in scope. Replacing z just by a single closed term does not prove this. At the join compare the pair **around** a and its second field. There is no need to decide equality of two entire tagged computations. The pair conclusion in §4 needs the erasure lemma of [Contractive tails](../notes/contractive-tails.md), not just unsolvability. A pair of projections alone need not give a pair.
* Two independent checks of §5 found ways to distinguish the depth-zero points by using a fresh argument. The proof of (6) uses an entire marked operand under R, tracking the open argument w when substitutions occur. The right side can be completed to a finished form at **one old field at a time**. An R inside a generator is off the path to that field. No assumption that X reaches a binder is used. A further check suggested the nested field order of (7). In the projection test exposing a head variable too early leaves a pending argument, hence the n binders are essential. No η rule is used.
* In §6 a review suggested the diamond after a comparison involving only two fixed points. Independent checks recovered the simultaneous version, reduced the tag requirement to two per operator and checked replacing surviving seeds under arbitrary enclosing abstractions. Each marked seed has normal halves and one internal step. Its reading needs X at generation **g+1**, not g. The common descendant can be outside the range of C. This is why (8) tracks the score on abstractions of arbitrary finished forests. One cannot directly cancel through an arbitrary zigzag of labels. Mere absence of outgoing changes from a normal form separates different normal forms. For actual isolation the reverse implication uses the open cut and perpendicularity from [C013](../research/claims/C013.md).
* The normal-generator calculation is for literal syntax. The conclusion in Γ does not allow cancellation of arbitrary closed injections. The proof for nested observers needs no membership test in Γ. It uses only that two periodic answers are equated and that the specified lists and projections still cancel.

## Finite traces

From the root run `python3.12 -B experiments/local-erasure/trace.py | diff - results/local-erasure/check.json`. [Source](../experiments/local-erasure/trace.py) and [output](../results/local-erasure/check.json). Python 3.12.4 with identical results on 3.13.13. No random inputs. At every contraction compare de Bruijn substitution against [independent fresh names](../experiments/fixed-descent/control.py) via the [existing driver](../experiments/regular-separation/probe.py). A head segment has limit 80, a normal form search 200. Exhaustion raises an error.

For both J and L take sample programs t I I and t I I I agreeing at numerals. For L use F = Ω. Test (1) on 16 pairs each, including open inputs and Ω. Decode r₀ through r₈. For n from 1 through 4 test (6) at the n-fold image of a free variable, I and Ω. Test the two old fields of (7) for n from 1 through 5 on all the corresponding projections and one projection with one extra binder. The 1,634 contraction checks give 32 shifts, 18 indices, 24 finite image equations, 30 projection tests and 10 unequal normal controls. No contractivity assumption is made on the sample printer. These calculations check the forward shapes and field order. They cannot test exhaustiveness or arbitrary histories.

SHA-256

```
1c03f70510886297db14587b6895ff2f92c82421b957fd85aa470a9b2366ec0f  experiments/fixed-descent/control.py
d410c4978ede2e9ac681f66f6e0c35c59d3935a39b7415149bd6c11fbe77f67b  experiments/regular-separation/probe.py
0f0c19e5acf19c557cc4fee1c13c45a8a3b9bf40084de28b4f94166b8e3ea10a  experiments/local-erasure/trace.py
20409d8f46bc03846cdf6e2592824655127f9c47be2c702ed2022f42d593d6c1  results/local-erasure/check.json
```

## Lean check

From the formal directory use `lake env lean --stdin` for each block with LEAN_NUM_THREADS=1 and the pinned Lean 4.33.1. Each passed. The four axiom reports gave propext and Quot.sound.

First, for the [mask relation](../formal/FrontierResearch/Recurrence.lean) allowing independent changes to spines with head x, if the original term is convertible to a renaming avoiding x, the altered term is convertible to the same result. This permits a new term in the local scope of a site. The converse for the particular Ω insertions is an ordinary argument.

```lean
import FrontierResearch.Recurrence
namespace FrontierResearch.LocalErase
open T Factor BohmView Recurrence
variable {A B : Type} {m n : T A} {x : A} {f : B → A}

theorem clean (z : T B) (e : ∀ i, f i ≠ x) (h : Mask x (ren f z) n) :
    n = ren f z := by
  induction z generalizing A with
  | var b =>
    cases h with
    | hide p => exact (noFreshHead (var b) e p).elim
    | var => rfl
  | app l r il ir =>
    cases h with
    | hide p => exact (noFreshHead (app l r) e p).elim
    | app u v => rw [il e u,ir e v]; rfl
  | lam t ih =>
    cases h with
    | hide p => cases p
    | lam u =>
      have a : ∀ i, Option.map f i ≠ some x := by
        intro i
        cases i with
        | none => simp
        | some i => simpa using e i
      rw [ih a u]; rfl

theorem transfer (z : T B) (e : ∀ i, f i ≠ x) (h : Mask x m n)
    (a : Beta m (ren f z)) : Beta n (ren f z) := by
  obtain ⟨_,p,q⟩ := churchRosser.mp a
  obtain ⟨v,_,rfl⟩ := unrename z q
  obtain ⟨_,r,d⟩ := push h p
  rw [clean v e d] at r
  exact churchRosser.mpr ⟨_,r,q⟩
#print axioms transfer
end FrontierResearch.LocalErase
```

Second, check the [literal tagged calls](../formal/FrontierResearch/Probes.lean#L261). The first statement reads a generation, the second checks one unfolding, and the last identifies an unchanged seed. These do not formalize the residual diamond or the forest score.

```lean
import FrontierResearch.Probes
namespace FrontierResearch.LocalRead
open T Factor BohmView BohmSeed Bohm Probes
local infixl:70 " ·ₗ " => T.app
variable {F : Closed} {X : Nat → Closed}
def mark (X : Nat → Closed) (g : Nat) := const (pack (X (g+1)))
theorem call (h : ∀ i, Beta (F ·ₗ X (i+1)) (X i)) (i g : Nat) :
    Beta (read (compile F) (mark X g ·ₗ tag i)) (X g) :=
  (readCongr _ (constApply (pack (X (g+1))) (tag i))).trans ((readPack F _).trans (h g))
theorem turn (h : ∀ i, Beta (F ·ₗ X (i+1)) (X i)) (i g : Nat) :
    Beta (layer (compile F) i (mark X (g+1))) (mark X g) :=
  constCongr (packCongr (call h i (g+1)))
theorem restore (F : Closed) (i : Nat) :
    Beta (seed (compile F) i : Closed) (const (pack (sol F i))) :=
  (seedConst _ _).trans (constCongr (packSol F i).symm)
#print axioms call
#print axioms turn
#print axioms restore
end FrontierResearch.LocalRead
```
