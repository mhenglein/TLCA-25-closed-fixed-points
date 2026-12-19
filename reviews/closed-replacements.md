# Checking the closed replacement example

19 December 2026 · [Argument](../notes/closed-replacements.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7866173662) · Base `5c266b2fd8bd3e85351fefb509486c8999d8b7a3`

## Proof review

* **Histories.** The proof search at a finite set of requests uses a joint hit. With no such hit each request has its own computable F-history. It is essential that (2) permits those histories. A fixed-set restriction alone does not suffice. Varying choices give the finite products with the *outermost* index zero. Statement (4) alone gives arbitrarily late hits, with no claim of eventual equality along arbitrary forward switching.
* **Syntax.** Independent review checked the seven and five head arguments, normality of the generators, [forward decoding](../formal/FrontierResearch/Generator.lean#L52) and use of the same installed parameters in the recursive X. The decoder uses the syntax of the inner list. Its call to the outer list is supplied via a wrapper argument. The variable there cannot be erased after a partial computation, since it is permanent in the decoded field. Replacing it by a term with head the bound field letter never creates a redex at the boundary. This matters for the proof about *every* reduct of (7).
* **Budget.** The left arm of a comparison, including the zero-round boundary, was checked separately. At the first full development the two tags become copies of the developed tag. The new J surface is exposed on a free continuation of that development. Thereafter even if a right print needs unbounded decoding work, a surviving whole wrapper witnesses a smaller comparison. There is no bound on the outer right arm. The verification of injectivity includes the entire exceptional block.
* **Changing an inner payload.** It is insufficient to cite only the global kernel at the outer root. Every requested forest is repeated at arbitrarily late indices. To exchange the root in a stage with a nonempty tail, one extra front puts it in a child with an empty tail at the next level. Only there use the transported link. Independent readings checked this correction, the single-exception induction and the fact that arbitrary closed changes still leave the requested slot distinguished by X.
* **Calls and tags.** A separate review checked the simultaneous marking at X and the infinite family at distinct normal tags. The first proof was sharpened to a uniform depth for all closed terminals at each C. A further reading checked the extension to arbitrary divergent tags. Changes inside the one designated W terminal can give a different right tag. Separation from all such W values is established before testing for equality between any two of them.

## Focused checks

In `formal/` with dependencies available, pipe the block below to `lake env lean --stdin` using one thread. The five axiom reports use only `propext` and `Quot.sound`.

* `exclude` is the descent with a set of possible source terms. It uses [directed budgets](../formal/FrontierResearch/Directed/Budget.lean#L54) and [the triangle](../formal/FrontierResearch/FastestPoint/Development.lean#L41). Its premises about the new field and finding a smaller comparison use the ordinary list proof. They have not been formalized.
* `mixed`, `cut` and `codes` check the literal call with independent closed labels, its full development and both code reductions. The hypothesis `dev q = q` holds for the installed normal codes. `uniform` checks the whole finite product test from (1) with B an arbitrary binary program implementing the product and k the total exponent.
* These checks do not constitute a kernel proof of the self-referential construction, the no-hit argument, cofinal presentations, closed count or any unrestricted spectrum claim.

```lean
import FrontierResearch.FastestPoint.Development
import FrontierResearch.Contexts
open FrontierResearch T Directed.Budget FastestPoint.Development
namespace Changes
local infixl:70 " ⋅ₗ " => T.app
set_option autoImplicit false
variable {A : Type} {s t x y z : T A} {n : Nat}

theorem saving (a : Compare (n+1) x y) (b : Red (dev x) z) : Compare n z y := by
  obtain ⟨w,c,e⟩ := a
  cases c with
  | more r v =>
    exact (Compare.left (show Compare n _ y from ⟨w,v,e⟩)
      ((Red.step (finish r) .refl).trans b))

theorem exclude (U : T A → Prop) (X : T A)
    (no : ∀ a, U a → ¬ Red X a)
    (cut : ∀ a, U a → ∃ b, Red (dev a) b ∧
        ∀ k, Compare k b X → ∃ c, U c ∧ Compare k c X)
    (a : T A) (u : U a) : ¬ Beta a X := by
  intro h
  obtain ⟨k,d⟩ := compareIff.mp h
  clear h
  induction k generalizing a with
  | zero =>
    obtain ⟨w,r,e⟩ := d
    cases r
    exact no _ u e
  | succ k ih =>
    obtain ⟨b,p,q⟩ := cut _ u
    obtain ⟨c,v,w⟩ := q _ (saving d p)
    exact ih c v w

def J : Closed := lam (lam (lam (lam (lam (lam
  (var (some (some (some (some none)))) ⋅ₗ lam (var none)))))))

def half (q t : Closed) : Closed :=
  lam (var none ⋅ₗ ren some J ⋅ₗ ren some q ⋅ₗ ren some t ⋅ₗ
    (var none ⋅ₗ var none))

def U (q t : Closed) := half q t ⋅ₗ half q t

theorem beta {m : T (Option A)} (x : T A) :
    Red (lam m ⋅ₗ x) (sub (plug x) m) :=
  .step (.root (.refl _) (.refl _)) .refl

theorem step (q l r : Closed) : Red (half q l ⋅ₗ half q r)
    (half q r ⋅ₗ J ⋅ₗ q ⋅ₗ l ⋅ₗ U q r) := by
  apply (beta _).trans
  simp only [sub,plug,cancel]
  exact .refl

theorem coeff (q r l : Closed) : Red (half q r ⋅ₗ J ⋅ₗ q ⋅ₗ l) (q ⋅ₗ ident) := by
  apply (Red.app (.app (beta _) .refl) .refl).trans
  simp only [sub,cancel,plug]
  apply (Red.app (.app (.app (.app (.app (beta _) .refl) .refl) .refl) .refl) .refl).trans
  apply (Red.app (.app (.app (.app (beta _) .refl) .refl) .refl) .refl).trans
  simp only [J,sub,up,plug,ren]
  apply (Red.app (.app (.app (beta _) .refl) .refl) .refl).trans
  simp only [sub,up,BohmSeed.shift,cancel]
  apply (Red.app (.app (beta _) .refl) .refl).trans
  simp only [sub,up,BohmSeed.shift,cancel]
  apply (Red.app (beta _) .refl).trans
  simp only [sub,up,BohmSeed.shift,cancel]
  apply (beta _).trans
  simp only [sub,up,cancel]
  exact .refl

theorem mixed (q l r : Closed) : Beta (half q l ⋅ₗ half q r) (U q r) :=
  ((step _ _ _).trans (.app (coeff q r l) .refl)).sound.trans
    ((step _ _ _).trans (.app (coeff q r r) .refl)).sound.symm

theorem cut (q t f : Closed) (normalQ : dev q = q) (decode : Red (q ⋅ₗ ident) f) :
    Red (dev (U q t)) (f ⋅ₗ U q (dev t)) := by
  have h : dev J = J := rfl
  have a : dev (U q t) =
      half q (dev t) ⋅ₗ J ⋅ₗ q ⋅ₗ dev t ⋅ₗ U q (dev t) := by
    unfold U half
    rw [dev]
    simp only [dev,devRen,h,normalQ,sub,cancel,plug]
  rw [a]
  exact .app ((coeff _ _ _).trans decode) .refl

def Q (d : Closed) : Closed :=
  lam (var none ⋅ₗ (var none ⋅ₗ ren some d ⋅ₗ ren some ident) ⋅ₗ ren some d)
def other (d : Closed) : Closed :=
  lam (var none ⋅ₗ (var none ⋅ₗ (var none ⋅ₗ ren some d ⋅ₗ ren some ident) ⋅ₗ ren some d))
theorem codes (d : Closed) :
    Red (Q d ⋅ₗ ident) (d ⋅ₗ ident ⋅ₗ d) ∧
    Red (other d ⋅ₗ ident) (d ⋅ₗ ident ⋅ₗ d) := by
  have e (u : Closed) : Red (ident ⋅ₗ u) u := beta _
  constructor
  · apply (beta _).trans
    simp only [sub,cancel,plug]
    exact .app ((e _).trans (.app (e _) .refl)) .refl
  · apply (beta _).trans
    simp only [sub,cancel,plug]
    exact (e _).trans (.app ((e _).trans (.app (e _) .refl)) .refl)

open Injective (it itAdd)
theorem uniform {F V X C : Closed}
    (absorb : ∀ h : Closed, Beta (h ⋅ₗ V) X →
       ∃ n, ∀ z : Closed, Beta (h ⋅ₗ it F n z) X)
    (x : Fixed F X) (c : Beta (C ⋅ₗ V) X) :
    ∃ m, ∀ (B : Closed) (k : Nat), m ≤ k →
      (∀ y : Closed, Beta (B ⋅ₗ V ⋅ₗ y) (it F k y)) →
      ∀ y : Closed, Beta (C ⋅ₗ (B ⋅ₗ X ⋅ₗ y)) X := by
  obtain ⟨m,r⟩ := absorb _ c
  refine ⟨m,?_⟩
  intro B k l g y
  let h : Closed := lam (ren some C ⋅ₗ (ren some B ⋅ₗ var none ⋅ₗ ren some y))
  have e (t : Closed) : Beta (h ⋅ₗ t) (C ⋅ₗ (B ⋅ₗ t ⋅ₗ y)) := by
    apply Beta.root.trans
    simp only [sub,cancel,plug]
    exact .refl
  have a : Beta (C ⋅ₗ it F k y) X := by
    have s : k = (k-m)+m := (Nat.sub_add_cancel l).symm
    rw [s,itAdd]
    exact r _
  obtain ⟨n,q⟩ := absorb _ ((e V).trans ((Beta.app .refl (g _)).trans a))
  have p : Beta (it F n X) X := by
    clear q
    induction n with
    | zero => exact .refl
    | succ i ih => exact (Beta.app .refl ih).trans x
  exact (e X).symm.trans ((Beta.app .refl p.symm).trans (q _))

#print axioms exclude
#print axioms mixed
#print axioms cut
#print axioms codes
#print axioms uniform
end Changes
```
