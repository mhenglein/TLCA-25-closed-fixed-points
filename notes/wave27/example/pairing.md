# pairing · Lean input

All closed fixed terms of the componentwise operator and inheritance of infinitude. Passed with warnings treated as errors.

[Transcript](../../../results/wave27/example/pairing.txt) · [Replay](../README.md#replay) · SHA-256 `830102a965e5c016159c9d168724fcc27381f5b2abfead00c3a53e918d20a733`

```lean
import FrontierResearch.Spectrum

/-! A paired operator combines two fixed-point tests in one lambda term.
    This is a control for the finite-construction route.  It proves the
    exact product law, so pairing cannot remove extra fixed points from
    either component. -/
namespace FrontierResearch.Wave27Pairing
open T Factor Projection
open Injective (box boxCongr fst snd fstBox sndBox project)
open Spectrum (step stepIff fixedCongr)
local infixl:70 " ·ₗ " => T.app

variable {P Q X Y : Closed}

def pairOp (P Q : Closed) : Closed :=
  step (const P) (const Q) ·ₗ ident

theorem constLeft (P X : Closed) : Beta (const P ·ₗ X) P :=
  constApply P X

theorem pairApply (P Q X : Closed) :
    Beta (pairOp P Q ·ₗ X) (box (P ·ₗ fst X) (Q ·ₗ snd X)) := by
  unfold pairOp
  apply Beta.trans (Spectrum.stepApply (const P) (const Q) ident X)
  apply boxCongr
  · exact (Beta.app (constApply P ident) .refl).trans .refl
  · exact (Beta.app (constApply Q (fst X)) .refl).trans .refl

theorem pairFixedIff (P Q X : Closed) :
    Fixed (pairOp P Q) X ↔
      ∃ x y : Closed, Beta X (box x y) ∧ Fixed P x ∧ Fixed Q y := by
  change Fixed (step (const P) (const Q) ·ₗ ident) X ↔ _
  rw [Spectrum.stepIff]
  constructor
  · rintro ⟨x,y,hx,hp,hq⟩
    refine ⟨x,y,hx,?_,?_⟩
    · have hp0 : Beta (const P ·ₗ ident) P := constApply P ident
      exact (fixedCongr hp0 .refl).mp hp
    · have hq0 : Beta (const Q ·ₗ x) Q := constApply Q x
      exact (fixedCongr hq0 .refl).mp hq
  · rintro ⟨x,y,hxy,hp,hq⟩
    refine ⟨x,y,hxy,?_,?_⟩
    · have hp0 : Beta (const P ·ₗ ident) P := constApply P ident
      exact (fixedCongr hp0 .refl).mpr hp
    · have hq0 : Beta (const Q ·ₗ x) Q := constApply Q x
      exact (fixedCongr hq0 .refl).mpr hq

theorem pairFixed (hp : Fixed P X) (hq : Fixed Q Y) :
    Fixed (pairOp P Q) (box X Y) := by
  exact pairFixedIff P Q _ |>.mpr ⟨X,Y,.refl,hp,hq⟩

theorem pairSeparation {X Y : Closed}
    (h : ¬ Beta X Y) : ¬ Beta (box X Q) (box Y Q) := by
  intro e
  exact h ((project e).1)

theorem pairInfiniteLeft (u : Nat → Closed)
    (hu : ∀ i, Fixed P (u i))
    (hd : ∀ i j, Beta (u i) (u j) → i = j)
    (hq : Fixed Q Y) :
    Infinite (pairOp P Q) := by
  refine ⟨fun i => box (u i) Y, ?_, ?_⟩
  · intro i
    exact pairFixed (hu i) hq
  · intro i j e
    have q := (project e).1
    exact hd i j q

theorem pairInfiniteRight (u : Nat → Closed)
    (hu : ∀ i, Fixed Q (u i))
    (hd : ∀ i j, Beta (u i) (u j) → i = j)
    (hp : Fixed P X) :
    Infinite (pairOp P Q) := by
  refine ⟨fun i => box X (u i), ?_, ?_⟩
  · intro i
    exact pairFixed hp (hu i)
  · intro i j e
    have q := (project e).2
    exact hd i j q

theorem pairGrid (u v : Nat → Closed)
    (hu : ∀ i, Fixed P (u i)) (hv : ∀ j, Fixed Q (v j))
    (hdu : ∀ i j, Beta (u i) (u j) → i = j)
    (hdv : ∀ i j, Beta (v i) (v j) → i = j) :
    (∀ i j, Fixed (pairOp P Q) (box (u i) (v j))) ∧
      (∀ i j k l, Beta (box (u i) (v j)) (box (u k) (v l)) →
        i = k ∧ j = l) := by
  constructor
  · intro i j
    exact pairFixed (hu i) (hv j)
  · intro i j k l e
    exact ⟨hdu i k (project e).1, hdv j l (project e).2⟩

theorem explicitControl : Infinite (pairOp ident (const ident)) := by
  obtain ⟨u,hu,hd⟩ := identityInfinite
  exact pairInfiniteLeft u hu hd (constApply ident ident)

#print axioms pairFixedIff
#print axioms pairInfiniteLeft
#print axioms pairInfiniteRight
#print axioms explicitControl
end FrontierResearch.Wave27Pairing
```
