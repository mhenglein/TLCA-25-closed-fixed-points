# Selections correct on the image · Lean input

28 December 2026 · [Reproduction](section-replay.md) · [Scope](sections.md)

After [Shape](Shape.md) and [Selector](Selector.md). Includes the correction to the original selection test. Compare the independent [Domain](Domain.md) calculation.

SHA-256 `eca5dd73a4722794095be33fb9aca93a825872e72b911cd8c51f1d8cd8149fa0`

```lean
/- The elementary diagonal obstruction applies to every closed section.
It does not classify the full row. -/
namespace FrontierResearch.CurriedCheck
open FrontierResearch T Factor Injective
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {V f k C H : Closed}

theorem diagonalSection (only : ∀ t, Fixed (V ·ₗ t) t → Beta t k)
    (s : ∀ t, Fixed (V ·ₗ t) (f ·ₗ t)) : Beta (f ·ₗ k) k := by
  let t := point f
  have p : Beta (f ·ₗ t) t := pointFixed f
  have a : Fixed (V ·ₗ t) t := (Beta.app .refl p.symm).trans ((s t).trans p)
  have e := only t a
  exact (Beta.app .refl e).symm.trans (p.trans e)

theorem candidateSection (c : Collapse C k)
    (s : ∀ t, Fixed (V0 C ·ₗ t) (f ·ₗ t)) : Beta (f ·ₗ k) k := by
  apply diagonalSection _ s
  intro t p
  exact p.symm.trans ((V0Apply C t t).trans (c _ _ (constApply t t)))

def tailProgram (C H f : Closed) := lam
  (ren some C ·ₗ box (ren some H) (box (ren some f ·ₗ var none) (var none)))

theorem liftSection (law : Feedback.Law V C H) (c : Collapse C k)
    (s : ∀ t, Fixed (V ·ₗ t) (f ·ₗ t)) : Fixed H (box (f ·ₗ k) k) := by
  let g := tailProgram C H f
  let w := point g
  let x := box (f ·ₗ w) w
  have e : Beta (g ·ₗ w) (C ·ₗ box H x) := by
    refine Beta.trans Beta.root ?_
    simp only [x,subBox,sub,cancel,plug]
    exact .refl
  have d : Beta (C ·ₗ box H x) w := e.symm.trans (pointFixed g)
  have a : Fixed H x :=
    (law x).trans (boxCongr ((Beta.app (Beta.app .refl (sndBox _ _)) (fstBox _ _)).trans (s w)) d)
  have b := d.symm.trans (c H x a)
  have r : Beta x (box (f ·ₗ k) k) := boxCongr (.app .refl b) b
  exact (Beta.app .refl r.symm).trans (a.trans r)

theorem candidateSurvives (law : Feedback.Law (V0 C) C H) (c : Collapse C k) :
    Fixed H (box k k) := by
  have a := liftSection law c (V0Section C)
  have b := candidateSection c (V0Section C)
  have r : Beta (box (selector (V0 C) ·ₗ k) k) (box k k) := boxCongr b .refl
  exact (Beta.app .refl r.symm).trans (a.trans r)

#print axioms diagonalSection
#print axioms candidateSection
#print axioms liftSection
#print axioms candidateSurvives
end FrontierResearch.CurriedCheck

/- The point need only lie in the domain of the proposed section
after *one* application of V. -/
namespace FrontierResearch.CurriedCheck
open FrontierResearch T Factor Injective
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {V f k C H : Closed}

def nextChoice (V f : Closed) := lam
  (ren some V ·ₗ var none ·ₗ (ren some f ·ₗ var none))

theorem diagonalRestricted (dom : Closed → Prop)
    (into : ∀ t z x, Beta (V ·ₗ t ·ₗ z) x → dom x)
    (only : ∀ t, Fixed (V ·ₗ t) t → Beta t k)
    (s : ∀ t, dom t → Fixed (V ·ₗ t) (f ·ₗ t)) : Beta (f ·ₗ k) k := by
  let g := nextChoice V f
  let t := point g
  have u : Beta (g ·ₗ t) (V ·ₗ t ·ₗ (f ·ₗ t)) := by
    refine Beta.trans Beta.root ?_
    simp only [sub,plug,cancel]
    exact .refl
  have e := u.symm.trans (pointFixed g)
  have d := s _ (into _ _ _ e)
  have a : Beta (f ·ₗ t) t := d.symm.trans e
  have et := only t ((Beta.app .refl a.symm).trans e)
  exact (Beta.app .refl et).symm.trans (a.trans et)

def Image (C w : Closed) : Prop := ∃ h x, Beta (C ·ₗ box h x) w

theorem candidateImage (c : Collapse C k)
    (s : ∀ t, Image C t → Fixed (V0 C ·ₗ t) (f ·ₗ t)) : Beta (f ·ₗ k) k := by
  apply diagonalRestricted _ _ _ s
  · intro t z x e
    exact ⟨_,_,(V0Apply C t z).symm.trans e⟩
  intro t p
  exact p.symm.trans ((V0Apply C t t).trans (c _ _ (constApply t t)))

#print axioms diagonalRestricted
#print axioms candidateImage
end FrontierResearch.CurriedCheck
```
