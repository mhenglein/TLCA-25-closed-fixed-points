import FrontierResearch.AnchoredTags.Outer

/-! The induction allows whole families of diagonal returns. Their pending
operators must avoid a slot constructor with one argument supplied. -/
namespace FrontierResearch.AnchoredTags.Pool
open T Stages LiteralReturn Recurrence Slots Probe Outer
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {c : Stages.Data} {X Y P Q R u v x y : Closed}
local infixl:70 " ·ₗ " => T.app

open TwoClasses.Return (encSmaller)

theorem drain (h : Red (wrap X) R) : ∃ z, Red X z ∧ R = wrap z := by
  generalize e : wrap X = v at h
  induction h generalizing X with
  | refl => exact ⟨_,.refl,e.symm⟩
  | step j _ ih =>
    cases e
    obtain ⟨_,l,rfl⟩ := wrapStep j
    obtain ⟨_,d,b⟩ := ih rfl
    exact ⟨_,.step l d,b⟩

theorem lower (l : Red (wrap (enc X Y)) R) (r : Red (wrap (enc u v)) R) :
    Shorten.Smaller X u R := by
  obtain ⟨_,a,rfl⟩ := drain l
  obtain ⟨_,b,e⟩ := drain r
  cases wrapInj e
  exact weaken (encSmaller a b) (by rw [ReturnedArguments.Mass.cover]; omega)

theorem mix (f : Front X Y R) (r : Red (wrap x) R) : False := by
  obtain ⟨_,_,rfl,_⟩ := f
  obtain ⟨_,_,e⟩ := drain r
  cases e

def Avoid (R : Closed) := ∃ p q, R = p ·ₗ q ∧ ∀ x, ¬ Beta p (w ·ₗ w ·ₗ x)

structure Family (c : Data) where
  good : Closed → Prop
  expose : ∀ {X R}, good X → Red X R →
    Avoid R ∨ ∃ Y, good Y ∧ Red (step c Y) R

def basic (h : Attached c) : Family c where
  good X := ∃ t, X = family c t
  expose := by
    rintro _ _ ⟨t,rfl⟩ l
    rcases Outer.tagged l with ⟨p,q,rfl,a,_⟩ | d
    · refine .inl ⟨_,_,rfl,fun x e => ?_⟩
      obtain ⟨z,l,r⟩ := churchRosser.mp e
      exact noFront h (X := ident) (y := ident) (R := z ·ₗ ident)
        ⟨_,_,rfl,a.trans l,.refl⟩ ⟨_,_,rfl,r,.refl⟩
    · exact .inr ⟨_,⟨_,rfl⟩,d⟩

theorem against (a : Family c) (g : a.good X) (l : Red X R) (r : Red (dataAt c u v) R) :
    ∃ Y, a.good Y ∧ Shorten.Smaller (first c Y) (value c v u) R := by
  rcases a.expose g l with ⟨p,q,rfl,d⟩ | ⟨Y,t,i⟩ <;>
    rcases Outer.data r with ⟨_,_,e,b,_⟩ | f
  · cases (T.app.inj e).1
    exact (d _ b.sound.symm).elim
  · obtain ⟨_,_,e⟩ := drain f
    cases e
  · obtain ⟨_,_,e'⟩ := drain i
    cases e.symm.trans e'
  · exact ⟨_,t,lower i f⟩

end FrontierResearch.AnchoredTags.Pool
