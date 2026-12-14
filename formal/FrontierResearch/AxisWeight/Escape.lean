import FrontierResearch.AxisWeight.Guard

/-! No list or kernel hypotheses in this module. A closed test looking
    for one specified value of a zero cannot have all of its feedback
    at the intended solutions, for two distinct targets at once. -/
namespace FrontierResearch.AxisWeight.Escape
open T Slots SwapLabels Projection LiteralReturn SuffixReturn.Rules
open TheoryReturn.Anchors (diag transposed mismatch)
open AnchorRows.Pins AnchorRows.Feedback
open Injective (box project boxCongr subBox)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false

variable {A B t D U V : Closed} {P : Closed → Prop}

def loop (D U V : Closed) : Closed :=
  lam (lam (ren some (ren some D) ·ₗ var (some none) ·ₗ
    (ren some (ren some U) ·ₗ var none) ·ₗ (ren some (ren some V) ·ₗ var none)))

def pick (D U V : Closed) : Closed :=
  lam (ren some (Stages.Y : Closed) ·ₗ (ren some (loop D U V) ·ₗ var none))

theorem run (D U V r x : Closed) :
    Beta (loop D U V ·ₗ r ·ₗ x) (D ·ₗ r ·ₗ (U ·ₗ x) ·ₗ (V ·ₗ x)) := by
  apply Beta.trans (.app .root .refl)
  apply Beta.trans .root
  simp only [sub,BohmSeed.shift,up,plug,cancel]
  exact .refl

def Solves (D U V r x : Closed) := Beta (D ·ₗ r ·ₗ (U ·ₗ x) ·ₗ (V ·ₗ x)) x

theorem solves (D U V r : Closed) : Solves D U V r (pick D U V ·ₗ r) := by
  have h : Beta (pick D U V ·ₗ r) (Stages.Y ·ₗ (loop D U V ·ₗ r)) := by
    apply Beta.trans .root
    simp only [sub,cancel]
    exact .refl
  exact (run _ _ _ _ _).symm.trans ((Beta.app .refl h).trans
    ((Stages.fixedUnroll _).red.sound.symm.trans h.symm))

theorem different (g : Guard.Test A B t) (D U V : Closed) :
    (Solves D U V (t ·ₗ A) (pick D U V ·ₗ (t ·ₗ A)) ∧
      ¬ Beta (pick D U V ·ₗ (t ·ₗ A)) A) ∨
    (Solves D U V (t ·ₗ B) (pick D U V ·ₗ (t ·ₗ B)) ∧
      ¬ Beta (pick D U V ·ₗ (t ·ₗ B)) B) := by
  by_cases e : Beta (pick D U V ·ₗ (t ·ₗ A)) A
  · exact .inr ⟨solves _ _ _ _,fun k => Guard.noReader g _ e k⟩
  · exact .inl ⟨solves _ _ _ _,e⟩

def Miss (P : Closed → Prop) (D U V r : Closed) :=
  ∃ x, Solves D U V r x ∧ ¬ P x

def ReadsAt (P : Closed → Prop) (D U V t a : Closed) :=
  ∀ x, Solves D U V (t ·ₗ a) x → P x → Beta (t ·ₗ x) (t ·ₗ a)

theorem outside (g : Guard.Test A B t)
    (l : ReadsAt P D U V t A) (r : ReadsAt P D U V t B) :
    Miss P D U V (t ·ₗ A) ∨ Miss P D U V (t ·ₗ B) := by
  rcases different g D U V with ⟨e,h⟩|⟨e,h⟩
  · exact .inl ⟨_,e,fun p => h (Guard.app g.1 (l _ e p))⟩
  · exact .inr ⟨_,e,fun p => h (Guard.app g.1 (r _ e p))⟩

/-- A constant constructor cannot test two different selected values. -/
theorem constant (g : Guard.Test A B t) (e : P A)
    (l : ∀ x, Solves D U V x A) : ¬ ReadsAt P D U V t B :=
  fun h => by
    have b := Guard.app g.1 (h _ (l _) e)
    obtain ⟨_,_,_,s,_⟩ := g
    exact s ident (.base b)

end FrontierResearch.AxisWeight.Escape
