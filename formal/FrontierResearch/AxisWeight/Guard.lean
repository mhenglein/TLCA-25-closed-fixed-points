import FrontierResearch.AnchorRows.Alternatives
import FrontierResearch.ZeroReturn.Sequence

/-! Make the two proposed arguments identifiable with one equation,
while keeping the targets distinct. The function is a zero, so it
preserves every inequality in beta itself. -/
namespace FrontierResearch.AxisWeight.Guard
open T Slots SwapLabels Projection LiteralReturn SuffixReturn.Rules
open TheoryReturn.Anchors (diag transposed mismatch)
open AnchorRows.Pins AnchorRows.Feedback
open Injective (box project boxCongr subBox)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
open Factor Equations OpenLabels.Wait RawChange.Ground
open ZeroReturn.Sequence (cancelBoth)

variable {A B z t X Y : Closed}

theorem head : ¬ Beta omegaTerm (Factor.J ·ₗ omegaTerm) := by
  intro h
  have d : Beta omegaTerm (lam (ren some omegaTerm ·ₗ var none)) := h.trans .root
  obtain ⟨u,l,r⟩ := churchRosser.mp d
  obtain ⟨_,e,_⟩ := Shorten.binder r
  rw [Factor.omegaControl.2.1 u l] at e
  cases e

theorem protectedZero (ne : ¬ Beta A B) : ∃ z, Zero z ∧ Shields z A B := by
  obtain ⟨z,h⟩ := shield [(A,B),(omegaTerm,Factor.J ·ₗ omegaTerm)] (by
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro _ (rfl|rfl)
    · exact ne
    · exact head)
  refine ⟨z,?_,h _ (by simp : (A,B) ∈ _)⟩
  intro u e
  have s : Shields z omegaTerm (Factor.J ·ₗ omegaTerm) :=
    h (omegaTerm,Factor.J ·ₗ omegaTerm) (by simp)
  have k : Extend z omegaTerm z omegaTerm := .add ⟨rfl,rfl⟩
  exact s omegaTerm (.chain (.flip k) (.chain (.base (ZeroReturn.Search.binder e))
    (.apply (.base .refl) k)))

theorem app (a : Zero z) (e : Beta (z ·ₗ X) (z ·ₗ Y)) : Beta X Y :=
  (cancelBoth a a e).2

def Test (A B t : Closed) := Zero t ∧
  ∃ x y, Shields x A B ∧ Extend x y (t ·ₗ A) (t ·ₗ B)

theorem tagged (a : Zero z) (b : Shields z A B) (n : Nat) :
    Test A B (z ·ₗ witness n) := by
  let f := const (const ident)
  have m (x : Closed) : Beta (f ·ₗ witness n ·ₗ x) ident :=
    (Beta.app (constApply _ _) .refl).trans (constApply _ _)
  have k (x : Closed) : Extend z f (z ·ₗ witness n ·ₗ x) ident :=
    .chain (.apply (.apply (.add ⟨rfl,rfl⟩) (.base .refl)) (.base .refl)) (.base (m x))
  exact ⟨slotZero a _,z,f,b,.chain (k A) (.flip (k B))⟩

theorem outside (ne : ¬ Beta A B) (u : Closed) :
    ∃ t, Test A B t ∧ ¬ Beta (t ·ₗ A) u ∧ ¬ Beta (t ·ₗ B) u := by
  obtain ⟨z,a,b⟩ := protectedZero ne
  have k (X Y : Closed) (p : Beta (z ·ₗ witness 0 ·ₗ X) u)
      (q : Beta (z ·ₗ witness 1 ·ₗ Y) u) : False :=
    witnessNe (i := 0) (j := 1) (by decide)
      (app a (cancelBoth (slotZero a _) (slotZero a _) (p.trans q.symm)).1)
  by_cases h : ∃ X, Beta (z ·ₗ witness 0 ·ₗ X) u
  · obtain ⟨_,p⟩ := h
    exact ⟨_,tagged a b 1,k _ _ p,k _ _ p⟩
  · exact ⟨_,tagged a b 0,fun e => h ⟨_,e⟩,fun e => h ⟨_,e⟩⟩

theorem noReader (w : Test A B t) (D : Closed) (x : Beta (D ·ₗ (t ·ₗ A)) A)
    (y : Beta (D ·ₗ (t ·ₗ B)) B) : False := by
  obtain ⟨_,_,_,s,e⟩ := w
  exact s _ (along (generated _) (context (generated _) D e) x y)

end FrontierResearch.AxisWeight.Guard
