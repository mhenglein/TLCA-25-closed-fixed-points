import FrontierResearch.LabelFibers.Global

/-! A count on all closed inputs from a condition on slots and one test at Ω. -/
namespace FrontierResearch.LabelFibers.Count
open T Factor Slots Projection SwapLabels TheoryReturn.Anchors Global
local infixl:70 " ·ₗ " => T.app

variable {C F X M a b : Closed}
def OnSlots (C F : Closed) := ∀ x y, InRange C (F ·ₗ enc x y)
def Action (F : Closed) :=
  ∀ x y, Beta (F ·ₗ (F ·ₗ enc x y)) (L ·ₗ (F ·ₗ enc x y))
def AtZero (F : Closed) := ∃ u v, Beta (F ·ₗ omegaTerm) (enc u v)

theorem exhaust (h : Realizes 1 C) (d : OnSlots C F) (v : Action F)
    (w : AtZero F) (u : Fixed F X) : ∃ i : Fin 2, Beta X (pointAt C i) := by
  obtain ⟨_,_,g⟩ := w
  obtain ⟨A,B,k⟩ := uniform g
  have f := u.symm.trans (k X)
  have s := (Beta.app .refl f.symm).trans u
  apply (restrictedIff h X).mp
  exact ⟨(d _ _).transport s.symm,(Beta.app .refl s.symm).trans
    ((v _ _).symm.trans ((Beta.app .refl s).trans u))⟩

theorem extract (d : OnSlots C F) (w : AtZero F) :
    ∃ A, Labels C A ∧ ∀ i : Fin 2, Fixed F (pointAt C i) → Beta (A ·ₗ pointAt C i) (rep C i) := by
  obtain ⟨_,_,g⟩ := w
  obtain ⟨A,B,k⟩ := uniform g
  refine ⟨A,?_,fun i e => (recover ((k _).symm.trans e)).1⟩
  intro x y
  obtain ⟨u,v,t⟩ := rangeIff.mp (d x y)
  exact ⟨(u,v),(recover ((k _).symm.trans t)).1⟩

theorem fixedAt {i : Fin 2} (h : Fixed F X) (t : Beta X (pointAt C i)) :
    Fixed F (pointAt C i) := (Beta.app .refl t.symm).trans (h.trans t)

theorem only (h : Realizes 1 C) (r : ¬ Scalar C diag transposed)
    (d : OnSlots C F) (v : Action F) (w : AtZero F) : Unique F := by
  have miss : ¬ (Fixed F (pointAt C (0 : Fin 2)) ∧ Fixed F (pointAt C (1 : Fin 2))) := by
    rintro ⟨u,t⟩
    obtain ⟨A,l,k⟩ := extract d w
    exact r ⟨A,rep C (0 : Fin 2),rep C (0 : Fin 2),rep C (1 : Fin 2),rep C (1 : Fin 2),
      l,k _ u,k _ t⟩
  refine ⟨_,pointFixed F,?_⟩
  intro Y p
  obtain ⟨i,f⟩ := exhaust h d v w (pointFixed F)
  obtain ⟨j,g⟩ := exhaust h d v w p
  by_cases t : i = j
  · subst j
    exact g.trans f.symm
  have ij : i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 := by omega
  rcases ij with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact (miss ⟨fixedAt (pointFixed F) f,fixedAt p g⟩).elim
  · exact (miss ⟨fixedAt p g,fixedAt (pointFixed F) f⟩).elim

theorem constantAction (h : Realizes 1 C) (i : Fin 2) :
    OnSlots C (const (pointAt C i)) ∧ Action (const (pointAt C i)) ∧ AtZero (const (pointAt C i)) := by
  obtain ⟨u,v⟩ := (restrictedIff h (pointAt C i)).mpr ⟨i,.refl⟩
  exact ⟨fun _ _ => u.transport (constApply _ _),fun _ _ => (constApply _ _).trans
    ((Beta.app .refl (constApply _ _)).trans v).symm,_,_,constApply _ _⟩

end FrontierResearch.LabelFibers.Count
