import FrontierResearch.AxisWeight.Selection

/-! Complete selection criterion for the A095 construction. -/
namespace FrontierResearch.AxisWeight.Main
open T Slots SwapLabels Projection LiteralReturn SuffixReturn.Rules
open TheoryReturn.Anchors (diag transposed mismatch)
open AnchorRows.Pins AnchorRows.Feedback
open Injective (box project boxCongr subBox)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
open AnchorRows AnchorRows.Count AnchorRows.Alternatives
open OpenLabels.Wait (Zero slotZero)
open Selection (Same Small)

variable {c : Stages.Data} {s : SetOfPairs} {p q : Pair} {g : Rule}
  (d : Search c s) (t : Table.Tape c g) (j : Table.Subrow g (rows d))

include d in
theorem atMostOne (e : Realizes 1 (C c)) (l : s.mem p) (h : s.mem q) : E p q :=
  (convertReal.mp e _ _).mp (recover (Test.collapse d (Diagonal.reflects e) l h)).1

include t j in
theorem criterion :
    Realizes 1 (C c) ↔ ∀ p q, s.mem p → s.mem q → E p q :=
  ⟨fun e _ _ => atMostOne d e,oneExact d t j⟩

include t j in
theorem singleCount (a : Small s ∨ ¬ s.mem diag) (l : s.mem p) :
    Same c s ∧ Exactly (Fixed (F c)) 1 ∧
      ∀ X : Closed, Fixed (F c) X ↔ Beta X (Z c p) := by
  have e := a.elim (Selection.small d t j) (Selection.withoutDiagonal d t j)
  exact ⟨e,Selection.unique d e l,Selection.countAll d e l⟩

theorem finite (l : List Pair) (a : ∀ p, s.mem p → ∃ q ∈ l, E p q) : Small s :=
  ⟨l,fun p m _ _ _ => a p m⟩

theorem two (u : Search c anchors) (b : Table.Tape c g) (v : Table.Subrow g (rows u)) :
    Beta (A c) (B c) ∧ ¬ Realizes 1 (C c) ∧ Exactly (Fixed (F c)) 1 ∧
      ∀ X : Closed, Fixed (F c) X ↔ Beta X (A c) := by
  have n : ¬ Realizes 1 (C c) := fun e => mismatch (atMostOne u e left right)
  have a := Classical.byContradiction (fun h => n ((choice u b v).mpr h))
  refine ⟨a,n,stopsWithOne u a,?_⟩
  intro X
  rw [displayed u]
  exact ⟨fun h => h.elim id (fun e => e.trans a.symm), Or.inl⟩

theorem one (u : Search c s) (b : Table.Tape c g) (v : Table.Subrow g (rows u))
    (eq : ∀ p q, s.mem p → s.mem q → E p q) (l : s.mem p) :
    Realizes 1 (C c) ∧ Exactly (Fixed (F c)) 1 := by
  have h : Same c s := fun _ _ a b => move u.covers (eq _ _ a b)
  exact ⟨oneExact u b v eq,Selection.unique u h l⟩

theorem allEqual (h : Same c Pins.all) : Leak.Many c := by
  let z := Factor.omegaTerm
  have w : Zero z := by
    intro m r
    have e := Factor.omegaControl.2.1 _ r
    cases e
  let v := fun n => (z ·ₗ witness (2*n) ·ₗ witness 0, z ·ₗ witness (2*n) ·ₗ witness 1)
  have r (n) : Leak.Row c z n (v n) := by
    refine ⟨⟨slotZero (slotZero w _) _,slotZero (slotZero w _) _,?_,
      (recover (h (v n) diag trivial trivial)).1⟩,_,_,_,⟨2*n,by omega,by omega,rfl⟩,rfl⟩
    exact fun e => witnessNe (i := 0) (j := 1) (by decide) (Guard.app (slotZero w _) e)
  exact ⟨v,fun n => (r n).1,fun i j => Leak.separate w (r i) (r j)⟩

theorem every (u : Search c Pins.all) :
    Laws (C c) (op c 3) (op c 4) ∧ ¬ Realizes 1 (C c) ∧ Leak.Many c ∧
      (∀ X : Closed, Fixed (F c) X ↔ ∃ p, Beta (Z c p.swap) (Z c p) ∧ Beta X (Z c p)) := by
  refine ⟨laws (supply u),fun e => mismatch (atMostOne u e trivial trivial),?_,?_⟩
  · by_cases h : ∃ p q, ¬ Beta (Z c p) (Z c q)
    · obtain ⟨p,q,m⟩ := h
      exact Leak.infinite u trivial trivial m
    exact allEqual (fun p q _ _ => Classical.byContradiction fun n => h ⟨p,q,n⟩)
  · intro X
    rw [count u ⟨diag,trivial,AnchorRows.Pins.refl _⟩]
    exact ⟨fun ⟨p,_,k,h⟩ => ⟨p,k,h⟩,fun ⟨p,k,h⟩ => ⟨p,trivial,k,h⟩⟩

end FrontierResearch.AxisWeight.Main
