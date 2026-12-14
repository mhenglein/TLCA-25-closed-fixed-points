import FrontierResearch.ClosedChoices.Strict

/-! A singleton set of uniform answers even for two tests with unrelated
    periods. Infinitely many other components avoid every productive call. -/
namespace FrontierResearch.ClosedChoices.Main
open T WeakHead Stages Choices Peel Escape Histories
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {C X Y Z R : Closed} {p q : Stages.Body}

open Canonical (outer escape escapeFixed)
open ClosedChoices.List (tied)
open DuplicationGroups.Unary (Productive)
open Injective (it itSub)

theorem prepend (u : Productive p) (n : Nat) : Productive (it fresh n p) := by
  induction n with
  | zero => exact u
  | succ _ ih =>
    intro i
    cases i with
    | zero => exact ⟨_,.refl,.skip⟩
    | succ i =>
      obtain ⟨_,r,v⟩ := ih i
      exact ⟨_,Red.app .refl r,.ap (.sym _) .sym v⟩

theorem missed {m : Stages.Data} (a : List.Covers m) (i : Nat) (h : Productive p) :
    let c := tied m
    ¬ Meet (outer c) (sub (plug (outer c)) p) (escape c i) := by
  intro c
  rintro ⟨k,j,d⟩
  have e := d.trans (Tail.fixedIter (escapeFixed c i) j)
  have v : From (outer c) (it (outer c) k (sub (plug (outer c)) p)) := by
    refine ⟨_,prepend h k,?_⟩
    rw [itSub]
    exact .refl
  exact unequal a (.inr v) e.symm

theorem collapse :
    ∃ (C : Closed) (x : Nat → Closed),
      Fixed C (Stages.Y ·ₗ C) ∧
      (∀ Y, Pass Y → Beta (Y ·ₗ C) (Stages.Y ·ₗ C) ∧ Fixed C (Y ·ₗ C)) ∧
      (∀ i, Fixed C (x i)) ∧ (∀ i j, Beta (x i) (x j) → i = j) ∧
      (∀ i p, Productive p → ¬ Meet C (sub (plug C) p) (x i)) := by
  obtain ⟨m,a⟩ := List.get
  exact ⟨outer (tied m),escape (tied m),List.fixed a defaultPass,
    fun _ h => ⟨List.same a h,List.fixed a h⟩,escapeFixed _,distinct a,
    fun i _ h => missed a i h⟩

theorem pointwise :
    ∃ C : Closed, Infinite C ∧ Fixed C (Stages.Y ·ₗ C) ∧
      ∀ Y : Closed, (∀ F, Repeats F (Y ·ₗ F)) → Beta (Y ·ₗ C) (Stages.Y ·ₗ C) := by
  obtain ⟨C,x,b,h,u,v,_⟩ := collapse
  exact ⟨C,⟨x,u,v⟩,b,fun Y d => (h Y ⟨(List.periodIff inert _).mpr (d _),
    (List.periodIff (OpenLabels.Wait.slotZero inert _) _).mpr (d _)⟩).1⟩

end FrontierResearch.ClosedChoices.Main
