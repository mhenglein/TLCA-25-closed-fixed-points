import FrontierResearch.InterpolationKernel.Matrix

/-! One search per cell. If an answer with a true bit is ever certified,
make the final bit false. No decision of negative beta tests is needed. -/
namespace FrontierResearch.InterpolationKernel.Diagonal
open T Data D Histories ZeroReturn.Sequence Print Read Matrix FiniteInterpolation.Thin
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E X Y Z H Q R u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

abbrev Feed := Closed → Closed
variable (m : Stages.Data) (g : Feed)

def goal (k i : Nat) (d : D) : Bool :=
  cell k i (l d) && decide (comparison.verify
    (p (p (syntaxOf (prog i ·ₗ prog k)) (syntaxOf (g (tag m (prog k) (l d))))) (r d)) = z)

theorem works : (∃ d, goal m g k i d = true) ↔
    ∃ t, cell k i t = true ∧ Beta (prog i ·ₗ prog k) (g (tag m (prog k) t)) := by
  constructor
  · rintro ⟨d,h⟩
    obtain ⟨v,c⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨_,v,(comparison.correct _ _).mpr ⟨_,of_decide_eq_true c⟩⟩
  · rintro ⟨t,v,h⟩
    obtain ⟨d,a⟩ := (comparison.correct _ _).mp h
    exact ⟨p t d,Bool.and_eq_true_iff.mpr ⟨v,decide_eq_true a⟩⟩

open scoped Classical in
noncomputable def answer : Board := fun k i =>
  if ∃ d, goal m g k i d = true then false else true

def approx (n : Nat) : Board := fun k i =>
  !(List.range (n+1)).any (fun j => goal m g k i (key j))

theorem converges : Tends (approx m g) (answer m g) := by
  intro k i
  unfold answer approx
  by_cases h : ∃ d, goal m g k i d = true
  · rw [if_pos h]
    obtain ⟨d,b⟩ := h
    obtain ⟨j,e⟩ := listing.covers d
    refine ⟨j,fun t w => ?_⟩
    have a : (List.range (t+1)).any (fun v => goal m g k i (key v)) = true :=
      List.any_eq_true.mpr ⟨j,List.mem_range.mpr (by omega),by rw [key,e]; exact b⟩
    exact congrArg Bool.not a
  · rw [if_neg h]
    refine ⟨0,fun t _ => ?_⟩
    have a : (List.range (t+1)).any (fun v => goal m g k i (key v)) = false := by
      apply Bool.eq_false_iff.mpr
      intro e
      obtain ⟨j,_,b⟩ := List.any_eq_true.mp e
      exact h ⟨_,b⟩
    exact congrArg Bool.not a

structure Embeds (g : Feed) : Prop where
  carry : ∀ {X Y}, Beta X Y → Beta (g X) (g Y)
  reflect : ∀ {X Y}, Beta (g X) (g Y) → Beta X Y

noncomputable def result (X : Closed) (k : Nat) :=
  g (tag m X (grid (answer m g) k))

theorem rejects (w : Prints m) (r : Embeds g) (e : Earliest X k) (b : i ≤ k) :
    ¬ Beta (prog i ·ₗ X) (result m g X k) := by
  intro a
  let t := grid (answer m g) k
  have p : Beta (prog i ·ₗ prog k) (g (tag m (prog k) t)) :=
    (Beta.app .refl e.1).trans (a.trans (r.carry (.app .refl (Injective.boxCongr e.1.symm .refl))))
  have yes : cell k i t = answer m g k i := Matrix.read _ b
  by_cases h : ∃ d, goal m g k i d = true
  · obtain ⟨d,h₁,h₂⟩ := (works m g).mp h
    have u : Earliest (prog k) k := ⟨.refl,fun n l => e.2 n (l.trans e.1)⟩
    have c := rowEq w u (r.reflect (p.symm.trans h₂))
    have v : cell k i t = true := by rw [cell,c]; exact h₁
    rw [yes,answer,if_pos h] at v
    cases v
  exact h ((works m g).mpr ⟨t,yes.trans (by rw [answer,if_neg h]),p⟩)

end FrontierResearch.InterpolationKernel.Diagonal
