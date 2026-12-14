import FrontierResearch.ReverseEdge.Escape

/-! Remove repetitions even modulo Γ and reversal. No effectiveness of the sequence is asserted. -/
namespace FrontierResearch.ReverseEdge.Sparse
open T Factor RawChange.Ground Slots ZeroReturn.Probes ZeroReturn.Sequence FiniteInterpolation.Thin
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

open _root_.FrontierResearch.ReverseEdge.Links (Written Common Edge Gamma)
variable {w : Nat → Closed} {ts : List Closed}

def Meets (X Y : Closed) := Gamma [] X Y ∨ Gamma [] X (L ·ₗ Y)

theorem twice (x : Closed) : Beta (L ·ₗ (L ·ₗ probe x)) (probe x) :=
  (Beta.app .refl (swap _ _)).trans (swap _ _)

theorem symm (e : Meets (probe x) (probe y)) : Meets (probe y) (probe x) := by
  rcases e with e | e
  · exact .inl (.flip e)
  exact .inr (.flip (.chain (context (Links.theory _) L e) (.base (twice y))))

def Unique (w : Nat → Closed) := ∀ i j, Meets (probe (w i)) (probe (w j)) → i = j

open SlotReturns.Pace (above pull many)

theorem late (a : Universal w) (k : Nat) :
    Late fun n => ∀ i ≤ k, ¬ Meets (probe (w n)) (probe (w i)) := by
  apply many k (P := fun i n => ¬ Meets (probe (w n)) (probe (w i)))
  intro i _
  obtain ⟨p,b⟩ := Escape.avoids a [] (probe (w i))
  obtain ⟨q,d⟩ := Escape.avoids a [] (L ·ₗ probe (w i))
  exact ⟨p+q,fun n h e => e.elim (b n (by omega)) (d n (by omega))⟩

def steps (N : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i+1 => steps N i + 1 + N (steps N i)

theorem increasing (N : Nat → Nat) (h : i < j) : steps N i < steps N j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [steps]
    by_cases a : i = j
    · rw [a]; omega
    have := ih (by omega)
    omega

theorem extract (a : Universal w) :
    ∃ f : Nat → Nat, (∀ i, i ≤ f i) ∧ (∀ i j, i < j → f i < f j) ∧
      Universal (fun i => w (f i)) ∧ Unique (fun i => w (f i)) := by
  let N := fun k => Classical.choose (late a k)
  have m (k n) (b : N k ≤ n) := Classical.choose_spec (late a k) n b
  let f := steps N
  have u (i) : i ≤ f i := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => exact Nat.le_trans (Nat.succ_le_succ ih) (Nat.le_add_right _ _)
  have d (i j) (h : i < j) : ¬ Meets (probe (w (f j))) (probe (w (f i))) := by
    cases j with
    | zero => omega
    | succ j =>
      have l : f i ≤ f j := by
        by_cases b : i = j
        · rw [b]; exact Nat.le_refl _
        exact Nat.le_of_lt (increasing _ (by omega))
      exact m (f j) _ (Nat.le_add_left _ _) (f i) l
  have v : Unique (fun i => w (f i)) := by
    intro i j h
    have l : ¬ i < j := fun t => d i j t (symm h)
    have r : ¬ j < i := fun t => d j i t h
    omega
  exact ⟨f,u,fun _ _ => increasing N,
    ⟨fun _ => a.1 _,fun i j h => v i j (h.imp Gen.base Gen.base),
       fun P t => pull (above u) (a.2.2 P t)⟩,v⟩

theorem uniform : ∃ w, Universal w ∧ Unique w := by
  obtain ⟨w,h⟩ := ZeroReturn.Sequence.sequence
  obtain ⟨f,_,_,a,b⟩ := extract h
  exact ⟨_,a,b⟩

end FrontierResearch.ReverseEdge.Sparse
