import FrontierResearch.ReverseEdge.Exclusion
import FrontierResearch.FiniteInterpolation.Sequence

/-! A single sequence separating the late images of every changing slot observation. -/
namespace FrontierResearch.ReverseEdge.Observers
open T Factor RawChange.Ground Slots ZeroReturn.Probes ZeroReturn.Sequence FiniteInterpolation.Thin
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

open _root_.FrontierResearch.ReverseEdge.Links (Written Common Edge Gamma)
open SlotReturns.Pace (many above pull)
open Sparse (steps increasing)
variable {w : Nat → Closed}

def Changes (H : Closed) :=
  ∃ a b x y, ¬ Gamma [] (H ·ₗ enc a b) (H ·ₗ enc x y)

theorem miss (k : Universal w) (v : Changes H) (Z : Closed) :
    Late fun n => ¬ Gamma [] (H ·ₗ probe (w n)) Z := by
  obtain ⟨a,b,x,y,e⟩ := v
  by_cases m : Gamma [] (H ·ₗ enc a b) Z
  · exact Escape.loses k (u := x) (v := y) (fun h => e (.chain m (.flip h)))
  exact Escape.loses k m

def Bound (w : Nat → Closed) (k i j : Nat) :=
  Changes (prog k) → ¬ Gamma [] (prog k ·ₗ probe (w j)) (prog k ·ₗ probe (w i))

theorem diagonal (a : Universal w) (n : Nat) :
    Late fun j => ∀ i ≤ n, ∀ k ≤ n, Bound w k i j := by
  apply many n (P := fun i j => ∀ k ≤ n, Bound w k i j)
  intro i _
  apply many n (P := fun k j => Bound w k i j)
  intro k _
  by_cases e : Changes (prog k)
  · obtain ⟨t,v⟩ := miss a e (prog k ·ₗ probe (w i))
    exact ⟨t,fun j h _ => v j h⟩
  exact ⟨0,fun _ _ p => (e p).elim⟩

def Distinct (w : Nat → Closed) :=
  ∀ H, Changes H → ∃ N, ∀ i j, N ≤ j → i < j →
    ¬ Gamma [] (H ·ₗ probe (w j)) (H ·ₗ probe (w i))

theorem select (a : Universal w) (b : Sparse.Unique w) :
    ∃ v, Universal v ∧ Sparse.Unique v ∧ Distinct v := by
  let N := fun k => Classical.choose (diagonal a k)
  have m (k n) (b : N k ≤ n) := Classical.choose_spec (diagonal a k) n b
  let f := steps N
  have u (i) : i ≤ f i := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => exact Nat.le_trans (Nat.succ_le_succ ih) (Nat.le_add_right _ _)
  have z : Sparse.Unique (fun i => w (f i)) := by
    intro i j e
    have h : f i = f j := b _ _ e
    have l : ¬ i < j := fun g => Nat.ne_of_lt (increasing N g) h
    have r : ¬ j < i := fun g => Nat.ne_of_lt (increasing N g) h.symm
    omega
  refine ⟨_,⟨fun i => a.1 (f i),fun i j h => z i j (h.imp Gen.base Gen.base),
    fun P t => pull (above u) (a.2.2 P t)⟩,z,?_⟩
  intro H e
  obtain ⟨k,v⟩ := FiniteInterpolation.Sequence.listed H
  have c : Changes (prog k) := by
    obtain ⟨a,b,x,y,d⟩ := e
    exact ⟨a,b,x,y,fun h => d (along (Links.theory _) h (.app v .refl) (.app v .refl))⟩
  refine ⟨k+1,?_⟩
  intro i j h p l
  cases j with
  | zero => omega
  | succ j =>
    have t : f i ≤ f j := by
      by_cases d : i = j
      · rw [d]; exact Nat.le_refl _
      exact Nat.le_of_lt (increasing _ (by omega))
    exact m (f j) _ (Nat.le_add_left _ _) (f i) t k (Nat.le_trans (by omega) (u j)) c
      (along (Links.theory _) l (.app v.symm .refl) (.app v.symm .refl))

theorem universal : ∃ v, Universal v ∧ Sparse.Unique v ∧ Distinct v := by
  obtain ⟨w,a,b⟩ := Sparse.uniform
  exact select a b

end FrontierResearch.ReverseEdge.Observers
