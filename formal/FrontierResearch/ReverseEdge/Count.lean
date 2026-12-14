import FrontierResearch.ReverseEdge.Observers
import FrontierResearch.ReverseEdge.Twice

/-! Uniform tails against all finite operators, and a condition on iterates giving a fixed point dichotomy. -/
namespace FrontierResearch.ReverseEdge.Count
open T Factor RawChange.Ground Slots ZeroReturn.Probes ZeroReturn.Sequence FiniteInterpolation.Thin Observers
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

open _root_.FrontierResearch.ReverseEdge.Links (Written Common Edge Gamma)
open Injective (Periodic it itAdd itCongr times)
variable {w : Nat → Closed}

theorem simultaneous (k : Distinct w) (e : Changes H) :
    ∃ N, ∀ i j, N ≤ j → i < j → ∀ F K X Y, Periodic F X → Periodic F Y →
      Gamma [] (K ·ₗ X) (H ·ₗ probe (w i)) →
      Gamma [] (K ·ₗ Y) (H ·ₗ probe (w j)) → Infinite F := by
  obtain ⟨N,h⟩ := k H e
  refine ⟨N,?_⟩
  intro i j t u F K X Y a b c d
  exact Links.detects b a (fun p =>
    h i j t u (.chain (.flip d) (.chain (context (Links.theory _) K p) c)))

def Annihilates (F : Closed) :=
  ∀ X Y, Common X Y → ∃ n, Beta (it F n X) (it F n Y)

theorem unique (a : Annihilates F) (h : ¬ Infinite F) (p : Periodic F X) :
    Beta X (point F) := by
  obtain ⟨n,e⟩ := a X (point F) (Links.finite h p ⟨0,pointFixed F⟩)
  obtain ⟨k,b⟩ := p
  have t := times b n
  rw [Nat.add_mul,Nat.one_mul,Nat.add_comm,itAdd] at t
  exact t.symm.trans ((itCongr .refl _
    (e.trans (Tail.fixedIter (pointFixed F) n))).trans (Tail.fixedIter (pointFixed F) _))

theorem dichotomy (a : Annihilates F) :
    Infinite F ∨ ∀ X, Periodic F X ↔ Beta X (point F) := by
  by_cases h : Infinite F
  · exact .inl h
  exact .inr fun _ => ⟨unique a h,fun e =>
    Injective.periodicCongr .refl e.symm ⟨0,pointFixed F⟩⟩

end FrontierResearch.ReverseEdge.Count
