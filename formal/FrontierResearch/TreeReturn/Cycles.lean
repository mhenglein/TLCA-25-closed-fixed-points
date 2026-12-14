import FrontierResearch.TreeReturn.Codes
import FrontierResearch.EquationStreams

/-! Solve finite tables of prescribed children. The table may have loops.
Nothing here asserts that an arbitrary two-slot input has an answer. -/
namespace FrontierResearch.TreeReturn.Cycles
open T Factor Slots Projection SwapLabels RawChange.Ground EquationStreams Codes
open Injective (box fst snd)
local infixl:70 " ·ₗ " => T.app

def TermOf (f : Closed → Closed) := ∃ h : Closed, ∀ z, Beta (h ·ₗ z) (f z)

variable {f g : Closed → Closed}

theorem given (x : Closed) : TermOf (fun _ => x) :=
  ⟨const x,constApply _⟩

theorem apply (a : TermOf f) (b : TermOf g) : TermOf (fun z => f z ·ₗ g z) := by
  obtain ⟨u,p⟩ := a
  obtain ⟨v,q⟩ := b
  refine ⟨lam ((ren some u ·ₗ var none) ·ₗ (ren some v ·ₗ var none)),fun z => ?_⟩
  apply Beta.trans Beta.root
  simp only [sub,cancel]
  exact .app (p z) (q z)

theorem boxed (a : TermOf f) (b : TermOf g) : TermOf (fun z => box (f z) (g z)) := by
  obtain ⟨u,p⟩ := a
  obtain ⟨v,q⟩ := b
  refine ⟨lam (box (ren some u ·ₗ var none) (ren some v ·ₗ var none)),fun z => ?_⟩
  apply Beta.trans Beta.root
  simp only [Injective.subBox,sub,cancel]
  exact Injective.boxCongr (p z) (q z)

theorem read (i : Nat) (a : TermOf f) : TermOf (fun z => coord i (f z)) := by
  induction i generalizing f with
  | zero => exact apply a (given K)
  | succ i ih => exact ih (f := fun z => snd (f z)) (apply a (given (const I)))

theorem encoded (C : Closed) (i : Nat) (t : Closed) (a : TermOf f) (b : TermOf g) :
    TermOf (fun z => parent C i t (f z) (g z)) := by
  obtain ⟨h,p⟩ := apply (apply (apply (given make)
    (apply (given C) (boxed a b))) (apply (given C) (boxed b a)))
      (given (box t (enc (witness i) I)))
  exact ⟨h,fun z => (p z).trans (makeEq _ _ _)⟩

theorem vector (n : Nat) (w : Nat → Closed → Closed) (h : ∀ i, TermOf (w i)) :
    TermOf (fun z => fill I n (fun i => w i z)) := by
  induction n generalizing w with
  | zero => exact given I
  | succ n ih => exact boxed (h 0) (ih (fun i => w (i+1)) (fun i => h (i+1)))

theorem simultaneous (n : Nat) (w : Nat → Closed → Closed) (h : ∀ i, TermOf (w i)) :
    ∃ z : Closed, ∀ i, i < n → Beta (coord i z) (w i z) := by
  obtain ⟨k,p⟩ := vector n w h
  exact ⟨point k,fun i b =>
    (under betaTheory ((pointFixed k).symm.trans (p _)) i).trans (reads I _ b)⟩

/-- Only the requested finite prefix is constrained. The two functions
    choose the child indices, including the index of the state itself. -/
theorem solve (C : Closed) (n : Nat) (t : Nat → Closed) (l r : Nat → Nat) :
    ∃ b : Nat → Closed, ∀ i, i < n →
      Beta (b i) (parent C i (t i) (b (l i)) (b (r i))) := by
  have d : TermOf (fun z => z) := ⟨I,fun _ => Beta.root⟩
  obtain ⟨z,h⟩ := simultaneous n
    (fun i z => parent C i (t i) (coord (l i) z) (coord (r i) z))
    (fun i => encoded _ _ _ (read _ d) (read _ d))
  exact ⟨fun i => coord i z,h⟩

end FrontierResearch.TreeReturn.Cycles
