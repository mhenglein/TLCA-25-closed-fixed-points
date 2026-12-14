import FrontierResearch.FeedbackReturn.Test

/-! Uniform in all closed preprocessing maps. The zero is chosen before
    the candidate H. At the cutoff and forever after, no protected input can
    still have a symmetric image. -/
namespace FrontierResearch.FeedbackReturn.Cutoff
open T Factor Slots Projection SwapLabels General
local infixl:70 " ·ₗ " => T.app

open CycleInputs (testInput Guard)
open OpenLabels.Wait (Zero)
open Injective (it itCongr)
variable {C Z X H : Closed} {n i : Nat} {b : Bool}

def FixPair (C K : Closed) (a b : Fin (n+1)) :=
  Fixed K (pointAt C a) ∧ Fixed K (pointAt C b)

theorem impossible (r : Realizes n C) (g : Guard n C Z)
    {a b : Fin (n+1)} (d : a ≠ b) (i : Nat) (x y G K W : Closed) (e : Beta x y) :
    ¬ Test.request (pointAt C a) (pointAt C b) (testInput C Z i) C x y G K W := by
  rintro ⟨p,f,u,v,t⟩
  have w : InRange C (G ·ₗ y) := ⟨W,(Beta.app .refl e.symm).trans p⟩
  have send (j : Fin (n+1)) (m : Beta (G ·ₗ (K ·ₗ pointAt C j)) (pointAt C j)) :
      CycleInputs.Reaches C Z i (G ·ₗ (K ·ₗ testInput C Z i)) j := by
    obtain ⟨l,u⟩ := (CycleInputs.settings r Z i j).1
    exact ⟨l,fun t a => .chain (.apply (.base .refl) (.apply (.base .refl) (u t a))) (.base m)⟩
  have k := Beta.app (Beta.refl (m := G)) f
  exact (CycleInputs.cycle r g ⟨a,b,d,send a u,send b v⟩ (w.transport k.symm)).1
    ((Beta.app .refl k.symm).trans (t.trans k))

theorem oneZero (r : Realizes n C) (g : Guard n C Z)
    {a b : Fin (n+1)} (d : a ≠ b) (i : Nat) :
    ∃ X, Zero X ∧ ∀ G K, InRange C (G ·ₗ X) →
      Beta (G ·ₗ (K ·ₗ pointAt C a)) (pointAt C a) →
      Beta (G ·ₗ (K ·ₗ pointAt C b)) (pointAt C b) →
      ¬ Fixed L (G ·ₗ (K ·ₗ testInput C Z i)) :=
  Test.ask (impossible r g d i)

theorem powersAnchor (r : Realizes n C) (u : Acts C H b) (a : Fin (n+1)) (k : Nat) :
    Fixed (power H k) (pointAt C a) := by
  apply (powerApply _ _ _).trans
  have e := Injective.times (m := 1) (u.fixedAnchor r a) k
  rw [Nat.one_mul] at e
  exact e

theorem uniform (r : Realizes n C) :
    ∃ Z, Guard n C Z ∧
    ∀ a b : Fin (n+1), a ≠ b → ∀ i, ∃ X, Zero X ∧
      ∀ H sign, Acts C H sign → ∀ m, InRange C (it H m X) →
        ∀ k, m ≤ k → ∀ K, FixPair C K a b →
          ¬ Fixed L (it H k (K ·ₗ testInput C Z i)) := by
  obtain ⟨Z,g⟩ := CycleInputs.guard r
  refine ⟨Z,g,fun a b d i => ?_⟩
  obtain ⟨X,t,h⟩ := oneZero r g d i
  refine ⟨X,t,fun H sign u m w k l K f s => ?_⟩
  have v := (advanceRange u w l).transport (powerApply H X k)
  have e := powerApply H (K ·ₗ testInput C Z i) k
  exact h (power H k) K v ((Beta.app .refl f.1).trans (powersAnchor r u a k))
    ((Beta.app .refl f.2).trans (powersAnchor r u b k))
    ((Beta.app .refl e).trans (s.trans e.symm))

end FrontierResearch.FeedbackReturn.Cutoff
