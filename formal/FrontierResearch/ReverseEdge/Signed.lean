import FrontierResearch.ReverseEdge.Exclusion
import FrontierResearch.OneContext.Reversible

/-! At a quiet mixed slot an admitted equation between data cannot be its own raw label. -/
namespace FrontierResearch.ReverseEdge.Signed
open T Factor RawChange.Ground Slots Projection SwapLabels SlotReturns Selector Reset Perturb Fiber
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

open Injective (box boxCongr)
open Equations (Extend)
variable {a b s t : Closed}

theorem units (h : AllUnits C) : OneContext.Paths.Units C := by
  intro d u
  obtain ⟨m,v⟩ := h d u
  exact ⟨m,fun x w => ⟨v.2.1 x w,v.2.2 x w⟩⟩

def Reports (C Y a b : Closed) :=
  ∃ f g : Closed → Closed, Maps f ∧ Maps g ∧
    (∀ z, InRange C z → Beta (f z) (g z)) ∧ Beta (f Y) a ∧ Beta (g Y) b

theorem read (d : Retracts C R) (u : AllUnits C) (p : InRange C a) (q : InRange C b)
    (h : Extend Y (R ·ₗ Y) a b) : Reports C Y a b := by
  obtain ⟨F,_,l,r⟩ := (OneContext.Reversible.two d (units u) p q).mp h
  refine ⟨fun z => F ·ₗ box z (R ·ₗ z),fun z => F ·ₗ box (R ·ₗ z) z,?_,?_,?_,l,r⟩
  · exact fun _ y => Program.apply (Program.lit _)
      (Program.pair y (Program.apply (Program.lit _) y))
  · exact fun _ y => Program.apply (Program.lit _)
      (Program.pair (Program.apply (Program.lit _) y) y)
  · exact fun z i => .app .refl (boxCongr (d.2 z i).symm (d.2 z i))

theorem force (r : Realizes n C) (d : Retracts C R) (u : AllUnits C)
    (s : Quiet C (source C X)) (e : Reports C (source C X) a b)
    (h : Beta (label C a b) X) : Beta X (alpha C) := by
  obtain ⟨f,g,m,w,z,p,q⟩ := e
  exact selector r d u s w m (fun y t => (z y t).symm) ((Beta.app .refl (boxCongr p q)).trans h)

def test (C a b : Closed) := source C (label C a b)

theorem collision (r : Realizes n C) (p : Beta (label C a b) (alpha C)) : Beta a b := by
  by_cases h : Beta a b
  · exact h
  rcases Reset.reflect r p h with e|e <;> exact e.1.trans e.2.symm

theorem detects (r : Realizes n C) (d : Retracts C R) (u : AllUnits C)
    (p : InRange C a) (q : InRange C b) (s : Quiet C (test C a b))
    (h : Extend (test C a b) (R ·ₗ test C a b) a b) : Beta a b :=
  collision r (force r d u s (read d u p q h) .refl)

end FrontierResearch.ReverseEdge.Signed
