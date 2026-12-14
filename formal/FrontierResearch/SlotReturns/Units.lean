import FrontierResearch.SlotReturns.Mask

/-! Explicit hypotheses for the identity operations from the open diagrams. -/
namespace FrontierResearch.SlotReturns.Units
open T Factor Projection Slots SwapLabels Reset Mask
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

variable {M d t : Closed}

def UnitAt (C M d : Closed) :=
  (∀ X Y, InRange C X → InRange C Y → InRange C (M ·ₗ X ·ₗ Y)) ∧
  (∀ X, InRange C X → Beta (M ·ₗ X ·ₗ d) X) ∧
  (∀ Y, InRange C Y → Beta (M ·ₗ d ·ₗ Y) Y)

def row (C : Closed) (i : Nat) := out C (anchor C) (witness i)

def Units (C : Closed) := ∀ i, ∃ M, UnitAt C M (row C i)

theorem distinctRows (r : Realizes n C) (e : Beta (row C i) (row C j)) : i = j :=
  witnessDistinct i j (cancelFirst r e)

theorem neutral (a : UnitAt C M d) (b : InRange C X) (e : Beta Y d) :
    Beta (M ·ₗ X ·ₗ Y) X :=
  (Beta.app .refl e).trans (a.2.1 _ b)

theorem replace (a : UnitAt C M d) (b : InRange C Y) (e : Beta X d) :
    Beta (M ·ₗ X ·ₗ Y) Y :=
  (Beta.app (.app .refl e) .refl).trans (a.2.2 _ b)

def protect (C : Closed) (l : List Closed) (k i : Nat) :=
  l ++ ((List.range k).filter fun j => j != i).map fun j => const (row C j)

theorem covers {l : List Closed} (h : Listed l Q X) (C : Closed) (k i : Nat) :
    Listed (protect C l k i) Q X := by
  obtain ⟨f,m,e⟩ := h
  exact ⟨f,List.mem_append_left _ m,e⟩

theorem other (l : List Closed) (Q C : Closed) (m : j < k) (h : j ≠ i) :
    Listed (protect C l k i) Q (row C j) :=
  ⟨const (row C j),List.mem_append_right _ (List.mem_map.mpr
    ⟨j,List.mem_filter.mpr ⟨List.mem_range.mpr m,by simp [h]⟩,rfl⟩),(constApply _ _).symm⟩

theorem fresh {l : List Closed} (r : Realizes n C) (h : ¬ Listed l Q (row C i)) :
    ¬ Listed (protect C l k i) Q (row C i) := by
  rintro ⟨f,m,e⟩
  rcases List.mem_append.mp m with a|a
  · exact h ⟨f,a,e⟩
  obtain ⟨j,b,rfl⟩ := List.mem_map.mp a
  have u := distinctRows r (e.trans (constApply _ _))
  have v := (List.mem_filter.mp b).2
  simp [u] at v

end FrontierResearch.SlotReturns.Units
