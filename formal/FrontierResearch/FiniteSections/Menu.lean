import FrontierResearch.FiniteSections.Refine
import FrontierResearch.FiniteSections.Raw

/-! One waiting input synchronizes an arbitrary finite set of tags.
No fixed-count bound is made on the particular map selected. -/
namespace FrontierResearch.FiniteSections.Menu
open T Factor BohmSeed FiniteInterpolation Codes Projection DeedBox.Missed
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

open Trial (FiniteTests)
open OneContext.Local (Hit)
variable {l t : List Closed}

theorem wait (l : List Closed) :
    ∃ z : Closed, ∀ h u : Closed, Listed l (h ·ₗ z) → Listed l (h ·ₗ u) →
      Beta (h ·ₗ z) (h ·ₗ u) := by
  classical
  let p (y : Closed) := Listed [y]
  let rest (y : Closed) := l.filter (fun x => decide (¬ p y x))
  let q (y : Closed) := Listed (rest y)
  have a (y x : Closed) (b : p y x) : ¬ q y x := by
    rintro ⟨v,m,e⟩
    exact (of_decide_eq_true (List.mem_filter.mp m).2) (listClosed _ e b)
  obtain ⟨z,h⟩ := Flexible.cuts l (P := p) (Q := q) (fun _ => listSearch _)
    (fun _ => listSearch _) (fun _ => listClosed _) (fun _ => listClosed _) a
  refine ⟨z,?_⟩
  rintro f u ⟨x,m,e⟩ ⟨y,k,g⟩
  by_cases r : p x y
  · obtain ⟨t,j,v⟩ := r
    cases List.mem_singleton.mp j
    exact e.trans (g.trans v).symm
  exact (h x m f u ⟨x,List.mem_cons_self,e⟩
    ⟨y,List.mem_filter.mpr ⟨k,decide_eq_true r⟩,g⟩).elim

def SameOn (F : Closed) (l : List Closed) :=
  ∀ u ∈ l, Beta (Tag.call F u) (Tag.call F (tag 0))

theorem synch (C : Closed) (a : SwapLabels.Realizes n C) (c : FiniteTests C)
    (r l : List Closed) :
    ∃ Q, (∀ x ∈ r, Hit C Q x) ∧ SameOn (padded Q) l := by
  let anchors := (List.finRange (n+1)).map (pointAt C)
  obtain ⟨z,h⟩ := wait anchors
  let m := z :: tag 0 :: l
  obtain ⟨d,b⟩ := Batch.choose c r m
  let G := padded (Interpret.term d)
  have prep (u : Closed) (j : u ∈ m) : Listed anchors (Tag.picker G ·ₗ u) := by
    have f : Fixed (after (Interpret.term d)) (ask u d) :=
      (Beta.app ((constApply _ _).trans (driven _)).symm .refl).trans (Tag.fixed G u)
    obtain ⟨i,e⟩ := (restrictedIff a _).mp (Count.one (b.2 u j) f)
    exact ⟨_,List.mem_map_of_mem (List.mem_finRange i),(Tag.applyPicker _ _).trans e⟩
  have conn (u : Closed) (j : u ∈ m) : Beta (Tag.call G u) (Tag.picker G ·ₗ z) :=
    (Tag.applyPicker G u).symm.trans
      (h _ _ (prep z List.mem_cons_self) (prep u j)).symm
  exact ⟨_,b.1,fun u w => (conn u (by simp [m,w])).trans (conn _ (by simp [m])).symm⟩

theorem onData (a : SwapLabels.Realizes n C) (c : FiniteTests C) (l : List Closed)
    (p : ∀ x ∈ t, InRange C x) (r : List Closed) :
    ∃ Q, (∀ x ∈ r, Hit C Q x) ∧ SameOn (padded Q) l ∧
      ∀ x ∈ t, Injective.Periodic (padded Q) x := by
  obtain ⟨s,_,u⟩ := Cycles.requests t p
  obtain ⟨Q,b,g⟩ := synch C a c (s ++ r) l
  refine ⟨Q,fun x i => b x (List.mem_append_right _ i),g,?_⟩
  intro x i
  exact Injective.periodicCongr (constApply _ _).symm .refl
    (u Q (fun y j => b y (List.mem_append_left _ j)) x i).2.2

end FrontierResearch.FiniteSections.Menu
