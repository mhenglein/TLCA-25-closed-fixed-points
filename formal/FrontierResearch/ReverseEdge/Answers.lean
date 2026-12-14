import FrontierResearch.ReverseEdge.Links

/-! For each classifier, all the label pairs coalesce even when the maps vary with requests. -/
namespace FrontierResearch.ReverseEdge.Answers
open T Factor RawChange.Ground Generator FiniteSections Tail FiniteIterates Projection Slots SwapLabels Menu Codes BohmSeed FiniteInterpolation
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

open _root_.FrontierResearch.ReverseEdge.Links (Written Common Edge Gamma)
open Trial (FiniteTests)
open OneContext.Local (Hit)
open DeedBox.Missed (Listed)
variable {l t : List Closed}

/-- Keep the actual written program in the A137 menu argument. -/
theorem choose (r : Realizes n C) (c : FiniteTests C) (l t : List Closed) :
    ∃ Q, Written (operator Q) ∧ (∀ x ∈ t, Hit C Q x) ∧ SameOn (padded Q) l := by
  let targets := (List.finRange (n+1)).map (pointAt C)
  obtain ⟨z,h⟩ := Menu.wait targets
  let m := z :: tag 0 :: l
  obtain ⟨d,b⟩ := Batch.choose c t m
  let G := padded (Interpret.term d)
  have prep (u : Closed) (j : u ∈ m) : Listed targets (Tag.picker G ·ₗ u) := by
    have f : Fixed (after (Interpret.term d)) (ask u d) :=
      (Beta.app ((constApply _ _).trans (driven _)).symm .refl).trans (Tag.fixed G u)
    obtain ⟨i,e⟩ := (restrictedIff r _).mp (Count.one (b.2 u j) f)
    exact ⟨_,List.mem_map_of_mem (List.mem_finRange i),(Tag.applyPicker _ _).trans e⟩
  have eq (u : Closed) (j : u ∈ m) : Beta (Tag.call G u) (Tag.picker G ·ₗ z) :=
    (Tag.applyPicker G u).symm.trans
      (h _ _ (prep z List.mem_cons_self) (prep u j)).symm
  exact ⟨_,⟨d,.inl rfl⟩,b.1,fun u w => (eq u (by simp [m,w])).trans (eq _ (by simp [m])).symm⟩

theorem edge (r : Realizes n C) (c : FiniteTests C) (a : InRange C X) (b : InRange C Y)
    (l : List Closed) : Edge l X Y := by
  have p : ∀ x ∈ [X,Y], InRange C x := by
    intro x h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl <;> assumption
  obtain ⟨t,_,h⟩ := Cycles.requests _ p
  obtain ⟨Q,w,d,v⟩ := choose r c (tag 1 :: l) t
  exact ⟨_,w,v,(h Q d X (by simp)).2.2,(h Q d Y (by simp)).2.2⟩

theorem collapse (r : Realizes n C) (c : FiniteTests C) (a : InRange C X) (b : InRange C Y) :
    Common X Y := fun l => .add (edge r c a b l)

theorem labels (r : Realizes n C) (c : FiniteTests C) (u v x y : Closed) :
    Common (label C u v) (label C x y) := by
  obtain ⟨M,h,t⟩ := Labels.extract r c u v x y
  exact along Links.common
    (context Links.common M (collapse r c (onRange _ _ _) (onRange _ _ _))) h t

theorem mixed (r : Realizes n C) (c : FiniteTests C) (u v x y : Closed) (a : InRange C X) :
    Common (enc (label C u v) (label C x y)) X := by
  obtain ⟨p,q,h⟩ := rangeIff.mp a
  exact Links.common.chain (slots Links.common (labels r c _ _ _ _) (labels r c _ _ _ _))
    (Links.common.base h.symm)

end FrontierResearch.ReverseEdge.Answers
