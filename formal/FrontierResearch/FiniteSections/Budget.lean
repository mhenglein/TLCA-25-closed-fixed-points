import FrontierResearch.FiniteSections.Deep

/-! If m different indices hit at most n+1 fixed classes and m exceeds
n+1, at most n indices can be isolated. -/
namespace FrontierResearch.FiniteSections.Budget
open T Projection FiniteIterates DeedBox.Redex
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

variable {s : List Nat}

def Covered (F C : Closed) (n : Nat) (s : List Nat) :=
  ∀ i ∈ s, ∃ a : Fin (n+1), Beta (candidate F i) (pointAt C a)

theorem split (b : Covered F C n s) (u : s.Nodup) :
    ∃ l : List Nat, ∃ t : List (Fin (n+1)), l.Nodup ∧ t.Nodup ∧
      l.length + t.length = s.length ∧
      (∀ i ∈ l, i ∈ s ∧ Repeated F i) ∧
      (∀ a ∈ t, ∃ i ∈ s, ¬ Repeated F i ∧ Beta (candidate F i) (pointAt C a)) := by
  induction s with
  | nil => exact ⟨[],[],by simp⟩
  | cons i s ih =>
    have v := List.nodup_cons.mp u
    obtain ⟨l,t,h,g,c,p,q⟩ := ih (fun j m => b j (List.mem_cons_of_mem _ m)) v.2
    by_cases z : Repeated F i
    · refine ⟨i::l,t,List.nodup_cons.mpr ⟨fun m => v.1 (p i m).1,h⟩,g,?_,?_,?_⟩
      · simp only [List.length_cons]; omega
      · intro j m
        rcases List.mem_cons.mp m with rfl|w
        · exact ⟨List.mem_cons_self,z⟩
        exact ⟨List.mem_cons_of_mem _ (p _ w).1,(p _ w).2⟩
      intro a m
      obtain ⟨j,d,r,y⟩ := q a m
      exact ⟨j,List.mem_cons_of_mem _ d,r,y⟩
    obtain ⟨a,e⟩ := b i List.mem_cons_self
    have fresh (m : a ∈ t) : False := by
      obtain ⟨j,d,_,y⟩ := q a m
      exact z ⟨j,fun w => v.1 (w.symm ▸ d),e.trans y.symm⟩
    refine ⟨l,a::t,h,List.nodup_cons.mpr ⟨fresh,g⟩,?_,?_,?_⟩
    · simp only [List.length_cons]; omega
    · exact fun j m => ⟨List.mem_cons_of_mem _ (p j m).1,(p j m).2⟩
    intro a' m
    rcases List.mem_cons.mp m with rfl|w
    · exact ⟨_,List.mem_cons_self,z,e⟩
    obtain ⟨j,d,r,y⟩ := q a' w
    exact ⟨j,List.mem_cons_of_mem _ d,r,y⟩

theorem allowance (b : Covered F C n s) (u : s.Nodup) (h : n+1 < s.length) :
    ∃ l : List Nat, l.Nodup ∧ s.length ≤ n + l.length ∧
      ∀ i ∈ l, i ∈ s ∧ Repeated F i := by
  obtain ⟨l,t,d,g,c,p,q⟩ := split b u
  have count {r : List (Fin (n+1))} (a : r.Nodup) : r.length ≤ n+1 := by
    simpa only [List.length_finRange] using a.length_le_of_subset
      (l₂ := List.finRange (n+1)) (fun i _ => List.mem_finRange i)
  have := count g
  obtain ⟨i,m⟩ := List.length_pos_iff_exists_mem.mp (show 0 < l.length by omega)
  obtain ⟨a,e⟩ := b i (p i m).1
  have k : ¬ a ∈ t := by
    intro v
    obtain ⟨j,_,r,y⟩ := q a v
    by_cases w : j = i
    · subst j; exact r (p i m).2
    exact r ⟨i,w,y.trans e.symm⟩
  have j := count (List.nodup_cons.mpr ⟨k,g⟩)
  rw [List.length_cons] at j
  exact ⟨l,d,by omega,p⟩

end FrontierResearch.FiniteSections.Budget
