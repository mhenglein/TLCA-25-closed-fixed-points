import FrontierResearch.FiniteSections.Cycles

/-! The same finite list of repeated indices works for every varying
observer on the chosen data, even one proposed after seeing the selected map. -/
namespace FrontierResearch.FiniteSections.Reach
open T Projection Slots Tail FiniteIterates FiniteInterpolation Codes Cycles Generator Recurrence
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

open Trial (FiniteTests)
open DeedBox.Redex (width Repeated Cofinal)
open OneContext.Local (Hit)
variable {s l : List Nat} {t : List Closed}

def Persists (F W : Closed) (l : List Nat) :=
  Universal W ∧ ∃ D, Red W D ∧ ∀ V, Red D V →
    (∀ i ∈ l, ¬ Lacks (DeedBox.Collision.code F) i V) ∧ l.length ≤ width V

theorem persists (d : varies F H) (p : twiceDeep F X) (b : Beta (H ·ₗ X) W)
    (u : l.Nodup) (k : 0 < l.length) (r : ∀ i ∈ l, Repeated F i) : Persists F W l := by
  obtain ⟨i,m⟩ := List.length_pos_iff_exists_mem.mp k
  obtain ⟨D,h,g⟩ := Deep.list d p b l r
  refine ⟨Deep.allTerms (r i m) d p b,D,h,fun V w => ⟨g V w,?_⟩⟩
  obtain ⟨t,a,z⟩ := DeedBox.Redex.cover (DeedBox.Collision.code F) V
  exact Nat.le_trans (u.length_le_of_subset (fun j v => z j (g V w j v))) a

def Sees (t : List Closed) (H : Closed) :=
  ∃ X ∈ t, ∃ Y ∈ t, ¬ Beta (H ·ₗ X) (H ·ₗ Y)

def Carries (F : Closed) (t : List Closed) (l : List Nat) :=
  ∀ H, Sees t H → ∀ X ∈ t, ∀ W, Beta (H ·ₗ X) W → Persists F W l

theorem chosen (a : Fit C Q t s n) (u : s.Nodup) (b : n+1 < s.length) :
    ∃ l : List Nat, l.Nodup ∧ l ⊆ s ∧ s.length ≤ n + l.length ∧
      Carries (operator Q) t l := by
  obtain ⟨l,p,h,r⟩ := pool a u b
  refine ⟨l,p,fun _ k => (r _ k).1,h,?_⟩
  rintro H ⟨x,w,y,j,g⟩ X m W e
  exact persists (observes a w j g) (periodDeep (a.1 X m).2.2) e p (by omega)
    (fun i z => (r i z).2)

theorem shared (a : SwapLabels.Realizes n C) (c : FiniteTests C)
    (t : List Closed) (h : ∀ x ∈ t, InRange C x) (r : List Closed)
    (u : s.Nodup) (b : n+1 < s.length) :
    ∃ Q, (∀ x ∈ r, Hit C Q x) ∧ Fit C Q t s n ∧
      ∃ l : List Nat, l.Nodup ∧ l ⊆ s ∧ s.length ≤ n + l.length ∧
        Carries (operator Q) t l := by
  obtain ⟨Q,v,f⟩ := fit a c t h r s
  exact ⟨Q,v,f,chosen f u b⟩

def Large (W : Closed) :=
  Universal W ∧ ∀ k, ∃ D, Red W D ∧ ∀ V, Red D V → k < width V

theorem large (a : ∀ k : Nat, ∃ F, ∃ l : List Nat, k < l.length ∧ Persists F W l) :
    Large W := by
  have each (k : Nat) : Universal W ∧ ∃ D, Red W D ∧ ∀ V, Red D V → k < width V := by
    obtain ⟨_,_,p,u,D,h,g⟩ := a k
    exact ⟨u,D,h,fun V t => Nat.lt_of_lt_of_le p (g V t).2⟩
  exact ⟨(each 0).1,fun k => (each k).2⟩

theorem excludes (a : Large W) (k : Nat) : ¬ Cofinal width W k := by
  intro c
  obtain ⟨D,h,g⟩ := a.2 k
  obtain ⟨V,v,b⟩ := c D h
  exact Nat.not_lt_of_le b (g V v)

theorem noReturn (a : Large W) : ¬ Recurrent W :=
  fun c => excludes a (width W) (fun _ h => ⟨_,c _ h,Nat.le_refl _⟩)

theorem strict (a : SwapLabels.Realizes n C) (c : FiniteTests C) (x : InRange C X)
    (y : InRange C Y) (e : ¬ Beta (H ·ₗ X) (H ·ₗ Y)) (b : Beta (H ·ₗ X) W) :
    Large W := by
  apply large
  intro k
  have t : ∀ w ∈ [X,Y], InRange C w := by
    intro w m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl <;> assumption
  obtain ⟨Q,_,_,l,_,_,g,r⟩ := shared (s := List.range (n+k+2)) a c [X,Y] t [] List.nodup_range
    (by rw [List.length_range]; omega)
  rw [List.length_range] at g
  exact ⟨operator Q,l,by omega,r H ⟨X,by simp,Y,by simp,e⟩ X (by simp) W b⟩

end FrontierResearch.FiniteSections.Reach
