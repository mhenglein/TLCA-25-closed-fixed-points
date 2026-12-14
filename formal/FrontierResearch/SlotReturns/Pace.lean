import FrontierResearch.FiniteInterpolation.Thin

/-! Slow a sequence to meet countably many prescribed schedules, even nonmonotone ones. -/
namespace FrontierResearch.SlotReturns.Pace
open FiniteInterpolation.Thin
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

variable {s : Nat → Nat} {T : Nat → Prop}

def Tends (s : Nat → Nat) := ∀ k, Late fun i => k ≤ s i

theorem pull (a : Tends s) (h : Late T) : Late fun i => T (s i) := by
  obtain ⟨k,v⟩ := h
  obtain ⟨i,b⟩ := a k
  exact ⟨i,fun j d => v _ (b j d)⟩

theorem above (h : ∀ i, i ≤ s i) : Tends s :=
  fun k => ⟨k,fun _ v => Nat.le_trans v (h _)⟩

theorem many {P : Nat → Nat → Prop} (n : Nat) (h : ∀ i ≤ n, Late (P i)) :
    Late fun j => ∀ i ≤ n, P i j := by
  obtain ⟨k,d⟩ := finite (T := P) (List.range (n+1))
    (fun i m => h i (by have := List.mem_range.mp m; omega))
  exact ⟨k,fun j b i e => d j b i (List.mem_range.mpr (by omega))⟩

theorem maximum (n : Nat) (P : Nat → Prop) (z : P 0) :
    ∃ k, P k ∧ ∀ j ≤ n, P j → j ≤ k := by
  induction n with
  | zero => exact ⟨0,z,fun _ d _ => d⟩
  | succ n ih =>
    by_cases e : P (n+1)
    · exact ⟨_,e,fun _ d _ => d⟩
    obtain ⟨k,v,h⟩ := ih
    exact ⟨k,v,fun j b m => h j (by have p : j ≠ n+1 := fun u => e (u ▸ m); omega) m⟩

theorem slow (a : Nat → Nat → Nat) (N : Nat → Nat) :
    ∃ s, Tends s ∧ ∀ j i n, j < s n → n ≤ a j i → N (s n) ≤ i := by
  let P := fun k n => k = 0 ∨ ∀ j ≤ k, ∀ i, n ≤ a j i → N k ≤ i
  have bound (k : Nat) : Late (P k) := by
    have v (j : Nat) : Late fun n => ∀ i, n ≤ a j i → N k ≤ i := by
      obtain ⟨t,d⟩ := many (P := fun i n => a j i < n) (N k)
        (fun i _ => ⟨a j i + 1,fun _ h => h⟩)
      exact ⟨t,fun n h i e => by
        by_cases u : i ≤ N k
        · have := d n h i u
          omega
        omega⟩
    obtain ⟨t,d⟩ := many (P := fun j n => ∀ i, n ≤ a j i → N k ≤ i) k (fun j _ => v j)
    exact ⟨t,fun n h => .inr (d n h)⟩
  let r := fun n => maximum n (fun k => P k n) (.inl rfl)
  let g := fun n => Classical.choose (r n)
  have h (n) : P (g n) n ∧ ∀ k ≤ n, P k n → k ≤ g n := Classical.choose_spec (r n)
  have d : Tends g := by
    intro k
    obtain ⟨t,u⟩ := bound k
    exact ⟨t+k,fun n v => (h n).2 k (by omega) (u n (by omega))⟩
  refine ⟨g,d,?_⟩
  intro j i n v
  exact ((h n).1.resolve_left (by omega)) j (by omega) i

end FrontierResearch.SlotReturns.Pace
