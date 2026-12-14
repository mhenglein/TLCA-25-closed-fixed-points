import FrontierResearch.DemandedSeeds.Balance

/-! Count distinct ordinary hits from marked generations. The indices selected
by Reached are in chronological order, with intervening events unrestricted. -/
namespace FrontierResearch.DemandedSeeds.Growth
open Balance Balance.Event
set_option autoImplicit false
variable {A B : Type} {i j k n b : Nat} {s t : Bool}

variable {l : List Event} {r z : List Nat}

inductive Reached : List Event → Nat → Prop where
  | zero : Reached [] 0
  | next {l n d} : Reached l n → n + 1 ≤ d → Reached (l ++ [mark d]) (n+1)
  | skip {l n e} : Reached l n → Reached (l ++ [e]) n

def tri : Nat → Nat
  | 0 => 0
  | n+1 => tri n + (n+1)

theorem twice (n : Nat) : 2 * tri n = n * (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tri, Nat.mul_add, ih, Nat.succ_mul n (n+1+1), Nat.mul_succ n (n+1)]
    omega

theorem sum (b : Nat) (l v : List Event) :
    demand b (l ++ v) = demand b l + demand b v := by
  induction l with
  | nil => simp [demand]
  | cons e l ih =>
    cases e <;> simp only [List.cons_append, demand, ih, Nat.add_assoc]

theorem generations (a : Reached l n) (b : Nat) :
    tri (n-b) ≤ demand b l := by
  induction a with
  | zero => simp [tri, demand]
  | @next l n d _ le ih =>
    rw [sum]
    simp only [demand]
    by_cases h : n < b
    · rw [Nat.sub_eq_zero_of_le h]
      exact Nat.zero_le _
    rw [show n + 1 - b = n - b + 1 by omega, tri]
    omega
  | skip _ ih => rw [sum]; omega

theorem quadratic (a : Reached l n) (h : Projects true b l r)
    (k : Projects false b l (r ++ z)) :
    (n-b) * (n-b+1) ≤ 2 * (b * hits l) := by
  rw [← twice]
  exact Nat.mul_le_mul_left 2 (Nat.le_trans (generations a b) (bound h k))

theorem length (l : List Event) : hits l ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons e l ih =>
    cases e <;> simp only [hits, List.length_cons] <;> omega

theorem both (a : Reached l n) (h : Projects true b l r) (k : Projects false b l r) :
    (n-b) * (n-b+1) ≤ 2 * (b * hits l) :=
  quadratic (z := []) a h (by simpa using k)

end FrontierResearch.DemandedSeeds.Growth
