import Init

/-! Dates of matched events on two histories. A charge on the common
trace can lose at most b from each selected event on the shorter side.
A skipped event on that side must itself have charge at most b. -/
namespace FrontierResearch.DemandedSeeds.Balance
set_option autoImplicit false
variable {A B : Type} {i j k n b : Nat} {s t : Bool}

inductive Event where
  | mark (date : Nat)
  | hit (date : Nat)
  | other

open Event

/-- On the first history, count both marked and ordinary hits.
    On the second, only ordinary hits have the selected colour. -/
def date (first : Bool) : Event → Nat
  | mark d => if first then d else 0
  | hit d => d
  | other => 0

/-- Each source event is skipped or matched to the next common event.
    The entries of the second list are already zero for the other colours. -/
inductive Projects (first : Bool) (b : Nat) : List Event → List Nat → Prop where
  | nil : Projects first b [] []
  | drop {e l r} : date first e ≤ b → Projects first b l r →
      Projects first b (e :: l) r
  | keep {e h l r} : h ≤ date first e → date first e ≤ h + b →
      Projects first b l r → Projects first b (e :: l) (h :: r)

def charge (first : Bool) (b : Nat) : List Event → Nat
  | [] => 0
  | e :: l => (date first e - b) + charge first b l

def demand (b : Nat) : List Event → Nat
  | [] => 0
  | mark d :: l => (d - b) + demand b l
  | _ :: l => demand b l

def hits : List Event → Nat
  | [] => 0
  | hit _ :: l => hits l + 1
  | _ :: l => hits l

variable {l : List Event} {r z : List Nat}

theorem low (h : Projects s b l r) : charge s b l ≤ r.sum := by
  induction h with
  | nil => exact Nat.le_refl _
  | drop e _ ih => rw [charge]; omega
  | keep _ e _ ih => rw [charge, List.sum_cons]; omega

theorem high (h : Projects s b l r) : r.sum ≤ charge s 0 l := by
  induction h with
  | nil => exact Nat.le_refl _
  | drop _ _ ih => rw [charge]; omega
  | keep h _ _ ih => rw [charge, List.sum_cons]; omega

theorem cancel (b : Nat) (l : List Event) :
    demand b l + charge false 0 l ≤ charge true b l + b * hits l := by
  induction l with
  | nil => simp [demand, charge, hits]
  | cons e l ih =>
    cases e <;> simp only [demand, charge, hits, date, Nat.mul_succ,
      Bool.false_eq_true, ↓reduceIte] <;> omega

/-- No conclusion about skipped events on the longer prefix is needed.
    In particular the common computation need not terminate. -/
theorem bound (a : Projects true b l r) (c : Projects false b l (r ++ z)) :
    demand b l ≤ b * hits l := by
  have := low a
  have k := high c
  rw [List.sum_append] at k
  have := cancel b l
  omega

theorem full (a : Projects true b l r) (c : Projects false b l r) :
    demand b l ≤ b * hits l :=
  bound (z := []) a (by simpa using c)

end FrontierResearch.DemandedSeeds.Balance
