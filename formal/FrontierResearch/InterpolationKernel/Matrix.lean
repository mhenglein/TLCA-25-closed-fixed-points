import FrontierResearch.InterpolationKernel.Read

/-! Read the row of an argument's first name. One bit in this row is reserved
for each program of index at most that name. -/
namespace FrontierResearch.InterpolationKernel.Matrix
open T Data D Histories Print Read FiniteInterpolation.Thin
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E X Y Z H Q R u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

abbrev Board := Nat → Nat → Bool

def bit (d : D) : Bool := decide (d = z)
def code (b : Bool) : D := if b then z else p z z

def packRows (f : Nat → D) : Nat → D
  | 0 => z
  | n+1 => p (f 0) (packRows (fun i => f (i+1)) n)

theorem length (f : Nat → D) (n : Nat) : depth (packRows f n) = n := by
  induction n generalizing f with
  | zero => rfl
  | succ _ ih => rw [packRows,depth,ih]

theorem extract (f : Nat → D) (h : i < n) : rowAt i (packRows f n) = f i := by
  induction n generalizing f i with
  | zero => cases h
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih _ (Nat.lt_of_succ_lt_succ h)

theorem keep {f g : Nat → D} (h : k ≤ n) (t : ∀ i < k, f i = g i) :
    ∃ d, packRows g n = cat (packRows f k) d := by
  induction k generalizing f g n with
  | zero => exact ⟨_,rfl⟩
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨d,b⟩ := ih (f := fun j => f (j+1)) (g := fun j => g (j+1))
        (Nat.le_of_succ_le_succ h) (fun j e => t _ (Nat.succ_lt_succ e))
      exact ⟨d,by rw [packRows,packRows,t 0 (by omega),b,cat]⟩

def line (M : Board) (i : Nat) := packRows (fun j => code (M i j)) (i+1)
def grid (M : Board) (k : Nat) := packRows (line M) (k+1)
def cell (k i : Nat) (d : D) := bit (rowAt i (rowAt k d))

theorem read (M : Board) (h : i ≤ k) : cell k i (grid M k) = M k i := by
  rw [cell,grid,extract _ (Nat.lt_succ_self k),line,extract _ (Nat.lt_succ_of_le h)]
  cases M k i <;> rfl

theorem rows {M N : Board} (h : ∀ j ≤ k, M k j = N k j) : line M k = line N k := by
  have go {f g : Nat → D} {n : Nat} (p : ∀ i < n, f i = g i) : packRows f n = packRows g n := by
    induction n generalizing f g with
    | zero => rfl
    | succ _ ih =>
      rw [packRows,packRows,p 0 (by omega)]
      exact congrArg _ (ih fun i e => p (i+1) (Nat.succ_lt_succ e))
  exact go fun i e => congrArg code (h i (Nat.le_of_lt_succ e))

variable {m : Stages.Data} {M N : Board}

theorem sameGrid (w : Prints m) (e : Earliest X k) (h : k ≤ n)
    (t : ∀ j ≤ k, ∀ i ≤ j, M j i = N j i) :
    Beta (tag m X (grid M k)) (tag m X (grid N n)) := by
  obtain ⟨d,b⟩ := keep (f := line M) (g := line N) (Nat.succ_le_succ h)
    (fun j v => rows (t j (Nat.le_of_lt_succ v)))
  rw [grid,grid,b,packRows,cat]
  exact grow w _ _ _ (by rw [length]; exact e.1)

def Tends (f : Nat → Board) (M : Board) :=
  ∀ k i, Late fun j => f j k i = M k i

theorem stabilizes {f : Nat → Board} (w : Prints m) (e : Earliest X k) (p : Tends f M) :
    Late fun j => Beta (tag m X (grid (f j) j)) (tag m X (grid M k)) := by
  have h := finite (T := fun a j => ∀ i ∈ List.range (a+1), f j a i = M a i)
    (List.range (k+1)) (fun a _ => finite (T := fun i j => f j a i = M a i)
      (List.range (a+1)) (fun i _ => p a i))
  obtain ⟨i,t⟩ := h
  refine ⟨i+k,fun j b => (sameGrid w e (by omega) ?_).symm⟩
  exact fun a u v z => (t j (by omega) a (List.mem_range.mpr (by omega))
    v (List.mem_range.mpr (by omega))).symm

end FrontierResearch.InterpolationKernel.Matrix
