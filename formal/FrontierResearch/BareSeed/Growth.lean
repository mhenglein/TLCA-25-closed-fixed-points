import FrontierResearch.BareSeed.Origin

/-! Force growth at every sufficiently late layer and identify the
only possible source of every new maximum. -/
namespace FrontierResearch.BareSeed.Growth
open Marks Marks.M Origin
set_option autoImplicit false
variable {A : Type}

structure Call (A : Type) where
  level : Nat
  body : M (Option A)
  arg : M A

def op (p : Call A) := lam p.level p.body

def term (p : Call A) := app (op p) p.arg

def size (p : Call A) := peak (term p)

def next (f : A) (p r : Call A) :=
  fill (slot p.arg) p.body = app (var f) (term r)

variable {p r : Call A} {f : A}

theorem opLe (p : Call A) : p.level ≤ size p := by
  simp only [size,term,op,peak]
  omega

theorem argLe (p : Call A) : top p.arg ≤ size p :=
  Nat.le_trans (rootBound p.arg) (Nat.le_max_right ..)

theorem budget (h : next f p r) : size r ≤ max (size p) (top p.arg+1) := by
  have a : peak p.body ≤ size p := Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_left ..)
  have b := peakSlot p.arg p.body (size p) a (Nat.le_max_right ..)
  rw [h,peak,Nat.max_le] at b
  exact b.2

theorem grow (h : next f p r) : size r ≤ size p + 1 := by
  have := budget h
  have := argLe p
  omega

theorem maximal (h : next f p r) (d : size r = size p + 1) : top p.arg = size p := by
  have := budget h
  have := argLe p
  omega

theorem preserve {q : T A} {m : Nat} (h : next f p r) (a : records m q (term p))
    (e : plain p.arg = q) : records m q (term r) := by
  have b := step a.1.2 e a.2
  rw [h] at b
  exact b.2

theorem read {q : T A} {m : Nat} {u : M A} (a : records m q u) (b : m < top u) :
    plain u = q := by
  cases u with
  | lam k t => exact a.1.resolve_left (Nat.not_le.mpr b)
  | var | app => exact False.elim ((Nat.not_lt_zero _) b)

theorem stable (h : next f p r) (d : size p < top r.arg) : plain r.arg = plain p.arg :=
  read (preserve h (start (plain p.arg) (Nat.le_refl (size p))) rfl).2 d

/-- The slack is a natural number which never increases. -/
theorem eventual (s : Nat → Nat) (b : Nat) (lower : ∀ i, i ≤ s i + b)
    (upper : ∀ i, s (i+1) ≤ s i + 1) : ∃ n, ∀ i, n ≤ i → s (i+1) = s i+1 := by
  suffices z : ∀ m i, s i + b ≤ m+i → ∃ n, ∀ j, n ≤ j → s (j+1) = s j+1 from
    z (s 0+b) 0 (Nat.le_refl _)
  intro m
  induction m with
  | zero =>
    intro i a
    have atLater (j : Nat) (d : i ≤ j) : s j + b ≤ j := by
      induction j with
      | zero => have : i = 0 := by omega
                subst i
                omega
      | succ j ih =>
        by_cases u : i ≤ j
        · have := ih u
          have := upper j
          omega
        · have : i = j+1 := by omega
          subst i
          omega
    exact ⟨i, fun j h => by
      have := atLater j h
      have := lower (j+1)
      have := upper j
      omega⟩
  | succ m ih =>
    intro i a
    by_cases z : ∃ j, i ≤ j ∧ s (j+1) < s j+1
    · obtain ⟨j,d,c⟩ := z
      have atLater (k : Nat) (u : i ≤ k) : s k + b ≤ m+1+k := by
        induction k with
        | zero => have : i = 0 := by omega
                  subst i
                  omega
        | succ k hyp =>
          by_cases v : i ≤ k
          · have := hyp v
            have := upper k
            omega
          · have : i = k+1 := by omega
            subst i
            omega
      have := atLater j d
      exact ih (j+1) (by omega)
    · refine ⟨i, fun j d => Nat.le_antisymm (upper j) (Nat.le_of_not_lt ?_)⟩
      exact fun c => z ⟨j,d,c⟩

end FrontierResearch.BareSeed.Growth
