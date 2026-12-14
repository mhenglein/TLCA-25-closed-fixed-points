import FrontierResearch.RotatingSeeds.Tracks

/-! Open the n binders together. In that body the free name f is none
and parameter j is some j, numbered from 1. -/
namespace FrontierResearch.RotatingSeeds.Spine
open T Tracks
set_option autoImplicit false
variable {A B : Type} {n : Nat}

def row (v : Nat → T A) : Nat → T A
  | 0 => v 0
  | k+1 => app (row v k) (v (k+1))

def slot : Nat → Nat → T A → Option (T A)
  | 0, _, t => some t
  | k+1, r, app p q => if r = k+1 then some q else slot k r p
  | _+1, _, _ => none

theorem read (v : Nat → T A) {r : Nat} (b : r ≤ n) :
    slot n r (row v n) = some (v r) := by
  induction n with
  | zero => have : r = 0 := by omega
            subst r; rfl
  | succ k ih =>
    rw [row,slot]
    split
    · subst r; rfl
    · exact ih (by omega)

theorem reconstruct (v : Nat → T A) {t : T A}
    (h : ∀ r, r ≤ n → slot n r t = some (v r)) : t = row v n := by
  induction n generalizing t with
  | zero => exact Option.some.inj (h 0 (by omega))
  | succ k ih =>
    have a := h (k+1) (by omega)
    cases t with
    | var | lam => cases a
    | app p q =>
      simp only [slot, ↓reduceIte, Option.some.injEq] at a
      rw [row, a]
      refine congrArg (fun s => app s (v (k+1))) (ih ?_)
      intro r b
      simpa only [slot, if_neg (by omega : r ≠ k+1)] using h r (by omega)

theorem fill (s : A → T B) (v : Nat → T A) (k : Nat) :
    sub s (row v k) = row (fun r => sub s (v r)) k := by
  induction k with
  | zero => rfl
  | succ _ ih => rw [row,sub,row,ih]

theorem equal {v u : Nat → T A} (e : row v n = row u n) (r : Nat) (b : r ≤ n) :
    v r = u r := by
  have a := read v b
  rw [e, read u b] at a
  exact (Option.some.inj a).symm

def parameters (n r : Nat) : T (Option Nat) := var (some (turns n r))

def pattern (n : Nat) : T (Option Nat) :=
  app (var none) (row (parameters n) n)

def supply (v : Nat → T Unit) : Option Nat → T Unit
  | none => var ()
  | some j => v j

theorem head {v : Nat → T Unit} {g : T (Option Nat)}
    (bound : ∀ j, g = var (some j) → 1 ≤ j ∧ j ≤ n)
    (binders : ∀ j, 1 ≤ j → j ≤ n → ∃ u, v j = lam u)
    (e : sub (supply v) g = var ()) : g = var none := by
  cases g with
  | lam | app => cases e
  | var x =>
    cases x with
    | none => rfl
    | some j =>
      obtain ⟨l,r⟩ := bound j rfl
      obtain ⟨_,a⟩ := binders j l r
      change v j = var () at e
      rw [a] at e
      cases e

end FrontierResearch.RotatingSeeds.Spine
