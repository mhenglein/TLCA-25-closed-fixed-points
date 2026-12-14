import FrontierResearch.RotatingSeeds.Spine

/-! Keep the full history on abstractions reachable through applications.
In a simultaneous substitution, a copy receives a new record at its
root only. The interiors of abstractions are ordinary terms. -/
namespace FrontierResearch.RotatingSeeds.Shell
open Tracks
set_option autoImplicit false
variable {A : Type}

abbrev History := Nat → Stamp

inductive Tree (A : Type) where
  | var (x : A)
  | app (p q : Tree A)
  | lam (h : History) (body : T (Option A))

open Tree

def plain : Tree A → T A
  | var x => .var x
  | app p q => .app (plain p) (plain q)
  | lam _ b => .lam b

def padding : History := fun _ => ⟨1,0⟩

def top : Tree A → History
  | lam h _ => h
  | _ => padding

def old (c t : Nat) (s : Stamp) := s.height < t+c+s.param

def prior (c t : Nat) : Tree A → Prop
  | var _ => True
  | app p q => prior c t p ∧ prior c t q
  | lam h _ => old c t (h 0)

def mark (s : Stamp) (v : Tree A) : Tree A :=
  match v with
  | lam h b => lam (fun | 0 => s | k+1 => h k) b
  | u => u

def erase (v : Nat → Tree A) := fun k => plain (v k)

def fill (c t : Nat) (v : Nat → Tree Unit) : Tree (Option Nat) → Tree Unit
  | var none => var ()
  | var (some j) => mark (newAt c t j) (v j)
  | app p q => app (fill c t v p) (fill c t v q)
  | lam h b => lam h (sub (up (Spine.supply (erase v))) b)

def row (v : Nat → Tree A) : Nat → Tree A
  | 0 => v 0
  | n+1 => app (row v n) (v (n+1))

def find : Nat → Nat → Tree A → Option (Tree A)
  | 0, _, u => some u
  | n+1, r, app p q => if r = n+1 then some q else find n r p
  | _+1, _, _ => none

def valid (n : Nat) : Tree (Option Nat) → Prop
  | var none => True
  | var (some j) => 1 ≤ j ∧ j ≤ n
  | app p q => valid n p ∧ valid n q
  | lam _ _ => True

theorem unmark (s : Stamp) (u : Tree A) : plain (mark s u) = plain u := by
  cases u <;> rfl

theorem eraseFill (c t : Nat) (v : Nat → Tree Unit) (u : Tree (Option Nat)) :
    plain (fill c t v u) = sub (Spine.supply (erase v)) (plain u) := by
  induction u with
  | var x =>
    cases x with
    | none => rfl
    | some j => exact unmark _ (v j)
  | app p q i j => rw [fill,plain,i,j,plain,sub]
  | lam => rfl

theorem eraseRow (v : Nat → Tree A) (n : Nat) :
    plain (row v n) = Spine.row (erase v) n := by
  induction n with
  | zero => rfl
  | succ _ ih => rw [row,plain,ih,Spine.row]; rfl

theorem read (v : Nat → Tree A) {r n : Nat} (b : r ≤ n) :
    find n r (row v n) = some (v r) := by
  induction n with
  | zero => have : r = 0 := by omega
            subst r; rfl
  | succ k ih =>
    rw [row,find]
    split
    · subst r; rfl
    · exact ih (by omega)

end FrontierResearch.RotatingSeeds.Shell
