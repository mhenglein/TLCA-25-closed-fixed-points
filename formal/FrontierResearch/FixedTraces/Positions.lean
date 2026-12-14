import FrontierResearch.FixedTraces.Shell
import FrontierResearch.FixedTraces.Select

/-! Separate probes for the two positions in the finite expansion. -/
namespace FrontierResearch.FixedTraces.Positions
open T Stage Recurrence Track Select Shell Bohm Put
set_option autoImplicit false
variable {A : Type} {c : Stages.Data} {k : Nat} {flip : Bool} {a b x y r : T A}

theorem mark (h : x = a ∨ x = b) (n : Nat) (bound : n ≤ k) :
    Mark c x (k-n) (shell c k flip a b n) := by
  induction n with
  | zero =>
    cases flip <;> rcases h with rfl | rfl <;>
      simp only [shell, side, Bool.false_eq_true, ↓reduceIte, Nat.sub_zero]
    · exact .inside .first
    · exact .atHead
    · exact .atHead
    · exact .inside .first
  | succ n ih =>
    rw [shell]
    apply Select.nest
    rw [show k-(n+1)+1 = k-n by omega]
    exact ih (by omega)

theorem toL (h : x = a ∨ x = b) (l : Red (K c k flip a b) r) (p : Red (L c y) r) :
    ∃ w q, (w = y ∨ Literal c w) ∧ Red x q ∧ Red w q ∧ nodes q < nodes r := by
  have d : Ends c (fun w => w = y ∨ Literal c w) :=
    fun i => ⟨.inr ((ends c i).1),.inr ((ends c i).2)⟩
  have m := mark (c := c) (flip := flip) h k (Nat.le_refl _)
  rw [Nat.sub_self] at m
  exact look d m (.step (.inl rfl) .nil) l p

theorem keep {r : Closed} (h : Red (out (lam (Stages.body c)) x) (closedIn r)) :
    ∃ v : Closed, Red x (closedIn v) ∧ nodes v < nodes r := by
  let s : A → Closed := fun _ => ident
  have p := Probes.subRed (fun i => closedIn (A := A) (s i)) h
  have e : sub (fun i => closedIn (A := A) (s i)) x = closedIn (sub s x) := by
    rw [closedIn,renSub]
    rfl
  rw [outSub,closedSub,e,Shell.outL] at p
  rw [Shell.outL] at h
  exact closedPayload h p

end FrontierResearch.FixedTraces.Positions
