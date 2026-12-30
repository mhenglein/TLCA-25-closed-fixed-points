# parity.lean

Historical Lean input for coordinator/rotation-audit. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch
/- If reversal of each committed opening flips a bit, can a single
aligned endpoint path give the same address after t versus t+1 steps?
Do the two-slot inequality and saturated field recurrence give h+t
including h+t=L? -/
namespace RotationAudit
set_option autoImplicit false
def run {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n+1, x => f (run f n x)

theorem onePath {α : Type} (back : α → α) (color : α → Bool)
    (flip : ∀ a, color (back a) = !(color a)) (t : Nat) (a b : α)
    (sameOrigin : run back t a = run back (t+1) b) : a ≠ b := by
  intro eq
  subst b
  have bad := congrArg color sameOrigin
  change color (run back t a) = color (back (run back t a)) at bad
  rw [flip] at bad
  cases h : color (run back t a) <;> simp [h] at bad

theorem ceiling (L h X t : Nat) (bound : h + t ≤ L) (pos : 1 ≤ h)
    (above : X ≤ h) (below : 1 + min (L-1) (min (h-1) X) ≤ X) :
    X = h ∧ run (fun a => min L (a+1)) t X = h+t := by
  have e : X = h := by omega
  refine ⟨e, ?_⟩
  induction t with
  | zero => exact e
  | succ t ih =>
    rw [run, ih (by omega)]
    omega
#print onePath
#print ceiling
#print axioms onePath
#print axioms ceiling
end RotationAudit

```
