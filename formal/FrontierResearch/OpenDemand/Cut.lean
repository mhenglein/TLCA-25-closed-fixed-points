import FrontierResearch.OpenDemand.Program
import FrontierResearch.Injective

/-! Finite replacements for a tagged self-application, open in its terminal.
The terminal need not be a fixed point. -/
namespace FrontierResearch.OpenDemand.Cut
open T Factor Bohm BohmSeed Shield Program Injective
set_option autoImplicit false
variable {A B : Type} {i j k n b : Nat} {s t : Bool}

local infixl:70 " ·ₗ " => T.app
variable {F X : Closed} {d z : T A}

def layers (F X : Closed) (d z : T A) : Nat → T A
  | 0 => const z
  | n+1 => bound F X d (layers F X d z n)

def stopAt (F X : Closed) (d z : T A) (n : Nat) :=
  gate X d I (layers F X d z n ·ₗ I)

theorem subLayers (s : A → T B) (F X : Closed) (d z : T A) (n : Nat) :
    sub s (layers F X d z n) = layers F X (sub s d) (sub s z) n := by
  induction n with
  | zero => rw [layers, layers, const, const, sub, shift]
  | succ n ih => rw [layers, layers, subBound, ih]

theorem noLayer (F X : Closed) (d z : T A) :
    Beta (stopAt F X d z 0) z :=
  (fire _ _ _).trans (constApply z I)

theorem another (F X : Closed) (d z : T A) (n : Nat) :
    Beta (stopAt F X d z (n+1)) (closedIn F ·ₗ stopAt F X d z n) := by
  unfold stopAt
  rw [layers]
  refine (fire _ _ _).trans ((useBound F X d _ I).trans (.app ?_ .refl))
  exact Beta.trans Beta.root (recover (closedIn F))

theorem decode (F X : Closed) (d z : T A) (n : Nat) :
    Beta (stopAt F X d z n) (it (closedIn F) n z) := by
  induction n with
  | zero => exact noLayer _ _ _ _
  | succ n ih => exact (another F X d z n).trans (.app .refl ih)

end FrontierResearch.OpenDemand.Cut
