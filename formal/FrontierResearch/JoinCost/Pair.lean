import FrontierResearch.JoinCost.Restart

/-! A join cannot be inside the unfinished prefixes on both sides.
Each reduction either ends on its own prefix or paid the full delay. -/
namespace FrontierResearch.JoinCost.Pair
open T Directed.Budget Directed.Delay
open FrontierResearch.JoinCost.Delay (pending Blocks)
open FrontierResearch.JoinCost.Restart (start)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {F U V R : Closed} {h k i j b : Nat}

def leading {A : Type} : T A → Nat
  | lam t => leading t + 1
  | _ => 0

theorem leadingRen {A B : Type} (t : T A) (f : A → B) :
    leading (ren f t) = leading t := by
  induction t generalizing B with
  | lam _ ih => rw [ren,leading,leading,ih]
  | _ => rfl

theorem length (i j : Nat) : leading (suspend i (half j)) = 2+i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [suspend,leading,leadingRen,ih]; omega

theorem distinguish (d : h ≠ k) : pending i h F ≠ pending j k F := by
  intro p
  have e := congrArg leading (T.app.inj (T.app.inj p).1).2
  unfold seed at e
  rw [length,length] at e
  omega

theorem phase (u : Rounds i (pending j h F) R) :
    (∃ r, R = pending r h F) ∨
    (∃ r, i = r+j ∧ Rounds r (start h F) R) := by
  induction j generalizing i with
  | zero => exact .inr ⟨i,rfl,u⟩
  | succ j ih =>
    by_cases a : pending (j+1) h F = R
    · exact .inl ⟨_,a.symm⟩
    have e : Tick (pending (j+1) h F) (pending j h F) :=
      (((tick (suspendNormal j (halfNormal h))).spine j).arg (seedNormal h)).arg (codeNormal F)
    obtain ⟨_,q,r⟩ := Delay.step e a u
    rcases ih r with p|⟨_,l,t⟩
    · exact .inl p
    · exact .inr ⟨_,by omega,t⟩

def Safe (F : Closed) (b : Nat) :=
  ∀ j, ∃ U, Rounds b (start j F) U ∧ Red (F ·ₗ Directed.Delay.point j F) U ∧ Blocks F U

end FrontierResearch.JoinCost.Pair
