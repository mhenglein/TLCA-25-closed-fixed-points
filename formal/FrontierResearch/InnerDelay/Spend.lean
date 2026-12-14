import FrontierResearch.Directed.Delay
import FrontierResearch.Stages

/-! Lift the forced rounds of a closed delayed call through one final
free argument. The endpoint is an application with a variable operator. -/
namespace FrontierResearch.InnerDelay.Spend
open T Factor Stages Directed Directed.Budget Directed.Delay
set_option autoImplicit false
local infixl:70 " ·ₗ " => T.app
theorem restore {m n : Closed} (h : Tick m n) {u : Body} (d : Par (w m ·ₗ a) u) :
    u = w m ·ₗ a ∨ u = w n ·ₗ a := by
  generalize e : w m = x at d
  cases d with
  | app l r =>
    cases r
    rw [←e] at l
    obtain ⟨v,j,rfl⟩ := Recurrence.unrenameStep m l
    rcases h.2 _ j with rfl|rfl
    · exact .inl (congrArg (fun p => p ·ₗ a) e)
    · exact .inr rfl
  | root =>
    have b := h.1
    cases m <;> cases e
    cases b

theorem one {m n : Closed} {i : Nat} {t : Body} (q : Tick m n)
    (ne : w m ≠ a) (d : Rounds i (w m ·ₗ a) (a ·ₗ t)) :
    ∃ j, i = j + 1 ∧ Rounds j (w n ·ₗ a) (a ·ₗ t) := by
  induction i with
  | zero =>
    generalize e : (w m ·ₗ a) = p at d
    cases d
    exact (ne (app.inj e).1).elim
  | succ k ih =>
    cases d with
    | more r s =>
      rcases restore q r with rfl|rfl
      · obtain ⟨j,e,u⟩ := ih s
        exact ⟨k,rfl,pad u (by omega)⟩
      · exact ⟨k,rfl,s⟩

theorem spendOpen {m n p : Closed} {h i : Nat} {t : Body}
    (hm : normal m = true) (hn : normal n = true) (hp : normal p = true)
    (d : Rounds i (w (chain h (suspend h m) ·ₗ n ·ₗ p) ·ₗ a) (a ·ₗ t)) :
    ∃ j, i = j + h ∧ Rounds j (w (m ·ₗ n ·ₗ p) ·ₗ a) (a ·ₗ t) := by
  induction h generalizing i with
  | zero => exact ⟨i,rfl,d⟩
  | succ k ih =>
    rw [chain,suspend] at d
    have step := (((tick (suspendNormal k hm)).spine k).arg hn).arg hp
    obtain ⟨j,e,u⟩ := one step (by intro l; cases l) d
    obtain ⟨l,g,q⟩ := ih u
    exact ⟨l,by omega,q⟩

theorem spent {h i : Nat} {F : Closed} {t : Body}
    (d : Rounds i (w (Delay.point h F) ·ₗ a) (a ·ₗ t)) :
    ∃ j, i = j + h ∧
      Rounds j (w (Delay.half h ·ₗ Delay.seed h ·ₗ Delay.code F) ·ₗ a) (a ·ₗ t) :=
  spendOpen (h := h) (halfNormal h) (seedNormal h) (codeNormal F) d

end FrontierResearch.InnerDelay.Spend
