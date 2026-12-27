# private-test.lean

Historical Lean input for swarm/R4. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch
open FrontierResearch FrontierResearch.T
namespace R4
-- Can a single parallel step drop two links of a left application spine?
def depth {A : Type} : T A → Nat
  | app m _ => depth m + 1
  | _ => 0

theorem dropAtMostOne {A : Type} {x y : T A} (h : Par x y) :
    depth x ≤ depth y + 1 := by
  induction h with
  | var => simp [depth]
  | lam => simp [depth]
  | root => simp [depth]
  | app _ _ ih _ => exact Nat.succ_le_succ ih

-- Can work below the key's outer lambda change its shape?
theorem keepBinder {A : Type} {m : T (Option A)} {y : T A}
    (h : Red (lam m) y) : ∃ n, y = lam n := by
  generalize eq : lam m = x at h
  induction h generalizing m with
  | refl => exact ⟨_, eq.symm⟩
  | step h _ ih =>
    subst_vars
    cases h with
    | lam => exact ih rfl

-- Do closed terms distinguish retaining a reference from capturing it?
example : Par (A := Empty)
    (lam (app (lam (lam (var (some none)))) (var none)))
    (lam (lam (var (some none)))) :=
  .lam (.root (.refl _) (.refl _))
#print axioms dropAtMostOne
#print axioms keepBinder
end R4

```
