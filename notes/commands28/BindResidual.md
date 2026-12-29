# BindResidual control · Lean input

28 December 2026 · [Reproduction](absence-replay.md)

A separate review control with a different criterion from the final theorem. See [discussion](../../reviews/commands28/absence.md).

SHA-256 `707d0e60195223ec92c02c18db2c25f798d06dacdd36c84bf26a85a383541846`

```lean
import FrontierResearch.Factor

/- Question: what survives when a protected self-application is copied or
   hidden under a binder?  These are controls for the proposed residual
   projection.  They do not model the C021 list itself. -/
namespace FrontierResearch.SideRoute
open T FrontierResearch.Factor
local infixl:70 " ·ₗ " => T.app

def I : Closed := lam (var none)
def W : Closed := lam (var none ·ₗ var none)
def P : Closed := W ·ₗ W

/- A normal self-application has no non-idle parallel step except its root. -/
theorem normal_self_cases {R T : Closed} (hn : normal R = true)
    (h : Par (R ·ₗ R) T) :
    T = R ·ₗ R ∨ ∃ b, R = lam b ∧ T = sub (plug R) b := by
  cases R with
  | var x =>
      cases h with
      | app a b => cases a; cases b; exact Or.inl rfl
  | app l r =>
      cases h with
      | app a b =>
          have ha := normalRigid hn a
          have hb := normalRigid hn b
          exact Or.inl (by rw [ha, hb])
  | lam body =>
      cases h with
      | app a b =>
          have ha := normalRigid hn a
          have hb := normalRigid hn b
          exact Or.inl (by rw [ha, hb])
      | root a b =>
          have hb : normal body = true := by simpa [normal] using hn
          have ha := normalRigid hb a
          have hc := normalRigid hn b
          exact Or.inr ⟨_, rfl, by rw [ha, hc]⟩

theorem protected_first_round {T : Closed} (h : Par P T) :
    T = P ∨ ∃ b, W = lam b ∧ T = sub (plug W) b := by
  exact normal_self_cases (by decide) h

/- A marked occurrence can be erased or duplicated by an enclosing redex. -/
def eraseCtx : Closed := lam (ren some I) ·ₗ P
def duplicateCtx : Closed := W ·ₗ P

theorem erase_mark : Par eraseCtx I := by
  exact .root (.refl _) (.refl _)

theorem duplicate_mark : Par duplicateCtx (P ·ₗ P) := by
  exact .root (.refl _) (.refl _)

theorem duplicate_under_binder :
    Par (lam (ren some duplicateCtx)) (lam (ren some (P ·ₗ P))) := by
  exact .lam (duplicate_mark.rename some)

end FrontierResearch.SideRoute

#print axioms FrontierResearch.SideRoute.protected_first_round
#print axioms FrontierResearch.SideRoute.erase_mark
#print axioms FrontierResearch.SideRoute.duplicate_mark
#print axioms FrontierResearch.SideRoute.duplicate_under_binder
```
