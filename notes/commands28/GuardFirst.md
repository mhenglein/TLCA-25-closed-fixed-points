# A first forced round · Lean input

28 December 2026 · [Reproduction](price-replay.md)

See [the argument](price.md) and [the scope of the independent tests](../../reviews/commands28/price.md).

SHA-256 `57f0831d3f845731ba236eab03470ab470cbfdff6b81febebb65f828d0e76f68`

```lean
import FrontierResearch.Factor

/- Question: does normality of R force every non-idle parallel step from
   B = R R to be the root contraction?  This is the exact first-round price
   needed by the guarded construction. -/
namespace FrontierResearch.DiagGuard
open T FrontierResearch.Factor
local infixl:70 " ·ₗ " => T.app

theorem normalSelf_cases {R T : Closed} (hn : normal R = true)
    (h : Par (R ·ₗ R) T) :
    T = R ·ₗ R ∨ ∃ b, R = lam b ∧ T = sub (plug R) b := by
  cases R with
  | var x =>
      cases h with
      | app a b =>
          cases a
          cases b
          exact Or.inl rfl
  | app l r =>
      cases h with
      | app a b =>
          have q := normalRigid hn a
          have q' := normalRigid hn b
          apply Or.inl
          rw [q, q']
  | lam b =>
      cases h with
      | app a c =>
          have q := normalRigid hn a
          have q' := normalRigid hn c
          apply Or.inl
          rw [q, q']
      | root a c =>
          have hb : normal b = true := by simpa [normal] using hn
          have q := normalRigid hb a
          have q' := normalRigid hn c
          exact Or.inr ⟨_, rfl, by rw [q, q']⟩

end FrontierResearch.DiagGuard

#print axioms FrontierResearch.DiagGuard.normalSelf_cases
```
