# Erasing an internal occurrence · Lean input

28 December 2026 · [Reproduction](rows-replay.md)

[Test history](moving.md) and [review](../../reviews/moves28/rows.md). Replayed separately from the combined theorem.

SHA-256 `be2b6c035238987b05d66156e9241ee1dbd053afeebdf80ab9fb288a196469b1`

```lean
import FrontierResearch.Factor
import FrontierResearch.Bohm

namespace FrontierResearch.MoveB.Hidden

open T Factor Bohm
local infixl:70 " ·ₗ " => T.app

def pair {A : Type} (x y : T A) : T A := x ·ₗ y
def s (a t : Closed) : Closed := pair a t

/- A beta-redex carries an `a`-colored call in a discarded argument. -/
def hidden (a g : Closed) : Closed :=
  lam ((lam (closedIn g ·ₗ var (some none))) ·ₗ
    (closedIn a ·ₗ var none))

theorem hidden_apply (a g t : Closed) :
    Beta (hidden a g ·ₗ t) (g ·ₗ t) := by
  unfold hidden
  apply Beta.trans Beta.root
  apply Beta.trans Beta.root
  simp only [sub, up, plug, closedSub, closedSelf, cancel]
  exact .refl

theorem colored_call_erases (a g t : Closed) :
    Beta (hidden a g ·ₗ (s a t)) (g ·ₗ (s a t)) :=
  hidden_apply a g (s a t)

end FrontierResearch.MoveB.Hidden
```
