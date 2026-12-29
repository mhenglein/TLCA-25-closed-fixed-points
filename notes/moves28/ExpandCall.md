# Expansion before moving · Lean input

28 December 2026 · [Reproduction](rows-replay.md)

[Test history](moving.md) and [review](../../reviews/moves28/rows.md). Replayed separately from the combined theorem.

SHA-256 `118f626b065d52612bd7f9179fbc43ed7770c3bd12f6ca02ff23b150a36086cf`

```lean
import FrontierResearch.Factor

namespace FrontierResearch.MoveB.Expand

open T Factor
local infixl:70 " ·ₗ " => T.app

def pair {A : Type} (x y : T A) : T A := x ·ₗ y
def s (a t : Closed) : Closed := pair a t
def omg : Closed := Factor.omegaTerm
def expand (a : Closed) : Closed := const a ·ₗ omg

theorem expand_beta (a : Closed) : Beta (expand a) a := by
  unfold expand
  exact constApply a omg

theorem colored_beta (a t : Closed) :
    Beta (s (expand a) t) (s a t) := by
  unfold s pair
  exact Beta.app (expand_beta a) .refl

end FrontierResearch.MoveB.Expand
```
