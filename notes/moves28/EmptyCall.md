# A constant response without a printer · Lean input

28 December 2026 · [Reproduction](rows-replay.md)

[Test history](moving.md) and [review](../../reviews/moves28/rows.md). Replayed separately from the combined theorem.

SHA-256 `cc99fa11d426f0a4baf9e61928c68bdf13449126b93d5188835f72616d30083b`

```lean
import FrontierResearch.Factor
import FrontierResearch.Bohm

namespace FrontierResearch.MoveB.EmptyList

open T Factor Bohm
local infixl:70 " ·ₗ " => T.app

def omg : Closed := Factor.omegaTerm
def list0 : Closed := ident
def I0 : Closed := point (lam (var none ·ₗ var none))

/- The zero-link literal list: the terminal literal is the whole payload. -/
def op0 : Closed :=
  lam (lam (closedIn omg ·ₗ (var none ·ₗ closedIn I0) ·ₗ closedIn list0))

def sol0 : Closed :=
  lam (closedIn omg ·ₗ (var none ·ₗ closedIn I0) ·ₗ closedIn list0)

theorem empty_list_fixed : Fixed op0 sol0 := by
  unfold Fixed op0 sol0
  apply Beta.trans Beta.root
  apply Beta.lam
  simp only [sub, up, closedSub]
  exact .refl

theorem op0_apply (u : Closed) : Beta (op0 ·ₗ u) sol0 := by
  unfold op0 sol0
  apply Beta.trans Beta.root
  apply Beta.lam
  simp only [sub, up, closedSub]
  exact .refl

theorem empty_list_independent (u v : Closed) :
    Beta (op0 ·ₗ u) (op0 ·ₗ v) := by
  exact (op0_apply u).trans (op0_apply v).symm

end FrontierResearch.MoveB.EmptyList
```
