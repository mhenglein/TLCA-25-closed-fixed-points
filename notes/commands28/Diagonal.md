# A proposed diagonal · Lean input

28 December 2026 · [Reproduction](feedback-replay.md) · [Scope](feedback.md)

Independent calculation with the two curried arguments. See [the review](../../reviews/commands28/feedback.md) for the non-pair case. The assumptions do not establish another fixed class.

SHA-256 `6fa5727dc944bd36f01aef5ceff97bb7e6b414c25dabbe058ad6895a9c924017`

```lean
import FrontierResearch.Injective
namespace FrontierResearch.ExtraZCheck
open T FrontierResearch.Injective
local infixl:70 " ·ₗ " => T.app
variable {H C X k : Closed}
theorem fixedDiagonal
    (hdiag : Beta (H ·ₗ X) (box (C ·ₗ H ·ₗ X) (C ·ₗ H ·ₗ X)))
    (hfix : Fixed H X)
    (hmark : Beta (C ·ₗ H ·ₗ X) k) :
    Beta X (box k k) := by
  exact hfix.symm.trans (hdiag.trans (boxCongr hmark hmark))
theorem markerFixed
    (hdiag : Beta (H ·ₗ (box k k))
      (box (C ·ₗ H ·ₗ (box k k)) (C ·ₗ H ·ₗ (box k k))))
    (hmark : Beta (C ·ₗ H ·ₗ (box k k)) k) :
    Fixed H (box k k) := by
  exact hdiag.trans (boxCongr hmark hmark)
end FrontierResearch.ExtraZCheck
```
