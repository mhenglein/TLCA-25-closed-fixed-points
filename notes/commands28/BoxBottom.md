# Read back the second field · Lean input

28 December 2026 · [Reproduction](dual-replay.md)

See [the argument](dual.md) and [the scope of the independent tests](../../reviews/commands28/dual.md).

SHA-256 `b258c591c91199b40c3cb85a7e5397127310064ee099bfde5edc6efbda61464b`

```lean
import FrontierResearch.TwoImages.Separate

namespace DiagChain

open FrontierResearch
open FrontierResearch.Recurrence
open FrontierResearch.TwoImages.Separate
open FrontierResearch.Shorten
open FrontierResearch.Injective

/- The exact two-coordinate projection used by the chain argument.
   This is intentionally only the local lemma; it does not assert A != B. -/
example {a b x y R : Closed}
    (l : Red (FrontierResearch.Injective.box a x) R)
    (r : Red (FrontierResearch.Injective.box b y) R) :
    Smaller x y R := by
  exact rightBox l r

/- The same fact can be unpacked to expose the strict node bound needed by
   a C021 chain descent. -/
example {a b x y R : Closed}
    (l : Red (FrontierResearch.Injective.box a x) R)
    (r : Red (FrontierResearch.Injective.box b y) R) :
    ∃ S, Red x S ∧ Red y S ∧ nodes S < nodes R := by
  obtain ⟨S, hx, hy, hlt⟩ := rightBox l r
  exact ⟨S, hx, hy, hlt⟩

end DiagChain
```
