# Transport after merger · Lean input

28 December 2026 · [Reproduction](dual-replay.md)

See [the argument](dual.md) and [the scope of the independent tests](../../reviews/commands28/dual.md).

SHA-256 `d78f68b2164b7e9f852cfa446c930eecc912cd9cd7944872129316ea93ded66b`

```lean
import FrontierResearch.RepresentedActions.Tags

namespace DiagChain

open FrontierResearch
open FrontierResearch.T
open FrontierResearch.Recurrence
open FrontierResearch.RepresentedActions.Tags
open FrontierResearch.Injective
open FrontierResearch.LiteralReturn (J separateBox)

local infixl:70 " ·ₗ " => T.app

/- The packet map used by the single extra-link variant. -/
def packet (x y : Closed) : Closed := pairTag x y

/- If the two output classes merge, the two displayed packet spellings merge
   by congruence. This is the exact point at which a packet colour/price
   invariant would have to distinguish beta-equivalent terms. -/
theorem packetCollapse {A B : Closed} (h : Beta A B) :
    Beta (packet A A) (packet A B) := by
  unfold packet pairTag
  exact boxCongr (boxCongr .refl h) .refl

/- The permanent links then transport that same equality to the two data
   endpoints. They do not reflect it back to a beta equality of the endpoints. -/
theorem linkTransport {c : Stages.Data} {A B a b : Closed}
    (h : Beta A B)
    (ha : Beta (J c (packet A A)) (J c a))
    (hb : Beta (J c (packet A B)) (J c b)) :
    Beta (J c a) (J c b) := by
  exact ha.symm.trans ((congrJ c (packetCollapse h)).trans hb)

/- The two normal data tags are beta-distinct before any classifier links are
   added. Hence the previous theorem exhibits only a kernel merger, not a
   contradiction in the raw beta calculus. -/
theorem dataTagsDistinct :
    ¬ Beta (dataTag (witness 0)) (dataTag (witness 1)) := by
  intro h
  have q := (project h).1
  exact Nat.zero_ne_one (witnessDistinct 0 1 q)

end DiagChain
```
