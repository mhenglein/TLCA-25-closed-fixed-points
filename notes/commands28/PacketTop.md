# An unfinished application versus a packet · Lean input

28 December 2026 · [Reproduction](dual-replay.md)

See [the argument](dual.md) and [the scope of the independent tests](../../reviews/commands28/dual.md).

SHA-256 `d9f8e21e63dd31c0f2b795de94c144eee47680f5675892cdba7c6e1064de6829`

```lean
import FrontierResearch.TwoImages.Separate

namespace DiagChain

open FrontierResearch
open FrontierResearch.T
open FrontierResearch.Recurrence
open FrontierResearch.Injective
open FrontierResearch.PairedReturn.Read (boxRed)

local infixl:70 " ·ₗ " => T.app

def packet (x y : Closed) : Closed :=
  FrontierResearch.Injective.box (FrontierResearch.Injective.box x y) (witness 2)

/- A raw pair packet stays an abstraction under every beta reduction. -/
theorem packetRedLambda {x y R : Closed} (h : Red (packet x y) R) :
    ∃ body, R = lam body := by
  obtain ⟨u, v, e, _, _⟩ := boxRed h
  exact ⟨_, e.trans rfl⟩

/- Therefore an endpoint that is still an application (the pending-program
   shape in the ordered certificate) cannot meet a raw pair packet. -/
theorem pendingNotPacket {x y R : Closed} (h : Red (packet x y) R) :
    ¬ ∃ f t, R = f ·ₗ t := by
  intro q
  obtain ⟨body, e⟩ := packetRedLambda h
  obtain ⟨f, t, rfl⟩ := q
  cases e

end DiagChain
```
