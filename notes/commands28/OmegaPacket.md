# An inert application versus a packet · Lean input

28 December 2026 · [Reproduction](dual-replay.md)

See [the argument](dual.md) and [the scope of the independent tests](../../reviews/commands28/dual.md).

SHA-256 `404cdd923af7e1711c5523af7c280de7738d75704845b1af538acb9eca5e73f0`

```lean
import FrontierResearch.Rigid
import FrontierResearch.TwoImages.Separate

namespace DiagChain

open FrontierResearch
open FrontierResearch.T
open FrontierResearch.Recurrence
open FrontierResearch.Factor
open FrontierResearch.Injective
open FrontierResearch.PairedReturn.Read (boxRed)
open FrontierResearch.Rigid.Return (tailRed)

local infixl:70 " ·ₗ " => T.app

def packet (x y : Closed) : Closed :=
  FrontierResearch.Injective.box (FrontierResearch.Injective.box x y) (witness 2)

/- An Omega-wrapped application retains its Omega application spine, while a
   raw packet retains its outer lambda. They cannot meet at the raw packet
   level. This is the shape check needed before opening J_B. -/
theorem omegaNotRawPacket {z x y R : Closed}
    (left : Red (Factor.omegaTerm ·ₗ z) R)
    (right : Red (packet x y) R) : False := by
  obtain ⟨q, e, _⟩ := tailRed left
  have packetLam : ∃ body : Stages.Body, R = lam body := by
    obtain ⟨u, v, g, _, _⟩ := boxRed right
    exact ⟨_, g.trans rfl⟩
  obtain ⟨body, f⟩ := packetLam
  rw [e] at f
  cases f

end DiagChain
```
