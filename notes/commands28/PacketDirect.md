# The two permanent packets · Lean input

28 December 2026 · [Reproduction](dual-replay.md)

See [the argument](dual.md) and [the scope of the independent tests](../../reviews/commands28/dual.md).

SHA-256 `2ce0755ff23788a36a28c935dbc41404668ba68d11464babe02fef6408afcf25`

```lean
import FrontierResearch.TwoImages.Separate

namespace DiagChain

open FrontierResearch
open FrontierResearch.T
open FrontierResearch.Recurrence
open FrontierResearch.Injective
open FrontierResearch.PairedReturn.Read (boxRed)
open FrontierResearch.TwoImages.Separate (rightBox earlier)
open FrontierResearch.Shorten (Smaller)

local infixl:70 " ·ₗ " => T.app

def packet (x y : Closed) : Closed :=
  FrontierResearch.Injective.box (FrontierResearch.Injective.box x y) (witness 2)

/- Exact two-projection descent for one pair packet. The outer box is peeled
   first; the inner boxes are then compared at their actual common reduct.
   No conversion of a payload to a chosen beta-equivalent spelling occurs. -/
theorem packetProjection {A B R : Closed}
    (l : Red (packet A A) R) (r : Red (packet A B) R) :
    Smaller A B R := by
  obtain ⟨u, v, hu, l1, r1⟩ := boxRed l
  obtain ⟨u', v', hv, l2, r2⟩ := boxRed r
  have same : FrontierResearch.Injective.box u v =
      FrontierResearch.Injective.box u' v' := hu.symm.trans hv
  have first : u = u' := by
    have body := T.lam.inj (by simpa only [FrontierResearch.Injective.box] using same)
    have head := (T.app.inj body).1
    have renamed := (T.app.inj head).2
    have unshift := congrArg (sub (plug ident)) renamed
    simpa only [cancel] using unshift
  subst first
  have small : Smaller A B u := rightBox l1 l2
  exact earlier small (by
    rw [hu]
    simp only [FrontierResearch.Injective.box, nodes, nodesRen]
    omega)

end DiagChain
```
