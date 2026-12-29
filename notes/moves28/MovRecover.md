# Retrieving the tail of a moving label · Lean input

28 December 2026 · [Reproduction](rows-replay.md)

[Test history](moving.md) and [review](../../reviews/moves28/rows.md). Replayed separately from the combined theorem.

SHA-256 `d3a90757a4641bfd799dcda43761ef200797dd41494f444cce465ceb5278bbdc`

```lean
import FrontierResearch.Probes
import FrontierResearch.Injective

namespace FrontierResearch.MoveA
open T Factor Injective
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false

def s (a : Closed) : Closed := lam (box (ren some a) (var none))
def gRetract (U : Closed) : Closed :=
  lam (ren some U ·ₗ (var none ·ₗ (const I : T (Option Empty))))

theorem sApply (a t : Closed) :
    Beta (s a ·ₗ t) (box a t) := by
  unfold s box
  apply Beta.trans Beta.root
  simp only [sub, up, plug, subRen, renRen, ren]
  rw [← BohmSeed.renAsSub some a]
  exact .refl

theorem gRetractApply (U z : Closed) :
    Beta (gRetract U ·ₗ z) (U ·ₗ (snd z)) := by
  unfold gRetract snd
  apply Beta.trans Beta.root
  simp only [sub, plug, cancel]
  exact .refl

theorem retractCall (a U t : Closed) :
    Beta (gRetract U ·ₗ (s a ·ₗ t)) (U ·ₗ t) := by
  apply Beta.trans (gRetractApply U (s a ·ₗ t))
  apply Beta.app .refl
  exact (Beta.app (sApply a t) .refl).trans (sndBox a t)

#print axioms retractCall

end FrontierResearch.MoveA
```
