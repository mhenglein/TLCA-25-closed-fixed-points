# The binder-only control · Lean input

28 December 2026 · [Reproduction](discount-replay.md)

Separate repair of a stopped variant. See [discussion](../../reviews/commands28/discount.md).

SHA-256 `fff4f3cb970878a58b0b6d4abb8c2497c8ec7e17b82cfbf44080efc57823ca97`

```lean
import FrontierResearch.Stages

namespace TagDecode
open FrontierResearch FrontierResearch.T FrontierResearch.Stages
local infixl:70 " ·ₗ " => T.app

/- A literal two-binder lift of the C021 classifier.  The extra binder is
   deliberately before the original stage payload; it is not a decoder. -/
def liftBody (c : Data) : T (Option (Option (Option Empty))) :=
  ren some (body c)

def classifier2 (c : Data) : Closed :=
  lam (lam (lam (liftBody c)))

def out2 (c : Data) (M : Closed) : Closed :=
  sub (plug M) (lam (lam (liftBody c)))

theorem liftSubst (z : T (Option (Option Empty))) (M : Closed) :
    sub (up (up (plug M))) (ren some z) =
      ren some (sub (up (plug M)) z) := by
  rw [subRen, renSub]
  rfl

theorem literal2 (c : Data) (M : Closed) :
    out2 c M = lam (lam (ren some (Stages.item c 0 M))) := by
  have t := outBody c M
  unfold Shorten.out at t
  rw [sub] at t
  unfold out2 liftBody
  rw [sub,sub,liftSubst,lam.inj t]

theorem apply2 (c : Data) (M : Closed) :
    Beta (classifier2 c ·ₗ M) (lam (lam (ren some (Stages.item c 0 M)))) := by
  rw [← literal2]
  exact .root

end TagDecode
#print axioms TagDecode.apply2
```
