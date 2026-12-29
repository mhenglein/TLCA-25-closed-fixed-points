# Pending · Lean input

28 December 2026 · [ordinary argument](../../reviews/descent28/waits.md) · [axioms](../../results/descent28/Pending.txt)

A wait operator with no abstraction reduct retains its normal argument in a comparison with another such wait. Zero is a hypothesis, so eventual success is excluded from this statement.

SHA-256 `1687b46da53e6d505dd7c91d4778b119f46e595e58f5b859a44ef6d09b3d714b`

```lean
import FrontierResearch.OpenLabels.Wait

/- Distinct zero wait operators cannot erase distinct normal final numerals.
   This is the retained-spelling control used in the S28 check. -/
namespace S28Pending
open FrontierResearch T Factor OpenLabels.Wait
local infixl:70 " ·ₗ " => T.app

theorem zeroArgs {X Y z z' : Closed}
    (hx : Zero X) (hy : Zero Y)
    (hz : normal z = true) (hz' : normal z' = true)
    (eq : Beta (X ·ₗ z) (Y ·ₗ z')) : z = z' := by
  obtain ⟨_, l, r⟩ := churchRosser.mp eq
  obtain ⟨_, _, rfl, _, u⟩ := finalArg hx l
  obtain ⟨_, _, w, _, v⟩ := finalArg hy r
  exact (Rigid.eq (normalRigid hz) u).symm.trans
    ((app.inj w).2.trans (Rigid.eq (normalRigid hz') v))

theorem noDistinctPending {X Y z z' : Closed}
    (hx : Zero X) (hy : Zero Y)
    (hz : normal z = true) (hz' : normal z' = true)
    (different : z ≠ z') : ¬ Beta (X ·ₗ z) (Y ·ₗ z') := by
  intro eq
  exact different (zeroArgs hx hy hz hz' eq)

end S28Pending
#print axioms S28Pending.zeroArgs
#print axioms S28Pending.noDistinctPending
```
