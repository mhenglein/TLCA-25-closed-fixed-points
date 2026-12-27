# front.lean

Historical Lean input for coordinator/tuple. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch
namespace FrontierResearch.TupleReview
open T
variable {A : Type}
def prepend (child : T A → T A) (blank : T A) : Nat → T A → T A
  | 0, tail => tail
  | k+1, tail => app (child blank) (prepend child blank k tail)

theorem clearPrefix (f blank : T A) (child : T A → T A)
    (front : ∀ x t, Beta (app (app f x) t)
      (app (app f blank) (app (child x) t)))
    (k : Nat) (x g : T A) :
    Beta (app (app f blank) (prepend child blank k (app (child x) g)))
         (app (app f x) g) := by
  induction k with
  | zero => exact (front x g).symm
  | succ k ih =>
    exact (front blank (prepend child blank k (app (child x) g))).symm.trans ih

#print axioms clearPrefix
end FrontierResearch.TupleReview

```
