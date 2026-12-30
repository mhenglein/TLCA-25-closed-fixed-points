# private.lean

Historical Lean input for hourly/20261226-2316/lifting. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch.FastestPoint.Development
import FrontierResearch.Factor

namespace Lifting
open FrontierResearch T FastestPoint.Development
local infixl:70 " ⬝ " => T.app

def pair {A : Type} (x y : T A) : T A :=
  lam (var none ⬝ ren some x ⬝ ren some y)

def J : Closed := lam (lam (var (some none) ⬝ var (some none) ⬝ var none))
def D (x y : Closed) := J ⬝ J ⬝ pair x y
def body {A : Type} (d g : T A) :=
  g ⬝ g ⬝ pair (d ⬝ d ⬝ g) (d ⬝ d ⬝ g)
def U : Closed := lam (lam (body (var (some none)) (var none)))
def X : Closed := U ⬝ U ⬝ J

def row1 (x y : Closed) : Closed := D x y
def row2 (x y : Closed) : Closed := D y (D x x)
def T1 : Closed := D X X
def T2 : Closed := D T1 T1

theorem x_to_Dxx : Par (dev X) (D X X) := by
  exact Par.root (.refl (body (ren some U) (var none))) (.refl J)

theorem fixed_pair :
    Beta X (row1 X X) ∧ Beta X (row2 X X) := by
  have hx : Beta X (D X X) := by
    exact (Par.sound (FastestPoint.Development.all X)).trans (Par.sound x_to_Dxx)
  have hpair : Beta (pair X X) (pair X (D X X)) := by
    unfold pair
    apply Beta.lam
    exact Beta.app (Beta.app .refl .refl) (Factor.weaken hx some)
  constructor
  · exact hx
  · change Beta X (D X (D X X))
    exact hx.trans (Beta.app (Beta.app .refl .refl) hpair)

theorem copied_reductions : Beta X T1 ∧ Beta T1 T2 := by
  have hx : Beta X (D X X) := by
    exact (Par.sound (FastestPoint.Development.all X)).trans (Par.sound x_to_Dxx)
  have hpair : Beta (pair X X) (pair T1 T1) := by
    unfold pair T1
    exact Beta.lam (Beta.app (Beta.app .refl (Factor.weaken hx some))
      (Factor.weaken hx some))
  have hd : Beta (D X X) (D T1 T1) := by
    exact Beta.app (Beta.app .refl .refl) hpair
  exact ⟨hx, hd⟩

#print axioms fixed_pair
#print axioms copied_reductions
end Lifting

```
