# driver.lean

Historical Lean input for swarm/A2. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch.FastestPoint.Development
namespace A2
open FrontierResearch T FastestPoint.Development
local infixl:70 " ⬝ " => T.app
def pair {A : Type} (x y : T A) : T A :=
  lam (var none ⬝ ren some x ⬝ ren some y)
def J : Closed := lam (lam (var (some none) ⬝ var (some none) ⬝ var none))
def D (x y : Closed) := J ⬝ J ⬝ pair x y
def body {A : Type} (d g : T A) :=
  g ⬝ g ⬝ pair (d ⬝ d ⬝ g) (d ⬝ d ⬝ g)
def U : Closed := lam (lam (body (var (some none)) (var none)))
def X := U ⬝ U ⬝ J
theorem driver : Par (dev X) (D X X) := by
  exact Par.root (.refl (body (ren some U) (var none))) (.refl J)
#print axioms driver
end A2

```
