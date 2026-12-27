# Seam.lean

Historical Lean input for related/geometry/scalar. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
/- Prepend Prices.lean and Alignment.lean. Question from §22.7.
   Can two oriented closed site interiors separated by the
   calibrated price nevertheless expose one another through an
   arbitrarily slow context that reduces to its formal argument? -/
namespace FrontierResearch.GeometryPrices
open T Directed.Budget FastestPoint.Development
open JoinCost.Zero OpenLabels.Fill Bohm Recurrence
open OpenLabels.Wait (Zero)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {F X U W V : Closed} {h j l b t m n : Nat}

theorem gap (q : ¬ Red X (P h F)) (a : Chosen (F ·ₗ Tm F h) X t l)
    (u : Compare j U X) (w : Red (power t U) W)
    (v : Rounds b (power l (Tm F h)) V)
    (link : Red (power m W) (power n V)) : h+m ≤ b+n+j := by
  have s : Red V (power b (power l (Tm F h))) :=
    complete.mp ⟨_,v,.refl⟩
  have c := (tailRed w m).trans (link.trans (tailRed s n))
  rw [← powerAdd, ← powerAdd, ← powerAdd] at c
  have p := bound q a ((complete.mpr c).right (tailCompare u (t+m)))
  omega

def Transparent (outer inner : Closed) :=
  ∃ D : T Unit, Red D (var ()) ∧ outer = sub (fun _ => inner) D

theorem restore {outer inner : Closed} (z : Zero inner)
    (e : Transparent outer inner) : ∃ n, power n outer = power n inner := by
  obtain ⟨D,r,rfl⟩ := e
  obtain ⟨n,d⟩ := openReached r
  exact ⟨n, by rw [powered z, d, sub]⟩

theorem separated (q : ¬ Red X (P h F)) (a : Chosen (F ·ₗ Tm F h) X t l)
    (u : Compare j U X) (w : Red (power t U) W)
    (v : Rounds b (power l (Tm F h)) V)
    (zw : Zero W) (zv : Zero V) (lt : b+j < h) :
    ¬ (Transparent W V ∨ Transparent V W) := by
  intro o
  have common : ∃ n, power n W = power n V := by
    rcases o with o | o
    · exact restore zv o
    · obtain ⟨n,d⟩ := restore zw o
      exact ⟨n,d.symm⟩
  obtain ⟨n,d⟩ := common
  have p := gap (m := n) (n := n) q a u w v (by rw [d]; exact .refl)
  omega

#print axioms gap
#print axioms separated
end FrontierResearch.GeometryPrices

```
