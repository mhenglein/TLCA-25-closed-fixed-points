# Iterating a pointwise action · Lean input

28 December 2026 · [Reproduction](probes-replay.md)

[Independent checks and subsequent repairs](../../reviews/keys28/probes.md). This control is separate from the final proof.

SHA-256 `33c4c54cdec86b0e12d44a31ae08bb133f44b382287814e1b9c97e33b759929c`

```lean
import FrontierResearch.Injective

namespace FrontierResearch.PrinterKeys

open T
open FrontierResearch.Injective (it Periodic cancelPeriodic)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false

/- Exact beta-level bridge from an H-period to a coordinate period.  The
   `pointwise` premise is the ordinary induction obtained by unfolding
   H X = λf.F_f (X f); it is deliberately explicit here. -/
theorem periodicCoordinate
    {H X : Closed} (F : Closed → Closed) (c : Closed)
    (pointwise : ∀ n,
      Beta (it H n X ·ₗ c) (it (F c) n (X ·ₗ c)))
    (h : Periodic H X) :
    Periodic (F c) (X ·ₗ c) := by
  obtain ⟨n, hper⟩ := h
  refine ⟨n, ?_⟩
  exact (pointwise (n+1)).symm.trans ((Beta.app hper .refl))

theorem jointFromH
    {H X : Closed} (F : Closed → Closed) (K J : Closed)
    (pointwise : ∀ n c,
      Beta (it H n X ·ₗ c) (it (F c) n (X ·ₗ c)))
    (h : Periodic H X) :
    Periodic (F K) (X ·ₗ K) ∧ Periodic (F J) (X ·ₗ J) := by
  exact ⟨periodicCoordinate F K (fun n => pointwise n K) h,
    periodicCoordinate F J (fun n => pointwise n J) h⟩

/- Once the list has installed a literal direct link for each c, the same
   H-periodic class collapses coordinatewise.  The second periodicity input
   is supplied by the default fixed-point equation. -/
theorem hLinksCollapse
    {H X : Closed} (F B : Closed → Closed)
    (pointwise : ∀ n c,
      Beta (it H n X ·ₗ c) (it (F c) n (X ·ₗ c)))
    (hX : Periodic H X)
    (hB : ∀ c, Periodic (F c) (B c))
    (links : ∀ c, Beta (F c ·ₗ (X ·ₗ c)) (F c ·ₗ (B c))) :
    ∀ c, Beta (X ·ₗ c) (B c) := by
  intro c
  exact cancelPeriodic
    (periodicCoordinate F c (fun n => pointwise n c) hX)
    (hB c) (links c)

end FrontierResearch.PrinterKeys

#print axioms FrontierResearch.PrinterKeys.periodicCoordinate
#print axioms FrontierResearch.PrinterKeys.jointFromH
#print axioms FrontierResearch.PrinterKeys.hLinksCollapse
```
