# sync_lift · Lean input

Lifting fixed families assuming a left inverse and the intertwining law. Passed with warnings treated as errors.

[Transcript](../../../results/wave27/example/sync_lift.txt) · [Replay](../README.md#replay) · SHA-256 `ffc2e4b3349e7e5e293a96527853dbabd6fb66cda6de8c3b41505478f5fff774`

```lean
import FrontierResearch.Spectrum

/-! A synchronization step with a recoverable state cannot hide an
    infinite family of fixed points.  This is the coupled analogue of the
    componentwise pairing control. -/
namespace FrontierResearch.Wave27Sync
open T Factor Spectrum
local infixl:70 " ·ₗ " => T.app

variable {E D H G : Closed}

theorem liftInfinite
    (left : ∀ t : Closed, Beta (D ·ₗ (E ·ₗ t)) t)
    (intertwine : ∀ t : Closed,
      Beta (H ·ₗ (E ·ₗ t)) (E ·ₗ (G ·ₗ t)))
    (u : Nat → Closed)
    (hu : ∀ i, Fixed G (u i))
    (hd : ∀ i j, Beta (u i) (u j) → i = j) :
    Infinite H := by
  refine ⟨fun i => E ·ₗ u i, ?_, ?_⟩
  · intro i
    exact (intertwine (u i)).trans
      (Beta.app (Beta.refl (m := E)) (hu i))
  · intro i j e
    have q := Beta.app (Beta.refl (m := D)) e
    exact hd i j ((left (u i)).symm.trans (q.trans (left (u j))))

theorem liftOne
    (_left : ∀ t : Closed, Beta (D ·ₗ (E ·ₗ t)) t)
    (intertwine : ∀ t : Closed,
      Beta (H ·ₗ (E ·ₗ t)) (E ·ₗ (G ·ₗ t)))
    (t : Closed) (ht : Fixed G t) :
    Fixed H (E ·ₗ t) :=
  (intertwine t).trans (Beta.app (Beta.refl (m := E)) ht)

#print axioms liftInfinite
#print axioms liftOne
end FrontierResearch.Wave27Sync
```
