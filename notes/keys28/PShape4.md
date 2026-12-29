# Projection on the hidden state · Lean input

28 December 2026 · [Reproduction](probes-replay.md)

[Independent checks and subsequent repairs](../../reviews/keys28/probes.md). This control is separate from the final proof.

SHA-256 `7530828d756efd3f8aca9c057034b01f71f66392cee0877f78990516a1371f68`

```lean
import FrontierResearch.Probes

namespace FrontierResearch.Pkeys4
open T Factor
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false

def w (τ : Closed) : Closed :=
  lam (var none ·ₗ ren some omegaTerm ·ₗ ren some τ)
def keyS (τ σ : Closed) : Closed := w τ ·ₗ K ·ₗ σ

theorem keyEraseGeneral (τ σ : Closed) :
    Beta (keyS τ σ) (omegaTerm ·ₗ σ) := by
  have a : Beta (w τ ·ₗ K) (K ·ₗ omegaTerm ·ₗ τ) := by
    unfold w
    apply Beta.trans Beta.root
    simp only [sub, plug, cancel]
    exact .refl
  have b : Beta (K ·ₗ omegaTerm ·ₗ τ) omegaTerm := by
    unfold K
    apply Beta.trans (Beta.app Beta.root .refl)
    simp only [sub]
    apply Beta.trans Beta.root
    simp only [up, plug]
    exact .refl
  exact (Beta.app a .refl).trans (Beta.app b .refl)

end FrontierResearch.Pkeys4
```
