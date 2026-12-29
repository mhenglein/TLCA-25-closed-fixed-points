# Direct swap · Lean input

28 December 2026 · [Reproduction](inert-replay.md)

[Comparison argument](three-rows.md). The translated pairing program is fixed on both sides, so matching projections alone is never used to compare arbitrary terms.

SHA-256 `ad40e5cce43b4aad5a0c9ed6a608bd68ee4ab8d146381d32eb0895637a8e9a25`

```lean
import FrontierResearch.Data
import FrontierResearch.Stages
import FrontierResearch.Injective
namespace FrontierResearch.J28Swap
open T Data Data.E
open Injective (fst snd)
local infixl:70 " ·ₗ " => T.app
local infixl:70 " ⬝ " => E.ap
set_option autoImplicit false

def fn3 (e : E) := fn2 (bindE e)
theorem use3 (e : E) (s t u : Closed) :
    Beta (fn3 e ·ₗ s ·ₗ t ·ₗ u)
      (value (consEnv u (consEnv t (consEnv s base))) e) :=
  (Beta.app (use2 _ _ _) .refl).trans (bindApply _ _ _)

def fn4 (e : E) := fn3 (bindE e)
theorem use4 (e : E) (r s t u : Closed) :
    Beta (fn4 e ·ₗ r ·ₗ s ·ₗ t ·ₗ u)
      (value (consEnv u (consEnv t (consEnv s (consEnv r base)))) e) :=
  (Beta.app (use3 _ _ _ _) .refl).trans (bindApply _ _ _)

def pairBody := v 0 ⬝ v 2 ⬝ v 1
def pack (x y : Closed) := fn3 pairBody ·ₗ x ·ₗ y

theorem left (x y : Closed) : Beta (fst (pack x y)) x :=
  (use3 pairBody x y Factor.K).trans ((Beta.app .root .refl).trans (constApply _ _))

theorem right (x y : Closed) : Beta (snd (pack x y)) y :=
  (use3 pairBody x y (const Factor.I)).trans ((Beta.app (constApply _ _) .refl).trans .root)

def recBody (M : Closed) :=
  c M ⬝ (c M ⬝ (v 3 ⬝ c Factor.K) ⬝ (v 2 ⬝ v 0 ⬝ v 1)) ⬝
    (c M ⬝ (v 1 ⬝ c Factor.K) ⬝ (v 1 ⬝ c (const Factor.I)))
def g (M w : Closed) := Stages.Y ·ₗ (fn4 (recBody M) ·ₗ w)
def call (M w x y : Closed) := g M w ·ₗ x ·ₗ y

theorem run (M w x y : Closed) : Beta (call M w x y)
    (M ·ₗ (M ·ₗ fst w ·ₗ call M w y x) ·ₗ (M ·ₗ fst x ·ₗ snd x)) :=
  (Beta.app (.app (Stages.fixedUnroll _).red.sound .refl) .refl).trans
    (use4 (recBody M) w (g M w) x y)

def response (M A : Closed) :=
  let h := c Stages.Y ⬝ (c (fn4 (recBody M)) ⬝ v 0)
  c (fn3 pairBody) ⬝ (h ⬝ v 0 ⬝ c A) ⬝ (h ⬝ c A ⬝ v 0)

def test (M A : Closed) := Stages.Y ·ₗ fn (response M A)
theorem expand (M A : Closed) :
    let w := test M A
    Beta w (pack (call M w w A) (call M w A w)) :=
  (Stages.fixedUnroll _).red.sound.trans (use1 (response M A) (test M A))

theorem congr₂ {x y u v : Closed} (M : Closed) (r : Beta x u) (s : Beta y v) :
    Beta (M ·ₗ x ·ₗ y) (M ·ₗ u ·ₗ v) := .app (.app .refl r) s

theorem collapse (M a b : Closed)
    (diag : ∀ t, Beta (M ·ₗ t ·ₗ t) a) (hit : Beta (M ·ₗ a ·ₗ b) b) : Beta a b := by
  let A := pack a b
  let w := test M A
  let p := call M w w A
  let q := call M w A w
  have unfoldW : Beta w (pack p q) := expand M A
  have l : Beta (fst w) p := (Beta.app unfoldW .refl).trans (left _ _)
  have r : Beta (snd w) q := (Beta.app unfoldW .refl).trans (right _ _)
  have hp : Beta p a := (run M w w A).trans
    ((congr₂ M (congr₂ M l (show Beta q q from .refl)) (congr₂ M l r)).trans (diag _))
  have hq : Beta q b := (run M w A w).trans
    ((congr₂ M ((congr₂ M l (show Beta p p from .refl)).trans (diag _))
      ((congr₂ M (left a b) (right a b)).trans hit)).trans hit)
  have h : Beta w A := unfoldW.trans (congr₂ (fn3 pairBody) hp hq)
  exact hp.symm.trans ((congr₂ (g M w) h h.symm).trans hq)

#print axioms collapse
end FrontierResearch.J28Swap
```
