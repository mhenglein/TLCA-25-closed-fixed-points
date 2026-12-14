import FrontierResearch.DiagonalTest.Cost

namespace FrontierResearch.LateSources.Programs
open T Stages Directed.Budget DiagonalTest.Steps DiagonalTest.Cost
open Injective (box)
set_option autoImplicit false
local infixl:70 " ·ₗ " => T.app

def fast (c : Data) (x : Closed) : Closed :=
  Y ·ₗ lam (w (classifier c) ·ₗ box (var none) (w x))

def fastBody (c : Data) : Body :=
  w Y ·ₗ lam (w (w (classifier c)) ·ₗ box (var none) (var (some none)))

theorem fastSub (c : Data) (x : Closed) :
    sub (plug x) (fastBody c) = fast c x := by
  simp only [fastBody, fast, sub, w, BohmSeed.shift, Injective.subBox, up, plug, cancel]

theorem four (c : Data) (x : Closed) :
    Rounds 4 (fast c x) (cell c (fast c x) x) := by
  unfold fast Y D
  apply Steps.more (.app (.root (.refl _) (.refl _)) (.refl _))
  apply Steps.more (.root (.refl _) (.refl _))
  change Rounds 2 (lam (w (classifier c) ·ₗ box (var none) (w x)) ·ₗ
    (Y ·ₗ lam (w (classifier c) ·ₗ box (var none) (w x)))) _
  apply Steps.more (.root (.refl _) (.refl _))
  simp only [sub, box, w, BohmSeed.shift, up, plug, cancel]
  apply Steps.more (.root (.refl _) (.refl _))
  exact .done

end FrontierResearch.LateSources.Programs
