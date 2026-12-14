import FrontierResearch.CongruenceFeedback.Universal

/-! A single guarded first reader makes all data equal. An exact classifier need not have even such a local reader. -/
namespace FrontierResearch.CongruenceFeedback.Readers
open T RawChange.Ground Systems Rows Slots SwapLabels Projection _root_.FrontierResearch.CongruenceFeedback.Guard
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

variable {f : Closed → Closed} {a b : Closed}

theorem reverse (h : Guarded C f) : Guarded C (fun X => f (L ·ₗ X)) := before h L

theorem two (p : Contractive C) (h : Guarded C f)
    (l : Beta (f (out E x y)) (label E x y)) (m : Beta (f (out E y x)) (label E y x))
    (n : Beta (f (out E a b)) (label E a b)) (v : Beta (f (out E b a)) (label E b a)) :
    Beta (out E x y) (out E a b) := by
  have k : Guarded C (fun X => enc (f X) (f (L ·ₗ X))) := slot h (reverse h)
  have t {u v : Closed} (e : Beta (f (out E u v)) (label E u v))
      (d : Beta (f (out E v u)) (label E v u)) :
      Beta (enc (f (out E u v)) (f (L ·ₗ out E u v))) (out E u v) := by
    refine encCongr e ?_
    have z := exchange (C := E) (a := u) (b := v) .refl
    have q := h (L ·ₗ out E u v) (out E v u)
    exact (Guard.lift betaTheory z q).trans d
  exact Systems.unique p k (t l m) (t n v)

theorem collapse (p : Contractive C) (h : Guarded C f)
    (r : ∀ x y, Beta (f (out E x y)) (label E x y)) (x y a b : Closed) :
    Beta (label E x y) (label E a b) :=
  (recover (two p h (r x y) (r y x) (r a b) (r b a))).1

theorem missed (p : Contractive C) (h : Guarded C f) (r : Realizes n E)
    (m : Beta (f (out E (witness 0) (witness 0))) (label E (witness 0) (witness 0)))
    (t : Beta (f (out E (witness 0) (witness 1))) (label E (witness 0) (witness 1)))
    (u : Beta (f (out E (witness 1) (witness 0))) (label E (witness 1) (witness 0))) : False :=
  FiniteSections.Labels.separates r (recover (two p h m m t u)).1

end FrontierResearch.CongruenceFeedback.Readers

