import FrontierResearch.LiteralReturn.Escapes
import FrontierResearch.ReturnedArguments.Split

/-! The literal reversed action with a binder before the two readers.
The extra equations are asked for on every closed tag. -/
namespace FrontierResearch.AnchoredTags.Probe
open T Stages LiteralReturn Recurrence Slots
open Injective (box)
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {c : Stages.Data} {X Y P Q R u v x y : Closed}
local infixl:70 " ·ₗ " => T.app

def first (c : Data) (X : Closed) := J c (box X (witness 1))
def second (c : Data) (X : Closed) := J c (box X (witness 2))
def rawPair (c : Data) (X : Closed) := enc (first c X) (second c X)
def step (c : Data) (X : Closed) := wrap (rawPair c X)
def openStep (c : Data) := wrap (enc (template c 1) (template c 2))
def driver (c : Data) := Head.loop (openStep c)
def family (c : Data) (t : Closed) := driver c ·ₗ driver c ·ₗ t
def anchor (c : Data) := dataAt c ident ident

theorem action (c : Data) (X : Closed) :
    Beta (candidate c ·ₗ X) (step c X) :=
  (candidateApply c X).trans (Slots.unroll _ _).sound

theorem openSub (c : Data) (X : Closed) : sub (plug X) (openStep c) = step c X := by
  rw [openStep,wrapSub,encSub,plugTemplate,plugTemplate]
  rfl

theorem unroll (c : Data) (t : Closed) : Red (family c t) (step c (family c t)) := by
  rw [← openSub]
  let d := driver c
  let b := sub Head.insert (openStep c)
  have u : WeakHead.Head (family c t) (lam (sub (up (plug d)) b) ·ₗ t) := .left .root
  have v : WeakHead.Head (lam (sub (up (plug d)) b) ·ₗ t)
      (sub (plug (family c t)) (openStep c)) := by
    unfold family driver
    rw [← Head.compose]
    exact .root
  exact .step u.par (.step v.par .refl)

theorem fixed (c : Data) (t : Closed) : Fixed (candidate c) (family c t) :=
  (action c _).trans (unroll _ _).sound.symm

def Attached (c : Data) :=
  ∀ t, Beta (first c (family c t)) (value c ident ident) ∧
       Beta (second c (family c t)) (value c ident ident)

theorem wraps (x : Closed) : Beta (L ·ₗ x) (wrap x) := by
  apply Beta.trans Beta.root
  rw [wrapSub]
  exact .refl

theorem anchorValue (h : Attached c) (t : Closed) :
    Beta (family c t) (anchor c) := by
  have e : Beta (rawPair c (family c t)) (anchor c) := encCongr (h t).1 (h t).2
  exact (unroll c t).sound.trans ((wraps _).symm.trans
    ((Beta.app .refl e).trans (swap _ _)))

theorem constAction (h : Attached c) (t u : Closed) :
    Beta (family c t) (family c u) :=
  (anchorValue h _).trans (anchorValue h _).symm

end FrontierResearch.AnchoredTags.Probe
