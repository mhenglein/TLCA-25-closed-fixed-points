import FrontierResearch.MixedGrid.Packing
import FrontierResearch.MixedGrid.Cells
import FrontierResearch.Arity.Masks

/-! Genuine labels modulo β. Reversal acts on this quotient.
    Only the two supplied closed terms are used to compute both outputs. -/
namespace FrontierResearch.Arity.Labels
open T SwapLabels MixedGrid.Sample MixedGrid.Cells MixedGrid.Graph MixedGrid.Packing
open Injective (box boxCongr)
open Masks
local infixl:70 " ·ₗ " => T.app

variable {C U V : Closed}

def kernel (C : Closed) : Setoid Raw where
  r p q := Beta (name C p) (name C q)
  iseqv := ⟨fun _ => .refl, fun h => Beta.symm h, fun h g => Beta.trans h g⟩

abbrev S (C : Closed) := Quotient (kernel C)
def tag (C : Closed) (p : Raw) : S C := Quotient.mk _ p
noncomputable def raw (x : S C) : Raw := Classical.choose (Quotient.exists_rep x)
theorem rawEq (x : S C) : tag C (raw x) = x := Classical.choose_spec (Quotient.exists_rep x)
noncomputable def read (x : S C) := name C (raw x)

def star (r : Realizes 1 C) : S C → S C :=
  Quotient.lift (fun p => tag C p.swap) (fun _ _ h => Quotient.sound (SwapLabels.reverse r h))

theorem inv (r : Realizes 1 C) (x : S C) : star r (star r x) = x :=
  Quotient.inductionOn x (fun _ => rfl)

theorem spell (C : Closed) (p : Raw) : Beta (name C p) (read (tag C p)) :=
  Quotient.exact (rawEq (tag C p)).symm

theorem same {x y : S C} {t : Closed} (u : Beta t (read x)) (v : Beta t (read y)) : x = y :=
  (rawEq x).symm.trans ((Quotient.sound (s := kernel C)
    (a := raw x) (b := raw y) (u.symm.trans v)).trans (rawEq y))

def anchor (C : Closed) : S C := tag C (witness 0,witness 0)
theorem self (r : Realizes 1 C) : star r (anchor C) = anchor C := rfl

noncomputable def first (t : Splits C U V) (X : Closed) : S C :=
  tag C (Classical.choose (t.1 X), Classical.choose (Classical.choose_spec (t.1 X)))

theorem outputs (r : Realizes 1 C) (t : Splits C U V) (X : Closed) :
    Beta (U ·ₗ X) (read (first t X)) ∧ Beta (V ·ₗ X) (read (star r (first t X))) := by
  have u := Classical.choose_spec (Classical.choose_spec (t.1 X))
  exact ⟨u.1.trans (spell _ (_, _)),u.2.trans (spell _ (_, _))⟩

noncomputable def m (r : Realizes 1 C) (t : Splits C U V) (x y : S C) :=
  first t (box (read x) (read (star r y)))

theorem both (r : Realizes 1 C) (t : Splits C U V) {x y : S C} {a b : Closed}
    (i : Beta a (read x)) (j : Beta b (read (star r y))) :
    Beta (cell U a b) (read (m r t x y)) ∧
    Beta (cell V a b) (read (star r (m r t x y))) := by
  have h := outputs r t (box (read x) (read (star r y)))
  exact ⟨(Beta.app .refl (boxCongr i j)).trans h.1, (Beta.app .refl (boxCongr i j)).trans h.2⟩

theorem diag (r : Realizes 1 C) (t : Splits C U V) (x : S C) : m r t x x = x := by
  obtain ⟨p,rfl⟩ := Quotient.exists_rep x
  exact same (both r t (x := tag C p) (y := tag C p) (spell C p) (spell C p.swap)).1
    ((t.2 p.1 p.2).1.trans (spell C p))

theorem other (r : Realizes 1 C) (t : Splits C U V) (x : S C) :
    Masks.Dual (star r) (m r t) x x = x := by
  rw [Masks.Dual,diag,inv]

end FrontierResearch.Arity.Labels
