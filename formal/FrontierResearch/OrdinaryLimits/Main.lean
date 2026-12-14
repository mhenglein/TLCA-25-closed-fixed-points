import FrontierResearch.OrdinaryLimits.Transfer

/-! Ordinary fixed classes and the existence of a single representative for a settled run. -/
namespace FrontierResearch.OrdinaryLimits.Main
open T Factor Slots SwapLabels Projection Histories FiniteInterpolation Thin Sequence Ground Switch
open Injective (box fst snd fstBox sndBox)
open OneContext.Local (Hit stable)
open RepresentedActions
open TestPair (Find Code lit first second both each)
open DeedBox.Missed (ClosedUnder)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {C h g w x y t : Closed} {A : Closed → Prop} {n i j : Nat}
variable {G H U V : Closed → Closed} {q : Nat → Closed}

open FiniteInterpolation.Main (Represents CountAt)

def reverse (H : Closed → Closed) (x : Closed) := L ·ₗ H x

theorem fixedIff (a : Return C H) (x : Closed) :
    Beta (reverse H x) x ↔ InRange C x ∧ Fixed L x := by
  constructor
  · intro e
    have d := (involution (a.1 x)).1.transport e.symm
    exact ⟨d,(Beta.app .refl (a.2 x d).symm).trans e⟩
  exact fun ⟨d,f⟩ => (Beta.app .refl (a.2 x d)).trans f

theorem ordinary (r : Realizes n C) (a : Return C H) :
    Exactly (fun x => Beta (reverse H x) x) (n+1) :=
  ⟨pointAt C,pointAtDistinct r,fun x => (fixedIff a x).trans (restrictedIff r x)⟩

theorem representsIff (s : Settles q H) : Represents q h ↔ Realizer (reverse H) h := by
  constructor
  · intro b x
    obtain ⟨k,e⟩ := s x
    obtain ⟨i,m,d⟩ := b x k
    exact d.symm.trans ((afterApply _ _).trans (.app .refl (e _ m)))
  intro e x k
  obtain ⟨j,m⟩ := s x
  exact ⟨j+k,by omega,(afterApply _ _).trans ((Beta.app .refl (m _ (by omega))).trans
    (e x).symm)⟩

theorem recover (a : Return C H) (e : Realizer (reverse H) h) :
    Realizer H (after h) :=
  fun x => (afterApply _ _).trans ((Beta.app .refl (e _)).trans (involution (a.1 x)).2)

theorem representative (a : Return C H) (s : Settles q H) :
    (∃ h, Represents q h) ↔ ∃ g, Realizer H g := by
  constructor
  · rintro ⟨_,e⟩
    exact ⟨_,recover a ((representsIff s).mp e)⟩
  rintro ⟨g,e⟩
  exact ⟨after g,(representsIff s).mpr (fun x => (afterApply _ _).trans (.app .refl (e x)))⟩

theorem both (r : Realizes n C) (a : Acts C H) (b : Local U)
    (d : ∀ x, InRange C (U x)) :
    Exactly (fun x => Beta (reverse (add H U) x) x) (n+1) ∧
    ∃ q, Stable q ∧ Runs C q ∧ CountAt C q n ∧ Settles q (add H U) ∧
      ((∃ h, Represents q h) ↔ (∃ h, Realizer H h) ∧ ∃ g, Realizer U g) := by
  have c := Transfer.combine a b
  obtain ⟨q,s,u,e⟩ := toRun c
  exact ⟨ordinary r c.2,q,s,u,⟨Count.separate r q,Count.exhaust r s u⟩,e,
    (representative c.2 e).trans (Transfer.iffBoth a b d)⟩


end FrontierResearch.OrdinaryLimits.Main
