import FrontierResearch.PairedReturn.Labels

/-! Local calculations for the proposed laws. The reversal
    acts on the returned term. There is no commutation assumption. -/
namespace FrontierResearch.PairedReturn.Laws
open T Slots Obstruction
open TwoClasses.Return TwoClasses.Range TwoClasses.Gate TwoClasses.Data
open Injective (box subBox project)
open Stages (classifier)
local infixl:70 " ·ₗ " => T.app
variable {s : Stages.Data} {K H M N X Y a b u v : Closed}

def put (H M N : Closed) : Closed :=
  lam (value (ren some (call H)) (box (ren some M ·ₗ var none) (ren some N ·ₗ var none)))

theorem putApply (H M N X : Closed) : Beta (put H M N ·ₗ X) (showPair H (M ·ₗ X) (N ·ₗ X)) := by
  apply Beta.trans Beta.root
  simp only [value,encSub,sub,turnSub,subBox,cancel]
  exact .refl

def Reversal (H M N X : Closed) :=
  Beta (M ·ₗ X) (H ·ₗ (put H M N ·ₗ X)) ∧
  Beta (N ·ₗ X) (H ·ₗ (L ·ₗ (put H M N ·ₗ X)))

theorem returnAt (l : Beta (M ·ₗ X) (H ·ₗ showPair H a b))
    (r : Beta (N ·ₗ X) (H ·ₗ showPair H b a)) :
    Beta (put H M N ·ₗ X) (showPair H a b) ∧ Reversal H M N X := by
  have t := (putApply H M N X).trans ((showCongr H l r).trans (returnPair H a b).symm)
  exact ⟨t,l.trans (.app .refl t.symm),
    r.trans (.app .refl ((Beta.app .refl t).trans (exchange _ _ _)).symm)⟩

theorem injective (off : Off s)
    (h : Beta (gate (classifier s) K ·ₗ X) (gate (classifier s) K ·ₗ Y)) : Beta X Y := by
  have t := project ((gateApply _ _ _).symm.trans (h.trans (gateApply _ _ _)))
  obtain ⟨_,l,r⟩ := churchRosser.mp t.1
  obtain ⟨_,u,v,_⟩ := classifierSmaller (off _) l r
  exact (project (project (u.sound.trans v.sound.symm)).1).1

/-- The matching property at this one datum and its prescribed first
    coordinate suffice. No assumption at off-image inputs enters here. -/
theorem forced (off : Off s)
    (pair : ∃ x y, Beta (M ·ₗ datum (classifier s) K u v) (target s K x y) ∧
                   Beta (N ·ₗ datum (classifier s) K u v) (target s K y x))
    (l : Beta (M ·ₗ datum (classifier s) K u v) (target s K u v)) :
    Beta (N ·ₗ datum (classifier s) K u v) (target s K v u) ∧
    Fixed (put (gate (classifier s) K) M N) (datum (classifier s) K u v) := by
  obtain ⟨x,y,i,j⟩ := pair
  have a := injective off (i.symm.trans l)
  have e := (exchange _ _ _).symm.trans ((Beta.app .refl a).trans (exchange _ _ _))
  exact ⟨j.trans (.app .refl e),(returnAt i j).1.trans a⟩

theorem allInputs (pair : ∀ X, ∃ u v, Beta (M ·ₗ X) (target s K u v) ∧
    Beta (N ·ₗ X) (target s K v u)) (X : Closed) :
    Reversal (gate (classifier s) K) M N X ∧
    ∃ u v, Beta (put (gate (classifier s) K) M N ·ₗ X) (datum (classifier s) K u v) := by
  obtain ⟨u,v,l,r⟩ := pair X
  exact ⟨(returnAt l r).2,u,v,(returnAt l r).1⟩

/-- No closed unsolvable can solve L (R X) = X. -/
theorem hasHead {R : Closed} (f : Fixed (Projection.after R) X) :
    ∃ t, Red X (wrap t) := by
  have e : Beta (L ·ₗ (R ·ₗ X)) (wrap (R ·ₗ X)) := by
    apply Beta.trans Beta.root
    rw [wrapSub]
    exact .refl
  obtain ⟨_,l,r⟩ := churchRosser.mp (f.symm.trans ((Projection.afterApply _ _).trans e))
  obtain ⟨_,_,rfl⟩ := Recurrence.packRed _ r
  exact ⟨_,l⟩

theorem notOmega (R : Closed) : ¬ Fixed (Projection.after R) Factor.omegaTerm := by
  intro h
  obtain ⟨_,l⟩ := hasHead h
  cases Bohm.omegaRigid.eq l

end FrontierResearch.PairedReturn.Laws
