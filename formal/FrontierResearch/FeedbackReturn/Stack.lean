import FrontierResearch.FeedbackReturn.Descent

/-! The obstruction survives any finite stack of recursive calls, each
    with an arbitrary closed test. Only the final labels need to be pairs. -/
namespace FrontierResearch.FeedbackReturn.Stack
open T Factor Slots Projection SwapLabels Orbit Range Copy Descent
local infixl:70 " ·ₗ " => T.app

open PairedReturn.Marks PairedReturn.Read PairedReturn.Obstruction
open Injective (box project boxCongr)
variable {J C X Y : Closed} {s : Stages.Data} {n : Nat}

def layer (J C : Closed) : Closed := lam (ren some (call J) ·ₗ (ren some (P C) ·ₗ var none))

theorem applyLayer (J C a b : Closed) : Beta (label (layer J C) a b) (call J ·ₗ out C a b) := by
  apply Beta.trans Beta.root
  rw [sub,sub,cancel,cancel]
  have f := boxCongr (Injective.fstBox a b) (Injective.sndBox a b)
  have g := boxCongr (Injective.sndBox a b) (Injective.fstBox a b)
  exact .app .refl ((applyP C _).trans (encCongr (.app .refl f) (.app .refl g)))

theorem zeros (J C : Closed) : Zeros (layer J C) := by
  intro a b v l
  obtain ⟨_,p,q⟩ := churchRosser.mp (l.sound.symm.trans (applyLayer _ _ _ _))
  obtain ⟨_,rfl,_⟩ := Shorten.binder p
  exact noCall q

theorem layerExact (J : Closed) (z : Zeros C) (r : Realizes n C) :
    Realizes n (layer J C) := by
  intro a b c d
  constructor
  · intro e
    have f := (applyLayer _ _ _ _).symm.trans (e.trans (applyLayer _ _ _ _))
    exact (r _ _ _ _).mp (recover ((starts (start z a b) (start z c d)).mp f)).1
  · intro e
    have f := (r _ _ _ _).mpr e
    exact (applyLayer _ _ _ _).trans ((Beta.app .refl
      (encCongr f (SwapLabels.reverse r f))).trans (applyLayer _ _ _ _).symm)

theorem layerBarrier (J : Closed) (z : Zeros C) (m : Barrier C) :
    Barrier (layer J C) := by
  intro c d u
  apply m c d
  intro a b
  obtain ⟨_,_,l,r,g⟩ := u a b
  obtain ⟨_,_,p,q,t,_⟩ := PairedReturn.Descent.firstSlot l r g (zeros J C _ _ _) (zeros J C _ _ _)
  have y : Meet (label (layer J C) a b) (label (layer J C) c d) := ⟨_,_,p,q,t⟩
  obtain ⟨_,_,b₁,b₂,k⟩ := y.change (applyLayer _ _ _ _) (applyLayer _ _ _ _)
  exact Descent.descend z b₁ b₂ k

def stack : List Closed → Closed → Closed
  | [], C => C
  | j::js, C => layer j (stack js C)

theorem stackOk (js : List Closed) (z : Zeros C) (m : Barrier C) (r : Realizes n C) :
    Zeros (stack js C) ∧ Barrier (stack js C) ∧ Realizes n (stack js C) := by
  induction js with
  | nil => exact ⟨z,m,r⟩
  | cons j js ih =>
    exact ⟨zeros j _,layerBarrier j ih.1 ih.2.1,layerExact j ih.1 ih.2.2⟩

theorem seedZero (s : Stages.Data) (K : Closed) : Zeros (PairedReturn.Labels.code s K) := by
  intro a b v l
  obtain ⟨_,p,q⟩ := churchRosser.mp (l.sound.symm.trans (PairedReturn.Labels.applyCode _ _ _ _))
  obtain ⟨_,rfl,_⟩ := Shorten.binder p
  exact PairedReturn.Descent.noCallLam q

theorem seedBarrier (b : Bounded s n) (K : Closed) :
    Barrier (PairedReturn.Labels.code s K) := by
  intro c d f
  have t (i : Nat) (l : n < i) : Beta d (witness i) :=
    (readProbe b l ((f _ _).change (PairedReturn.Labels.outCode s K (witness 0) (witness i))
      (PairedReturn.Labels.outCode _ _ _ _))).2
  have := witnessDistinct _ _ ((t (n+1) (by omega)).symm.trans (t (n+2) (by omega)))
  omega

theorem instanceOne {K₁ : Closed} (b : Bounded s 1) (r : Realizes 1 (Stages.classifier s))
    (k : TwoClasses.Data.Respects K₁) (js : List Closed) (J : Closed) :
    let g := stack js (PairedReturn.Labels.code s K₁)
    Realizes 1 (copy J g) ∧ (∀ U V, ¬ Laws (copy J g) U V) ∧
      ∀ R, (∀ a b, Fixed R (out (copy J g) a b)) →
        ¬ InRange (copy J g) (R ·ₗ PairedReturn.Obstruction.test) := by
  have e := PairedReturn.Labels.codeKernel (offOfClean (cleanOfBounded b)) r k
  obtain ⟨z,m,t⟩ := stackOk js (seedZero _ _) (seedBarrier b _) e
  exact ⟨exactCopy J z t,Descent.noLaws z m J,Descent.noHit z m J⟩

end FrontierResearch.FeedbackReturn.Stack
