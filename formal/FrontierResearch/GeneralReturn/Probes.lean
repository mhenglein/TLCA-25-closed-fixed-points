import FrontierResearch.GeneralReturn.Local

/-! The chosen data key and the two literal slot maps.
    The list and second classifier are parameters, as in C016. -/
namespace FrontierResearch.GeneralReturn.Probes
open T Slots SwapLabels TwoClasses.Return TwoClasses.Range TwoClasses.Gate
open Local
open Injective (box boxCongr subBox project)
open Stages (classifier)
local infixl:70 " ·ₗ " => T.app
variable {s : Stages.Data} {J K X Y u v x y H G a b : Closed}

def dataTag {A : Type} (p : T A) := box (BohmSeed.tag 0) p
def makeKey {A : Type} (j k p : T A) := box (j ·ₗ dataTag p) (k ·ₗ dataTag p)
def key (J K u v : Closed) := makeKey J K (box u v)
def code (J K : Closed) : Closed :=
  let k := makeKey (ren some J) (ren some K)
  lam (ren some (call (gate J K)) ·ₗ box (k (var none)) (k (turn (var none))))
def pick (H M N : Closed) : Closed :=
  lam (ren some (call H) ·ₗ box (ren some M ·ₗ var none) (ren some N ·ₗ var none))
def leftMap (H G : Closed) := pick H H G
def rightMap (H G : Closed) := pick H G H

theorem applyCode (J K u v : Closed) : Beta (label (code J K) u v)
    (pairSlot (gate J K) (key J K u v) (key J K v u)) := by
  apply Beta.trans Beta.root
  simp only [makeKey,dataTag,sub,subBox,turnSub,plug,cancel,BohmSeed.tagSub]
  have t := boxCongr (Beta.refl (m := witness 0)) (turnBox u v)
  exact .app .refl (boxCongr .refl (boxCongr (.app .refl t) (.app .refl t)))

theorem outCode (J K u v : Closed) : Beta (Projection.out (code J K) u v)
    (showPair (gate J K) (key J K u v) (key J K v u)) :=
  (encCongr (applyCode _ _ _ _) (applyCode _ _ _ _)).trans (showEq _ _ _).symm

theorem applyPick (H M N X : Closed) :
    Beta (pick H M N ·ₗ X) (pairSlot H (M ·ₗ X) (N ·ₗ X)) := by
  apply Beta.trans Beta.root
  simp only [sub,subBox,cancel,plug]
  exact .refl

theorem combine (H G X : Closed) :
    Beta (enc (leftMap H G ·ₗ X) (rightMap H G ·ₗ X)) (retract H G ·ₗ X) :=
  (encCongr (applyPick _ _ _ _) (applyPick _ _ _ _)).trans
    ((showEq _ _ _).symm.trans (retractApply _ _ _).symm)

def On (J K X u v : Closed) : Prop :=
  let H := gate J K
  let G := companion J K
  Beta (leftMap H G ·ₗ X) (label (code J K) u v) ∧
  Beta (rightMap H G ·ₗ X) (label (code J K) v u)

theorem onIff :
    On J K X u v ↔ Beta (retract (gate J K) (companion J K) ·ₗ X)
      (Projection.out (code J K) u v) :=
  ⟨fun ⟨l,r⟩ => (combine _ _ _).symm.trans (encCongr l r),
   fun e => recover ((combine _ _ _).trans e)⟩

theorem onData (h : Links K (gate J K)) (u v : Closed) :
    On J K (Projection.out (code J K) u v) u v := by
  have e := outCode J K u v
  exact onIff.mpr ((Beta.app .refl e).trans
    ((retractFix (returnsGate h) _ _).trans e.symm))

theorem onProbe (l : Beta (gate J K ·ₗ X) (key J K u v))
    (r : Beta (companion J K ·ₗ X) (key J K v u)) : On J K X u v :=
  onIff.mpr ((retractApply _ _ _).trans
    ((showCongr _ l r).trans (outCode _ _ _ _).symm))

def Kernel (J K : Closed) : Prop :=
  ∀ u v x y, Beta (key J K u v) (key J K x y) ↔ PairRel 1 u v x y

def Separate (J K : Closed) : Prop :=
  ∀ u v, Fresh (gate J K) (key J K u v)

theorem exactKernel (k : Kernel (classifier s) K) (f : Separate (classifier s) K)
    (t : Avoids s (gate (classifier s) K)) : Realizes 1 (code (classifier s) K) := by
  intro u v x y
  have z := applyCode (classifier s) K u v
  have w := applyCode (classifier s) K x y
  constructor
  · intro e
    have g := (freshIff (readHere t) (f u v) (f x y)).mp (z.symm.trans (e.trans w))
    exact (k _ _ _ _).mp g.1
  · intro e
    exact z.trans ((Beta.app .refl
      (boxCongr ((k _ _ _ _).mpr e) ((k _ _ _ _).mpr (pairRelReverse e)))).trans w.symm)

theorem exactlyTwo (k : Kernel (classifier s) K) (f : Separate (classifier s) K)
    (t : Avoids s (gate (classifier s) K)) :
    Projection.Exactly
      (fun X => Projection.InRange (code (classifier s) K) X ∧ Fixed L X) 2 :=
  Projection.restricted (exactKernel k f t)

theorem outsideRange (f : Separate (classifier s) K)
    (t : Avoids s (gate (classifier s) K)) (X : Closed) :
    ¬ Projection.InRange (code (classifier s) K) (outside (gate (classifier s) K) X) := by
  intro w
  obtain ⟨u,v,e⟩ := Projection.rangeIff.mp w
  have q := (recover (e.trans (outCode _ _ _ _))).1
  have b := (freshIff (readHere t) (freshTwo (gateBoxed _ _) X) (f u v)).mp q
  exact twoNotBox X _ _ b.1

theorem failRange (f : Separate (classifier s) K)
    (t : Avoids s (gate (classifier s) K)) (h : Links K (gate (classifier s) K))
    (X u v : Closed) : ¬ On (classifier s) K (outside (gate (classifier s) K) X) u v := by
  intro g
  have z := (retractFix (returnsGate h) (const (const X)) (const (const X))).symm.trans
    (onIff.mp g)
  exact outsideRange f t X (Projection.rangeIff.mpr ⟨u,v,z⟩)

theorem fullCount (t : Avoids s (gate (classifier s) K))
    (h : Links K (gate (classifier s) K)) :
    Infinite (candidate s K) ∧
      ∀ X, Fixed (candidate s K) X ↔ ∃ a, Beta X (showPair (gate (classifier s) K) a a) :=
  ⟨manyHere (returnsGate h) (readHere t) (gateBoxed _ _),
   allHere (returnsGate h) (readHere t)⟩

end FrontierResearch.GeneralReturn.Probes
