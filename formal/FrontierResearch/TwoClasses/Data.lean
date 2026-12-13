import FrontierResearch.TwoClasses.Gate

/-! Separate the two designated points and exclude the extra family
    from the entire encoded data set, under explicit partition premises. -/
namespace FrontierResearch.TwoClasses.Data
open Return Range Gate
open T Slots SwapLabels
open Injective (box boxCongr project)
local infixl:70 " ·ₗ " => T.app
variable {J K X Y a b u v x y : Closed} {s : Stages.Data}

theorem pairNotWitness (a b : Closed) (i : Nat) : ¬ Beta (box a b) (witness i) := by
  intro h
  obtain ⟨_,l,r⟩ := churchRosser.mp h
  have t : Rigid (witness i) := rigidLam (rigidSpine _ i)
  cases t.eq r
  obtain ⟨_,w,d⟩ := Shorten.binder l
  cases lam.inj w
  obtain ⟨_,_,j,_,_⟩ := Payload.aRed d
  cases i <;> cases j

theorem tagRecover (r : Realizes 1 J) (h : Beta (J ·ₗ tag0 X) (label J u v)) :
    Beta (box X ident) u ∧ Beta (witness 2) v := by
  have d := (r (box X ident) (witness 2) u v).mp h
  rcases d with d | d | ⟨_,d,_⟩
  · exact d
  · exact (pairNotWitness _ _ _ d.1).elim
  · rcases d with d | d <;> exact (pairNotWitness _ _ _ d.1).elim

theorem gateInj (r : Realizes 1 J) (h : Beta (gate J K ·ₗ X) (gate J K ·ₗ Y)) :
    Beta X Y := by
  have t := project ((gateApply _ _ _).symm.trans (h.trans (gateApply _ _ _)))
  exact (project (tagRecover (u := box Y ident) (v := witness 2) r t.1).1).1

def key (J K u v : Closed) := box (label J u v) (label K u v)
def row (J K u v : Closed) := box (key J K u v) (key J K v u)
def datum (J K u v : Closed) := showPair (gate J K) (key J K u v) (key J K v u)
def Respects (K : Closed) : Prop :=
  ∀ u v x y, PairRel 1 u v x y → Beta (label K u v) (label K x y)

theorem rowNotStep (r : Realizes 1 J) :
    ¬ Beta (row J K u v) (step (gate J K) (box a b)) := by
  intro h
  obtain ⟨l,f⟩ := project ((h.trans (flipStep _ _ _)).symm)
  have i := tagRecover r (project ((gateApply _ _ _).symm.trans l)).1
  have j := tagRecover r (project ((gateApply _ _ _).symm.trans f)).1
  exact pairNotWitness _ _ _ (i.1.trans j.2.symm)

theorem keyIff (r : Realizes 1 J) (c : Respects K) :
    Beta (key J K u v) (key J K x y) ↔ PairRel 1 u v x y :=
  ⟨fun e => (r _ _ _ _).mp (project e).1,
   fun e => boxCongr ((r _ _ _ _).mpr e) (c _ _ _ _ e)⟩

theorem dataKernel (r : Realizes 1 (Stages.classifier s)) (c : Respects K) (off : Off s) :
    Beta (datum (Stages.classifier s) K u v) (datum (Stages.classifier s) K x y) ↔
      PairRel 1 u v x y := by
  constructor
  · intro h
    rcases (showIff (gateReads s K off)).mp h with h | h | h
    · exact (keyIff r c).mp (project h).1
    · exact (rowNotStep r h).elim
    · exact (rowNotStep r h.symm).elim
  · intro h
    exact showCongr _ ((keyIff r c).mpr h) ((keyIff r c).mpr (pairRelReverse h))

theorem dataFixed (r : Realizes 1 (Stages.classifier s)) (c : Respects K) (off : Off s)
    (links : Links K (gate (Stages.classifier s) K)) (u v : Closed) :
    Fixed (candidate s K) (datum (Stages.classifier s) K u v) ↔
      ∃ i : Fin 2, Beta (datum (Stages.classifier s) K u v)
        (datum (Stages.classifier s) K (witness 0) (witness i.val)) := by
  have move : Beta (candidate s K ·ₗ datum (Stages.classifier s) K u v)
      (datum (Stages.classifier s) K v u) := act (returnsGate links) _ _
  have eq := (dataKernel (u := u) (v := v) (x := v) (y := u) r c off).trans
    (r _ _ _ _).symm
  constructor
  · intro f
    obtain ⟨i,t⟩ := (symmIff r u v).mp (eq.mp (f.symm.trans move))
    exact ⟨i,(dataKernel r c off).mpr ((r _ _ _ _).mp t)⟩
  · rintro ⟨i,t⟩
    have p := (symmIff r u v).mpr ⟨i,(r _ _ _ _).mpr ((dataKernel r c off).mp t)⟩
    exact move.trans (eq.mpr p).symm

theorem separated (r : Realizes 1 (Stages.classifier s)) (c : Respects K) (off : Off s)
    (i j : Fin 2) (e : Beta (datum (Stages.classifier s) K (witness 0) (witness i.val))
      (datum (Stages.classifier s) K (witness 0) (witness j.val))) : i = j :=
  distinct r ((r _ _ _ _).mpr ((dataKernel r c off).mp e))

theorem outsideMissing (r : Realizes 1 (Stages.classifier s)) (off : Off s) (K X u v : Closed) :
    ¬ Beta (outside (gate (Stages.classifier s) K) X) (datum (Stages.classifier s) K u v) := by
  intro e
  rcases (showIff (gateReads s K off)).mp e with d | d | d
  · exact twoNotBox X _ _ (project d).1
  · exact freshTwo (gateBoxed _ _) X _ _ (project (d.trans (flipStep _ _ _))).1
  · exact rowNotStep r d.symm

end FrontierResearch.TwoClasses.Data
