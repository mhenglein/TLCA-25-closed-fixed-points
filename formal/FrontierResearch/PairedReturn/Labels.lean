import FrontierResearch.PairedReturn.Obstruction

/-! The actual C016 label on a pair is d applied to the row of two keys.
    Its closed range gives exactly the controlled data after encoding. -/
namespace FrontierResearch.PairedReturn.Labels
open T Slots SwapLabels Marks Read Descent Obstruction
open TwoClasses.Return TwoClasses.Range TwoClasses.Gate TwoClasses.Data
open Injective (box boxCongr subBox)
open Stages (classifier)
local infixl:70 " ·ₗ " => T.app
variable {s : Stages.Data} {K R U V X u v x y : Closed} {n i : Nat}

def code (s : Stages.Data) (K : Closed) : Closed :=
  let j := classifier s
  let k (t : T (Option Empty)) := box (ren some j ·ₗ t) (ren some K ·ₗ t)
  lam (ren some (call (gate j K)) ·ₗ box (k (var none)) (k (turn (var none))))

theorem applyCode (s : Stages.Data) (K u v : Closed) :
    Beta (label (code s K) u v) (call (gate (classifier s) K) ·ₗ row (classifier s) K u v) := by
  apply Beta.trans Beta.root
  simp only [sub,subBox,turnSub,plug,cancel]
  exact .app .refl (boxCongr .refl (boxCongr (.app .refl (turnBox _ _)) (.app .refl (turnBox _ _))))

theorem outCode (s : Stages.Data) (K u v : Closed) :
    Beta (Projection.out (code s K) u v) (datum (classifier s) K u v) :=
  (encCongr (applyCode _ _ _ _) (applyCode _ _ _ _)).trans (showEq _ _ _).symm

theorem rangeCode (s : Stages.Data) (K X : Closed) :
    Projection.InRange (code s K) X ↔ ∃ u v, Beta X (datum (classifier s) K u v) := by
  rw [Projection.rangeIff]
  constructor
  · rintro ⟨u,v,t⟩
    exact ⟨u,v,t.trans (outCode _ _ _ _)⟩
  · rintro ⟨u,v,t⟩
    exact ⟨u,v,t.trans (outCode _ _ _ _).symm⟩

theorem codeKernel (off : Off s) (r : Realizes 1 (classifier s)) (c : Respects K) :
    Realizes 1 (code s K) := by
  intro u v x y
  constructor
  · intro e
    have t := (applyCode s K u v).symm.trans (e.trans (applyCode _ _ _ _))
    have a := (kernel (gateReads s K off)).mp t
    exact (dataKernel r c off).mp ((showIff (gateReads s K off)).mpr a)
  · intro h
    have k := (dataKernel r c off).mpr h
    exact (Slots.recover ((outCode _ _ _ _).trans (k.trans (outCode _ _ _ _).symm))).1

theorem exactlyTwo (off : Off s) (r : Realizes 1 (classifier s)) (c : Respects K) :
    Projection.Exactly (fun X => Projection.InRange (code s K) X ∧ Fixed L X) 2 :=
  Projection.restricted (codeKernel off r c)

theorem noCodeRetraction (b : Bounded s n) (K R : Closed) :
    ¬ Projection.Retracts (code s K) R := by
  rintro ⟨p,q⟩
  have f (i : Nat) : Fixed R (probe s K i) :=
    q _ ((rangeCode _ _ _).mpr ⟨_,_,.refl⟩)
  exact noRetraction b R K ((rangeCode _ _ _).mp (p Obstruction.test)) (f _) (f _)

/-- A code-valued return at the test input pins down the second normal
    coordinate of every unlisted probe passed by the first slot map. -/
theorem slotTest (b : Bounded s n) (l : n < i)
    (a : Beta (U ·ₗ Obstruction.test) (label (code s K) u v))
    (f : Beta (U ·ₗ Projection.out (code s K) (witness 0) (witness i))
      (label (code s K) (witness 0) (witness i))) : Beta v (witness i) := by
  obtain ⟨_,_,g,t,m⟩ :=
    (inputs U _ _).change (f.trans (applyCode _ _ _ _)) (a.trans (applyCode _ _ _ _))
  have d := rowDescent (cleanOfBounded b) g t m
  have j := (boxMeet (boxMeet d).1).1
  exact witnessMeet (boxMeet (Trace.recover (offProbe b l) j)).2

/-- Even dropping every requirement on V leaves inconsistent laws. -/
theorem noSlot (b : Bounded s n) (K U : Closed)
    (a : ∃ u v, Beta (U ·ₗ Obstruction.test) (label (code s K) u v))
    (f : ∀ u v, Beta (U ·ₗ Projection.out (code s K) u v) (label (code s K) u v)) :
    False := by
  obtain ⟨_,_,t⟩ := a
  have e := witnessDistinct _ _ ((slotTest (i := n+1) b (by omega) t (f _ _)).symm.trans
    (slotTest (i := n+2) b (by omega) t (f _ _)))
  omega

theorem noLaws (b : Bounded s n) (K U V : Closed) : ¬ Projection.Laws (code s K) U V := by
  rintro ⟨a,f⟩
  obtain ⟨u,v,t,_⟩ := a Obstruction.test
  exact noSlot b K U ⟨u,v,t⟩ f

end FrontierResearch.PairedReturn.Labels
