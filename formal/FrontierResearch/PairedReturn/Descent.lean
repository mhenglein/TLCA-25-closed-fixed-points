import FrontierResearch.PairedReturn.Trace

/-! Descent for the recursive return, charged to the left endpoint.
    Neither the second classifier nor a choice of preimages is needed. -/
namespace FrontierResearch.PairedReturn.Descent
open T Slots Recurrence Marks Read
open TwoClasses.Return TwoClasses.Range TwoClasses.Gate TwoClasses.Data
open Injective (box)
open Stages (classifier)
local infixl:70 " ·ₗ " => T.app
variable {s : Stages.Data} {X Y U V P Q K H a b c d u v x y : Closed}

/-- The list must avoid matching any A₀-tag, even after reduction. -/
def Clean (s : Stages.Data) := ∀ X, Trace.Off s (tag0 X)

theorem gateMeet (clean : Clean s)
    (h : Meet (gate (classifier s) K ·ₗ X) (gate (classifier s) K ·ₗ Y)) : Meet X Y := by
  have j := boxMeet (h.change (gateApply _ _ _) (gateApply _ _ _))
  exact (boxMeet (boxMeet (Trace.recover (clean X) j.1)).1).1

theorem gateClear (l : Red (gate X K ·ₗ Y) P) : Clear P := by
  obtain ⟨_,i,j⟩ := churchRosser.mp (l.sound.symm.trans (gateApply _ _ _))
  obtain ⟨_,_,rfl,_⟩ := boxRed j
  intro _ _ t
  obtain ⟨_,_,_,_,v⟩ := t.follow i
  exact boxClear _ _ v

theorem gateLess (clean : Clean s)
    (l : Red (gate (classifier s) K ·ₗ X) P)
    (r : Red (gate (classifier s) K ·ₗ Y) Q) (h : Match P Q) : Less X Y P := by
  have e : Clear P := gateClear l
  rcases gateCases l with ⟨_,_,rfl,i⟩ | i <;> rcases gateCases r with ⟨_,_,rfl,j⟩ | j
  · exact ⟨_,_,i,j,(parts h e).2,by rw [nodes]; omega⟩
  · obtain ⟨_,_,rfl,_⟩ := boxRed j
    cases h with | mark f => exact (e f).elim
  · obtain ⟨_,_,rfl,_⟩ := boxRed i
    cases h with | mark f => exact (e f).elim
  · obtain ⟨_,_,t,u,w,m⟩ := boxLess i j h
    obtain ⟨_,_,p,q,z,n⟩ := Trace.classifierLess (clean _) t u w
    obtain ⟨_,_,f,g,k,o⟩ := boxLess p q z
    obtain ⟨_,_,l',r',h',d⟩ := boxLess f g k
    exact ⟨_,_,l',r',h',by omega⟩

theorem keyTag (clean : Clean s)
    (h : Meet (gate (classifier s) K ·ₗ X) (key (classifier s) K u v)) :
    Meet (box X ident) u ∧ Beta v (witness 2) := by
  have i := boxMeet (h.left (gateApply _ _ _))
  have j := boxMeet (Trace.recover (clean X) i.1)
  exact ⟨j.1,witnessMeet (i := 2) j.2⟩

/-- A direct row cannot match a returned state. The two tags together
    would force a pair to have normal form e₂. -/
theorem mismatch (clean : Clean s) (K X u v : Closed) :
    ¬ Meet (step (gate (classifier s) K) X) (row (classifier s) K u v) := by
  intro h
  obtain ⟨i,j⟩ := boxMeet h
  have f := keyTag clean i
  have g := keyTag clean j
  exact pairNotWitness _ _ _ (witnessMeet ((f.1.change .refl g.2).symm))

theorem noCallLam {z : T (Option Empty)} (l : Red (call H ·ₗ box a b) (lam z)) : False := by
  obtain ⟨_,_,e,_⟩ := last l
  cases e

theorem firstSlot (l : Red (enc X U) P) (r : Red (enc Y V) Q) (h : Match P Q)
    (i : ¬ Red X ident) (j : ¬ Red Y ident) : Less X Y P := by
  obtain ⟨_,_,f,_,k⟩ := (Shape.raw X U).follow l
  obtain ⟨_,_,g,_,t⟩ := (Shape.raw Y V).follow r
  rcases aligned k t h with w | ⟨rfl,_⟩ | ⟨rfl,_⟩
  · exact ⟨_,_,f,g,w.1,(shapeSize k).1⟩
  · exact (i f).elim
  · exact (j g).elim

theorem back (clean : Clean s)
    (f : Red (call (gate (classifier s) K) ·ₗ box a b) (call (gate (classifier s) K) ·ₗ X))
    (g : Red (call (gate (classifier s) K) ·ₗ box c d) (call (gate (classifier s) K) ·ₗ Y))
    (l : Red (step (gate (classifier s) K) X) P)
    (r : Red (step (gate (classifier s) K) Y) Q) (h : Match P Q) :
    Less (call (gate (classifier s) K) ·ₗ box a b) (call (gate (classifier s) K) ·ₗ box c d) P := by
  obtain ⟨_,_,i,j,w,m⟩ := boxLess l r h
  obtain ⟨_,_,p,q,z,n⟩ := gateLess clean i j w
  obtain ⟨_,_,u,v,t,e⟩ := firstSlot p q z (fun b => noCallLam (f.trans b))
    (fun b => noCallLam (g.trans b))
  exact ⟨_,_,f.trans u,g.trans v,t,by omega⟩

/-- The last-return argument handles mixed cases directly on the
    penultimate state. It need not be a literal data row. -/
theorem rowDescent (clean : Clean s) {P Q : Closed}
    (l : Red (call (gate (classifier s) K) ·ₗ row (classifier s) K u v) P)
    (r : Red (call (gate (classifier s) K) ·ₗ row (classifier s) K x y) Q)
    (h : Match P Q) : Meet (row (classifier s) K u v) (row (classifier s) K x y) := by
  have e : Clear P := clearNoLam (fun _ g => noCallLam (l.trans g))
  obtain ⟨_,_,rfl,i⟩ := last l
  obtain ⟨_,_,rfl,j⟩ := last r
  have t := (parts h e).2
  rcases i with i | ⟨_,f,_,i⟩ <;> rcases j with j | ⟨_,g,_,j⟩
  · exact ⟨_,_,i,j,t⟩
  · exact (mismatch clean _ _ _ _ ⟨_,_,j,i,t.symm⟩).elim
  · exact (mismatch clean _ _ _ _ ⟨_,_,i,j,t⟩).elim
  · obtain ⟨_,_,p,q,z,m⟩ := back clean f g i j t
    exact rowDescent clean p q z
termination_by nodes P
decreasing_by subst_vars; rw [nodes]; omega

theorem dataMeet (clean : Clean s)
    (h : Meet (datum (classifier s) K u v) (datum (classifier s) K x y)) :
    Meet (row (classifier s) K u v) (row (classifier s) K x y) := by
  obtain ⟨_,_,l,r,t⟩ := h
  obtain ⟨_,_,i,j,g,_⟩ := firstSlot l r t noCallLam noCallLam
  exact rowDescent clean i j g

theorem outsideTest (s : Stages.Data) (K u v : Closed) :
    ¬ Beta (datum (classifier s) K u v) (enc ident ident) := by
  intro e
  obtain ⟨_,l,r⟩ := churchRosser.mp (Slots.recover e).1
  have t : Rigid ident := Factor.normalRigid (by rfl)
  cases t.eq r
  exact noCallLam l

end FrontierResearch.PairedReturn.Descent
