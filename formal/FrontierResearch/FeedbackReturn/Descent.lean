import FrontierResearch.FeedbackReturn.Copy

/-! Peel a feedback layer off a comparison through a T(I,I) mark.
    This works for any J, including choices without a clock. -/
namespace FrontierResearch.FeedbackReturn.Descent
open T Factor Slots Projection SwapLabels Orbit Range Copy
local infixl:70 " ·ₗ " => T.app

open Recurrence PairedReturn.Marks PairedReturn.Read PairedReturn.Obstruction
open Injective (box)
variable {J C U X Y A B : Closed} {a b c d : Closed}

theorem noCall {v : T (Option Empty)} (r : Red (call J ·ₗ X) (lam v)) : False := by
  obtain ⟨_,_,f,_⟩ := last r
  cases f

theorem noPairId (a b : Closed) : ¬ Red (box a b) ident :=
  fun e => TwoClasses.Data.pairNotWitness _ _ 0 e.sound

theorem noCross (z : Zeros C) (a b J X : Closed) :
    ¬ Meet (out C a b) (step J X) := by
  rintro ⟨_,_,l,r,g⟩
  obtain ⟨_,_,u,v,t,_⟩ := PairedReturn.Descent.firstSlot l r g (z a b _) (noPairId _ _)
  obtain ⟨_,_,rfl,_,_⟩ := boxRed v
  cases t with
  | abs => exact z a b _ u
  | mark i => exact clearNoLam (fun _ e => z a b _ (u.trans e)) i

theorem descend {A B : Closed} (z : Zeros C)
    (l : Red (call J ·ₗ out C a b) A) (r : Red (call J ·ₗ out C c d) B)
    (g : Match A B) : Meet (out C a b) (out C c d) := by
  have e : Clear A := clearNoLam (fun _ t => noCall (l.trans t))
  obtain ⟨_,_,rfl,i,f⟩ := last l
  obtain ⟨_,_,rfl,j,h⟩ := last r
  have t := (parts g e).2
  cases i <;> cases j
  · exact ⟨_,_,f,h,t⟩
  · exact (noCross z _ _ _ _ ⟨_,_,f,h,t⟩).elim
  · exact (noCross z _ _ _ _ ⟨_,_,h,f,t.symm⟩).elim
  · rename_i i j
    obtain ⟨_,_,u,v,w,m⟩ := PairedReturn.Descent.firstSlot f h t (noPairId _ _) (noPairId _ _)
    obtain ⟨_,_,p,q,k,o⟩ := boxLess u v w
    exact descend z ((advances _ _ i).trans p) ((advances _ _ j).trans q) k
termination_by nodes A
decreasing_by subst_vars; rw [nodes]; omega

theorem oldData (z : Zeros C)
    (e : Meet (label (copy J C) a b) (label (copy J C) c d)) :
    Meet (out C a b) (out C c d) := by
  obtain ⟨_,_,l,r,g⟩ := (boxMeet (e.change (applyCopy _ _ _ _) (applyCopy _ _ _ _))).1
  exact descend z l r g

theorem oldRange (z : Zeros C)
    (e : Meet (out (copy J C) a b) (out (copy J C) c d)) :
    Meet (out C a b) (out C c d) := by
  obtain ⟨_,_,l,r,g⟩ := e.change (outCopy _ _ _ _) (outCopy _ _ _ _)
  obtain ⟨_,_,u,v,t,_⟩ := PairedReturn.Descent.firstSlot l r g (noPairId _ _) (noPairId _ _)
  exact oldData (J := J) z ((show Meet (labelAt J (out C a b)) (labelAt J (out C c d))
    from ⟨_,_,u,v,t⟩).change (applyCopy _ _ _ _).symm (applyCopy _ _ _ _).symm)

def Barrier (C : Closed) :=
  ∀ c d, ¬ ∀ a b, Meet (out C a b) (out C c d)

theorem noFirst (z : Zeros C) (m : Barrier C)
    (p : ∃ c d, Beta (U ·ₗ PairedReturn.Obstruction.test) (label (copy J C) c d))
    (f : ∀ a b, Beta (U ·ₗ out (copy J C) a b) (label (copy J C) a b)) : False := by
  obtain ⟨c,d,e⟩ := p
  exact m c d (fun a b => oldData z ((inputs U _ _).change (f a b) e))

theorem noLaws (z : Zeros C) (m : Barrier C) (J U V : Closed) :
    ¬ Laws (copy J C) U V := by
  rintro ⟨p,f⟩
  obtain ⟨c,d,e,_⟩ := p PairedReturn.Obstruction.test
  exact noFirst z m ⟨c,d,e⟩ f

theorem noHit (z : Zeros C) (m : Barrier C) (J R : Closed)
    (f : ∀ a b, Fixed R (out (copy J C) a b)) :
    ¬ InRange (copy J C) (R ·ₗ PairedReturn.Obstruction.test) := by
  intro p
  obtain ⟨c,d,e⟩ := rangeIff.mp p
  exact m c d (fun a b => oldRange z ((inputs R _ _).change (f a b) e))

end FrontierResearch.FeedbackReturn.Descent
