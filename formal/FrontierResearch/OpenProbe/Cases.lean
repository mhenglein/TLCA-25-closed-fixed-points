import FrontierResearch.OpenProbe.Boundary

/-! Classification by open erasure and checks of its hypotheses. -/
namespace FrontierResearch.OpenProbe.Cases
open T Factor BohmSeed Bohm Cancel Action Boundary
open Injective (it OneToOne)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {F R X Y : Closed}

/-- The right-erasing case retains the full count of F. -/
theorem classify (F R : Closed) :
    (Erases R ∧ Nonempty (Iso (Classes F) (Classes (action F R)))) ∨
    (¬ Erases R ∧ Erases F ∧ Unique (action F R)) ∨
    (¬ Erases R ∧ ¬ Erases F ∧ Infinite (action F R)) := by
  by_cases r : Erases R
  · exact .inl ⟨r,⟨sameCount F r⟩⟩
  by_cases f : Erases F
  · exact .inr (.inl ⟨r,f,left f R⟩)
  · exact .inr (.inr ⟨r,f,Sequence.infinite f r⟩)

theorem constant (X : Closed) : Erases (const X) := by
  refine ⟨1,X,?_⟩
  change Beta (closedIn (const X) ·ₗ var ()) _
  rw [closedIn,const,ren,renRen]
  have h := constApply (closedIn X) (var ())
  rw [const,closedRen,closedIn] at h
  rw [show (fun x : Empty => Option.map (Empty.elim : Empty → Unit) (some x)) =
      Empty.elim by funext x; cases x]
  exact h

theorem closedPower (e : Erases F) : ∃ W, Tail.constantAt F W := by
  obtain ⟨k,W,h⟩ := e
  refine ⟨W,k,?_⟩
  intro X
  have q := eraseAt h X
  rw [closedSelf,closedSelf] at q
  exact q

theorem two (a : Fixed F X) (b : Fixed F Y) (d : ¬ Beta X Y) : ¬ Erases F := by
  intro e
  obtain ⟨_,k,h⟩ := closedPower e
  exact d ((Tail.fixedIter a k).symm.trans ((h X).trans ((h Y).symm.trans (Tail.fixedIter b k))))

theorem identity : ¬ Erases ident := by
  intro f
  obtain ⟨Z,h⟩ := closedPower f
  exact Tail.identityNotConstant Z h

theorem injective (g : OneToOne F) : ¬ Erases F := by
  intro f
  obtain ⟨_,k,h⟩ := closedPower f
  have c (j : Nat) (e : Beta (it F j (witness 0)) (it F j (witness 1))) : False := by
    induction j with
    | zero => cases witnessDistinct 0 1 e
    | succ _ ih => exact ih (g _ _ e)
  exact c k ((h _).trans (h _).symm)

theorem controls (X : Closed) :
    Infinite (action ident ident) ∧ Unique (action (const X) ident) ∧
    Nonempty (Iso (Classes ident) (Classes (action ident (const X)))) :=
  ⟨Sequence.infinite identity identity,left (constant X) _,⟨sameCount _ (constant X)⟩⟩

/-- A control using C010. The partition hypothesis here is explicit. -/
theorem singletonLift {C : Closed} (r : Injective.Realizes C) (W : Closed) :
    let J := Injective.lift C (const W)
    Unique J ∧ Infinite (action J J) := by
  let J := Injective.lift C (const W)
  have f : ¬ Erases J := injective (Injective.injective r _)
  refine ⟨⟨point J,pointFixed J,?_⟩,Sequence.infinite f f⟩
  intro X h
  have a := Injective.forth (F := const W) (C := C) (X := X) (n := 0) h
  have b := Injective.forth (F := const W) (C := C) (X := point J) (n := 0) (pointFixed J)
  have l := a.symm.trans (constApply W _)
  have k := b.symm.trans (constApply W _)
  exact Injective.reflects r ⟨0,h⟩ ⟨0,pointFixed J⟩ (l.trans k.symm)

end FrontierResearch.OpenProbe.Cases
