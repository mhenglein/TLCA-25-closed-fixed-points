import FrontierResearch.PeriodAmplification.Book

/-! The injection and the coding of fixed points work uniformly in F.
    The second coordinate of every fixed point is the same constant. -/
namespace FrontierResearch.PeriodAmplification.Base
open T Stages Recurrence LiteralReturn Book
open Injective (box subBox boxCongr project fst snd fstBox sndBox it itAdd itCongr Periodic)
open PairedReturn.Read (boxRed)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {α : Type} {X Y Z R P Q F H A B : Closed} {c : Stages.Data} {i j k n : Nat}

open Injective (mapped unfoldLift forth backPeriod cancelPeriodic)
open Factor (Iso classMap)

def run (c : Stages.Data) (F : Closed) := Injective.lift (classifier c) F
def key (c : Stages.Data) := classifier c ·ₗ entry c 0
def put (c : Stages.Data) (X : Closed) := box X (key c)

theorem step (c : Stages.Data) (F X : Closed) :
    Beta (run c F ·ₗ X) (box (F ·ₗ fst X) (classifier c ·ₗ box (run c F) X)) :=
  unfoldLift _ _ _

theorem misses (c : Stages.Data) (F X : Closed) : ¬Beta (run c F ·ₗ X) ident := by
  intro q
  obtain ⟨_,l,r⟩ := churchRosser.mp ((step _ _ _).symm.trans q)
  have t : Rigid ident := rigidLam (rigidSpine (none : Option Empty) 0)
  cases t.eq r
  obtain ⟨_,_,u,_⟩ := boxRed l
  cases u

theorem first (c : Stages.Data) (F X : Closed) :
    Beta (fst (run c F ·ₗ X)) (F ·ₗ fst X) := mapped _ _ _ 1

theorem accepted (c : Stages.Data) (F X : Closed) :
    accept (box (run c F) X) ↔ Periodic (run c F) X ∧ Fixed F (fst X) := by
  rw [Book.pair]
  exact and_congr_right fun _ =>
    ⟨fun h => (first _ _ _).symm.trans h,fun h => (first _ _ _).trans h⟩

variable (b : Roles c)
include b

theorem injective (F : Closed) : Injective.OneToOne (run c F) := by
  intro x y h
  have e := (project ((step _ _ _).symm.trans (h.trans (step _ _ _)))).2
  rcases (kernel b _ _).mp e with a|⟨p,q⟩
  · exact (project a).2
  · exact cancelPeriodic ((accepted _ _ _).mp p).1 ((accepted _ _ _).mp q).1 h

theorem periodic (p : Periodic (run c F) X) (d : Fixed F (fst X)) :
    Beta (run c F ·ₗ X) (put c (fst X)) :=
  (step _ _ _).trans (boxCongr d (member b ((accepted _ _ _).mpr ⟨p,d⟩)))

theorem fixed (p : Periodic (run c F) X) (d : Fixed F (fst X)) : Fixed (run c F) X := by
  have q : Periodic (run c F) (run c F ·ₗ X) := by
    obtain ⟨k,e⟩ := p
    refine ⟨k,?_⟩
    change Beta (it (run c F) (k+1) (it (run c F) 1 X)) _
    rw [← itAdd, Nat.add_comm 1, itAdd]
    exact .app .refl e
  have v := (first c F X).trans d
  have h : Fixed F (fst (run c F ·ₗ X)) := (Spectrum.fixedCongr .refl v).mpr d
  exact cancelPeriodic q p ((periodic b q h).trans
    ((boxCongr v .refl).trans (periodic b p d).symm))

theorem form (p : Fixed (run c F) X) : Beta (put c (fst X)) X :=
  (periodic b ⟨0,p⟩ (forth (n := 0) p)).symm.trans p

theorem putFixed (p : Fixed F X) : Fixed (run c F) (put c X) := by
  let Y := Injective.back (classifier c) F 0 X
  have g : Fixed (run c F) Y := backPeriod (n := 0) _ p
  have e : Beta (put c X) Y :=
    (boxCongr (fstBox _ _).symm .refl).trans (form b g)
  exact (Spectrum.fixedCongr .refl e).mpr g

def fixedIso (F : Closed) : Iso (Classes F) (Classes (run c F)) where
  toFun := classMap (put c) (putFixed b) (fun e => boxCongr e .refl)
  fromFun := classMap fst (fun h => forth (n := 0) h) (fun h => .app h .refl)
  left := by
    intro x
    obtain ⟨⟨z,_⟩,rfl⟩ := Quotient.exists_rep x
    exact Quotient.sound (fstBox z _)
  right := by
    intro x
    obtain ⟨⟨z,h⟩,rfl⟩ := Quotient.exists_rep x
    exact Quotient.sound (form b h)

end FrontierResearch.PeriodAmplification.Base
