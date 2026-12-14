import FrontierResearch.OpenProbe.Sequence
import FrontierResearch.Spectrum

/-! If the right factor erases, all fixed functions are constant and
    their values are exactly the original fixed points of the left factor. -/
namespace FrontierResearch.OpenProbe.Boundary
open T Factor BohmSeed Bohm Cancel Action
open Injective (it)
open Spectrum (fixedCongr)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {F R H X W : Closed}

theorem someEmpty : (some : Empty → Option Empty) = Empty.elim := by
  funext x; cases x

theorem asConstant (p : Fixed (action F R) H)
    (h : Beta (closedIn H ·ₗ var ()) (closedIn W)) : Beta H (const W) := by
  apply (p.symm.trans (firstClosed _ _ _)).trans
  have w := weaken h (fun _ => (none : Option Empty))
  rw [ren,closedRen,closedRen,ren] at w
  unfold const
  rw [someEmpty]
  apply Beta.lam
  rw [body,someEmpty]
  exact (openAt p (var none) 1).symm.trans w

theorem left (f : Erases F) (R : Closed) : Unique (action F R) := by
  obtain ⟨n,W,c⟩ := f
  have a {U : Closed} (p : Fixed (action F R) U) : Beta U (const W) :=
    asConstant p ((openAt p (var ()) n).trans (eraseAt c _))
  exact ⟨_,pointFixed _,fun _ p => (a p).trans (a (pointFixed _)).symm⟩

theorem right (r : Erases R) (p : Fixed (action F R) H) :
    ∃ W : Closed, Beta H (const W) := by
  obtain ⟨n,V,c⟩ := r
  refine ⟨it F n (H ·ₗ V),asConstant p ?_⟩
  rw [liftIt]
  exact (openAt p (var ()) n).trans (itArg _ _ (.app .refl c))

theorem actConstant (F R X : Closed) :
    Beta (action F R ·ₗ const X) (const (F ·ₗ X)) := by
  apply (firstClosed _ _ _).trans
  unfold body const
  rw [someEmpty]
  apply Beta.lam
  apply Beta.app .refl
  change Beta (closedIn (lam (ren Empty.elim X)) ·ₗ _) (closedIn X)
  rw [closedIn,ren]
  change Beta (lam (ren (Option.map Empty.elim) (closedIn X)) ·ₗ _) _
  rw [closedRen]
  have c := constApply (closedIn X : T (Option Empty))
    (closedIn R ·ₗ var none)
  rw [const,closedRen] at c
  exact c

theorem reflect {X Y : Closed} (h : Beta (const X) (const Y)) : Beta X Y :=
  (constApply X ident).symm.trans ((Beta.app h .refl).trans (constApply Y ident))

theorem constantIff (F R X : Closed) :
    Fixed (action F R) (const X) ↔ Fixed F X :=
  ⟨fun e => reflect ((actConstant _ _ _).symm.trans e),
   fun e => (actConstant _ _ _).trans (constCongr e)⟩

def value (H : Closed) := H ·ₗ ident

theorem back (r : Erases R) (p : Fixed (action F R) H) :
    Fixed F (value H) ∧ Beta (const (value H)) H := by
  obtain ⟨W,b⟩ := right r p
  have q := (fixedCongr .refl b).mp p
  have a : Beta (value H) W := (Beta.app b .refl).trans (constApply W ident)
  exact ⟨(fixedCongr .refl a).mpr ((constantIff F R W).mp q),
    (constCongr a).trans b.symm⟩

def sameCount (F : Closed) (r : Erases R) :
    Iso (Classes F) (Classes (action F R)) where
  toFun := classMap const (fun p => (constantIff _ _ _).mpr p) constCongr
  fromFun := classMap value (fun p => (back r p).1) (fun h => .app h .refl)
  left := by
    intro x
    obtain ⟨⟨v,p⟩,rfl⟩ := Quotient.exists_rep x
    exact Quotient.sound (constApply v ident)
  right := by
    intro x
    obtain ⟨⟨v,p⟩,rfl⟩ := Quotient.exists_rep x
    exact Quotient.sound (back r p).2

end FrontierResearch.OpenProbe.Boundary
