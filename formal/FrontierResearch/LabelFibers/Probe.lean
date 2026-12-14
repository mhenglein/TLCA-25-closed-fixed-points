import FrontierResearch.LabelFibers.Escapes
import FrontierResearch.TheoryReturn.Search

/-! The schedule reads labels at every zero with two selector arguments. Markers only need normality. -/
namespace FrontierResearch.LabelFibers.Probe
open Fiber
open SuffixReturn.Rules (Pair)
open T Factor Slots RawChange.Ground Move Catalog
open TheoryReturn TheoryReturn.Edge TheoryReturn.Path Erase
open OpenLabels.Wait (Zero)
open ZeroReturn.Probes (probe zeroArgs)
open Injective (fst snd)

variable {g : Frame} {X Y W u v : Closed} {c : Stages.Data} {f : Rule} {p : Pair}
def frame (W u v : Closed) : Frame := ⟨fst W,snd W,u,v⟩

theorem split (z : Zero W) (u v : Closed) : Split (frame W u v) := by
  intro e
  obtain ⟨_,_,_,l,r,t⟩ := extension e
  obtain ⟨_,_,rfl,_,a⟩ := OpenLabels.Wait.finalArg z l
  obtain ⟨_,_,rfl,_,b⟩ := OpenLabels.Wait.finalArg z r
  have na : normal (Factor.K : Closed) = true := rfl
  have nb : normal (const I : Closed) = true := rfl
  cases Rigid.eq (normalRigid na) a
  cases Rigid.eq (normalRigid nb) b
  have d : PairedReturn.Read.Clear _ := PairedReturn.Read.clearNoLam
    (fun _ k => (zeroArgs z).1 _ (l.trans k))
  have h := Read.same (Read.parts t d).2 na
  cases h

theorem zeroVsHead {b : T (Option Empty)} (z : Zero X) (l : Red Y (lam b)) :
    ¬ Eqn g Y X := by
  intro t
  obtain ⟨_,m⟩ := extension t
  obtain ⟨_,_,r,u,k⟩ := m.left l.sound
  obtain ⟨_,rfl,_⟩ := Shorten.binder r
  exact Read.noHead k.symm (fun _ e => z _ (u.trans e))

theorem safe {b : T (Option Empty)} (z : Zero W) (u v : Closed) (l : Red Y (lam b)) :
    Away (frame W u v) Y :=
  ⟨zeroVsHead (zeroArgs z).1 l,zeroVsHead (zeroArgs z).2.1 l⟩

theorem guards (s : Tape c f) (z : Zero W) (u v : Closed) : Guard s (frame W u v) := by
  refine ⟨split z _ _,?_,?_⟩
  · intro i
    have h := OpenLabels.Parts.closedHead (s.norm i)
    generalize s.marker i = a at h ⊢
    cases a with
    | lam => exact safe z _ _ .refl
    | app | var => cases h
  · intro p X f
    cases f with
    | label p =>
      unfold Wide.cell LiteralReturn.value LiteralReturn.J
      rw [Stages.outBody]
      exact safe z _ _ .refl
    | extra t =>
      obtain ⟨_,l⟩ := t
      exact safe z _ _ l

def Local (C B X : Closed) :=
  ∀ {p q : Pair}, Proof C B X p q → Fiber (Equations.Extend B X) p q

theorem reads (s : Schedule c) (z : Zero W) (u v : Closed) :
    Local (LiteralReturn.op c 0) (probe W) (enc u v) :=
  fun {_ _} t => Readback.reflection (guards s z u v) t

end FrontierResearch.LabelFibers.Probe
