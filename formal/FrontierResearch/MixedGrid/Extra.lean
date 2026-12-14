import FrontierResearch.MixedGrid.Count
import FrontierResearch.LabelFibers.ReturnTest

/-! A closed partner operation on the wide list has infinitely many fixed
    classes outside the labels. The proof uses the literal tape hypotheses. -/
namespace FrontierResearch.MixedGrid.Extra
open T Slots Projection SwapLabels Stages LiteralReturn Recurrence SuffixReturn
open LabelFibers LabelFibers.Catalog
open Graph Count
open Injective (box subBox)
open TwoClasses.Return (encSmaller)
local infixl:70 " ·ₗ " => T.app

variable {c : Data} {f : Rule} {i j : Nat} {R : Closed}

def mark (X : Closed) := box (enc X ident) (witness 2)
def bodyOf : T (Option Empty) → Shorten.Template
  | lam b => b
  | _ => var none

def template (c : Data) := bodyOf (sub (fun _ =>
  box (enc (var none) (BohmSeed.tag 0)) (BohmSeed.tag 2)) (lam (body c)))

def partner (c : Data) := Shorten.fn (template c)
def pointAtIndex (c : Data) (i : Nat) := Shorten.state (template c) i

theorem term (c : Data) (X : Closed) :
    Shorten.out (template c) X = J c (mark X) := by
  unfold Shorten.out template
  change sub (plug X) (sub (fun _ => box (enc (var none) (BohmSeed.tag 0))
    (BohmSeed.tag 2)) (lam (body c))) = J c (mark X)
  unfold J Shorten.out
  rw [subSub]
  congr 1
  funext t
  cases t with
  | some x => nomatch x
  | none => rw [subBox,encSub,BohmSeed.tagSub,BohmSeed.tagSub]; rfl

theorem eval (c : Data) (X : Closed) :
    Beta (partner c ·ₗ X) (J c (mark X)) := by
  rw [← term]
  exact .root

theorem works (w : First.Wide c) : Partner (op c 0) (partner c) := by
  intro a b
  exact (eval _ _).trans ((applyOp _ _ _).symm.trans (First.visible w (a,b) ident).2)

theorem fixed (c : Data) (i : Nat) : Fixed (partner c) (pointAtIndex c i) :=
  Shorten.fixed _ _

theorem stages (l : Red (pointAtIndex c i) R) :
    (∃ g, R = g ·ₗ witness i) ∨ Red (J c (mark (pointAtIndex c i))) R := by
  rw [← term]
  exact Shorten.casesState l

theorem notApplication {x y u : Closed} (l : Red (J c x) (y ·ₗ u)) : False := by
  unfold J at l
  rw [outBody] at l
  obtain ⟨_,e,_⟩ := Shorten.binder l
  cases e

theorem noFront (s : Tape c f) {p : Rules.Pair} {X R : Closed} (t : Front c p X)
    (l : Red (pointAtIndex c i) R) (r : Red X R) : False := by
  cases t with
  | extra v =>
    exact Escapes.pairZero v ((eval c _).symm.trans
      ((fixed c i).trans (l.sound.trans r.sound.symm)))
  | label p =>
    rcases stages l with ⟨_,rfl⟩ | a
    · exact notApplication r
    have ne : mark (pointAtIndex c i) ≠ box (box p.1 p.2) (witness 0) :=
      fun e => witnessNe (i := 2) (j := 0) (by decide)
        (by rw [(separateBox e).2]; exact .refl)
    rcases Escapes.firstEdge s (by decide) ne a r with ⟨e,_⟩ | ⟨_,_,_,v,_,u,w,k⟩
    · cases e
    obtain ⟨_,d,b,j⟩ := encSmaller u w
    exact noFront s v d b
termination_by nodes R
decreasing_by omega

theorem outside (s : Tape c f) (i : Nat) (a b : Closed) :
    ¬ Beta (pointAtIndex c i) (label (op c 0) a b) := by
  intro e
  obtain ⟨_,l,r⟩ := churchRosser.mp (e.trans (LiteralReturn.labels c _ _))
  exact noFront s (.label (a,b)) l r

theorem distinct (s : Tape c f) {R : Closed} (ne : i ≠ j)
    (l : Red (pointAtIndex c i) R) (r : Red (pointAtIndex c j) R) : False := by
  rcases stages l with ⟨_,e⟩ | a <;> rcases stages r with ⟨_,u⟩ | b
  · exact ne (witnessDistinct _ _ (by rw [(app.inj (e.symm.trans u)).2]; exact .refl))
  · cases e; exact notApplication b
  · cases u; exact notApplication a
  have m : mark (pointAtIndex c i) ≠ mark (pointAtIndex c j) := by
    intro e
    have t := (app.inj (app.inj (separateBox e).1).1).2
    exact ne (witnessDistinct _ _ (by rw [(app.inj t).2]; exact .refl))
  rcases Escapes.firstEdge s (by decide) m a b with ⟨_,_,u,v,k⟩ | ⟨_,_,_,w,_,u,v,k⟩
  · obtain ⟨_,d,t,h⟩ := encSmaller u v
    exact distinct s ne d t
  · obtain ⟨_,d,t,h⟩ := encSmaller u v
    exact noFront s w d t
termination_by nodes R
decreasing_by omega

theorem infinite (s : Tape c f) : Infinite (partner c) := by
  refine ⟨pointAtIndex c,fixed c,?_⟩
  intro i j e
  obtain ⟨_,l,r⟩ := churchRosser.mp e
  exact Classical.byContradiction (fun d => distinct s d l r)

end FrontierResearch.MixedGrid.Extra
