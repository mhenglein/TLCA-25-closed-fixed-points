import FrontierResearch.LabelFibers.Contrasts

/-! Determine the success set of the extended list. Follow the first edge of a smaller comparison, including the two new stops. -/
namespace FrontierResearch.LabelFibers.Escapes
open Factor
open T Slots Projection SwapLabels SuffixReturn.Rules Move Contrasts Catalog
open Stages LiteralReturn SuffixReturn Recurrence
open Injective (box)
open TwoClasses.Return (encSmaller)
open PairedReturn.Read (boxRed)

variable {c : Data} {extra : Rule} {i j : Nat} {X Y R Z B : Closed} {p : Pair}
def Admitted (c : Data) (X : Closed) :=
  ∃ p a b, Front c p a ∧ Beta X (enc a b)

def SmallerFront (c : Data) (X R : Closed) :=
  ∃ p a b, Front c p a ∧ Shorten.Smaller X (enc a b) R

theorem listed (s : Tape c extra) (pos : 0 < i ∧ i ≤ 2) (e : s.dom Z)
    (d : Shorten.Smaller (box X (witness i)) Z R) : SmallerFront c X R := by
  obtain ⟨_,l,r,t⟩ := d
  rcases s.stops e r with ⟨_,_,_,_,h,_⟩ | u
  · obtain ⟨_,_,f,_⟩ := boxRed l
    cases h.symm.trans f
  cases u with
  | rawTag a =>
    have h := (joinBox l a).1
    omega
  | aTag f a => exact ⟨_,_,_,f,LiteralReturn.weaken (joinBox l a).2 t⟩
  | bTag f a => exact ⟨_,_,_,f,LiteralReturn.weaken (joinBox l a).2 t⟩
  | uTag _ a =>
    have h := (joinBox l a).1
    omega
  | vTag _ a =>
    have h := (joinBox l a).1
    omega

theorem firstEdge (s : Tape c extra) (pos : 0 < i ∧ i ≤ 2)
    (ne : box X (witness i) ≠ box Y (witness j))
    (l : Red (LiteralReturn.J c (box X (witness i))) R)
    (r : Red (LiteralReturn.J c (box Y (witness j))) R) :
    (i = j ∧ Shorten.Smaller X Y R) ∨ SmallerFront c X R := by
  obtain ⟨_,a,b,d⟩ := leave (Links.extract l r) ne
  cases a with
  | start => exact (b rfl).elim
  | stop =>
    obtain ⟨_,g,h,t⟩ := d
    obtain ⟨e,w⟩ := joinBox g h
    exact .inl ⟨e,LiteralReturn.weaken w t⟩
  | first k => exact .inr (listed s pos (s.first k) d)
  | second k => exact .inr (listed s pos (s.second k) d)

theorem necessary (s : Tape c extra) (h : NameAt (op c 0) (op c 1) X p) : Admitted c X := by
  obtain ⟨_,l,r⟩ := churchRosser.mp ((applyOp c 1 X).symm.trans (h.trans (LiteralReturn.labels c _ _)))
  have ne : box X (witness 1) ≠ box (box p.1 p.2) (witness 0) :=
    fun e => witnessNe (i := 1) (j := 0) (by decide) (by rw [(separateBox e).2]; exact .refl)
  rcases firstEdge s (by decide) ne l r with ⟨e,_⟩ | ⟨_,_,_,f,_,u,v,_⟩
  · cases e
  · exact ⟨_,_,_,f,u.sound.trans v.sound.symm⟩

theorem values (h : First.Wide c) (e : Extras c) (w : Front c p X) (b : Closed) :
    BothAt (op c 0) (op c 1) (op c 2) (enc X b) p := by
  cases w with
  | label p =>
    have a := encCongr (LiteralReturn.labels c p.1 p.2).symm (Beta.refl (m := b))
    obtain ⟨l,r⟩ := First.visible h p b
    exact ⟨(Beta.app .refl a).trans l,(Beta.app .refl a).trans r⟩
  | extra t => exact extraAnswer e t _

theorem success (s : Tape c extra) (h : First.Wide c) (e : Extras c) (X : Closed) :
    (∃ p, BothAt (op c 0) (op c 1) (op c 2) X p) ↔ Admitted c X := by
  constructor
  · rintro ⟨_,u,_⟩
    exact necessary s u
  · rintro ⟨p,_,_,f,w⟩
    obtain ⟨l,r⟩ := values h e f _
    exact ⟨p,(Beta.app .refl w).trans l,(Beta.app .refl w).trans r⟩

theorem pairZero (e : Two X) (v : Beta (LiteralReturn.J c Y) X) : False := by
  obtain ⟨_,x⟩ := e
  obtain ⟨_,l,r⟩ := churchRosser.mp (v.trans x.sound)
  unfold LiteralReturn.J at l
  rw [outBody] at l
  obtain ⟨_,rfl,j⟩ := Shorten.binder r
  obtain ⟨_,rfl,_⟩ := Shorten.binder j
  obtain ⟨_,z,t⟩ := Shorten.binder l
  cases z
  exact noLam t

theorem noFront (s : Tape c extra) {p : Pair} {X B R : Closed} (f : Front c p X)
    (l : Red (escape c i) R) (r : Red (enc X B) R) : False := by
  rcases stopsEscape l with ⟨_,rfl⟩ | a
  · obtain ⟨_,_,_,z,y⟩ := (Shape.raw _ _).follow r
    have m : Beta B (witness i) := by cases y <;> exact z.sound
    have u := (fixedEscape c i).symm.trans (candidateApply c _)
    have k := (recover (r.sound.trans (l.sound.symm.trans u))).2
    obtain ⟨_,d,t⟩ := churchRosser.mp (k.symm.trans m)
    cases Rigid.eq (normalRigid (BohmSeed.tagNormal i)) t
    exact noWitness d
  obtain ⟨_,pr,q,t⟩ := encSmaller a r
  cases f with
  | extra v => exact pairZero v (pr.sound.trans q.sound.symm)
  | label =>
    have ne : box (escape c i) (witness 2) ≠ box (box p.1 p.2) (witness 0) :=
      fun e => witnessNe (i := 2) (j := 0) (by decide)
        (by rw [(separateBox e).2]; exact .refl)
    rcases firstEdge s (by decide) ne pr q with ⟨e,_⟩ | ⟨_,_,_,k,_,y,d,w⟩
    · cases e
    · exact noFront s k y d
termination_by nodes R
decreasing_by omega

theorem misses (s : Tape c extra) (i : Nat) : ¬ Admitted c (escape c i) := by
  rintro ⟨_,_,_,h,w⟩
  obtain ⟨_,l,r⟩ := churchRosser.mp w
  exact noFront s h l r

theorem distinct (s : Tape c extra) {R : Closed} (ne : i ≠ j)
    (l : Red (escape c i) R) (r : Red (escape c j) R) : False := by
  rcases stopsEscape l with ⟨_,e⟩ | a <;> rcases stopsEscape r with ⟨_,f⟩ | b
  · exact ne (witnessDistinct _ _ (by rw [(app.inj (e.symm.trans f)).2]; exact .refl))
  · cases e
    exact pendingImpossible b
  · cases f
    exact pendingImpossible a
  obtain ⟨_,p,q,t⟩ := encSmaller a b
  have h : box (escape c i) (witness 2) ≠ box (escape c j) (witness 2) := by
    intro e
    have k := (app.inj (separateBox e).1).2
    exact ne (witnessDistinct _ _ (by rw [k]; exact .refl))
  rcases firstEdge s (by decide) h p q with ⟨_,_,u,v,k⟩ | ⟨_,_,_,w,_,u,v,_⟩
  · exact distinct s ne u v
  · exact noFront s w u v
termination_by nodes R
decreasing_by omega

theorem inside (a : InRange (op c 0) X) : Admitted c X := by
  obtain ⟨u,v,t⟩ := rangeIff.mp a
  exact ⟨(u,v),_,_,.label _,t.trans (outs _ _ _)⟩

theorem count (s : Tape c extra) (g : Covers c) (k : Realizes 1 (op c 0))
    (h : First.Wide c) (e : Extras c) :
    Exactly (fun X => Admitted c X ∧ Fixed (candidate c) X) 2 ∧
    (∀ i, ¬ Admitted c (escape c i)) ∧ Infinite (candidate c) := by
  obtain ⟨m,u,v⟩ := restricted k
  refine ⟨⟨m,u,fun X => Iff.trans ?_ (v X)⟩,misses s,escape c,fixedEscape c,?_⟩
  · constructor
    · rintro ⟨a,f⟩
      obtain ⟨p,l,r⟩ := (success s h e X).mpr a
      have t : Beta X (out (op c 0) p.2 p.1) := f.symm.trans ((afterApply _ _).trans
        ((Beta.app .refl (assembleApply _ _ _)).trans ((swap _ _).trans (encCongr r l))))
      have y : InRange (op c 0) X := rangeIff.mpr ⟨_,_,t⟩
      exact ⟨y,(onData g y).symm.trans f⟩
    · rintro ⟨a,f⟩
      exact ⟨inside a,(onData g a).trans f⟩
  · intro i j z
    obtain ⟨_,l,r⟩ := churchRosser.mp z
    exact Classical.byContradiction fun d => distinct s d l r

end FrontierResearch.LabelFibers.Escapes
