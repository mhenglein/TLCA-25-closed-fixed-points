import FrontierResearch.TheoryReturn.Consequences

/-! Check the unrestricted count for the second A076 list.
    Adapt the first-edge proof from SuffixReturn.Controls. An arbitrary
    second cell now needs a separate argument in the pending case. -/
namespace FrontierResearch.TheoryReturn.Count
open T Stages Recurrence Slots SwapLabels Projection LiteralReturn SuffixReturn.Rules
open SuffixReturn.First (Schedule front)
open Injective (box)
open PairedReturn.Read (boxRed)
open TwoClasses.Return (encSmaller)
variable {c : Data} {i j : Nat} {X Y R u v : Closed}

theorem listedJoin (s : Schedule c) (pos : 0 < i ∧ i ≤ 2) {Z : Closed} (m : s.dom Z)
    (d : Shorten.Smaller (box X (witness i)) Z R) :
    ∃ p b, Shorten.Smaller X (front c p b) R := by
  obtain ⟨_,l,r,t⟩ := d
  rcases s.stops m r with ⟨_,_,_,_,e,_⟩ | h
  · obtain ⟨_,_,f,_⟩ := boxRed l
    cases e.symm.trans f
  cases h with
  | rawTag a =>
    have e := (joinBox l a).1
    omega
  | aTag a => exact ⟨_,_,weaken (joinBox l a).2 t⟩
  | bTag a => exact ⟨_,_,weaken (joinBox l a).2 t⟩

theorem readTag (s : Schedule c) (pos : 0 < i ∧ i ≤ 2)
    (ne : box X (witness i) ≠ box Y (witness j))
    (l : Red (J c (box X (witness i))) R) (r : Red (J c (box Y (witness j))) R) :
    (i = j ∧ Shorten.Smaller X Y R) ∨ ∃ p b, Shorten.Smaller X (front c p b) R := by
  obtain ⟨_,a,b,d⟩ := leave (Links.extract l r) ne
  cases a with
  | start => exact (b rfl).elim
  | stop =>
    obtain ⟨_,g,h,t⟩ := d
    obtain ⟨e,w⟩ := joinBox g h
    exact .inl ⟨e,weaken w t⟩
  | first k => exact .inr (listedJoin s pos (s.first k) d)
  | second k => exact .inr (listedJoin s pos (s.second k) d)

theorem noFront (s : Schedule c) {p : Pair} {b R : Closed}
    (l : Red (escape c i) R) (r : Red (front c p b) R) : False := by
  have eq := (fixedEscape c i).symm.trans (candidateApply c (escape c i))
  rcases stopsEscape l with ⟨_,rfl⟩ | a
  · have k := (recover (eq.symm.trans (l.sound.trans r.sound.symm))).2
    obtain ⟨_,_,_,j,g⟩ := (Shape.raw _ _).follow r
    have n : Red b (witness i) := by cases g <;> exact j
    obtain ⟨_,f,t⟩ := churchRosser.mp (k.trans n.sound)
    cases Rigid.eq (Factor.normalRigid (BohmSeed.tagNormal _)) t
    exact noWitness f
  obtain ⟨_,d,q,t⟩ := encSmaller a r
  have h : box (escape c i) (witness 2) ≠ box (box p.1 p.2) (witness 0) :=
    fun e => SwapLabels.witnessNe (i := 2) (j := 0) (by decide)
      (by rw [(separateBox e).2]; exact .refl)
  rcases readTag s (by decide) h d q with ⟨e,_⟩ | ⟨_,_,_,f,g,k⟩
  · cases e
  · exact noFront s f g
termination_by nodes R
decreasing_by omega

theorem outside (s : Schedule c) (i : Nat) : ¬ InRange (op c 0) (escape c i) := by
  intro d
  obtain ⟨a,b,e⟩ := rangeIff.mp d
  obtain ⟨_,l,r⟩ := churchRosser.mp (e.trans (outs c a b))
  exact noFront s (p := (a,b)) l r

theorem distinctEscapes (s : Schedule c) {R : Closed} (ne : i ≠ j)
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
  rcases readTag s (by decide) h p q with ⟨_,_,u,v,k⟩ | ⟨_,_,_,u,v,_⟩
  · exact distinctEscapes s ne u v
  · exact noFront s u v
termination_by nodes R
decreasing_by omega

theorem infiniteOutside (s : Schedule c) :
    (∀ i, ¬ InRange (op c 0) (escape c i)) ∧ Infinite (candidate c) := by
  refine ⟨outside s,escape c,fixedEscape c,?_⟩
  intro i j h
  obtain ⟨_,l,r⟩ := churchRosser.mp h
  exact Classical.byContradiction fun e => distinctEscapes s e l r

theorem wideCount (s : Schedule c) (g : Covers c) :
    Exactly (fun X => InRange (op c 0) X ∧ Fixed (candidate c) X) 2 ∧
      (∀ i, ¬ InRange (op c 0) (escape c i)) ∧ Infinite (candidate c) := by
  obtain ⟨m,d,k⟩ := restricted (SuffixReturn.First.kernel s g)
  refine ⟨⟨m,d,fun X => Iff.trans ?_ (k X)⟩,infiniteOutside s⟩
  exact ⟨fun ⟨r,p⟩ => ⟨r,(onData g r).symm.trans p⟩,fun ⟨r,p⟩ => ⟨r,(onData g r).trans p⟩⟩

end FrontierResearch.TheoryReturn.Count
