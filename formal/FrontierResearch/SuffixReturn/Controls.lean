import FrontierResearch.SuffixReturn.Conflict

/-! The original proposals of LiteralReturn.Range and LiteralReturn.Escapes
    with additional tags. Only the first two positive tags need inversion. -/
namespace FrontierResearch.SuffixReturn.Controls
open T Stages Recurrence Slots SwapLabels Projection LiteralReturn Rules
open Injective (box)
open PairedReturn.Read (boxRed)
open TwoClasses.Return (encSmaller)
open Table (ListData)
local infixl:70 " ·ₗ " => T.app
variable {c : Data} {f : Family} {i j : Nat} {X Y R u v : Closed}

theorem onImage (s : ListData c f) (g : Covers c) (z : Close c f) (h : Requests c f) :
    Exactly (fun X => InRange (op c 0) X ∧ Fixed (candidate c) X) 2 := by
  obtain ⟨m,d,k⟩ := restricted (Table.exactKernel s z h g)
  refine ⟨m,d,fun X => Iff.trans ?_ (k X)⟩
  exact ⟨fun ⟨r,p⟩ => ⟨r,(onData g r).symm.trans p⟩,fun ⟨r,p⟩ => ⟨r,(onData g r).trans p⟩⟩

theorem listedJoin (s : ListData c f) (pos : 0 < i ∧ i ≤ 2) {k : Address}
    (d : Shorten.Smaller (box X (witness i)) (program c k) R) :
    ∃ u v, Shorten.Smaller X (dataAt c u v) R := by
  obtain ⟨_,l,r,t⟩ := d
  rcases Table.casesRed s (Table.listed s k) r with ⟨_,_,_,e,_⟩ | h
  · obtain ⟨_,_,f,_⟩ := boxRed l
    cases e.symm.trans f
  rcases h with h | ⟨_,b,_,_,_,_,w⟩
  case inr =>
    have := Table.high b
    have := (joinBox l w).1
    omega
  cases h with
  | plain a =>
    have e := (joinBox l a).1
    omega
  | forward a => exact ⟨_,_,weaken (joinBox l a).2 t⟩
  | backward a => exact ⟨_,_,weaken (joinBox l a).2 t⟩

theorem readTag (s : ListData c f) (pos : 0 < i ∧ i ≤ 2)
    (ne : box X (witness i) ≠ box Y (witness j))
    (l : Red (J c (box X (witness i))) R) (r : Red (J c (box Y (witness j))) R) :
    (i = j ∧ Shorten.Smaller X Y R) ∨ ∃ u v, Shorten.Smaller X (dataAt c u v) R := by
  obtain ⟨_,a,b,d⟩ := leave (Links.extract l r) ne
  cases a with
  | start => exact (b rfl).elim
  | stop =>
    obtain ⟨_,g,h,t⟩ := d
    obtain ⟨e,w⟩ := joinBox g h
    exact .inl ⟨e,weaken w t⟩
  | first k => exact .inr (listedJoin s pos (k := (k,false)) d)
  | second k => exact .inr (listedJoin s pos (k := (k,true)) d)

theorem offImage (s : ListData c f) (h : Beta (op c 1 ·ₗ X) (label (op c 0) u v)) :
    InRange (op c 0) X := by
  obtain ⟨_,l,r⟩ := churchRosser.mp ((applyOp c 1 X).symm.trans (h.trans (labels c _ _)))
  have ne : box X (witness 1) ≠ box (box u v) (witness 0) :=
    fun e => witnessNe (i := 1) (j := 0) (by decide) (by rw [(separateBox e).2]; exact .refl)
  rcases readTag s (by decide) ne l r with ⟨e,_⟩ | ⟨a,b,_,p,q,_⟩
  · cases e
  · exact rangeIff.mpr ⟨_,_,p.sound.trans (q.sound.symm.trans (outs c a b).symm)⟩

theorem succeeds (s : ListData c f) (g : Covers c) (X : Closed) :
    (∃ u v, Beta (op c 1 ·ₗ X) (label (op c 0) u v) ∧
      Beta (op c 2 ·ₗ X) (label (op c 0) v u)) ↔ InRange (op c 0) X := by
  constructor
  · rintro ⟨_,_,h,_⟩
    exact offImage s h
  · intro t
    obtain ⟨a,b,e⟩ := rangeIff.mp t
    obtain ⟨h,k⟩ := dataEquations g a b
    exact ⟨a,b,(Beta.app .refl e).trans h,(Beta.app .refl e).trans k⟩

theorem noDatum (s : ListData c f) {u v R : Closed}
    (l : Red (escape c i) R) (r : Red (dataAt c u v) R) : False := by
  rcases stopsEscape l with ⟨_,rfl⟩ | a
  · exact pendingImpossible r
  obtain ⟨_,p,q,t⟩ := encSmaller a r
  have h : box (escape c i) (witness 2) ≠ box (box u v) (witness 0) :=
    fun e => SwapLabels.witnessNe (i := 2) (j := 0) (by decide)
      (by rw [(separateBox e).2]; exact .refl)
  rcases readTag s (by decide) h p q with ⟨e,_⟩ | ⟨_,_,_,f,g,k⟩
  · cases e
  · exact noDatum s f g
termination_by nodes R
decreasing_by omega

theorem outside (s : ListData c f) (i : Nat) : ¬ InRange (op c 0) (escape c i) := by
  intro d
  obtain ⟨a,b,e⟩ := rangeIff.mp d
  obtain ⟨_,l,r⟩ := churchRosser.mp (e.trans (outs c a b))
  exact noDatum s l r

theorem distinctEscapes (s : ListData c f) {R : Closed} (ne : i ≠ j)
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
  · exact noDatum s u v
termination_by nodes R
decreasing_by omega

theorem infiniteOutside (s : ListData c f) :
    (∀ i, ¬ InRange (op c 0) (escape c i)) ∧ Infinite (candidate c) := by
  refine ⟨outside s,escape c,fixedEscape c,?_⟩
  intro i j h
  obtain ⟨_,l,r⟩ := churchRosser.mp h
  exact Classical.byContradiction fun e => distinctEscapes s e l r

end FrontierResearch.SuffixReturn.Controls
