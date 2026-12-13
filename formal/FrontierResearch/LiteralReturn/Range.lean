import FrontierResearch.LiteralReturn.Failure

/-! The first actual edge of a certificate leaving a tag is a smaller
    join. A join to a list program must expose a tag of the same kind. -/
namespace FrontierResearch.LiteralReturn
open T Slots Stages Recurrence
open Injective (box)
open Projection SwapLabels
open PairedReturn.Read (boxRed)
variable {c : Stages.Data} {i j : Nat} {X Y U V P Q R u v : Closed}
local infixl:70 " ·ₗ " => T.app

theorem separateBox (h : box X U = box Y V) : X = Y ∧ U = V := by
  have e := app.inj (lam.inj h)
  have a := congrArg (sub (plug ident)) (app.inj e.1).2
  have b := congrArg (sub (plug ident)) e.2
  rw [cancel,cancel] at a b
  exact ⟨a,b⟩

theorem joinBox (l : Red (box X (witness i)) P) (r : Red (box Y (witness j)) P) :
    i = j ∧ Shorten.Smaller X Y P := by
  obtain ⟨e,_,_,a,b,d,n⟩ := tagged (m := false) l r ⟨.refl _,fun _ => rfl⟩
  cases d.2 rfl
  exact ⟨e,_,a,b,n⟩

theorem leave (h : Links.Chain c (box X U) Y (nodes R) (box X U) Y)
    (ne : box X U ≠ Y) :
    ∃ Z, Links.Vertex c (box X U) Y Z ∧ Z ≠ box X U ∧ Shorten.Smaller (box X U) Z R := by
  by_cases e : ∃ Z, Links.Vertex c (box X U) Y Z ∧ Z ≠ box X U ∧ Shorten.Smaller (box X U) Z R
  · exact e
  have stay : ∀ {M N}, Links.Chain c (box X U) Y (nodes R) M N →
      (M = box X U ↔ N = box X U) := by
    intro M N t
    induction t with
    | refl => exact Iff.rfl
    | link => constructor <;> intro eq <;> cases eq
    | join p q l r lt =>
      constructor
      · rintro rfl
        exact Classical.byContradiction fun k => e ⟨_,q,k,_,l,r,lt⟩
      · rintro rfl
        exact Classical.byContradiction fun k => e ⟨_,p,k,_,r,l,lt⟩
    | symm _ ih => exact ih.symm
    | trans _ _ a b => exact a.trans b
  exact (ne ((stay h).mp rfl).symm).elim

theorem weaken {A B : Closed} (l : Shorten.Smaller A B P) (lt : nodes P < nodes R) :
    Shorten.Smaller A B R := by
  obtain ⟨_,a,b,k⟩ := l
  exact ⟨_,a,b,Nat.lt_trans k lt⟩

theorem listedJoin (s : Script c) (pos : 0 < i) {k : Address}
    (d : Shorten.Smaller (box X (witness i)) (program c k) R) :
    ∃ u v, Shorten.Smaller X (dataAt c u v) R := by
  obtain ⟨_,l,r,t⟩ := d
  rcases s.stops k r with ⟨_,_,e,_⟩ | h
  · obtain ⟨_,_,f,_⟩ := boxRed l
    cases e.symm.trans f
  cases h with
  | plain a =>
    have e := (joinBox l a).1
    omega
  | forward a => exact ⟨_,_,weaken (joinBox l a).2 t⟩
  | backward a => exact ⟨_,_,weaken (joinBox l a).2 t⟩

theorem readTag (s : Script c) (pos : 0 < i)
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

theorem offImage (s : Script c) (h : Beta (op c 1 ·ₗ X) (label (op c 0) u v)) :
    InRange (op c 0) X := by
  obtain ⟨_,l,r⟩ := churchRosser.mp ((applyOp c 1 X).symm.trans (h.trans (labels c _ _)))
  have ne : box X (witness 1) ≠ box (box u v) (witness 0) :=
    fun e => witnessNe (i := 1) (j := 0) (by decide) (by rw [(separateBox e).2]; exact .refl)
  rcases readTag s (by decide) ne l r with ⟨e,_⟩ | ⟨a,b,_,p,q,_⟩
  · cases e
  · exact rangeIff.mpr ⟨_,_,p.sound.trans (q.sound.symm.trans (outs c a b).symm)⟩

theorem succeeds (s : Script c) (g : Covers c) (X : Closed) :
    (∃ u v, Beta (op c 1 ·ₗ X) (label (op c 0) u v) ∧
      Beta (op c 2 ·ₗ X) (label (op c 0) v u)) ↔ InRange (op c 0) X := by
  constructor
  · rintro ⟨_,_,h,_⟩
    exact offImage s h
  · intro t
    obtain ⟨a,b,e⟩ := rangeIff.mp t
    obtain ⟨h,k⟩ := dataEquations g a b
    exact ⟨a,b,(Beta.app .refl e).trans h,(Beta.app .refl e).trans k⟩

theorem recovers (s : Script c) (g : Covers c) (h : Beta (op c 1 ·ₗ X) (op c 1 ·ₗ Y)) :
    Beta X Y := by
  by_cases e : box X (witness 1) = box Y (witness 1)
  · rw [(separateBox e).1]
    exact .refl
  obtain ⟨_,l,r⟩ := churchRosser.mp ((applyOp c 1 X).symm.trans (h.trans (applyOp c 1 Y)))
  rcases readTag s (by decide) e l r with ⟨_,_,i,j,_⟩ | ⟨a,b,_,i,j,_⟩
  · exact i.sound.trans j.sound.symm
  have x := i.sound.trans (j.sound.symm.trans (outs c a b).symm)
  have w := (Beta.app .refl x).trans (dataEquations g a b).1
  obtain ⟨p,q,y⟩ := rangeIff.mp (offImage s (h.symm.trans w))
  have t := (Beta.app .refl y).trans (dataEquations g p q).1
  have u := w.symm.trans (h.trans t)
  exact x.trans ((encCongr u (reverse (kernel s g) u)).trans y.symm)

end FrontierResearch.LiteralReturn
