import FrontierResearch.TheoryReturn.Stops

/-! Every label equation in the one-equation extension descends to
    the old walk. The two extensions need never coexist in a path. -/
namespace FrontierResearch.TheoryReturn.Separate
open T Factor Slots Recurrence LiteralReturn Stages SuffixReturn Rules Edge Path Boundary Stops Table

open Conflict (Test score readAt sameAs)
open Descent (Numbers Goes)
open SwapLabels (label Realizes)
variable {ch : Choice} {f : Family} {p q : Pair} {X Y P Q : Closed} {len k : Nat}
variable (g : Test ch.probe f) (o : Pair) (guard : Guard ch f)
variable (early : Earlier ch f len)
include guard early

theorem step (ih : Less ch len f k) (a : ∃ p, Source g.table X p) (b : ∃ q, Source g.table Y q)
    (l : Red X P) (r : Red Y Q) (m : Chain ch.frame len P Q) (lt : nodes P < k) :
    score g o X = score g o Y := by
  obtain ⟨_,x⟩ := a
  obtain ⟨_,y⟩ := b
  apply sameAs g o x y
  apply align guard early g.table g.nums x y l r m
  rintro _ _ ⟨_,_,i,j,w,t⟩
  exact ih ⟨_,_,i,j,w,Nat.lt_trans t lt⟩

noncomputable def weights (g : Test ch.probe f) (o : Pair) (guard : Guard ch f) (early : Earlier ch f len)
    (ih : Less ch len f k) :
    Links.Weights (src ch) where
  limit := k
  ok X := ∃ p, Source g.table X p
  val := score g o
  first i := ⟨_,listed g.table (i,false)⟩
  second i := ⟨_,listed g.table (i,true)⟩
  pair i := (sameAs g o (listed g.table (i,false)) (listed g.table (i,true)) (.rel (g.allowed i))).symm
  agree a b l r := step g o guard early ih a b l r (.refl _ _)

include g in
theorem compare (ih : Less ch len f (nodes P))
    (l : Red (value (src ch) p.1 p.2) P) (r : Red (value (src ch) q.1 q.2) Q)
    (t : Chain ch.frame len P Q) : Goes ch.probe f p q := by
  have ok : Weight.Compatible (ch.frame,len) (weights g p guard early ih) :=
    fun a b l r => step g p guard early ih a b l r
  have a : Source g.table (raw p.1 p.2) p := .inl rfl
  have b : Source g.table (raw q.1 q.2) q := .inl rfl
  have e := Weight.read ok ⟨_,a⟩ ⟨_,b⟩ l r t (Nat.le_refl _)
  change score g p _ = score g p _ at e
  rw [readAt g p a,readAt g p b] at e
  have u : Goes ch.probe f p p := .rel (.inl ⟨.refl,.refl⟩)
  by_cases w : Goes ch.probe f p q
  · exact w
  · simp [Links.mark,u,w] at e

include g in
theorem atLength {p q : Pair} {P Q : Closed}
    (l : Red (CellAt ch p) P) (r : Red (CellAt ch q) Q)
    (t : Chain ch.frame len P Q) : Goes ch.probe f p q := by
  apply compare g guard early _ l r t
  rintro a d ⟨_,_,i,j,w,k⟩
  exact atLength (p := a) (q := d) i j w
termination_by nodes P

omit early
include g

theorem descend {p q : Pair} {P Q : Closed}
    (l : Red (CellAt ch p) P) (r : Red (CellAt ch q) Q)
    (t : Chain ch.frame len P Q) : Goes ch.probe f p q := by
  induction len using Nat.strongRecOn generalizing p q P Q with
  | ind k ih =>
    apply atLength g guard _ l r t
    intro i h a b x y u v m
    exact ih i h u v m

abbrev tag (c : Data) (p : Pair) := label (op c 0) p.1 p.2

theorem induced (h : Added ch (tag (src ch) p) (tag (src ch) q)) : Goes ch.probe f p q := by
  obtain ⟨_,t⟩ := Boundary.trace h
  obtain ⟨_,_,l,r,w⟩ := t.change (labels _ _ _) (labels _ _ _)
  exact descend g guard l r w

omit g guard

variable {c : Data} {a b : Pair}
abbrev Joins (c : Data) (a b p q : Pair) :=
  Equations.Extend (mixed c a b) (datum c q) (tag c p) (tag c q)

/-- Each answer can be argued for in a different extension, using different
    arbitrary contexts. Only the proposed answer p has to be the same. -/
theorem conflict (s : ListData c f) (d : Numbers c) (z : Close c f)
    (h : Requests c f) (v : Covers c) (x : E a.swap a) (y : E b.swap b)
    (l : Joins c a b p a) (r : Joins c a b p b) : E a b := by
  by_cases ne : E a b
  · exact ne
  let t : Test ⟨c,a,b⟩ f :=
    ⟨s,d,exactKernel s z h v,ne,fun i => admittedE z h (s.pair i)⟩
  have u := induced (ch := ⟨⟨c,a,b⟩,a,.inl rfl⟩) (p := p) (q := a) t
    ⟨fun w => ne (walkE z w),.rel x⟩ l
  have w := induced (ch := ⟨⟨c,a,b⟩,b,.inr rfl⟩) (p := p) (q := b) t
    ⟨fun w => ne (walkE z w),.rel y⟩ r
  exact walkE z (u.symm.trans w)

end FrontierResearch.TheoryReturn.Separate
