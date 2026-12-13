import FrontierResearch.SuffixReturn.Tail

/-! A different list defeats the mixed test. Only the first slot
    is constrained, so the comparisons must read it in both rows. -/
namespace FrontierResearch.SuffixReturn.First
open T Factor Stages Slots LiteralReturn Recurrence SwapLabels Projection Rules
open PairedReturn.Marks PairedReturn.Read
open Injective (box project)
open TwoClasses.Return (shapeSize)
local infixl:70 " ·ₗ " => T.app
variable {c : Data} {m : Bool} {i j n : Nat} {p q : Pair} {X Y P Q M N u v x y : Closed}

def front (c : Data) (p : Pair) (b : Closed) := enc (value c p.1 p.2) b

inductive Stop (c : Data) (p : Pair) (P : Closed) : Prop where
  | rawTag : Red (raw p.1 p.2) P → Stop c p P
  | aTag {B : Closed} : Red (box (front c p B) (witness 1)) P → Stop c p P
  | bTag {B : Closed} : Red (box (front c p.swap B) (witness 2)) P → Stop c p P

/-- Assign the raw pair of a literal source. Other inputs need no assignment law. -/
structure Schedule (c : Data) where
  dom : Closed → Prop
  pair : Closed → Pair
  data : ∀ u v, dom (raw u v)
  atData : ∀ u v, pair (raw u v) = (u,v)
  first : ∀ k, dom (entry c k)
  second : ∀ k, dom (twice c k)
  link : ∀ k, E (pair (entry c k)) (pair (twice c k))
  marker : Address → Closed
  norm : ∀ a, normal (marker a) = true
  apart : ∀ a, marker a ≠ ident
  unique : ∀ {a b}, marker a = marker b → a = b
  stops : ∀ {X P}, dom X → Red X P →
    (∃ i g t, X = program c i ∧ P = g ·ₗ t ∧ Beta t (marker i)) ∨ Stop c (pair X) P

def Wide (c : Data) :=
  ∀ (p : Pair) (b : Closed), Link c (box (front c p b) (witness 1)) (raw p.1 p.2) ∧
    Link c (box (front c p b) (witness 2)) (raw p.2 p.1)

theorem visible (h : Wide c) (p : Pair) (b : Closed) :
    Beta (op c 1 ·ₗ enc (label (op c 0) p.1 p.2) b) (label (op c 0) p.1 p.2) ∧
    Beta (op c 2 ·ₗ enc (label (op c 0) p.1 p.2) b) (label (op c 0) p.2 p.1) := by
  have e := encCongr (labels c p.1 p.2) (Beta.refl (m := b))
  exact ⟨(Beta.app .refl e).trans ((applyOp c 1 _).trans
    ((linked (h p b).1).trans (labels _ _ _).symm)),
    (Beta.app .refl e).trans ((applyOp c 2 _).trans
    ((linked (h p b).2).trans (labels _ _ _).symm))⟩

theorem readFirst (d : Below m (front c p X) (front c q Y) n) :
    Below m (value c p.1 p.2) (value c q.1 q.2) n := by
  obtain ⟨_,_,l,r,⟨i,j⟩,lt⟩ := d
  obtain ⟨_,_,a,_,s⟩ := (Shape.raw _ _).follow l
  obtain ⟨_,_,g,_,t⟩ := (Shape.raw _ _).follow r
  rcases aligned s t i with w | ⟨rfl,_⟩ | ⟨rfl,_⟩
  · exact ⟨_,_,a,g,⟨w.1,fun e => (s.det t (j e)).1⟩,Nat.lt_trans (shapeSize s).1 lt⟩
  · exact (valueNotI _ _ _ a).elim
  · exact (valueNotI _ _ _ g).elim

def flip (g : Score m) : Score m where
  f u v := g.f v u
  respects h := g.respects (pairRelReverse h)
  reads l r e := g.reads r l (fun h => (e h).symm)

theorem exposed (g : Score m) (l : Stop c p P) (r : Stop c q Q) (t : Test m P Q)
    (ih : ∀ v : Score m, Smaller c v (nodes P)) : g.f p.1 p.2 = g.f q.1 q.2 := by
  cases l <;> rename_i a <;> cases r <;> rename_i b <;> obtain ⟨e,d⟩ := tagged a b t <;> try contradiction
  · obtain ⟨_,_,l,r,⟨i,j⟩,_⟩ := d
    obtain ⟨u,v⟩ := boxMeet ⟨_,_,l,r,i⟩
    apply g.reads u v
    intro e
    cases j e
    exact project (l.sound.trans r.sound.symm)
  · exact ih g (readFirst (p := p) (q := q) d)
  · exact ih (flip g) (readFirst (p := p.swap) (q := q.swap) d)

theorem clear (e : Stop c p P) {a b : Closed} (t : Match P (a ·ₗ b)) : False := by
  have k : ∃ u v, P = box u v := by
    cases e <;> rename_i l <;> obtain ⟨_,_,h,_⟩ := boxRed l <;> exact ⟨_,_,h⟩
  obtain ⟨_,_,rfl⟩ := k
  cases t with | mark g => exact boxClear _ _ g

variable (s : Schedule c)

theorem pending {a b : Address} {w z : Closed} (l : Beta u (s.marker a)) (r : Beta v (s.marker b))
    (h : Match (w ·ₗ u) (z ·ₗ v)) : a = b := by
  cases h with
  | ap _ g =>
    obtain ⟨_,_,i,j,t⟩ := (show Meet u v from ⟨_,_,.refl,.refl,g⟩).change l r
    cases Rigid.eq (normalRigid (s.norm _)) i
    cases Rigid.eq (normalRigid (s.norm _)) j
    exact s.unique (same t (s.norm _))
  | mark g h t =>
    rcases t with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · cases g <;> exact (s.apart a (rigidBeta (normalRigid (s.norm _)) (normalRigid (by rfl)) l.symm)).elim
    · cases h <;> exact (s.apart b (rigidBeta (normalRigid (s.norm _)) (normalRigid (by rfl)) r.symm)).elim

def wt (s : Schedule c) (g : Score m) (X : Closed) := g.f (s.pair X).1 (s.pair X).2

theorem step (g : Score m) (ih : ∀ v : Score m, Smaller c v n)
    (a : s.dom X) (b : s.dom Y) (l : Red X P) (r : Red Y Q)
    (t : Test m P Q) (lt : nodes P < n) : wt s g X = wt s g Y := by
  rcases s.stops a l with ⟨_,_,_,rfl,rfl,x⟩ | x <;>
    rcases s.stops b r with ⟨_,_,_,rfl,rfl,y⟩ | y
  · cases pending s x y t.1
    rfl
  · exact (clear y t.1.symm).elim
  · exact (clear x t.1).elim
  · apply exposed g x y t
    rintro w _ _ _ _ ⟨_,_,i,j,h,k⟩
    exact ih w ⟨_,_,i,j,h,Nat.lt_trans k lt⟩

def weights (s : Schedule c) (g : Score m) (ih : ∀ v : Score m, Smaller c v n) :
    Links.Weights c where
  limit := n
  ok := s.dom
  val := wt s g
  first := s.first
  second := s.second
  pair k := (g.respects (s.link k)).symm
  agree a b l r := step s g ih a b l r ⟨.refl _,fun _ => rfl⟩

include s in
theorem compare {P Q u v x y : Closed} (l : Red (value c u v) P) (r : Red (value c x y) Q)
    (h : Test m P Q) (g : Score m) : g.f u v = g.f x y := by
  have ih : ∀ w : Score m, Smaller c w (nodes P) := by
    rintro t a b d e ⟨_,_,i,j,k,lt⟩
    exact compare i j k t
  have p := s.data u v
  have q := s.data x y
  suffices wt s g (raw u v) = wt s g (raw x y) by
    rwa [wt,wt,s.atData,s.atData] at this
  cases m with
  | false =>
    cases h.2 rfl
    exact Links.read (f := weights s g ih) p q l r (Nat.le_refl _)
  | true =>
    have k : LiteralReturn.Compare.Compatible (weights s g ih) :=
      fun a b i j d => step s g ih a b i j ⟨d,by simp⟩
    exact LiteralReturn.Compare.read k p q l r h.1 (Nat.le_refl _)
termination_by nodes P

include s in
theorem kernel (g : Covers c) : Realizes 1 (op c 0) := by
  intro u v x y
  constructor
  · intro e
    obtain ⟨_,l,r⟩ := churchRosser.mp ((labels c _ _).symm.trans (e.trans (labels c _ _)))
    have t := compare s l r (m := false) ⟨.refl _,fun _ => rfl⟩ (countClass u v)
    have h : PairRel 1 u v u v := .inl ⟨.refl,.refl⟩
    by_cases k : PairRel 1 u v x y
    · exact k
    · simp [countClass,Links.mark,h,k] at t
  · exact fun e => (labels _ _ _).trans ((preserves g e).trans (labels _ _ _).symm)

include s in
theorem forced (b : 1 < j)
    (p : Beta (M ·ₗ out (op c 0) (witness 0) (witness j))
      (label (op c 0) (witness 0) (witness j)))
    (q : Beta (M ·ₗ enc ident ident) (label (op c 0) u v)) : Beta (witness j) v := by
  obtain ⟨_,_,l,r,h⟩ := (inputs M (label (op c 0) (witness 0) (witness j))
    (label (op c 0) (witness j) (witness 0))).change
      (p.trans (labels c _ _)) (q.trans (labels c _ _))
  have e := compare s l r (m := true) ⟨h,by simp⟩ (countProbe b)
  have g : PairRel 1 (witness 0) (witness j) (witness 0) (witness j) :=
    .inl ⟨.refl,.refl⟩
  by_cases t : PairRel 1 (witness 0) (witness j) u v
  · exact (LiteralReturn.singleton b t).2
  · simp [countProbe,Links.mark,g,t] at e

include s in
theorem noLaws : ¬ Laws (op c 0) M N := by
  intro h
  obtain ⟨_,_,q,_⟩ := h.1 (enc ident ident)
  exact witnessNe (i := 2) (j := 3) (by decide)
    ((forced s (by decide) (h.2 _ _) q).trans (forced s (by decide) (h.2 _ _) q).symm)

end FrontierResearch.SuffixReturn.First
