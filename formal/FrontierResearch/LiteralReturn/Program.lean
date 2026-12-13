import FrontierResearch.LiteralReturn.Compare
import FrontierResearch.Projection

/-! A list program can stop with its number still last, or expose a tag.
    At the latter stop the recursive labels must be literal sources of
    reductions. Equality after conversion alone would lose the size bound. -/
namespace FrontierResearch.LiteralReturn
open T Factor Stages Recurrence Slots PairedReturn.Marks PairedReturn.Read
open Injective (box subBox project)
open SwapLabels (PairRel)
local infixl:70 " ·ₗ " => T.app
variable {c : Data} {P Q X Y u v x y : Closed}

def raw (u v : Closed) := box (box u v) (witness 0)
def J (c : Data) (X : Closed) := Shorten.out (body c) X
def value (c : Data) (u v : Closed) := J c (raw u v)
def dataAt (c : Data) (u v : Closed) := enc (value c u v) (value c v u)
def op (c : Data) (i : Nat) : Closed :=
  lam (ren some (classifier c) ·ₗ box (var none) (BohmSeed.tag i))

theorem applyOp (c : Data) (i : Nat) (X : Closed) :
    Beta (op c i ·ₗ X) (J c (box X (witness i))) := by
  apply Beta.trans Beta.root
  rw [sub,cancel,subBox,BohmSeed.tagSub]
  exact .root

theorem labels (c : Data) (u v : Closed) :
    Beta (SwapLabels.label (op c 0) u v) (value c u v) := applyOp c 0 _

theorem outs (c : Data) (u v : Closed) :
    Beta (Projection.out (op c 0) u v) (dataAt c u v) :=
  encCongr (labels c u v) (labels c v u)

inductive Exposed (c : Data) (u v P : Closed) : Prop where
  | plain : Red (raw u v) P → Exposed c u v P
  | forward : Red (box (dataAt c u v) (witness 1)) P → Exposed c u v P
  | backward : Red (box (dataAt c v u) (witness 2)) P → Exposed c u v P

theorem Exposed.boxed (e : Exposed c u v P) : ∃ a b, P = box a b := by
  cases e with
  | plain l | forward l | backward l =>
    obtain ⟨a,b,h,_⟩ := boxRed l
    exact ⟨a,b,h⟩

abbrev Address := Nat × Bool
def last (c : Data) (i : Address) :=
  if i.2 then c.d ·ₗ index c i.1 else index c i.1
def program (c : Data) (i : Address) := c.e ·ₗ last c i

structure Script (c : Data) where
  marker : Address → Closed
  norm : ∀ i, normal (marker i) = true
  apart : ∀ i, marker i ≠ ident
  unique : ∀ {i j}, marker i = marker j → i = j
  number : ∀ i, Beta (last c i) (marker i)
  fst : Address → Closed
  snd : Address → Closed
  pair : ∀ k, PairRel 1 (fst (k,false)) (snd (k,false)) (fst (k,true)) (snd (k,true))
  stops : ∀ i {P}, Red (program c i) P →
    (∃ f t, P = f ·ₗ t ∧ Beta t (marker i)) ∨ Exposed c (fst i) (snd i) P

namespace Script
variable (s : Script c) {i j : Address}

theorem sameNumber (h : Meet (s.marker i) (s.marker j)) : i = j := by
  obtain ⟨_,_,l,r,g⟩ := h
  cases Rigid.eq (normalRigid (s.norm i)) l
  cases Rigid.eq (normalRigid (s.norm j)) r
  exact s.unique (same g (s.norm i))

theorem noAnchor {f t : Closed} (h : Beta t (s.marker i)) :
    ¬ Shape ident ident (f ·ₗ t) := by
  intro e
  cases e <;> exact s.apart i (rigidBeta (normalRigid (s.norm i))
    (normalRigid (by rfl)) h.symm)

theorem lastMatch {f t g z : Closed} (a : Beta t (s.marker i)) (b : Beta z (s.marker j))
    (h : Match (f ·ₗ t) (g ·ₗ z)) : i = j := by
  cases h with
  | ap _ e => exact s.sameNumber ((show Meet t z from ⟨_,_,.refl,.refl,e⟩).change a b)
  | mark l r d =>
    rcases d with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact (s.noAnchor a l).elim
    · exact (s.noAnchor b r).elim

def Source (X u v : Closed) : Prop :=
  X = raw u v ∨ ∃ i, X = program c i ∧ u = s.fst i ∧ v = s.snd i

def Pending (P u v : Closed) : Prop :=
  ∃ i f t, P = f ·ₗ t ∧ Beta t (s.marker i) ∧ u = s.fst i ∧ v = s.snd i

theorem casesRed (g : s.Source X u v) (r : Red X P) :
    s.Pending P u v ∨ Exposed c u v P := by
  rcases g with rfl | ⟨i,rfl,rfl,rfl⟩
  · exact .inr (.plain r)
  rcases s.stops i r with ⟨_,_,e,h⟩ | h
  · exact .inl ⟨_,_,_,e,h,rfl,rfl⟩
  · exact .inr h

theorem sourceUnique (p : s.Source X u v) (q : s.Source X x y) :
    Beta u x ∧ Beta v y := by
  rcases p with rfl | ⟨i,rfl,rfl,rfl⟩ <;> rcases q with e | ⟨j,e,rfl,rfl⟩
  · exact project (project (show Beta (raw u v) (raw x y) by rw [e]; exact .refl)).1
  · cases e
  · cases e
  · have h := (app.inj e).2
    have t : Meet (last c i) (last c j) := by rw [h]; exact ⟨_,_,.refl,.refl,.refl _⟩
    cases s.sameNumber (t.change (s.number i) (s.number j))
    exact ⟨.refl,.refl⟩

end Script
end FrontierResearch.LiteralReturn
