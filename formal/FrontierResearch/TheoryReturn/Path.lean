import FrontierResearch.Equations
import FrontierResearch.TheoryReturn.Transport

/-! Factor arbitrary uses of one equation through two reducts and a finite
    chain of structural comparisons. Replay does not increase the length. -/
namespace FrontierResearch.TheoryReturn.Path
open T Factor Slots Recurrence SuffixReturn Edge
open Bohm (closedSelf)
local infixl:70 " ·ₗ " => T.app

variable {g : Frame} {A B : Type} {m n p q : T A} {k j : Nat} {X Y : Closed}

inductive Chain (g : Frame) {A : Type} : Nat → T A → T A → Prop where
  | nil {m : T A} : Chain g 0 m m
  | cons {k : Nat} {m n p : T A} : Step g m n → Chain g k n p → Chain g (k+1) m p

theorem Chain.refl (k : Nat) (m : T A) : Chain g k m m := by
  induction k with
  | zero => exact .nil
  | succ _ ih => exact .cons (.refl _) ih

theorem Chain.append (h : Chain g k m n) (a : Chain g j n p) : Chain g (k+j) m p := by
  induction h with
  | nil => simpa using a
  | cons s _ ih =>
    rw [Nat.succ_add]
    exact .cons s (ih a)

theorem Chain.symm (h : Chain g k m n) : Chain g k n m := by
  induction h with
  | nil => exact .nil
  | cons e _ ih => exact ih.append (.cons e.symm .nil)

theorem Chain.ap (h : Chain g k m n) (t : Chain g k p q) : Chain g k (m ·ₗ p) (n ·ₗ q) := by
  induction h generalizing p with
  | nil => cases t; exact .nil
  | cons e _ ih =>
    cases t with
    | cons u a => exact .cons (.ap e u) (ih a)

theorem Chain.subst (h : Chain g k m n) (s : A → T B) : Chain g k (sub s m) (sub s n) := by
  induction h with
  | nil => exact .nil
  | cons e _ ih => exact .cons (e.subst (fun _ => .refl _)) ih

theorem Chain.rename (h : Chain g k m n) (r : A → B) : Chain g k (ren r m) (ren r n) := by
  induction h with
  | nil => exact .nil
  | cons e _ ih => exact .cons (e.rename _) ih

theorem Chain.cancelShift (h : Chain g k (ren some m) (ren some n)) : Chain g k m n := by
  have t := h.subst (plug I)
  rwa [cancel,cancel] at t

theorem Chain.red (h : Chain g k m n) (e : Red m p) : ∃ q, Red n q ∧ Chain g k p q := by
  induction h generalizing p with
  | nil => exact ⟨_,e,.nil⟩
  | cons r _ ih =>
    obtain ⟨_,v,f⟩ := r.red e
    obtain ⟨_,d,t⟩ := ih v
    exact ⟨_,d,.cons f t⟩

def Meet (g : Frame) (k : Nat) (m n : T A) := ∃ p q, Red m p ∧ Red n q ∧ Chain g k p q

theorem Meet.symm (h : Meet g k m n) : Meet g k n m := by
  obtain ⟨_,_,i,j,t⟩ := h
  exact ⟨_,_,j,i,t.symm⟩

theorem Meet.trans (h : Meet g k m n) (t : Meet g j n p) : Meet g (k+j) m p := by
  obtain ⟨_,_,a,b,c⟩ := h
  obtain ⟨_,_,u,v,w⟩ := t
  obtain ⟨_,l,r⟩ := b.confluent u
  obtain ⟨_,i,s⟩ := c.symm.red l
  obtain ⟨_,f,y⟩ := w.red r
  exact ⟨_,_,a.trans i,v.trans f,s.symm.append y⟩

theorem Meet.left (h : Meet g k m n) (e : Beta m p) : Meet g k p n := by
  obtain ⟨_,_,i,j,t⟩ := h
  obtain ⟨_,l,r⟩ := churchRosser.mp e
  obtain ⟨_,a,b⟩ := i.confluent l
  obtain ⟨_,c,f⟩ := t.red a
  exact ⟨_,_,r.trans b,j.trans c,f⟩

theorem Meet.change (h : Meet g k m n) (l : Beta m p) (r : Beta n q) : Meet g k p q :=
  ((h.left l).symm.left r).symm

theorem Meet.ap (h : Meet g k m n) (t : Meet g j p q) : Meet g (k+j) (m ·ₗ p) (n ·ₗ q) := by
  obtain ⟨_,_,a,b,c⟩ := h
  obtain ⟨_,_,u,v,w⟩ := t
  exact ⟨_,_,.app a u,.app b v,(c.ap (.refl _ _)).append ((Chain.refl _ _).ap w)⟩

abbrev Eqn (g : Frame) := Equations.Extend (enc g.a g.b) (enc g.c g.d)

theorem equation (g : Frame) : Meet g 1 (enc g.a g.b) (enc g.c g.d) := by
  have lit (p : Closed) : Lit p p := ⟨_,.refl,(closedSelf _).symm⟩
  have s : Slot g g.a g.b g.c g.d := .inl (.inl ⟨lit _,lit _,lit _,lit _⟩)
  exact ⟨_,_,.refl,.refl,.cons (.mark (.raw _ _) (.raw _ _) s) .nil⟩

theorem extension (h : Eqn g X Y) : ∃ k, Meet g k X Y := by
  induction h with
  | base e =>
    obtain ⟨_,l,r⟩ := churchRosser.mp e
    exact ⟨0,_,_,l,r,.nil⟩
  | add e =>
    obtain ⟨rfl,rfl⟩ := e
    exact ⟨1,equation g⟩
  | flip _ ih =>
    obtain ⟨_,v⟩ := ih
    exact ⟨_,v.symm⟩
  | chain _ _ ih jh =>
    obtain ⟨_,l⟩ := ih
    obtain ⟨_,r⟩ := jh
    exact ⟨_,l.trans r⟩
  | apply _ _ ih jh =>
    obtain ⟨_,l⟩ := ih
    obtain ⟨_,r⟩ := jh
    exact ⟨_,l.ap r⟩

end FrontierResearch.TheoryReturn.Path
