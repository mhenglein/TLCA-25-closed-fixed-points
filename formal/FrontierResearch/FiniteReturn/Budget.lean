import FrontierResearch.LiteralReturn.Escapes
import FrontierResearch.Directed.Criteria

/-! Carry the cost of the left path through the passive constructor, both
tags and the list reader. No bound is imposed on the right path. -/
namespace FrontierResearch.FiniteReturn.Budget
open T Stages Slots Directed.Budget Directed.Project LiteralReturn
open Injective (box)
open PairedReturn.Read (boxRed)
local infixl:70 " ·ₗ " => T.app

variable {c : Data} {i j b : Nat} {a d m n x y P : Closed}

theorem carry (s : Shape a d m) (p : Rounds i m n) :
    ∃ u v, Rounds i a u ∧ Rounds i d v ∧ Shape u v n := by
  induction p generalizing a d with
  | done => exact ⟨_,_,.done,.done,s⟩
  | more h _ ih =>
    obtain ⟨_,_,l,r,t⟩ := s.move h
    obtain ⟨_,_,u,v,w⟩ := ih t
    exact ⟨_,_,.more l u,.more r v,w⟩

theorem slots (p : Compare i (enc a d) (enc m n)) :
    Compare i a m ∧ Compare i d n := by
  obtain ⟨_,l,r⟩ := p
  obtain ⟨_,_,h,g,s⟩ := carry (.raw a d) l
  obtain ⟨_,_,t,u,z⟩ := (Shape.raw m n).follow r
  obtain ⟨rfl,rfl⟩ := s.det z rfl
  exact ⟨⟨_,h,t⟩,⟨_,g,u⟩⟩

theorem boxes (h : Rounds i (box a d) P) :
    ∃ u v, P = box u v ∧ Rounds i a u ∧ Rounds i d v := by
  generalize eq : box a d = z at h
  induction h generalizing a d with
  | done => exact ⟨_,_,eq.symm,.done,.done⟩
  | more g _ ih =>
    cases eq
    cases g with
    | lam g =>
      cases g with
      | app l r =>
        cases l with
        | app f m =>
          cases f
          obtain ⟨_,q,rfl⟩ := Recurrence.unrenameStep a m
          obtain ⟨_,s,rfl⟩ := Recurrence.unrenameStep d r
          obtain ⟨_,_,e,t,u⟩ := ih rfl
          exact ⟨_,_,e,.more q t,.more s u⟩

theorem unbox (h : Compare i (box x (witness j)) (box y (witness b))) :
    j = b ∧ Compare i x y := by
  obtain ⟨_,l,r⟩ := h
  obtain ⟨_,_,rfl,u,_⟩ := boxes l
  obtain ⟨_,_,e,v,_⟩ := boxRed r
  cases (separateBox e).1
  exact ⟨(joinBox (erase l) r).1,_,u,v⟩

/-- Only the return tag of interest must expose one of the allowed
arguments. A stuck program with a number last needs no such witness. -/
def Reads (c : Data) (j : Nat) (B : Closed → Prop) : Prop :=
  ∀ {M : Closed}, End c M → ∀ {u v}, Red M (box u v) → Beta v (witness j) →
    ∃ Y, B Y ∧ Red Y u

theorem readEnd {B : Closed → Prop} (s : Reads c j B)
    (e : End c m) (p : Compare i (box x (witness j)) m) :
    ∃ Y, B Y ∧ Compare i x Y := by
  obtain ⟨_,l,r⟩ := p
  obtain ⟨_,_,rfl,t,u⟩ := boxes l
  obtain ⟨_,a,b⟩ := s e r (erase u).sound.symm
  exact ⟨_,a,_,t,b⟩

theorem projectTag {B : Closed → Prop} (s : Reads c j B)
    (q : ∀ {u v}, Red m (box u v) → Beta v (witness j) → ∃ Y, B Y ∧ Red Y u)
    (p : Compare i (J c (box x (witness j))) (J c m)) :
    ∃ Y, B Y ∧ Compare i x Y := by
  obtain ⟨M,src,z⟩ := project p
  rcases src with rfl | e
  · obtain ⟨_,l,r⟩ := z
    obtain ⟨_,_,rfl,t,u⟩ := boxes l
    obtain ⟨_,a,b⟩ := q r (erase u).sound.symm
    exact ⟨_,a,_,t,b⟩
  · exact readEnd s e z

theorem readData {B : Closed → Prop} (s : Reads c j B) (d : j ≠ 0)
    (p : Compare i (J c (box x (witness j))) (value c m n)) :
    ∃ Y, B Y ∧ Compare i x Y := by
  apply projectTag s _ p
  intro u v r t
  obtain ⟨_,_,e,_,w⟩ := boxRed r
  cases (separateBox e).2
  exact (SwapLabels.witnessNe d (t.symm.trans w.sound.symm)).elim

theorem readCall {B : Closed → Prop} (s : Reads c j B) (yB : B y)
    (p : Compare i (J c (box x (witness j))) (J c (box y (witness j)))) :
    ∃ Y, B Y ∧ Compare i x Y := by
  apply projectTag s _ p
  intro u v r _
  obtain ⟨_,_,e,w,_⟩ := boxRed r
  cases (separateBox e).1
  exact ⟨_,yB,w⟩

end FrontierResearch.FiniteReturn.Budget
