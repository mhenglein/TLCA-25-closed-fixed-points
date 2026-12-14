import FrontierResearch.AnchoredTags.Unary

/-! All productive unary calls and all direct tags satisfy the pending
operator test. The printed list needs only the two-period subfamily. -/
namespace FrontierResearch.AnchoredTags.Calls
open T WeakHead Factor Choices Slots Probe Pool Unary
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {c : Stages.Data} {X Y P Q R u v x y : Closed}
local infixl:70 " ·ₗ " => T.app

open Stages (Data Body)
open LiteralReturn (J noWitness)
open DuplicationGroups.Unary (Call)
open ClosedChoices.Escape (unfoldOnce)

theorem noId (h : Beta (J c X) ident) : False := by
  obtain ⟨_,a,b⟩ := churchRosser.mp h
  cases Rigid.eq (normalRigid (by rfl : normal ident = true)) b
  exact noWitness (i := 0) a

theorem avoids (h : Test c P) (x : Closed) (k : Beta P (w ·ₗ w ·ₗ x)) : False := by
  rcases stable h k with z | g
  · exact z _ (Slots.unroll _ _)
  obtain ⟨t,b⟩ := g ident
  have e : Beta (enc x ident) (enc (second c t) (first c t)) :=
    b.trans (Slots.unroll _ _).sound.symm
  exact noId (recover e).2.symm

def Before (c : Data) (R : Closed) := ∃ p q, R = p ·ₗ q ∧ Test c p

theorem front (h : Test c P) (t : Outer.Front P Q R) : Before c R := by
  obtain ⟨_,_,e,d,_⟩ := t
  exact ⟨_,_,e,stable h d.sound⟩

theorem read (c : Data) {m q : Body} (h : Path m (fresh ·ₗ q))
    (l : Red (sub (plug (F c)) m) R) :
    Before c R ∨ Red (step c (sub (plug (F c)) q)) R := by
  generalize w : fresh ·ₗ q = z at h
  induction h with
  | refl =>
    cases w
    have r : Red (F c ·ₗ sub (plug (F c)) q) R := l
    rcases Shorten.expose .root r with b | b
    · exact .inl (front (.inr fun y => ⟨y,(turn c y).sound⟩) (Outer.inside b))
    · rw [openSub] at b
      exact .inr b
  | @step m n r a f ih =>
    cases w
    rcases Shorten.expose (HiddenDemand.Arity.lift a (plug (F c))) l with b | b
    · cases m with
      | var | lam => cases a
      | app u v =>
        exact .inl (front (pending c (.step a f)) (Outer.inside b))
    · exact ih b rfl

def State (c : Data) (X : Closed) := Call (F c) X ∨ ∃ t, X = family c t

theorem expose (g : State c X) (l : Red X R) :
    Before c R ∨ ∃ Y, State c Y ∧ Red (step c Y) R := by
  rcases g with ⟨p,h,rfl⟩ | ⟨_,rfl⟩
  · obtain ⟨q,w,d⟩ := unfoldOnce h
    rcases read c w l with b | b
    · exact .inl b
    · exact .inr ⟨_,.inl ⟨_,d,rfl⟩,b⟩
  rcases Outer.tagged l with b | b
  · exact .inl (front (.inr fun y => ⟨family c y,(Probe.unroll c y).sound⟩) b)
  · exact .inr ⟨_,.inr ⟨_,rfl⟩,b⟩

def full (c : Data) : Family c where
  good := State c
  expose g l := by
    rcases expose g l with ⟨_,_,e,b⟩ | d
    · exact .inl ⟨_,_,e,avoids b⟩
    · exact .inr d

end FrontierResearch.AnchoredTags.Calls
