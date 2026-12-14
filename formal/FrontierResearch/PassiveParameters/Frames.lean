import FrontierResearch.Relevant
import FrontierResearch.ZeroReturn.Search

/-! Outside the designated closed leaves every abstraction uses its
binder. The flag records whether a marked leaf actually occurs. -/
namespace FrontierResearch.PassiveParameters.Frames
open T Relevant Bohm OpenLabels.Wait
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {A B : Type} {S : Closed → Prop} {X Y U V : Closed}
variable {m n : T A} {b c : Prop}

def Zeros (S : Closed → Prop) := ∀ {U}, S U → Zero U

structure Pool (S : Closed → Prop) : Prop where
  zero : ∀ {U}, S U → Zero U
  stays : ∀ {U V}, S U → Red U V → S V

def tag (U : Closed) : T A := omega ·ₗ const (closedIn U)

inductive Frame (S : Closed → Prop) (X : Closed) : {A : Type} → T A → Prop → Prop where
  | leaf {A : Type} (x : A) : Frame S X (var x) False
  | slot {A : Type} {U : Closed} : S U → Frame S X (closedIn U : T A) False
  | ink {A : Type} {U : Closed} : Beta X U → Frame S X (tag U : T A) True
  | ap {A : Type} {m n : T A} {b c : Prop} :
      Frame S X m b → Frame S X n c → Frame S X (m ·ₗ n) (b ∨ c)
  | bind {A : Type} {m : T (Option A)} {b : Prop} :
      Uses none m → Frame S X m b → Frame S X (lam m) b

def Visible (S : Closed → Prop) (X U : Closed) : Prop :=
  ∃ (A : Type) (b : Prop), Frame S X (closedIn U : T A) b ∧ b

def Seen (S : Closed → Prop) (X : Closed) : Prop :=
  ∃ U, S U ∧ Visible S X U

theorem closeRen (U : Closed) (f : A → B) : ren f (closedIn U) = closedIn U := by
  rw [closedIn,renRen,closedIn]
  congr 1
  funext x
  cases x

theorem tagRen (U : Closed) (f : A → B) : ren f (tag U) = tag U := by
  simp only [tag,omega,numeral,const,ren,renSpine,Option.map_none,closeRen]

theorem tagSub (U : Closed) (s : A → T B) : sub s (tag U) = tag U := by
  have h : ∀ {C : Type}, (tag U : T C) = closedIn (tag U) :=
    fun {C} => (tagRen U (Empty.elim : Empty → C)).symm
  rw [h,closedSub]
  exact h.symm

theorem omegaRigid : Rigid (omega : T A) := by
  have d : Rigid (numeral 1 : T A) := rigidLam (rigidSpine _ 1)
  intro n p
  cases p with
  | app l r => cases d l; cases d r; rfl
  | root l r => cases d r; cases rigidSpine none 1 l; rfl

theorem tagStep (p : Par (tag U : T A) n) :
    ∃ V, Par U V ∧ n = tag V := by
  cases p with
  | app l r =>
    cases omegaRigid l
    cases r with
    | lam a =>
      obtain ⟨_,p,rfl⟩ := Recurrence.unrenameStep _ a
      obtain ⟨V,t,rfl⟩ := Recurrence.unrenameStep _ p
      exact ⟨V,t,rfl⟩

theorem slotApp (s : Zeros S) (u : S U) :
    ∃ l r : T A, closedIn U = l ·ₗ r := by
  cases U with
  | var x => cases x
  | lam _ => exact (s u _ .refl).elim
  | app _ _ => exact ⟨_,_,rfl⟩

theorem tagZero (U : Closed) : Zero (tag U) := by
  apply slotZero
  intro t h
  have e : lam t = omega := Rigid.eq omegaRigid h
  cases e

end FrontierResearch.PassiveParameters.Frames
