# TesterRead.lean

Historical Lean input for coordinator/neutral-review. See [scope and replay](../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
import FrontierResearch.Stages
import FrontierResearch.UniformViews.Expose

/- Does the actual C021 tester supply P on a stack?
   Check the entire classifier family for all closed inputs, allowing
   an arbitrary finite stack. The only assumption about P is its
   equation to a three-field Omega application. No test of the
   installation of enumerators or separation of fixed points. -/
namespace Tested
open FrontierResearch FrontierResearch.T FrontierResearch.Factor
open FrontierResearch.UniformViews FrontierResearch.WeakHead
open FrontierResearch.Probes
open FrontierResearch.UniformViews.Spine
set_option autoImplicit false
local infixl:70 " •ₐ " => T.app
variable {A C E : Type} {m n t u p k : T A} {x : A} {i j : Nat}
variable {X Y P B : Closed}

open FrontierResearch.Recurrence FrontierResearch.OpenLabels.Wait
variable {c : Stages.Data} {U V R D A₁ A₂ : Closed} {w : Stages.Body}

theorem hs (s : A → T C) (h : WeakHead.Head m n) :
    WeakHead.Head (sub s m) (sub s n) := by
  induction h with
  | root => rw [contractSub]; exact .root
  | left _ ih => exact .left ih

theorem ps (s : A → T C) (h : Path m n) : Path (sub s m) (sub s n) := by
  induction h with
  | refl => exact .refl
  | step a _ ih => exact .step (hs s a) ih

/-- Operator is on the way to its last binder. The token can be anything.
    The pending final argument is an arbitrary filled tail. -/
def Ready (c : Stages.Data) (i : Nat) (X Y : Closed) :=
  ∃ (l : Closed) (r : Stages.Body) (q : Closed), Y = l •ₐ sub (plug X) r ∧
    Path l (sub (plug X) (lam (Stages.row c i q)))

theorem initial {t : Stages.Body} :
    Ready c i X (sub (plug X) (Stages.stage c i Y t)) :=
  ⟨_,_,_,rfl,ps _ (Stages.reachRow c i Y)⟩

theorem Ready.move (h : Ready c i X Y) (e : WeakHead.Head Y V) :
    Ready c i X V := by
  obtain ⟨l,r,q,rfl,g⟩ := h
  cases e with
  | root =>
    cases g with
    | step d _ => cases d
    | refl =>
      rw [← contractSub,Stages.fill]
      exact initial
  | left a =>
    cases g with
    | refl => cases a
    | step j k =>
      cases a.det j
      exact ⟨_,_,_,rfl,k⟩

theorem Ready.split (h : Ready c i X Y) (e : Red Y V) :
    ∃ (l r q : Closed), V = l •ₐ r ∧ Beta l (sub (plug X) (lam (Stages.row c i q))) := by
  obtain ⟨_,g,f⟩ := factor e
  have keep : ∀ {p t}, Path p t → Ready c i X p → Ready c i X t := by
    intro p t a b
    induction a with
    | refl => exact b
    | step j _ ih => exact ih (b.move j)
  obtain ⟨l,r,q,rfl,k⟩ := keep g h
  cases f with
  | app a _ => exact ⟨_,_,q,rfl,a.red.sound.symm.trans k.red.sound⟩

theorem Ready.zero (h : Ready c i X Y) : Zero Y := by
  intro b r
  obtain ⟨_,_,_,e,_⟩ := h.split r
  cases e

theorem rowRead (c : Stages.Data) (i : Nat) (X Y q : Closed) :
    ∃ t, Beta (sub (plug X) (lam (Stages.row c i q)) •ₐ Y) t ∧ Ready c i X t := by
  have e := subRed (plug X) (Red.step (WeakHead.Head.root
    (b := Stages.row c i q) (x := ren some Y)).par .refl)
  rw [Stages.fill,sub,cancel] at e
  exact ⟨_,e.sound,initial⟩

theorem rowNotSelf (c : Stages.Data) (i : Nat) (X q : Closed) :
    ¬ Beta (sub (plug X) (lam (Stages.row c i q))) Factor.self := by
  intro e
  obtain ⟨_,g,f⟩ := rowRead c i X ident q
  have s : Beta (Factor.self •ₐ ident) ident :=
    (show Red (Factor.self •ₐ ident) ident from
      Red.step (WeakHead.Head.root (b := var none •ₐ var none) (x := ident)).par
        (Red.step (WeakHead.Head.root (b := var none) (x := ident)).par .refl)).sound
  obtain ⟨_,r⟩ := transfer ((s.symm.trans (e.symm.app .refl)).trans g) ⟨_,.refl⟩
  exact f.zero _ r

theorem Ready.notOmega (h : Ready c i X Y) : ¬ Beta Y omegaTerm := by
  intro e
  obtain ⟨_,l,r⟩ := churchRosser.mp e
  rw [Factor.omegaControl.2.1 _ r] at l
  obtain ⟨_,_,_,w,g⟩ := h.split l
  exact rowNotSelf _ _ _ _ (g.symm.trans (by rw [← (T.app.inj w).1]; exact .refl))

theorem Ready.restart (h : Ready c i X Y) (z : Zero V) : ¬ Beta Y (V •ₐ U) := by
  intro e
  obtain ⟨_,l,r⟩ := churchRosser.mp e
  obtain ⟨_,_,_,eq,g⟩ := h.split l
  obtain ⟨_,_,eq',k,_⟩ := finalArg z r
  have v := T.app.inj (eq.symm.trans eq')
  rw [v.1] at g
  have j := k.sound.trans g
  obtain ⟨_,f⟩ := transfer j.symm ⟨_,.refl⟩
  exact z _ f

#print axioms Ready.notOmega
#print axioms Ready.restart


theorem rebase (a : Stack m i t) (e : Beta n m) :
    ∃ p, Stack n i p ∧ Beta p t := by
  induction a with
  | nil => exact ⟨_,.nil,e⟩
  | push _ ih =>
    obtain ⟨_,l,r⟩ := ih
    exact ⟨_,.push l,r.app .refl⟩



theorem unstack (a : Stack m (i+1) t) :
    ∃ x, Stack (m •ₐ x) i t := by
  induction i generalizing t with
  | zero =>
    cases a with | push u => cases u; exact ⟨_,.nil⟩
  | succ _ ih =>
    cases a with
    | push u =>
      obtain ⟨_,g⟩ := ih u
      exact ⟨_,.push g⟩


def Gives (X P : Closed) := ∃ i t, Stack X i t ∧ Beta t P

theorem Gives.back (e : Gives Y P) (r : Beta X Y) : Gives X P := by
  obtain ⟨_,_,a,b⟩ := e
  obtain ⟨_,d,f⟩ := rebase a r
  exact ⟨_,_,d,f.trans b⟩

theorem stable (a : Stack X i Y) (z : Zero X) : Zero Y := by
  induction a with
  | nil => exact z
  | push _ ih => exact slotZero ih _

theorem chop (z : Zero X) (w : Zero Y) (e : Beta (X •ₐ A₁) (Y •ₐ A₂)) :
    Beta X Y ∧ Beta A₁ A₂ := by
  obtain ⟨_,l,r⟩ := churchRosser.mp e
  obtain ⟨_,_,rfl,u,g⟩ := finalArg z l
  obtain ⟨_,_,h,v,d⟩ := finalArg w r
  cases h
  exact ⟨churchRosser.mpr ⟨_,u,v⟩,churchRosser.mpr ⟨_,g,d⟩⟩

theorem lengthMatch (s : Stack omegaTerm i U) (t : Stack omegaTerm j V)
    (e : Beta U V) : i = j := by
  induction s generalizing j V with
  | nil =>
    cases t with
    | nil => rfl
    | push k =>
      obtain ⟨_,l,r⟩ := churchRosser.mp e
      rw [Factor.omegaControl.2.1 _ l] at r
      obtain ⟨_,_,f,h,_⟩ := finalArg (stable k Spine.omega) r
      rw [← (T.app.inj f).1] at h
      exact (stable k Spine.omega _ h).elim
  | push g ih =>
    cases t with
    | nil =>
      obtain ⟨_,l,r⟩ := churchRosser.mp e
      rw [Factor.omegaControl.2.1 _ r] at l
      obtain ⟨_,_,f,h,_⟩ := finalArg (stable g Spine.omega) l
      rw [← (T.app.inj f).1] at h
      exact (stable g Spine.omega _ h).elim
    | push k =>
      exact congrArg Nat.succ (ih k (chop (stable g Spine.omega) (stable k Spine.omega) e).1)

theorem Ready.strip (h : Ready c i X Y) (z : Zero V)
    (a : Gives Y (V •ₐ U)) : Gives Y V := by
  obtain ⟨_,_,t,e⟩ := a
  cases t with
  | nil => exact (h.restart z e).elim
  | push k => exact ⟨_,_,k,(chop (stable k h.zero) z e).1⟩

theorem Ready.noSupply (h : Ready c i X Y) (g : Stack omegaTerm j P) : ¬ Gives Y P := by
  induction g with
  | nil =>
    rintro ⟨_,_,u,e⟩
    cases u with
    | nil => exact h.notOmega e
    | push k =>
      obtain ⟨_,l,r⟩ := churchRosser.mp e
      rw [Factor.omegaControl.2.1 _ r] at l
      obtain ⟨_,_,f,u,_⟩ := finalArg (stable k h.zero) l
      rw [← (T.app.inj f).1] at u
      exact (stable k h.zero _ u)
  | push k ih => exact fun a => ih (h.strip (stable k Spine.omega) a)

theorem classifier (g : Stack omegaTerm j P) (c : Stages.Data) (A₁ : Closed) :
    ¬ Gives (Stages.classifier c •ₐ A₁) P := by
  intro e
  have b : Beta (Stages.classifier c •ₐ A₁) (lam (Stages.item c 0 A₁)) := by
    rw [← Stages.outBody]
    exact (Red.step (WeakHead.Head.root (b := lam (Stages.body c)) (x := A₁)).par .refl).sound
  obtain ⟨i,t,u,r⟩ := e.back b.symm
  cases i with
  | zero =>
    cases u
    obtain ⟨_,f⟩ := transfer r ⟨_,.refl⟩
    exact stable g Spine.omega _ f
  | succ i =>
    obtain ⟨x,l⟩ := unstack u
    have d : Beta (lam (Stages.item c 0 A₁) •ₐ x) (sub (plug x) (Stages.item c 0 A₁)) :=
      (Red.step WeakHead.Head.root.par .refl).sound
    have p : Ready c 0 x (sub (plug x) (Stages.item c 0 A₁)) := initial
    exact p.noSupply g (Gives.back ⟨_,_,l,r⟩ d.symm)

theorem extend (a : Stack X i Y) (d : Stack Y j V) : Stack X (i+j) V := by
  induction d with
  | nil => exact a
  | push _ ih => exact .push ih

/-- Only the off-key mismatch is used, not any list injection, time
    bound or theory generated by a classifier kernel. -/
theorem offKey {J K : Closed} (d : ¬ Beta J K)
    (p : Beta P (omegaTerm •ₐ K •ₐ U •ₐ P))
    (q : Beta X (omegaTerm •ₐ J •ₐ V •ₐ P)) : ¬ Gives X P := by
  intro e
  obtain ⟨i,t,u,f⟩ := e.back q.symm
  have n : 3 + i = 3 :=
    lengthMatch (extend (.push (.push (.push .nil))) u) (.push (.push (.push .nil))) (f.trans p)
  have z : i = 0 := by omega
  subst i
  cases u
  have g := (chop (slotZero (slotZero Spine.omega _) _) (slotZero (slotZero Spine.omega _) _) (f.trans p)).1
  have h := (chop (slotZero Spine.omega _) (slotZero Spine.omega _) g).1
  exact d (chop Spine.omega Spine.omega h).2

#print axioms classifier
#print axioms offKey
end Tested
#eval Lean.versionString
namespace Tested
open FrontierResearch FrontierResearch.T FrontierResearch.Factor
open FrontierResearch.UniformViews.Spine
local infixl:70 " •ₐ " => T.app
#check @Stages.reachRow
#check @Stages.fill
#print Stack
#print Shows
#print Tested.Ready
#print Tested.Gives
#check @Ready.split
#check @Ready.noSupply
#check @Tested.classifier
#check @Tested.offKey
theorem auditTransport {P K U J X : Closed} {c : Stages.Data}
    (target : Beta P (omegaTerm •ₐ K •ₐ U •ₐ P))
    (key : Beta J (Stages.classifier c •ₐ X)) : ¬ Gives J P := by
  intro h
  obtain ⟨_,_,a,b⟩ := h.back key.symm
  exact Tested.classifier (P := omegaTerm •ₐ K •ₐ U •ₐ P)
    (.push (.push (.push .nil))) c X ⟨_,_,a,b.trans target⟩
theorem auditFour {P K U J X : Closed} {c : Stages.Data}
    (target : Beta P (omegaTerm •ₐ K •ₐ U •ₐ P))
    (key : Beta J (Stages.classifier c •ₐ X)) (a b d e : Closed) :
    ¬ Beta (J •ₐ a •ₐ b •ₐ d •ₐ e) P :=
  fun eq => auditTransport target key ⟨4,_,.push (.push (.push (.push .nil))),eq⟩
#check @auditFour
#print axioms auditTransport
#print axioms auditFour
end Tested

```
