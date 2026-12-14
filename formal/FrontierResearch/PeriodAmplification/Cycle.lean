import FrontierResearch.PeriodAmplification.Packets

/-! Whole cycles of cells above a periodic input. No minimality of
    the supplied return time for that input is needed. -/
namespace FrontierResearch.PeriodAmplification.Cycle
open T Stages Recurrence LiteralReturn Base Book Cell Packets
open Injective (box subBox boxCongr project fst snd fstBox sndBox it itAdd itCongr Periodic)
open PairedReturn.Read (boxRed)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {α : Type} {X Y Z R P Q F H A B : Closed} {c : Stages.Data} {i j k n : Nat}

def atPhase (c : Stages.Data) (F A : Closed) (n : Nat) (X : Closed) (i : Nat) :=
  state c (run c F) (stream F A n X i)

def label (c : Stages.Data) (F A : Closed) (n : Nat) := encode c (run c F) F A n

def Different (F A : Closed) (n : Nat) (R Q : Closed) :=
  ∃ X Y i j, i ≤ n ∧ j ≤ n ∧ Beta R (stream F A n X i) ∧
    Beta Q (stream F A n Y j) ∧ ¬(i = j ∧ Beta X Y)

theorem keep (F A : Closed) (n : Nat) (R Q : Closed) (e : Different F A n R Q) :
    Different F A n (snd R) (snd Q) := by
  obtain ⟨X,Y,i,j,u,v,a,b,d⟩ := e
  exact ⟨X,Y,prev n i,prev n j,inRange _ u,inRange _ v,
    (Beta.app a .refl).trans (Packets.tail _ _ _ _ _),
    (Beta.app b .refl).trans (Packets.tail _ _ _ _ _),
    fun h => d ⟨undo u v h.1,h.2⟩⟩

theorem apart (F A : Closed) (n : Nat) (R Q : Closed) (e : Different F A n R Q) :
    ¬Beta R Q := by
  obtain ⟨_,_,_,_,_,_,a,b,d⟩ := e
  exact fun g => d (distinguish (a.symm.trans (g.trans b)))

variable (p : Beta (it F (n+1) A) A)
include p

theorem advance (c : Stages.Data) (X : Closed) (i : Nat) :
    Beta (run c F ·ₗ atPhase c F A n X i) (atPhase c F A n X (i+1)) :=
  Cell.advance c (Packets.tail F A n X (i+1)) ((valueStep p _).trans (get F A n X (i+1)).symm)

theorem wrap (c : Stages.Data) (X : Closed) :
    Beta (run c F ·ₗ atPhase c F A n X n) (atPhase c F A n X 0) :=
  Cell.advance c (Packets.tail F A n X 0) ((valueStep p _).trans (get F A n X 0).symm)

theorem iter (c : Stages.Data) (X : Closed) (i : Nat) :
    Beta (it (run c F) i (label c F A n ·ₗ X)) (atPhase c F A n X i) := by
  induction i with
  | zero => exact encodeAt _ _ _ _ _ _
  | succ i ih => exact (Beta.app .refl ih).trans (advance p c X i)

theorem closes (c : Stages.Data) (X : Closed) :
    Beta (it (run c F) (n+1) (label c F A n ·ₗ X)) (label c F A n ·ₗ X) :=
  (Beta.app .refl (iter p c X n)).trans ((wrap p c X).trans (encodeAt _ _ _ _ _ _).symm)

theorem position (c : Stages.Data) (X : Closed) (i : Nat) :
    Beta (fst (it (run c F) i (label c F A n ·ₗ X))) (it F (prev n i) A) :=
  (Beta.app (iter p c X i) .refl).trans ((Cell.value _ _ _).trans (get _ _ _ _ _))

variable (h : ¬Fixed F A)
include h

theorem away (R Q : Closed) (e : Different F A n R Q) : ¬Fixed F (data R) := by
  obtain ⟨X,_,i,_,u,_,a,_,_⟩ := e
  have d := (dataCongr a).trans (get _ _ _ _ _)
  exact fun g => shifted p h (inRange n u) ((Spectrum.fixedCongr .refl d).mp g)

variable (b : Roles c)
include b

theorem distinct (u : i ≤ n) (v : j ≤ n)
    (d : Beta (it (run c F) i (label c F A n ·ₗ X))
      (it (run c F) j (label c F A n ·ₗ Y))) : i = j ∧ Beta X Y := by
  apply Classical.byContradiction
  intro ne
  have e : Different F A n (stream F A n X i) (stream F A n Y j) :=
    ⟨_,_,_,_,u,v,.refl,.refl,ne⟩
  obtain ⟨_,l,r⟩ := churchRosser.mp ((iter p c X i).symm.trans (d.trans (iter p c Y j)))
  exact Cell.disjoint b (keep _ _ _) (apart _ _ _) (away p h) e l r

end FrontierResearch.PeriodAmplification.Cycle
