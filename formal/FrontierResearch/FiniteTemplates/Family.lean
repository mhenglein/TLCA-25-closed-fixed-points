import FrontierResearch.FiniteTemplates.Print

/-! One step sends a whole searchable safe family to the first answer.
    An open chain ending in the second answer always gives that answer. -/
namespace FrontierResearch.FiniteTemplates.Family
open T WeakHead Bohm BohmSeed Recurrence Address Guard Program Print Separate Histories
open Injective (it itSub itCongr Periodic)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {α δ : Type} {m n l v r : T α} {i j k : Nat} {X Y Z C R : Closed}

open DeedBox.Missed (Listed ClosedUnder listClosed listSearch)
variable {P : Closed → Prop} {F A B : Closed}

def Rich (F A B : Closed) :=
  Fixed F A ∧ Fixed F B ∧ ¬ Beta A B ∧ Infinite F

def Away (F A B : Closed) (i : Nat) :=
  ∃ z : Nat → Closed, z 0 = B ∧ (∀ j, Fixed F (z j)) ∧
    (∀ j k, Beta (z j) (z k) → j = k) ∧
    (∀ j, ¬ Beta (z j) A) ∧
    ∀ j p, Safe i (call p) → ¬ Beta (z j) (p ·ₗ F ·ₗ A ·ₗ B)

theorem second (g : Fixed F B) (A : Closed) (h : High (call Y)) :
    Beta (Y ·ₗ F ·ₗ A ·ₗ B) B := by
  obtain ⟨k,u⟩ := h
  have t := DuplicationGroups.Context.applySub u (args F A B)
  rw [Guard.fill,itSub] at t
  exact t.trans (Tail.fixedIter g _)

theorem full (u : Search P) (d : ClosedUnder P)
    (g : ∀ p, P p → Safe i (call p)) (a : P defaultProgram) (b : P firstProgram) :
    ∃ F A B : Closed, Rich F A B ∧ Away F A B i ∧
      ∀ p, P p → Beta (F ·ₗ (p ·ₗ F ·ₗ A ·ₗ B)) A := by
  obtain ⟨m,h⟩ := JointImages.Block.menu u d a
  have w : All m P := h
  have s := sound w g
  let c := tied m i
  refine ⟨Term.map c i,Term.first c i,Term.extra c i 0,⟨keeps w a b i,Term.fixed _ _ _,
    fun e => anchors s 0 e.symm,infinite s⟩,⟨Term.extra c i,rfl,Term.fixed _ _,?_,
      anchors s,?_⟩,?_⟩
  · intro j k e
    exact Classical.byContradiction fun ne => unlike s (.tag ne) e
  · intro j p t
    have v := outside s t j
    rw [Term.eqUse] at v
    exact v
  · intro p t
    have v := hit w a i t
    rw [answer,Term.eqUse] at v
    exact v

theorem family (u : Search P) (d : ClosedUnder P) (g : ∀ p, P p → Safe i (call p)) :
    ∃ F A B : Closed, Rich F A B ∧ Away F A B i ∧
      ∀ p, P p → Beta (F ·ₗ (p ·ₗ F ·ₗ A ·ₗ B)) A := by
  let l := [firstProgram,defaultProgram]
  have k : ClosedUnder (fun p => P p ∨ Listed l p) :=
    fun e h => h.imp (d e) (listClosed _ e)
  have s (p) (t : P p ∨ Listed l p) : Safe i (call p) := by
    rcases t with h|⟨q,v,e⟩
    · exact g _ h
    apply safeBeta _ (callBeta e.symm)
    rcases List.mem_cons.mp v with rfl|w
    · exact firstSafe i
    cases List.mem_singleton.mp w
    exact defaultSafe i
  obtain ⟨F,A,B,v,m,h⟩ := full (u.union (listSearch _)) k s
    (.inr ⟨_,by simp [l],.refl⟩) (.inr ⟨_,List.mem_cons_self,.refl⟩)
  exact ⟨F,A,B,v,m,fun p r => h p (.inl r)⟩

end FrontierResearch.FiniteTemplates.Family
