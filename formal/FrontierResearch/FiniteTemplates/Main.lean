import FrontierResearch.FiniteTemplates.Family

/-! Arbitrary finite lists of closed programs applied to an operator
    and two distinct supplied fixed points. -/
namespace FrontierResearch.FiniteTemplates.Main
open T WeakHead Bohm BohmSeed Recurrence Address Guard Family Histories Data
open Injective (it itSub itCongr Periodic)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {α δ : Type} {m n l v r : T α} {i j k : Nat} {X Y Z C R : Closed}

open DeedBox.Missed (Listed ClosedUnder listClosed listSearch)
variable {P : Closed → Prop} {F A B : Closed}

def Rule (F A B : Closed) (P : Closed → Prop) :=
  ∀ p, P p → (High (call p) → Beta (p ·ₗ F ·ₗ A ·ₗ B) B) ∧
    (¬ High (call p) → Beta (F ·ₗ (p ·ₗ F ·ₗ A ·ₗ B)) A)

def Low (P : Closed → Prop) (p : Closed) := P p ∧ ¬ High (call p)

theorem necessary (u : Search P) (r : Rich F A B) (h : Rule F A B P) :
    Search (Low P) := by
  have e : Low P = fun p => P p ∧ Beta (F ·ₗ (p ·ₗ F ·ₗ A ·ₗ B)) A := by
    funext p
    apply propext
    constructor
    · exact fun t => ⟨t.1,(h _ t.1).2 t.2⟩
    rintro ⟨w,t⟩
    exact ⟨w,fun k => r.2.2.1 (t.symm.trans ((Beta.app .refl
      ((h _ w).1 k)).trans r.2.1))⟩
  rw [e]
  apply ZeroReturn.Interpolation.bothTest u
  exact JointImages.Test.compare
    (.pair (.fixed (syntaxOf F)) (.pair (.pair (.pair .input (.fixed (syntaxOf F)))
      (.fixed (syntaxOf A))) (.fixed (syntaxOf B)))) (.fixed (syntaxOf A))
    (fun _ => rfl) (fun _ => rfl)

theorem criterion (u : Search P) (d : ClosedUnder P)
    (g : ∀ p, P p → ¬ Bad i (call p)) :
    Search (Low P) ↔ ∃ F A B, Rich F A B ∧ Away F A B i ∧ Rule F A B P := by
  constructor
  · intro w
    have l : ClosedUnder (Low P) := by
      rintro x y e ⟨h,t⟩
      refine ⟨d e h,?_⟩
      rintro ⟨k,v⟩
      exact t ⟨k,(Separate.callBeta e).trans v⟩
    obtain ⟨F,A,B,r,a,h⟩ := family w l (i := i) (fun p k => ⟨k.2,g p k.1⟩)
    exact ⟨F,A,B,r,a,fun p k => ⟨second r.2.1 A,fun t => h p ⟨k,t⟩⟩⟩
  rintro ⟨_,_,_,r,_,h⟩
  exact necessary u r h

theorem finiteSearch (l : List Closed) : Search (Low (Listed l)) := by
  classical
  let v := l.filter (fun y => decide (¬ High (call y)))
  have k : Low (Listed l) = Listed v := by
    funext x
    apply propext
    constructor
    · rintro ⟨⟨y,d,e⟩,t⟩
      refine ⟨y,List.mem_filter.mpr ⟨d,decide_eq_true ?_⟩,e⟩
      rintro ⟨n,u⟩
      exact t ⟨n,(Separate.callBeta e).trans u⟩
    rintro ⟨y,w,e⟩
    obtain ⟨d,k⟩ := List.mem_filter.mp w
    refine ⟨⟨y,d,e⟩,?_⟩
    rintro ⟨n,u⟩
    exact of_decide_eq_true k ⟨n,(Separate.callBeta e.symm).trans u⟩
  rw [k]
  exact listSearch _

/-- One choice of the triple works for the entire finite portfolio.
    No normal forms or open laws are assumed of its members. -/
theorem portfolio (l : List Closed) :
    ∃ F A B i, Rich F A B ∧ Away F A B i ∧ Rule F A B (fun p => p ∈ l) := by
  obtain ⟨i,t⟩ := Guard.fresh l
  have g (p) (w : Listed l p) : ¬ Bad i (call p) := by
    obtain ⟨q,d,e⟩ := w
    rintro ⟨k,x,u⟩
    exact t q d ⟨k,x,(Separate.callBeta e.symm).trans u⟩
  obtain ⟨F,A,B,u,v,r⟩ := (criterion (listSearch l) (listClosed l) g).mp (finiteSearch l)
  exact ⟨F,A,B,i,u,v,fun p h => r p ⟨p,h,.refl⟩⟩

theorem after (h : Fixed F A) (e : Beta (F ·ₗ X) A) (n : Nat) : Beta (it F (n+1) X) A := by
  rw [Nat.add_comm,Injective.itAdd]
  exact (itCongr .refl n e).trans (Tail.fixedIter h _)

theorem periodic (h : Fixed F A) (e : Beta (F ·ₗ X) A) (n : Nat)
    (u : Periodic F (it F n X)) : Beta (it F n X) A := by
  cases n with
  | zero =>
    obtain ⟨k,v⟩ := u
    exact v.symm.trans (after h e k)
  | succ n => exact after h e n

theorem defeat (l : List Closed) :
    ∃ F A B, Fixed F A ∧ Fixed F B ∧ ¬ Beta A B ∧ Infinite F ∧
      ∀ p ∈ l, ∀ n, Periodic F (it F n (p ·ₗ F ·ₗ A ·ₗ B)) →
        Beta (it F n (p ·ₗ F ·ₗ A ·ₗ B)) A ∨ Beta (it F n (p ·ₗ F ·ₗ A ·ₗ B)) B := by
  obtain ⟨F,A,B,_,⟨a,b,e,h⟩,_,r⟩ := portfolio l
  refine ⟨F,A,B,a,b,e,h,?_⟩
  intro p t n u
  by_cases d : High (call p)
  · exact .inr ((itCongr .refl n ((r p t).1 d)).trans (Tail.fixedIter b _))
  exact .inl (periodic a ((r p t).2 d) n u)

end FrontierResearch.FiniteTemplates.Main
