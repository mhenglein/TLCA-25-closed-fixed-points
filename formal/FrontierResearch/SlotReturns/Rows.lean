import FrontierResearch.SlotReturns.Change

/-! Every finite set of self-dependent requests leaves a row for an arbitrary tag. -/
namespace FrontierResearch.SlotReturns.Rows
open T Factor Projection Slots SwapLabels Reset Mask Units Change
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

variable {l : List Closed} {t s : Closed}

universe w

theorem room {α : Type w} (l : List α) (P : Nat → α → Prop)
    (h : ∀ i j a, P i a → P j a → i = j) :
    ∃ i ≤ l.length, ∀ a ∈ l, ¬ P i a := by
  induction l generalizing P with
  | nil => exact ⟨0,by simp,by simp⟩
  | cons a l ih =>
    by_cases e : ∃ k, P k a
    · obtain ⟨k,v⟩ := e
      let f := fun i : Nat => if i < k then i else i+1
      obtain ⟨i,b,m⟩ := ih (fun i => P (f i)) (by
        intro i j x y z
        have u := h _ _ x y z
        unfold f at u
        split at u <;> split at u <;> omega)
      refine ⟨f i,by rw [List.length_cons]; unfold f; split <;> omega,?_⟩
      refine List.forall_mem_cons.mpr ⟨?_,m⟩
      intro t
      have g := h _ _ _ t v
      unfold f at g
      split at g <;> omega
    obtain ⟨i,b,m⟩ := ih P h
    exact ⟨i,by simp; omega,List.forall_mem_cons.mpr ⟨fun t => e ⟨i,t⟩,m⟩⟩

theorem missed (r : Realizes n C) (l : List Closed) (Q : Closed) :
    ∃ i < l.length+1, ¬ Listed l Q (row C i) := by
  obtain ⟨i,b,h⟩ := room l (fun i f => Beta (row C i) (f ·ₗ Q))
    (fun _ _ _ u v => distinctRows r (u.trans v.symm))
  exact ⟨i,by omega,fun ⟨f,m,e⟩ => h f m e⟩

def Response (C R t : Closed) (l : List Closed) (Q : Closed) :=
  (∀ X, InRange C (Q ·ₗ X)) ∧
  (∀ X, Listed l Q X → Beta (Q ·ₗ X) (R ·ₗ X)) ∧
  ∀ j < l.length+1, Beta (Q ·ₗ row C j) (signal C t l (l.length+1) j Q (row C j))

theorem response (r : Realizes n C) (d : Retracts C R) (a : Units C)
    (l : List Closed) (t : Closed) : ∃ Q, Response C R t l Q := by
  let m := fun i => Classical.choose (a i)
  have u : ∀ i, UnitAt C (m i) (row C i) := fun i => Classical.choose_spec (a i)
  obtain ⟨Q,h⟩ := Program.tie (Change.coded C R t m l (l.length+1) (l.length+1))
  refine ⟨Q,fun X => (lands d u).transport (h X),fun X e => (h X).trans (agrees r d u e),?_⟩
  intro j v
  apply (h _).trans
  have b := atRow (t := t) (l := l) (i := l.length+1) (Q := Q) r d u v
  rw [if_pos v] at b
  exact b

theorem changes (r : Realizes n C) (a : Response C R t l Q) :
    ∃ i < l.length+1, ¬ Fixed Q (row C i) := by
  obtain ⟨i,b,h⟩ := missed r l Q
  exact ⟨i,b,fun e => fresh r h ((reset r).mp (cancelSecond r
    ((a.2.2 i b).symm.trans e)))⟩

theorem separate (r : Realizes n C) (a : Response C R t l Q) (b : Response C R s l F)
    (h : ∀ i < l.length+1, Beta (Q ·ₗ row C i) (F ·ₗ row C i)) : Beta t s := by
  obtain ⟨i,d,u⟩ := missed r l Q
  exact identify r (fresh r u) (cancelSecond r
    ((a.2.2 i d).symm.trans ((h i d).trans (b.2.2 i d))))

end FrontierResearch.SlotReturns.Rows
