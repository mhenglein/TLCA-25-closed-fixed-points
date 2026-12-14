import FrontierResearch.FiniteTemplates.Descent

/-! No seed is printed. Strict descent excludes all collisions with
    safe specializations, including those outside the supplied list. -/
namespace FrontierResearch.FiniteTemplates.Separate
open T WeakHead Bohm BohmSeed Recurrence Address Guard Stages Term Program Descent
open Injective (it itSub itCongr Periodic)
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {α δ : Type} {m n l v r : T α} {i j k : Nat} {X Y Z C R : Closed}

open Canonical (box inner)
variable {m : Stages.Data} {p : Guard.Body}

def Sound (m : Stages.Data) (i : Nat) :=
  (∀ k, Safe i (Guard.call (entry m k))) ∧
    ∀ k, Safe i (Guard.call (twice m k))

theorem callBeta (h : Beta X Y) : Beta (Guard.call X) (Guard.call Y) :=
  .app (.app (.app (Factor.weaken h Empty.elim) .refl) .refl) .refl

theorem onLeft (s : Sound m i) (j k : Nat) :
    Rival m i j (entry (tied m i) k) :=
  .pending (idx m i k) (safeBeta (s.1 k) (callBeta (.app .refl (openKey (idx m i k)).symm)))

theorem onRight (s : Sound m i) (j k : Nat) :
    Rival m i j (twice (tied m i) k) :=
  .pending (dbl m i k) (safeBeta (s.2 k) (callBeta (.app .refl (openKey (dbl m i k)).symm)))

theorem classify (s : Sound m i) (h : Rival m i j Z)
    (v : Links.Vertex (tied m i) (state (tied m i) i j) Z X) :
    X = state (tied m i) i j ∨ Rival m i j X := by
  cases v with
  | start => exact .inl rfl
  | stop => exact .inr h
  | first k => exact .inr (onLeft s j k)
  | second k => exact .inr (onRight s j k)

theorem cross (s : Sound m i) (h : Rival m i j Z)
    (p : Links.Chain (tied m i) (state (tied m i) i j) Z k X Y)
    (ih : ∀ {W P}, Rival m i j W → Red (state (tied m i) i j) P →
      Red W P → nodes P < k → False) :
    X = state (tied m i) i j ↔ Y = state (tied m i) i j := by
  induction p with
  | refl => rfl
  | link n => exact iff_of_false (apart (onLeft s j n)) (apart (onRight s j n))
  | join a d l r t =>
    rcases classify s h a with e | u <;> rcases classify s h d with f | v
    · exact iff_of_true e f
    · rw [e] at l; exact (ih v l r t).elim
    · rw [f] at r; exact (ih u r l t).elim
    · exact iff_of_false (apart u) (apart v)
  | symm _ u => exact u.symm
  | trans _ _ u v => exact u.trans v

theorem disjoint {X R : Closed} (s : Sound m i) (h : Rival m i j X)
    (l : Red (state (tied m i) i j) R) (r : Red X R) : False := by
  obtain ⟨Z,Q,u,v,w,t⟩ := smaller h l r
  apply apart u
  apply (cross s u (Links.extract v w) ?_).mp rfl
  intro W P d a e lt
  exact disjoint s d a e
termination_by nodes R
decreasing_by exact Nat.lt_trans lt t

theorem unlike (s : Sound m i) (h : Rival m i j X) :
    ¬ Beta (extra (tied m i) i j) (out (tied m i) i X) := by
  intro e
  obtain ⟨_,l,r⟩ := churchRosser.mp e
  obtain ⟨_,u,v,_⟩ := smallerOut l r
  apply apart h
  apply (cross s h (Links.extract u v) ?_).mp rfl
  exact fun k a b _ => disjoint s k a b

theorem anchors (s : Sound m i) (j : Nat) :
    ¬ Beta (extra (tied m i) i j) (first (tied m i) i) :=
  unlike s .base

theorem infinite (s : Sound m i) : Infinite (Term.map (tied m i) i) := by
  refine ⟨extra (tied m i) i,fixed _ _,fun j k e => ?_⟩
  exact Classical.byContradiction fun d => unlike s (.tag d) e

theorem outside (s : Sound m i) (d : Safe i p) (j : Nat) :
    ¬ Beta (extra (tied m i) i j) (use (tied m i) i p) := by
  intro e
  obtain ⟨_,l,r⟩ := churchRosser.mp e
  obtain ⟨_,u,v⟩ := fromUse d l r
  exact unlike s u (l.sound.trans v.sound.symm)

end FrontierResearch.FiniteTemplates.Separate
