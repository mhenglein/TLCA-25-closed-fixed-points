import FrontierResearch.FiniteSections.Budget

/-! Only the requested points need lie on actual cycles. The finite
coverage premise suffices and no stagewise upper bound is assumed. -/
namespace FrontierResearch.FiniteSections.Cycles
open T Projection Slots Tail FiniteIterates FiniteInterpolation Codes Batch Budget
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

open Trial (Good FiniteTests)
open Injective (Periodic)
open OneContext.Local (Hit)
open DeedBox.Redex (Repeated)
variable {s : List Nat} {t : List Closed} {d : Data.D}

theorem tested (a : SwapLabels.Realizes n C) (v : Meets C t (s.map BohmSeed.tag) d (Interpret.term d)) :
    Covered (operator (Interpret.term d)) C n s := by
  intro i h
  apply (restrictedIff a _).mp
  have q := v.2 (BohmSeed.tag i) (List.mem_map_of_mem h)
  rw [literalAsk] at q
  exact Count.one q ((Beta.app (driven _).symm .refl).trans (fixedCandidate _ _))

theorem step (p : Fixed Q X) : Beta (operator Q ·ₗ X) (L ·ₗ X) :=
  (Beta.app (driven _) .refl).trans ((afterApply _ _).trans (.app .refl p))

theorem turn (a : InRange C X) (e : Fixed Q X) (p : Fixed Q (L ·ₗ X)) :
    Periodic (operator Q) X :=
  ⟨1,(Beta.app .refl (step e)).trans ((step p).trans (involution a).2)⟩

theorem raw (e : Beta X (P C ·ₗ u)) (a : Hit C Q u) : Fixed Q X :=
  (Beta.app .refl e).trans (a.2.trans e.symm)

theorem requests (t : List Closed) (a : ∀ x ∈ t, InRange C x) :
    ∃ r : List Closed, r.length = 2*t.length ∧
      ∀ Q, (∀ w ∈ r, Hit C Q w) →
        ∀ x ∈ t, Fixed Q x ∧ Fixed Q (L ·ₗ x) ∧ Periodic (operator Q) x := by
  induction t with
  | nil => exact ⟨[],by simp⟩
  | cons x t ih =>
    have b := a x List.mem_cons_self
    obtain ⟨u,e⟩ := b
    obtain ⟨v,p⟩ := (involution (a x List.mem_cons_self)).1
    obtain ⟨r,k,w⟩ := ih (fun y q => a y (List.mem_cons_of_mem _ q))
    refine ⟨u::v::r,by simp only [List.length_cons]; omega,?_⟩
    intro Q h Y m
    rcases List.mem_cons.mp m with rfl | i
    · have f := raw e (h u (by simp))
      have g := raw p (h v (by simp))
      exact ⟨f,g,turn (a _ List.mem_cons_self) f g⟩
    exact w Q (fun y j => h y (by simp [j])) Y i

def Fit (C Q : Closed) (t : List Closed) (s : List Nat) (n : Nat) :=
  (∀ x ∈ t, Fixed Q x ∧ Fixed Q (L ·ₗ x) ∧ Periodic (operator Q) x) ∧
    Covered (operator Q) C n s

theorem fit (a : SwapLabels.Realizes n C) (c : FiniteTests C)
    (t : List Closed) (h : ∀ x ∈ t, InRange C x) (r : List Closed) (s : List Nat) :
    ∃ Q, (∀ x ∈ r, Hit C Q x) ∧ Fit C Q t s n := by
  obtain ⟨l,_,u⟩ := requests t h
  obtain ⟨d,v⟩ := Batch.choose c (l ++ r) (s.map BohmSeed.tag)
  exact ⟨_,fun x m => v.1 x (List.mem_append_right _ m),
    u _ (fun x m => v.1 x (List.mem_append_left _ m)),tested a v⟩

theorem pool (a : Fit C Q t s n) (u : s.Nodup) (b : n+1 < s.length) :
    ∃ l : List Nat, l.Nodup ∧ s.length ≤ n + l.length ∧
      ∀ i ∈ l, i ∈ s ∧ Repeated (operator Q) i :=
  allowance a.2 u b

theorem observes (a : Fit C Q t s n) (x : X ∈ t) (y : Y ∈ t)
    (e : ¬ Beta (H ·ₗ X) (H ·ₗ Y)) : varies (operator Q) H :=
  Deep.variesOn (once (periodDeep (a.1 _ x).2.2)) (once (periodDeep (a.1 _ y).2.2)) e

end FrontierResearch.FiniteSections.Cycles
