import FrontierResearch.FiniteSections.Batch
import FrontierResearch.DeedBox.Redex

/-! One repeated index suffices on the second iterated intersection of
images. The two substitutions use the same index before the common cut. -/
namespace FrontierResearch.FiniteSections.Deep
open T Factor Generator Recurrence Tail Probes FiniteIterates DeedBox Collision Redex
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

open Injective (it itCongr itAdd Periodic)
open BohmSeed (seed)
open Bohm BohmSeed BohmView
open AllPoints (throughTerm universalU)

theorem single (eq : Beta (sol G i) (sol G j)) (ne : i ≠ j)
    (p : twiceDeep G Z) (b : Beta (H ·ₗ Z) W) (a : Avoids (compile G) i W) :
    settles G H W := by
  obtain ⟨k,u⟩ := axes eq ne
  obtain ⟨v,t⟩ := u k (Nat.le_refl _)
  obtain ⟨x,e,d⟩ := p (k+1)
  let c := closedIn H ·ₗ v
  have obs (s : Bool → Closed) : sub s c = H ·ₗ sub s v := by
    unfold c; rw [sub,closedSub,closedSelf]
  have l : Beta (sub (fill x (sol G i)) c) W := by
    rw [obs]
    exact (Beta.app .refl ((betaFill .refl eq v).trans ((t x).1.trans e))).trans b
  have r : Beta (sub (fill (sol G i) x) c) W := by
    rw [obs]
    exact (Beta.app .refl ((t x).2.trans e)).trans b
  obtain ⟨m,q⟩ := uniformCut d l r a a
  refine ⟨m+(k+1),?_⟩
  intro y
  have z := q y
  rw [obs] at z
  rw [itAdd]
  exact (Beta.app .refl ((betaFill .refl eq v).trans (t _).1).symm).trans z

theorem mandatory (r : Repeated F i) (d : varies F H)
    (p : twiceDeep F X) (b : Beta (H ·ₗ X) W) :
    ¬ Avoids (Collision.code F) i W := by
  intro a
  obtain ⟨j,h,e⟩ := r
  have w : Beta (pad F AllPoints.U) F := constApply _ _
  obtain ⟨n,q⟩ := single e h (changeF w.symm p) b a
  have m (y : Closed) : Beta (H ·ₗ it F n y) W :=
    (Beta.app .refl (itCongr w.symm n .refl)).trans (q y)
  obtain ⟨x,y,t⟩ := d n
  exact t ((m x).trans (m y).symm)

theorem allTerms (r : Repeated F i) (d : varies F H)
    (p : twiceDeep F X) (b : Beta (H ·ₗ X) W) : Universal W := by
  intro D
  apply Classical.byContradiction
  intro h
  apply mandatory r d p b
  have a := throughTerm (seedGenerates F AllPoints.U i) (universalU D)
  exact fun _ u => ⟨_,.refl,lacksFromMissing a (fun v => h (generatesBack u v))⟩

theorem list (d : varies F H) (p : twiceDeep F X) (b : Beta (H ·ₗ X) W)
    (l : List Nat) (r : ∀ i ∈ l, Repeated F i) :
    ∃ D, Red W D ∧ ∀ V, Red D V → ∀ i ∈ l, ¬ Lacks (Collision.code F) i V :=
  simultaneously l (fun i h => retain (mandatory (r i h) d p b))

theorem wide (d : varies F H) (p : twiceDeep F X) (b : Beta (H ·ₗ X) W)
    {l : List Nat} (u : l.Nodup) (r : ∀ i ∈ l, Repeated F i) :
    ∃ D, Red W D ∧ ∀ V, Red D V → l.length ≤ width V := by
  obtain ⟨D,h,g⟩ := list d p b l r
  refine ⟨D,h,fun V w => ?_⟩
  obtain ⟨s,m,a⟩ := cover (Collision.code F) V
  exact Nat.le_trans (u.length_le_of_subset (fun i v => a i (g V w i v))) m

theorem variesOn (p : deep F X) (q : deep F Y) (e : ¬ Beta (H ·ₗ X) (H ·ₗ Y)) :
    varies F H := by
  intro k
  obtain ⟨x,a⟩ := p k
  obtain ⟨y,b⟩ := q k
  exact ⟨x,y,fun t => e ((Beta.app .refl a.symm).trans (t.trans (.app .refl b)))⟩

end FrontierResearch.FiniteSections.Deep
