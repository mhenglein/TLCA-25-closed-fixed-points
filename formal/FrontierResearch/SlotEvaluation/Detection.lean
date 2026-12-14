import FrontierResearch.SlotEvaluation.Route

/-! Two probes suffice even for finite observation paths. At a representative,
for each implementing key exactly one anchor can be detected. -/
namespace FrontierResearch.SlotEvaluation.Detection
open T Factor BohmSeed Bohm Recurrence Probes Slots Observe OpenFixedEquations
set_option autoImplicit false
variable {A : Type} {i j k n : Nat} {C E F G H Q R U V W X Y Z u v x y : Closed} {q : Nat → Closed}
local infixl:70 " ·ₗ " => T.app

open ClosedChoices.Orbit (cancelArg)
open Address (omegaInert)
open Engine Compact Projection FiniteInterpolation Thin Sequence DeedBox.Missed
variable {D : Closed} {b : Choice.Body} {P : Closed → Closed → Prop} {p : Key}

theorem force (path : Path P)
    (a : observe D P (const omegaTerm) omegaTerm)
    (e : observe D P (Pair.item b omegaTerm) (omegaTerm ·ₗ X)) :
    Pair.Range b X := by
  rcases applyOnce path a with u|⟨K,u⟩
  · exact (Pair.extra X (u _ _ e)).elim
  have j := (u _ _ e).trans (Pair.applyItem b _ _)
  exact ⟨_,cancelArg omegaInert j.symm⟩

def Detects (p : Key) (X : Closed) :=
  ∃ D P, Path P ∧ observe D P (const omegaTerm) omegaTerm ∧
    observe D P (Image.item p omegaTerm) (omegaTerm ·ₗ X)

theorem detects : Detects p X ↔ Evaluate.Admits p X := by
  constructor
  · rintro ⟨D,P,h,a,e⟩
    obtain ⟨t,v⟩ := force (b := solve p (var none)) h a e
    rw [solveSub] at v
    exact ⟨t,v⟩
  rintro ⟨t,v⟩
  let D : Closed := lam (var none ·ₗ closedIn t)
  have r (H : Closed) : Beta (D ·ₗ H) (H ·ₗ t) := by
    apply Beta.trans .root
    rw [sub,closedSub,closedSelf]; exact .refl
  refine ⟨D,Beta,.id,(r _).trans (constApply _ _),?_⟩
  apply (r _).trans
  apply (Pair.applyItem (solve p (var none)) _ _).trans
  rw [solveSub]
  exact .app .refl v

theorem late (r : SwapLabels.Realizes n C) (d : 0 < n) (a : Runs C q) :
    Late fun j => ∃ X, Fixed (after (q j)) X ∧ ¬ Detects (direct (after (q j))) X := by
  obtain ⟨k,u⟩ := Runs.isolates r a
  refine ⟨k,?_⟩
  intro j m
  obtain ⟨X,f,b⟩ := Runs.gap (u j m) d
  exact ⟨X,f,fun t => b (detects.mp t)⟩

theorem unique (r : SwapLabels.Realizes n C) (a : Runs C q) (b : Main.Represents q F)
    (u : Implements p F) :
    (∀ i : Fin (n+1), Fixed F (pointAt C i)) ∧
    ∃ i : Fin (n+1), ∀ j : Fin (n+1), Detects p (pointAt C j) ↔ i = j := by
  obtain ⟨v,i,e⟩ := Runs.represented r a b u
  exact ⟨v,i,fun j => detects.trans (e j)⟩

end FrontierResearch.SlotEvaluation.Detection
