import FrontierResearch.PeriodicOpen.Bounds
import FrontierResearch.OpenProbe.Readout

/-! Open power laws and one-sided comparisons between closed fixed points. -/
namespace FrontierResearch.PeriodicOpen.Powers
open T Bohm Relevant Directed.Budget Bounds
open Injective (it itSub Periodic)
open OpenProbe OpenProbe.Observer OpenProbe.Readout
local infixl:70 " ·ₗ " => T.app
set_option autoImplicit false
variable {F H X Y : Closed} {a b i j k : Nat}

def power (F : Closed) (a : Nat) := it (closedIn F) a (var ())

theorem applied (F : Closed) (a i : Nat) :
    atMark i (power F a) = it F a (mark i) := by
  rw [atMark,power,itSub,closedSub,closedSelf]; rfl

theorem openLaw :
    Beta (power F a) (power F b) ↔
    ∃ k l, ∀ r, ∃ i, r ≤ i ∧ Meet k l (it F a (mark i)) (it F b (mark i)) := by
  simp only [← applied,uniform]

def observation (F H : Closed) : T Unit :=
  closedIn H ·ₗ (closedIn (choose F) ·ₗ var ())

def sample (F H : Closed) (i : Nat) := H ·ₗ (choose F ·ₗ mark i)

theorem observed (F H : Closed) (i : Nat) :
    atMark i (observation F H) = sample F H i := by
  rw [atMark,observation,sub,closedSub,closedSelf,sub,closedSub,closedSelf]; rfl

theorem detects :
    Eventually F H ↔
    ∃ k, ∀ r, ∃ i j, i ≠ j ∧ r ≤ j ∧ Compare k (sample F H i) (sample F H j) := by
  simp only [← observed,← directedIff]
  change Eventually F H ↔ Lost (probe F ident) H
  rw [criterion]
  exact ⟨Or.inr,fun h => h.elim (fun d => False.elim (Cases.identity d)) id⟩

theorem delay (h : ¬ Eventually F H) (d : i ≠ j)
    (u : bound k (Recurrence.nodes (observation F H)) ≤ j) :
    ¬ Compare k (sample F H i) (sample F H j) := by
  rw [← observed,← observed]
  exact fun b => h (necessity (directed d u b) Cases.identity)

theorem deep (p : Tail.deep F X) (q : Tail.deep F Y)
    (d : ¬ Beta (H ·ₗ X) (H ·ₗ Y)) : ¬ Eventually F H := by
  rintro ⟨n,W,b⟩
  have c : Tail.settles F H W := by
    refine ⟨n,fun Z => ?_⟩
    have t := Slots.instantiate b (fun _ => Z)
    rw [sub,closedSub,itSub,closedSub,sub,closedSub,closedSelf,closedSelf,closedSelf] at t
    exact t
  exact d ((Tail.observeDeep c p).trans (Tail.observeDeep c q).symm)

/-- A single cutoff works in both directions, over all unequal late indices.
    The existence of the conversions is where finiteness is used. -/
theorem finiteTest (fin : ¬ Infinite F) (h : ¬ Eventually F H) (k : Nat) :
    ∃ r, ∀ i j, r ≤ i → r ≤ j → i ≠ j →
      Fixed F (choose F ·ₗ mark i) ∧ Fixed F (choose F ·ₗ mark j) ∧
      Beta (sample F H i) (sample F H j) ∧
      ¬ Compare k (sample F H i) (sample F H j) ∧ ¬ Compare k (sample F H j) (sample F H i) :=
  ⟨_,fun _ _ a b d => ⟨Readout.all _ _,Readout.all _ _,.app .refl (finiteRange fin _ _),
    delay h d b,delay h (Ne.symm d) a⟩⟩

theorem periodicTest (fin : ¬ Infinite F) (p : Periodic F X) (q : Periodic F Y)
    (d : ¬ Beta (H ·ₗ X) (H ·ₗ Y)) (k : Nat) :
    ∃ r, ∀ i j, i ≠ j → r ≤ j →
      Beta (sample F H i) (sample F H j) ∧ ¬ Compare k (sample F H i) (sample F H j) :=
  ⟨_,fun _ _ e b => ⟨.app .refl (finiteRange fin _ _),
    delay (deep (Tail.once (Tail.periodDeep p)) (Tail.once (Tail.periodDeep q)) d) e b⟩⟩

end FrontierResearch.PeriodicOpen.Powers
