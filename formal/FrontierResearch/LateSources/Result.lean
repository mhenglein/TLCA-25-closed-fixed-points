import FrontierResearch.LateSources.Entries
import FrontierResearch.LateSources.Many
import FrontierResearch.LateSources.Programs

/-! A supply of disjoint proper two-cycles of the shift. The very
same hypothesis gives infinitely many stationary classes of the shift. -/
namespace FrontierResearch.LateSources.Result
open T Stages Directed.Budget InnerDelay.Paths
open DiagonalTest.Steps Stationary Programs Many
open Injective (box)
set_option autoImplicit false
variable {c : Data} {b : Nat} {S : Closed → Prop} {x y : Closed}

def Pairs (c : Data) (X Y : Nat → Closed) : Prop :=
  (∀ i, Red (X i) (cell c (X i) (Y i))) ∧
  (∀ i, Rounds 4 (Y i) (cell c (Y i) (X i))) ∧
  (∀ i j, Beta (X i) (X j) → i = j) ∧
  (∀ i j, Beta (Y i) (Y j) → i = j) ∧
  ∀ i j, ¬ Beta (X i) (Y j)

/-- If the active sources all have the same diagonal value, only
the sources in that one class need to be checked. -/
theorem anchored (k : Closed) (m : S k)
    (a : ∀ z, S z → Beta (cell c z z) k)
    (h : ∀ z, S z → Beta z k → Price c b z (box k k)) : Bound c S b := by
  intro z s t
  exact ⟨k,k,h z s (t.trans (a z s)),fun _ _ => m⟩

theorem fastPrice (c : Data) (x : Closed) :
    Price c 4 (fast c x) (box (fast c x) x) := price ⟨_,four c x,.refl⟩

theorem pairs (e : Prints c S) (q : Bound c S b) :
    ∃ X Y, Pairs c X Y := by
  let B : Nat → Body := fun _ => fastBody c
  let X := pick c B (b+4)
  let Y := fun i => fast c (X i)
  have g (i : Nat) : Duo.Slow c (delay c B (b+4) i) (X i) (Y i) := by
    have a := Choice.slow c (fastBody c) (delay c B (b+4) i)
    rw [Choice.fill,fastSub] at a
    exact a
  have apart (i j : Nat) : ¬ Beta (X i) (Y j) := by
    have l := above c B (b+4) i
    exact separate e q (by omega) (g i) (fastPrice c (X j)) (by omega)
  have inj (i j : Nat) : Beta (X i) (X j) → i = j :=
    Many.injective e q (by omega)
  refine ⟨X,Y,fun i => Duo.unfoldSlow (g i),fun i => four _ _,inj,?_,apart⟩
  intro i j a
  have l := (erase (four c (X i))).sound
  have r := (erase (four c (X j))).sound
  have t := off e (l.symm.trans (a.trans r)) (fun u => apart i i u.symm)
  exact inj i j t.2

theorem both (e : Prints c S) (q : Bound c S b) :
    (∃ X Y, Pairs c X Y) ∧
    ∃ U : Nat → Closed, (∀ i, Red (U i) (cell c (U i) (U i))) ∧
      ∀ i j, Beta (U i) (U j) → i = j :=
  ⟨pairs e q,Many.diagonal e q⟩

/-- Incompatibility with the full diagonal, independent of effectivity. -/
theorem noBound (a : Cover.Diagonal c) (e : Prints c S) : ¬ Bound c S b := by
  intro q
  obtain ⟨U,t,k⟩ := Many.diagonal e q
  have h (i : Nat) := (t i).sound.trans (a (U i))
  exact Nat.zero_ne_one (k 0 1 ((h 0).trans (h 1).symm))

end FrontierResearch.LateSources.Result
