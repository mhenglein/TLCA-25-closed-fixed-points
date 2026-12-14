import FrontierResearch.LateSources.Choice

/-! Choose a different rule at every index if desired. An arbitrary
finite lower threshold also leaves infinitely many fresh solutions. -/
namespace FrontierResearch.LateSources.Many
open T Stages InnerDelay.Paths DiagonalTest.Steps Stationary
open Choice (fill slow finite Pays)
open Injective (box)
set_option autoImplicit false
variable {c : Data} {B : Nat → Body} {b i j n : Nat} {S : Closed → Prop}

noncomputable def cost (c : Data) (A : Body) (h : Nat) : Nat :=
  Classical.choose (finite c A h)

noncomputable def delay (c : Data) (B : Nat → Body) (n : Nat) : Nat → Nat
  | 0 => n+1
  | i+1 =>
    let h := delay c B n i
    h + cost c (B i) h + 1

theorem grows (l : i ≤ j) : delay c B n i ≤ delay c B n j := by
  induction l with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [delay]; omega

theorem above (c : Data) (B : Nat → Body) (n i : Nat) : n < delay c B n i := by
  have h := grows (c := c) (B := B) (n := n) (Nat.zero_le i)
  rw [delay] at h
  exact h

noncomputable def pick (c : Data) (B : Nat → Body) (n i : Nat) : Closed :=
  Choice.point c (B i) (delay c B n i)

theorem earlier (e : Prints c S) (q : Bound c S b) (l : b ≤ n) (m : i < j) :
    ¬ Beta (pick c B n j) (pick c B n i) := by
  have a := above c B n j
  have t := grows (c := c) (B := B) (n := n) (i := i+1) m
  rw [delay] at t
  have s : Pays c (B i) (delay c B n i) (cost c (B i) (delay c B n i)) :=
    Classical.choose_spec (finite _ _ _)
  exact separate e q (Nat.lt_of_le_of_lt l a) (slow _ _ _) s (by omega)

theorem injective (e : Prints c S) (q : Bound c S b) (l : b ≤ n)
    (a : Beta (pick c B n i) (pick c B n j)) : i = j := by
  by_cases t : i < j
  · exact (earlier e q l t a.symm).elim
  by_cases s : j < i
  · exact (earlier e q l s a).elim
  omega

theorem rules (e : Prints c S) (q : Bound c S b) (B : Nat → Body) :
    ∃ x : Nat → Closed,
      (∀ i, Red (x i) (cell c (x i) (fill (B i) (x i)))) ∧
      ∀ i j, Beta (x i) (x j) → i = j :=
  ⟨pick c B b,fun _ => Duo.unfoldSlow (slow _ _ _),
    fun _ _ => injective e q (Nat.le_refl b)⟩

theorem diagonal (e : Prints c S) (q : Bound c S b) :
    ∃ x : Nat → Closed, (∀ i, Red (x i) (cell c (x i) (x i))) ∧
      ∀ i j, Beta (x i) (x j) → i = j :=
  rules e q (fun _ => var none)

end FrontierResearch.LateSources.Many
