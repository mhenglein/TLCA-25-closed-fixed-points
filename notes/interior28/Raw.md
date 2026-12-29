# Phase separation · Lean input

28 December 2026 · [Reproduction](replay.md)

[Raw obstruction](retract.md). Required assumptions include disjointness. See the [review](../../reviews/interior28/readback.md) for the limit of the auxiliary height test.

SHA-256 `b81d713ac235661075cb49e334d1c413f959864e0ecbf45359f1d9c1e8f4f4b8`

```lean
import FrontierResearch

namespace FrontierResearch.P28
open T
local infixl:70 " ·ₗ " => T.app

/- First falsifier: the displayed one-row orbit cannot contain a fixed point
   when its time labels are cross-time disjoint.  This formalizes only the
   raw-orbit subclass, not the whole internal level. -/
theorem no_raw_orbit_fixed
    (F : Closed) (P : Nat → Closed) (d : Closed)
    (shift : ∀ i, Beta (F ·ₗ (P i ·ₗ d)) (P (i + 1) ·ₗ d))
    (cross : ∀ {i j}, i ≠ j → ¬ Beta (P i ·ₗ d) (P j ·ₗ d)) :
    ∀ i, ¬ Fixed F (P i ·ₗ d) := by
  intro i hfix
  apply cross (i := i) (j := i + 1)
  · omega
  · exact hfix.symm.trans (shift i)

/- The same obstruction survives a finite family of raw orbit points when a
   candidate is required to be one of them. -/
theorem no_raw_orbit_fixed_eq
    (F : Closed) (P : Nat → Closed) (d X : Closed)
    (shift : ∀ i, Beta (F ·ₗ (P i ·ₗ d)) (P (i + 1) ·ₗ d))
    (cross : ∀ {i j}, i ≠ j → ¬ Beta (P i ·ₗ d) (P j ·ₗ d))
    (hX : ∃ i, Beta X (P i ·ₗ d)) :
    ¬ Fixed F X := by
  rintro hfix
  obtain ⟨i, hi⟩ := hX
  have hpi : Fixed F (P i ·ₗ d) :=
    (Beta.app .refl hi.symm).trans (hfix.trans hi)
  exact no_raw_orbit_fixed F P d shift cross i hpi

/- Whole phase images in one row.  This is the form needed for a generated
   subalgebra whose values all retain one displayed row but may carry an
   arbitrary payload. -/
theorem no_phase_fixed
    (F : Closed) (P : Nat → Closed → Closed)
    (shift : ∀ i x, Beta (F ·ₗ (P i x)) (P (i + 1) x))
    (cross : ∀ {i j x y}, i ≠ j → ¬ Beta (P i x) (P j y)) :
    ∀ i x, ¬ Fixed F (P i x) := by
  intro i x hfix
  apply cross (i := i) (j := i + 1) (x := x) (y := x)
  · omega
  · exact hfix.symm.trans (shift i x)

theorem no_phase_member_fixed
    (F : Closed) (P : Nat → Closed → Closed) (X : Closed)
    (shift : ∀ i x, Beta (F ·ₗ (P i x)) (P (i + 1) x))
    (cross : ∀ {i j x y}, i ≠ j → ¬ Beta (P i x) (P j y))
    (member : ∃ i x, Beta X (P i x)) :
    ¬ Fixed F X := by
  rintro hfix
  obtain ⟨i, x, hi⟩ := member
  have hpi : Fixed F (P i x) :=
    (Beta.app .refl hi.symm).trans (hfix.trans hi)
  exact (no_phase_fixed F P shift cross i x) hpi

/- The path construction indexes a row by all integers.  Repeat the phase
   check with Int so a proposed retract cannot escape through negative times. -/
theorem no_int_phase_fixed
    (F : Closed) (P : Int → Closed → Closed)
    (shift : ∀ i x, Beta (F ·ₗ (P i x)) (P (i + 1) x))
    (cross : ∀ {i j x y}, i ≠ j → ¬ Beta (P i x) (P j y)) :
    ∀ i x, ¬ Fixed F (P i x) := by
  intro i x hfix
  apply cross (i := i) (j := i + 1) (x := x) (y := x)
  · omega
  · exact hfix.symm.trans (shift i x)

theorem no_int_phase_member_fixed
    (F : Closed) (P : Int → Closed → Closed) (X : Closed)
    (shift : ∀ i x, Beta (F ·ₗ (P i x)) (P (i + 1) x))
    (cross : ∀ {i j x y}, i ≠ j → ¬ Beta (P i x) (P j y))
    (member : ∃ i x, Beta X (P i x)) :
    ¬ Fixed F X := by
  rintro hfix
  obtain ⟨i, x, hi⟩ := member
  have hpi : Fixed F (P i x) :=
    (Beta.app .refl hi.symm).trans (hfix.trans hi)
  exact (no_int_phase_fixed F P shift cross i x) hpi

/- Sharp support test.  A finite-support construction would need to supply a
   beta-invariant height whose value rises under F.  Without this transport
   law, finite syntax/support alone does not obstruct a fixed point. -/
theorem no_fixed_of_strict_support
    (F : Closed) (height : Closed → Nat)
    (betaInv : ∀ {X Y}, Beta X Y → height X = height Y)
    (step : ∀ X, height (F ·ₗ X) = height X + 1) :
    ∀ X, ¬ Fixed F X := by
  intro X hfix
  have h := betaInv hfix
  rw [step X] at h
  omega

def comp (rho F : Closed) : Closed :=
  lam (ren some rho ·ₗ (ren some F ·ₗ var none))

theorem compApply (rho F X : Closed) :
    Beta (comp rho F ·ₗ X) (rho ·ₗ (F ·ₗ X)) := by
  apply Beta.trans Beta.root
  simp only [sub, plug, cancel]
  exact .refl

/- An invariant retract whose entire range lies in one nonrepeating raw orbit
   would turn the ordinary fixed point of rho∘F into a forbidden raw fixed
   point.  `stable` is deliberately stated only on the retract range; this
   does not assume an inverse for F on arbitrary terms. -/
theorem no_invariant_retract_raw
    (F rho : Closed) (P : Nat → Closed) (d : Closed)
    (shift : ∀ i, Beta (F ·ₗ (P i ·ₗ d)) (P (i + 1) ·ₗ d))
    (cross : ∀ {i j}, i ≠ j → ¬ Beta (P i ·ₗ d) (P j ·ₗ d))
    (range : ∀ Y, ∃ i, Beta (rho ·ₗ Y) (P i ·ₗ d))
    (idem : ∀ Y, Beta (rho ·ₗ (rho ·ₗ Y)) (rho ·ₗ Y))
    (stable : ∀ Y, Beta (rho ·ₗ Y) Y →
      ∃ Z, Beta (F ·ₗ Y) (rho ·ₗ Z)) :
    False := by
  let H : Closed := comp rho F
  let X : Closed := point H
  have hp : Beta (H ·ₗ X) X := by
    exact pointFixed H
  have hp' : Beta (comp rho F ·ₗ X) X := by
    simpa [H] using hp
  have hloop : Beta (rho ·ₗ (F ·ₗ X)) X :=
    (compApply rho F X).symm.trans hp'
  have hidX : Beta (rho ·ₗ X) X := by
    exact (Beta.app .refl hloop.symm).trans ((idem (F ·ₗ X)).trans hloop)
  obtain ⟨Z, hstable⟩ := stable X hidX
  have hcollapse : Beta (rho ·ₗ (F ·ₗ X)) (F ·ₗ X) := by
    exact (Beta.app .refl hstable).trans ((idem Z).trans hstable.symm)
  have hfix : Fixed F X := hcollapse.symm.trans hloop
  obtain ⟨i, hi⟩ := range (F ·ₗ X)
  have hraw : Beta X (P i ·ₗ d) := hloop.symm.trans hi
  exact no_raw_orbit_fixed_eq F P d X shift cross ⟨i, hraw⟩ hfix

theorem no_invariant_retract_row
    (F rho : Closed) (P : Nat → Closed → Closed)
    (shift : ∀ i x, Beta (F ·ₗ (P i x)) (P (i + 1) x))
    (cross : ∀ {i j x y}, i ≠ j → ¬ Beta (P i x) (P j y))
    (range : ∀ Y, ∃ i x, Beta (rho ·ₗ Y) (P i x))
    (idem : ∀ Y, Beta (rho ·ₗ (rho ·ₗ Y)) (rho ·ₗ Y))
    (stable : ∀ Y, Beta (rho ·ₗ Y) Y →
      ∃ Z, Beta (F ·ₗ Y) (rho ·ₗ Z)) :
    False := by
  let H : Closed := comp rho F
  let X : Closed := point H
  have hp : Beta (H ·ₗ X) X := by
    exact pointFixed H
  have hp' : Beta (comp rho F ·ₗ X) X := by
    simpa [H] using hp
  have hloop : Beta (rho ·ₗ (F ·ₗ X)) X :=
    (compApply rho F X).symm.trans hp'
  have hidX : Beta (rho ·ₗ X) X := by
    exact (Beta.app .refl hloop.symm).trans ((idem (F ·ₗ X)).trans hloop)
  obtain ⟨Z, hstable⟩ := stable X hidX
  have hcollapse : Beta (rho ·ₗ (F ·ₗ X)) (F ·ₗ X) := by
    exact (Beta.app .refl hstable).trans ((idem Z).trans hstable.symm)
  have hfix : Fixed F X := hcollapse.symm.trans hloop
  obtain ⟨i, x, hi⟩ := range (F ·ₗ X)
  have hraw : Beta X (P i x) := hloop.symm.trans hi
  have hpi : Fixed F (P i x) :=
    (Beta.app .refl hraw.symm).trans (hfix.trans hraw)
  exact (no_phase_fixed F P shift cross i x) hpi

theorem no_invariant_retract_int_row
    (F rho : Closed) (P : Int → Closed → Closed)
    (shift : ∀ i x, Beta (F ·ₗ (P i x)) (P (i + 1) x))
    (cross : ∀ {i j x y}, i ≠ j → ¬ Beta (P i x) (P j y))
    (range : ∀ Y, ∃ i x, Beta (rho ·ₗ Y) (P i x))
    (idem : ∀ Y, Beta (rho ·ₗ (rho ·ₗ Y)) (rho ·ₗ Y))
    (stable : ∀ Y, Beta (rho ·ₗ Y) Y →
      ∃ Z, Beta (F ·ₗ Y) (rho ·ₗ Z)) :
    False := by
  let H : Closed := comp rho F
  let X : Closed := point H
  have hp : Beta (H ·ₗ X) X := by
    exact pointFixed H
  have hp' : Beta (comp rho F ·ₗ X) X := by
    simpa [H] using hp
  have hloop : Beta (rho ·ₗ (F ·ₗ X)) X :=
    (compApply rho F X).symm.trans hp'
  have hidX : Beta (rho ·ₗ X) X := by
    exact (Beta.app .refl hloop.symm).trans ((idem (F ·ₗ X)).trans hloop)
  obtain ⟨Z, hstable⟩ := stable X hidX
  have hcollapse : Beta (rho ·ₗ (F ·ₗ X)) (F ·ₗ X) := by
    exact (Beta.app .refl hstable).trans ((idem Z).trans hstable.symm)
  have hfix : Fixed F X := hcollapse.symm.trans hloop
  obtain ⟨i, x, hi⟩ := range (F ·ₗ X)
  have hraw : Beta X (P i x) := hloop.symm.trans hi
  have hpi : Fixed F (P i x) :=
    (Beta.app .refl hraw.symm).trans (hfix.trans hraw)
  exact (no_int_phase_fixed F P shift cross i x) hpi

end FrontierResearch.P28

#print axioms FrontierResearch.P28.no_raw_orbit_fixed
#print axioms FrontierResearch.P28.no_phase_member_fixed
#print axioms FrontierResearch.P28.no_int_phase_member_fixed
#print axioms FrontierResearch.P28.no_fixed_of_strict_support
#print axioms FrontierResearch.P28.no_invariant_retract_raw
#print axioms FrontierResearch.P28.no_invariant_retract_row
#print axioms FrontierResearch.P28.no_invariant_retract_int_row
```
