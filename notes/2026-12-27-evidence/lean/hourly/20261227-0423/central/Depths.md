# Depths.lean

Historical Lean input for hourly/20261227-0423/central. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
namespace RepeatExit
theorem depthAllowance {n i p q : Nat} (large : 47 ≤ n)
    (idx : 2^n ≤ i+1) (bits : p+q ≤ n) :
    let N := 2*n^3
    let B := 2^(n/2)
    N+p+q+(n*B)*(N+p) < 8*(i/2-2*n*B) ∧ i/2+2*p+q+4 < i := by
  dsimp only
  have h4 := Nat.mul_le_mul_right (2^(n/2)) (fourth n (by omega))
  rw [←Nat.pow_add, Nat.sub_add_cancel (show n/2 ≤ n by omega)] at h4
  have hx := Vertical.powBound n (by omega)
  have c := Nat.mul_le_mul_left n (show 47 ≤ n by omega)
  have d := Nat.mul_le_mul_left (n^2) (show 47 ≤ n by omega)
  have f := Nat.mul_le_mul_left (n^3) (show 47 ≤ n by omega)
  have hB : 1 ≤ 2^(n/2) := Nat.pow_pos (by decide)
  have base : 2*n^3+n ≤ n^4/2 := by
    simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul] at *
    omega
  have a := Nat.mul_le_mul_left (n*2^(n/2)) (show p ≤ n by omega)
  have e := Nat.mul_le_mul_right (2^(n/2)) (show 2*n^2 ≤ n^4 by
    simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul] at c d f ⊢
    omega)
  have g := Nat.mul_le_mul_left (n^4) hB
  have p1 : n*2^(n/2)*(2*n^3) = 2*(n^4*2^(n/2)) := by
    rw [show n^4 = n^3*n by rfl]
    ac_rfl
  have p2 : n*2^(n/2)*n = n^2*2^(n/2) := by rw [Nat.pow_two];ac_rfl
  rw [Nat.mul_add (n*2^(n/2)),p1]
  rw [p2] at a
  rw [Nat.mul_assoc] at e
  have space : 8*n ≤ 2^n := by
    simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul] at c d
    omega
  have h3 : n^3 = n*n*n := by simp [Nat.pow_succ]
  have extra := Nat.mul_le_mul_left (n*2^(n/2)) (show 47 ≤ n by omega)
  rw [Nat.mul_assoc 2 n (2^(n/2))]
  rw [←h3] at hx
  omega

-- Index a of an actual paid start, within the last 2*n*B+1.
theorem locate {j t width b : Nat} (rise : j+b ≤ t) (room : width < b)
    (J : 0 < j) {u : Nat} (pick : u ≤ width) :
    2 ≤ t-u ∧ j+(b-width) ≤ t-u := by omega

-- The deletion list collects the first and last
-- B hits for each site. A bad depth is charged to a single site.
-- Direct finite-list union version. Extra duplicates may remain.
theorem escapes (cost : Nat) (keys : List Nat) (emissions : Nat → List Nat)
    (cap : ∀ z, (emissions z).length ≤ cost) :
    (keys.flatMap emissions).length ≤ keys.length*cost := by
  induction keys with
  | nil => simp
  | cons z keys ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    have := cap z
    omega

theorem absent {w : Nat} (L : List Nat) (short : L.length ≤ w) :
    ∃ a : Nat, a ≤ w ∧ a ∉ L := by
  apply Classical.byContradiction
  intro h
  have sub : ∀ a ∈ List.range (w+1), a ∈ L := by
    intro a ha
    apply Classical.byContradiction
    intro bad
    exact h ⟨a, Nat.le_of_lt_succ (List.mem_range.mp ha),bad⟩
  have bound := List.Nodup.length_le_of_subset (List.nodup_range (n:=w+1)) sub
  rw [List.length_range] at bound
  omega
#print axioms depthAllowance
#print axioms locate
#print axioms escapes
#print axioms absent
end RepeatExit

```
