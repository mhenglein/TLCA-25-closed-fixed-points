# Cycle.lean

Historical Lean input for hourly/20261227-0324/central. See [scope and replay](../../../../README.md#lean-inputs). This may be a fragment or a failed attempt.

```lean
namespace Vertical

-- An exact prefix R ++ periodic-stream segment is tracked at a leaf.
-- One edge erases a matching alpha suffix and appends a compatible
-- beta suffix. Once the depth is small, stop.
inductive Back {V : Type} (E : V → V → Nat → Nat → Prop)
    (cut : Nat) : Nat → V → Nat → Prop
 | done {k v d} : d ≤ cut → Back E cut k v d
 | step {k v u d d' a b} : E v u a b → d + b = d' + a →
     Back E cut k u d' → Back E cut (k+1) v d

-- An edge v→u has adjusted loss a−b−8. No positive cycle admits
-- a potential on vertices bounding every adjusted loss.
theorem telescoping {V : Type} (E : V → V → Nat → Nat → Prop)
    (w : V → Nat) (N : Nat) (lim : ∀ v, w v ≤ N)
    (bellman : ∀ v u a b, E v u a b → w v + a ≤ w u + b + 8)
    {k cut d : Nat} {v : V} (h : Back E cut k v d) :
    w v + d ≤ N+cut+8*k := by
  induction h with
  | @done k v d small => have := lim v; omega
  | step edge loss _ ih =>
    have := bellman _ _ _ _ edge
    omega

theorem noBound {V : Type} (E : V → V → Nat → Nat → Prop)
    (w : V → Nat) (N p q i delta r t : Nat)
    (lim : ∀ v, w v ≤ N)
    (room : N+p+q+8*delta < 8*i)
    (pos : 1 ≤ r) (starts : i+r ≤ t+delta)
    (v : V) (path : Back E (p+q+1) (r-1) v (1+8*(t-1))) :
    ¬ (∀ v u a b, E v u a b → w v + a ≤ w u + b + 8) := by
  intro be
  have := telescoping E w N lim be path
  omega

theorem powBound (n : Nat) (h : 16 ≤ n) : n*n*n+n+1 < 2^n := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases small : k=15
    · subst k; decide
    specialize ih (by omega)
    have h1 := Nat.mul_le_mul_right k (show 16 ≤ k by omega)
    have h2 := Nat.mul_le_mul_right (k*k) (show 16 ≤ k by omega)
    rw [← Nat.mul_assoc k k k] at h2
    simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one,
      Nat.pow_succ]
    omega

theorem room {p q i n delta m : Nat} (bits : p+q ≤ n) (n0 : 16 ≤ n)
    (index : 2^n ≤ i+1) (far : 8*delta ≤ p) (period : m ≤ n) :
    8*m*n*p+p+q+8*delta < 8*i := by
  have hi := powBound n n0
  have hp := Nat.mul_le_mul (Nat.mul_le_mul_right n period) (show p ≤ n by omega)
  have slack : p+q+8*delta ≤ 2*n := by omega
  -- Strengthen the small linear margin using delta ≤ p/8.
  have spare := Nat.mul_le_mul_left 8 hp
  rw [Nat.mul_assoc 8 m n, Nat.mul_assoc 8 (m*n) p]
  omega
#print axioms telescoping
#print axioms noBound
#print axioms room
end Vertical

```
