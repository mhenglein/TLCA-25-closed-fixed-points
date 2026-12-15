# Review of moving all inputs to complete orbits

15 December 2026 · [Proof](../notes/complete-orbits.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7730452900) · base `d72ea8909974c28608713ccb67074deefd0a7cde`

## Ordinary proofs

* An independent reading of the extension construction supplied the decreasing-index rule and the finite cutoffs. An earlier version used auxiliary complete orbits to refute false alarms. One missed point suffices. The sole purpose of a cutoff is to contradict a finite certificate. No assumption about the value of a name failing to receive a final order is needed.
* In the [initial extension sketch](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7730837688) the finite lookup required totalization. An arbitrary totalization might distinguish equivalent names on divergence. The written proof first applies equivariant extension with integer translation and an identity target, using the clause requiring no properness. A second reading confirmed this use, orientation of the shift, direct code and finite trace bounds. Only the anchor values are prescribed in that criterion.
* Independent inspection of the [lift test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7730606101) confirmed that the constant payloads exhaust the fixed multiset if one varies. The nonuniform choice of two unequal values occurs once before iteration. Direct realization of the next link works before computing the kernel. The converse can change J and need only fix the fixed points.
* A separate reading gave the stronger infinitely-many-rows hypothesis in §4. A binder at one filling forces binders at that filling in every later row. A single zero in the first row would give no contradiction. The same reading checked that the stored closures never enter the parameter, even for positions selected after arbitrarily long prefixes. The proof for a finite chain obtains one constant factor for all indices. It gives no classifier on the fixed promise. No result settles the original count.

## Two auxiliary Lean tests

From `formal/` with Lean v4.33.1 and one thread, send the following to `lake env lean --stdin`. The initial iteration sum left an unsolved successor case after simplification. Explicit congruence below passes. Both axiom reports list only propext and Quot.sound. This checks the contrary cutoffs and the arithmetic contradiction after reaching a variable head. It does not formalize the schedule, λ-reductions, fixed count or timing arguments.

```lean
import Std
namespace CompleteOrbitTest
variable {X : Type} (f : X → X)
def step (f : X → X) : Nat → X → X
  | 0, x => x
  | n+1, x => f (step f n x)
theorem add (m n : Nat) (x : X) :
    step f (m+n) x = step f n (step f m x) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg f ih
theorem missed {q : X} (inj : ∀ x y, f x = f y → x = y)
    (miss : ∀ x, f x ≠ q) (m n : Nat)
    (eq : step f m q = step f n q) : m = n := by
  induction m generalizing n with
  | zero =>
    cases n with
    | zero => rfl
    | succ n => exact False.elim (miss _ eq.symm)
  | succ m ih =>
    cases n with
    | zero => exact False.elim (miss _ eq)
    | succ n => exact congrArg Nat.succ (ih n (inj _ _ eq))
theorem cut {q : X} (inj : ∀ x y, f x = f y → x = y)
    (miss : ∀ x, f x ≠ q) (s p u : Nat) :
    step f p (step f (s+u) q) ≠ step f u (step f (s+p+1) q) := by
  rw [← add, ← add]
  intro eq
  have := missed f inj miss _ _ eq
  omega
theorem arity (k : Nat → Nat) (r : Nat)
    (h : ∀ n, r ≤ n → k n = k (n+1) + 1) : False := by
  have bound (m : Nat) : m + k (r+m) = k r := by
    induction m with
    | zero => simp
    | succ m ih =>
      have := h (r+m) (by omega)
      rw [← Nat.add_assoc]
      omega
  have := bound (k r + 1)
  omega
#print axioms cut
#print axioms arity
end CompleteOrbitTest
```

## Replaying finite controls

Run `python3.12 -B experiments/complete-orbits/trace.py` with Python 3.12.4. No random input. SHA-256 of [source](../experiments/complete-orbits/trace.py) and [output](../results/complete-orbits/trace.json), respectively

    9257700c6fe7c48aed81d5f7928462bb1d4eedec5b96d9820b1ecbb673831821
    94aa0a90e1a7c61fccaf0e8039c07433e0d781a69a634004c2fa1853a47570ef

Every contraction is checked by de Bruijn substitution and independently using fresh names. Use six operators and six inputs including a free index under a binder and Ω. Check T(S_{f x}) against one advance inside Sₓ, both shift composites to the required precision, one decoder step at Ω and the constant-predecessor control. Formula (2) has finite tests for all 288 functions on sets of size 1 through 4 with positions 0 through 4. Compare connected components in a layered undirected graph against direct pair iteration to a repeat or equality. Recorded triples give function count, comparisons and agreements of the input points. All 108,900 comparisons match across the two methods. These tests say nothing alone about unbounded searches.
