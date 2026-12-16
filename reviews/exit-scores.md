# Audit of the first-exit scores

16 December 2026 · [Proof and bounds](../notes/exit-scores.md) · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7772301825) · Base eabc0b9

## Independent checks and scope

The first control from an independent construction used a register t with update B(t) and the same P on both sides of every link. The signed difference was q/(1+q), by the geometric series with the j-th register Bʲ(P). That exhibits infinite support but gives no undecidability. The note uses a bit test on a changing index instead. The back links certify the changing states using (3). A second reader checked the raw head stops, the need to pass a explicitly, positive level coverage, and the bit formula. A separate algebra check ruled out cancelling 1−q by setting q to one in a formal series.

In particular the current triple of facts is simultaneous.

1. There is one fixed operator for all rows of the table, at any **chosen** delay N.
2. P and S are distinct. The comparison uses a pending Ω against an abstraction on the other side, then strict descent in a common reduct. It is not a measurement of bounded search.
3. Both terms across the designated contraction are in P. These are first hits in specified expansions, without an assumption of shortest paths or a claim about an invariant of β-classes. Counting exits to an unprinted class after its separation is different.

For the limit claim an independently checkable estimate is that the first n bits in the rounding mode have sum exactly the floor of the sum of the first n rationals. This loses less than one in total. The positive weights of the resulting averages sum to one by the derivative of the geometric series on 0 < q < 1. For the last mode nₖ₊₁ = nₖ², so both the earlier contribution and the bound on the later tail tend to zero at the stated q. No oracle for convergence is used in the bit generator.

## Is finite support equivalent to a constant tail?

Yes for the coefficient differences, after the common shift. The following check in `formal/` via `lake env lean --stdin` passed on Lean 4.33.1 with `propext` and `Quot.sound`. The first draft failed to keep the required lower bound in induction on a proof of ≤. Induction on the natural index with a separate equality case sufficed. No analytic or λ-calculus claims are part of the Lean check.

```lean
import Std

def jumps (b : Nat → Int) (n : Nat) : Int :=
  match n with
  | 0 => b 0
  | k+1 => b (k+1) - b k

theorem partialSum (b : Nat → Int) (n : Nat) :
    ((List.range (n+1)).map (jumps b)).sum = b n := by
  induction n with
  | zero => simp [jumps]
  | succ k h =>
    rw [List.range_succ,List.map_append,List.sum_append,h]
    simp only [List.map_singleton,List.sum_singleton,jumps]
    omega

theorem support (b : Nat → Int) (N : Nat) :
    (∀ n, N < n → jumps b n = 0) ↔ (∀ n, N ≤ n → b n = b N) := by
  constructor
  · intro h n l
    induction n with
    | zero => rw [show N = 0 by omega]
    | succ k ih =>
      by_cases e : N = k+1
      · rw [e]
      have a := h (k+1) (by omega)
      have d := ih (by omega)
      change b (k+1) - b k = 0 at a
      change b (k+1) = b N
      omega
  · intro h n hn
    cases n with
    | zero => omega
    | succ k => rw [jumps, h (k+1) (by omega), h k (by omega)]; omega
#print axioms partialSum
#print axioms support
```

## Finite controls

From the repository root run

```sh
python3.12 experiments/exit-scores/trace.py | diff - results/exit-scores/check.json
```

The [fixture](../experiments/exit-scores/trace.py) uses the actual two generators with one alternating row, taking the index as j. For N = 0,1 it checks P and S openings, the stored contraction, the two orders of the first link, and six selected displays including both branches per delay. All 220 β-steps use both de Bruijn and fresh-name substitution. This control checks a particular decoder and does not implement the universal table or a proof of separation.

The algebra check enumerates 48-bit truncations with two common corrections and three delays. It includes the compensating coefficient where a finite word is extended by zeros. The [result](../results/exit-scores/check.json) includes 3,528 coefficient checks and 144 exact rational comparisons. It does not infer an infinite tail from a finite one.
