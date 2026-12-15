# Review of the commuting equations

15 December 2026 · [Proof](../notes/commuting-equations.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7731116215) · base `5e5a2279780bc8a6ca0fae2b695a4e6739b66d0a`

## Ordinary proofs

* The square list in §5 has a circular witness. The [initial query test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7731534941) also left a gap. On the two paths to a common reduct there is no reason for the argument of P to agree with that of Q. An independent search found no general alignment argument. The common fixed count question in §4 is retained separately from existence.
* An independent reading checked the unary version of [the guard](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7731611055). Even after exterior substitutions, a surviving query without a binder at its test must still have the specified ancestors. A closed observer ensures the later free head must come from one of the finitely many sites of the join. A subterm in an erasable position would not suffice. Applying a restored numeral to I twice demands all positions through the terminal variable even at zero. Thus different readings force different sites, with no bound assumed on the observers.
* Another reading checked the two drivers in §4. Both copies of d in d d are needed, possibly on consecutive descents. A restored mark in the body of an I digit stays variable-headed even after the driver has been substituted. Therefore an eventual repeated digit forces both parities, after which every driver digit is I. Projection supplies the coordinates of the query. No unrestricted pair expansion was used.
* A separate reading verified the argument of (3) including zero exponents, and suggested extending it to pointwise equivalent implementations. At Ω I all markers away from the exposed pair spine and terminal application can be ignored for the latter purpose. Applying the second test Ω K rules out a constant terminal operator. The terminal state normalizes even when the first entries contain arbitrary unsolvables. This is the part needed before substituting in an open productive program.
* In the positive example use a Y with the open fixed-point law to define q, as required by the use of i free. Only the weaker pointwise choice assumption is made in (3). Every translate of such a word choice misses the equalizer. The injection from §1 does not imply an existence theorem for joint solutions. All counts for unrestricted single equations in [the original problem](../research/problem.md) beyond 1 and countable infinity remain open.

## Arithmetic control

Question for Lean v4.33.1 through stdin, one thread from `formal/` with `lake env lean --stdin`. Do two simultaneous exponent equations at a pending application imply the stated lattice membership and exclude the offset (1,−1) even for horizontal and vertical words? Both statements pass with propext and Quot.sound only. No reduction, productivity, guard or general count proof is claimed in Lean.

```lean
import Std
namespace CommonShift
-- Compare two integer labels at a shared pending application.
theorem moments (a b i j p u k l : Nat)
    (first : i + k*a = p + l*a) (second : j + k*b = u + l*b) :
    ∃ z : Int, (i : Int) - p = z*a ∧ (j : Int) - u = z*b := by
  refine ⟨(l : Int) - k, ?_, ?_⟩
  · rw [Int.sub_mul, ← Int.natCast_mul, ← Int.natCast_mul]
    omega
  · rw [Int.sub_mul, ← Int.natCast_mul, ← Int.natCast_mul]
    omega
theorem distinct (i j a b k l : Nat)
    (first : i + 1 + k*a = i + l*a)
    (second : j + k*b = j + 1 + l*b) : False := by
  rcases Nat.le_total k l with h | h
  · have h' := Nat.mul_le_mul_right b h
    omega
  · have h' := Nat.mul_le_mul_right a h
    omega
#print axioms moments
#print axioms distinct
end CommonShift
```

## Finite checks

Run `python3.12 -B experiments/commuting-equations/trace.py` with Python 3.12.4. SHA-256 of [source](../experiments/commuting-equations/trace.py) and [output](../results/commuting-equations/trace.json) respectively

    2cfb7b7466547aad87f58847feaa2eee2999b4940024589162fed9b5a5f7b3ec
    5c352cb1d383f48e5b1b0a819baedb975292243800c64b1f45027c4cb54b8564

Use both the de Bruijn and fresh-name substitution implementations on every contraction. Test the open movement, guard identities and the curve i ↦ ⟨i,q(i)⟩ using the direct double driver for q. Check commutation with an open stream argument at each of the two starting tails. Use only β for the two-digit unfoldings, with one contraction for the double driver and two for the single driver. Test the guard at n = 0,…,15, both starts and four parameters including an open variable and two divergent terms. This makes 128 readings.

The first open-curve run froze a recursive call only at two binder depths. The composition crossed more binders and the run hit the interpreter recursion limit. The script now permits the unchanged recursive calls under 0 through 8 additional binders. Freezing only omits reductions. The final comparison tests literal equality after the chosen reductions. The 512-contraction cap for each segment would give UNKNOWN if reached.

The 31 words through length four on an open query give 15 distinct results, one per exponent pair. Compare lattice membership by divisibility and cross products to pairs of pending states within four blocks, for a,b from 0 through 3 excluding (0,0) and i,j,p,u from 0 through 4. All 9,375 finite comparisons agree, with 899 positive results. These deterministic tests cannot decide an unbounded count.
