# What the cut test checks

16 December 2026 · [Argument](../notes/labelled-cut.md) · [Issue 150](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7766039287) · [Source §96](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/17d16f16c92004b8d452559516f180c16d493237/notes/overnight-coupled-r2.md#96-draft-checkpoint-on-ranks-at-an-intermediate-input)

Base 8dc6b292fa389d6daf0f81936648dd1e1b938803. This is a review of a proposed added instruction for the printer. The mathematical argument assumes the earlier construction and its projection lemmas. It has no end-to-end formal verification.

## Failure modes

* A join at the chosen cut can raise ranks. An independent review of the forward comparison, including §§1–4 as written, found that the direction needed can be retained at a supplied stop. The important requirement is that a mark encloses the wrapper, not just some descendant. Mark the entire operand afresh. Its other copies may appear anywhere in other payloads.
* The competing path can be arbitrarily long. The cost used for selecting the old wrapper is the cost of the direct comparison from the prescribed stop plus the auxiliary conversions. Supply these paths in the test. Neither a uniform bound over all future splits nor separation in advance was assumed. Prepending the direct early exposures checks the use of the same excess further down.
* A new high binder on a later walk could be created from low nodes. A certificate requires a bit already on a high node of the early input to reach a future binder. Completing the observation only after this event, and using cofinal completion again after any additional reductions, is essential.
* Project through the cut prefix first. Counting all the freshly prescribed opening steps as residuals below the cut would incorrectly use a rank bound on them. Complete only in the suffix.
* Positive drift of a simulated active history can overestimate actual excess. The finite graph test rejects a positive cycle, with no conclusion about realizability in that case. It never infers a third class from that cycle. A separate independent reader checked the height and graph arguments and flagged the order of choices. The fixed comparison budgets explicitly exclude the later window certificates. The reachable overflow variant also incorporates the suggestion to start only from possible minimum displays.

## Finite controls

Run the [trace](../experiments/labelled-cut/trace.py) with Python 3.12.4 from the repository root. No random input or packages. The 400-step cap in the gate check raises an error if exhausted.

```sh
python3.12 experiments/labelled-cut/trace.py | diff - results/labelled-cut/check.json
shasum -a 256 experiments/{fixed-descent/control,regular-separation/probe,labelled-cut/trace}.py results/labelled-cut/check.json
```

The [result](../results/labelled-cut/check.json) counts 309 contractions with ordered histories. Their erasures agree with the existing de Bruijn and fresh-name implementations. This cross-check concerns the ordinary terms only. The ordered histories use the new implementation of (219).

* At a constant index and print replace I inside a generator print by (λu v.I) y z on the two operand variables. On the direct path erase it before taking the operands. On the competing path expand first, duplicating both operands in the new payload. Check presence of the numbers in both places, exact labelled equality of the two original cuts before joining, and equality of the full labelled arms after the two erasures. Test Ω, K, I Ω and I applied to another free variable. This accounts for 68 steps. The generator is a simplified control, with no use of list injectivity.
* For seven SK trees follow the checking argument of (227) to the next literal P before applying the program. Check that the two omitted numbers are absent from the **entire** new child, including its application root. Check coverage by the current and next Q words and compute c = 18 on all seven. The ordinary argument for the subsequent application to F is separate. No self-referential printer is evaluated.

```text
1c03f70510886297db14587b6895ff2f92c82421b957fd85aa470a9b2366ec0f  control.py
d410c4978ede2e9ac681f66f6e0c35c59d3935a39b7415149bd6c11fbe77f67b  probe.py
f97970e1df65949da775ca1ba1a7a3f1b2446678761fa2c47acd88dce53fc765  trace.py
52e55ea9f78813629ce70b177e961948a833eaafcc603e797391afdce5208c7e  check.json
```

## Arithmetic check

Use `LEAN_NUM_THREADS=1 lake env lean --stdin` from `formal/` with Lean 4.33.1. Does the second pricing suffice for a uniform excess bound, and does stepping back by ℓ require infinitely many high-input certificates? Here q′ is the new terminal rank after pulling back, and P k in the second check stands for existence of a low cut at k with the invariants. Both checks passed. Lean reported propext, Classical.choice and Quot.sound for stepBound and propext and Quot.sound for window. These are the arithmetic implications only. The transfer, the last-binder comparison and existence of low cuts are hypotheses.

```lean
import Std
theorem stepBound (c e t l q q' K : Int)
    (hc : 0 < c) (ht : 0 ≤ t) (hl : 0 ≤ l)
    (rank : c * (e - 1) ≤ q) (budget : c * e ≤ K + 2*c)
    (transfer : q + c*t - c*l ≤ q')
    (last : 0 < t → q + c*(t-1) ≤ K) :
    c * (e+t-l-1) ≤ q' ∧ c * (e+t-l) ≤ K + 2*c := by
  have cl := Int.mul_nonneg (Int.le_of_lt hc) hl
  simp only [Int.mul_sub, Int.mul_add, Int.mul_one] at *
  by_cases h : t = 0
  · subst t
    simp only [Int.mul_zero] at *
    omega
  · have hk := last (by omega)
    omega

theorem window (l r k : Nat) (hl : 0 < l) (hr : r ≤ k)
    (P : Nat → Prop) (start : P k)
    (shift : ∀ j, r + l ≤ j → P j → P (j-l)) :
    ∃ i, r ≤ i ∧ i < r+l ∧ P i := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases h : r+l ≤ k
    · exact ih (k-l) (by omega) (by omega) (shift k h start)
    · exact ⟨k, hr, by omega, start⟩
#print axioms stepBound
#print axioms window
```
