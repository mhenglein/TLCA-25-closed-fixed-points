# Review of the state recovery test

17 December 2026 · [Proof](../notes/hidden-state.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7820765893) · codex/tlca-25-20261214 from 2b53cdc4351b64b319d61c937ec381948ba23193. Exact verified revision and release on [#150](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150).

## Independent checks

* A first attempt used a recursive argument carrying an omitted name and showed it could never be printed. This also follows from [Erasing arguments](../notes/erasing-arguments.md#1-the-test) in the case of constant abstractions. The new test allows use of both names, even when the visible and recursive templates differ only in the position of an application. Two independent readings obtained the obstruction for the list with arbitrary alternatives.
* Requiring immediate recovery would reject a genuine collision. The counterexample τ=a(n I), σ=a(n I) I uses the next application to I before recovery. A separate family requires arbitrarily many fields. The bounded test checks intermediate states as well, either by the argument in §2 or directly in the experiment.
* A reviewer challenged the extension to arbitrary D, especially a supposed mismatch **inside** another old wrapper. The child lacks the current local c on both sides, excluding either strict nesting. The terminal state has a nonnormal parent. Thus the cover cannot cross from it into that parent. For the next visible state use the nondecreasing sizes instead. A single site chosen before a copying reduction could be erased. The proof maintains the complete collection at a retained field until the path has been joined.
* For the sharpness example the first wrapper must stay outside the guarded expression. Independent review checked the scope of the free generators, preservation of the operand also at a reduct of F, and the minimum argument for the delayed tags. One dummy step suffices. The first payload field accounts for the one possible extra choice in decoding. All later fresh choices are too expensive.
* Final review checked the case of dropping n, the bound using the first recovery and the inverse history maps with the one-step shift. The semantic essentiality assumptions on D remain separate from the finite syntax test.

## Reproduction

Use the pinned toolchain with one Lean thread.

```sh
python3.12 experiments/hidden-state/trace.py | diff - results/hidden-state/check.json
cd formal
python3.12 ../experiments/hidden-state/trace.py --stdin | lake env lean --stdin
```

SHA-256

* [Experiment and stdin](../experiments/hidden-state/trace.py) 5c98ad77f28f8ca968f9d4806a1b8c10e08b9e166327ad2877e49b77bc51152b
* [Interning and substitution](../experiments/crossing-costs/trace.py) ccc9a09180f594e1a594dc8ea6784c8a515d31fdead90b60242174a3c641fa70
* [Results](../results/hidden-state/check.json) f899a3e8bafde9a194098d14a4e69a6fcc6709fad17b93c72503427194ec3476

Python 3.12.4 PASS. The sample has 82 neutral templates, including internal binders. All 6,724 ordered pairs agree with a separate bottom-up check of construction from a packet at offsets 0 and 2 out to 16 steps. The independent predicate checks every required intermediate state. Among them 122 first succeed at k=1 and 223 at k=2. A separate unary test uses k=1 to 18. These are bounded comparisons. The bound for arbitrary syntax uses the ordinary proof in §2.

For all 345 successes the script installs the two normal generators, compares both decoded payloads to repeated actual openings using independently supplied states, and tests the two reductions to the common field. It follows the delayed driver with a divergent tag through the head steps, verifying the arity sequence and the exact next call. The six reported examples include a separate k=7 control. I originally included σ=n, τ=a n in the positive examples. It failed the construction check. The visible state omits a, so this now has its own negative assertion.

Lean 4.33.1 stdin PASS. Do the three laws in §4 really transfer infinite histories after an arbitrary finite delay? Histories.inverse takes the laws on functions as hypotheses and constructs the inverse maps on paths, reporting Quot.sound. Histories.samePeriod checks the shifted map on any period without axioms. The forward map acts pointwise, and the inverse laws then preserve least periods. An initial induction needed the index equality (i+k)+1=(i+1)+k before applying the hypothesis. The λ-calculus verification of the laws, injection proof and count are ordinary arguments.
