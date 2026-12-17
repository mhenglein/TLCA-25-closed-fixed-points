# Review of updated inputs containing recursive calls

17 December 2026 · [Proofs](../notes/nested-state.md) · [Issue claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7822307493) · codex/tlca-25-20261214 from 0db304407a3f43a12370bfb54f4e74447bfaaa2f. Exact revision and release on [#150](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150).

## Adversarial checks

* A local example with an extra copy of the whole input established only that opposite calls can nest at an essential site. An independent construction using two coordinates gave an actual collision. I adapted it to the one-coordinate driver and direct normal decoder of §1. A second review checked the word proof and supplied the repair for the exact tuple compiler. The term interpreting its own program's output need only compute the **normal** tuple, so no assumption of directed reduction to arbitrary nonnormal syntax is involved.
* The merger takes place under the input binder. Unlike an equality of applications to every closed term, this yields an equality of fixed points by β alone. It refutes separation for a particular construction under (A),(B). The independent count for this operator is ℵ₀. The earlier theorem with (C) is unaffected.
* For §2 the independent-of-state unary case is already in [Open transport](../notes/open-transport.md#1-a-lifting-test-and-its-limitation). The visible state may now matter, and several calls can update differently. Independent review checked the continuation reduction, the argument at a free terminal, the open weakening and the use of the earlier guard lemma. The terminal recovers an η-expansion. The proof uses at least one application of F to eliminate that expansion.
* For §3 an independent check covered the constructor with two fields, scope of the hidden expression under the new binder, mark placement at a join, and the adjustment of G to long outputs. The known [omission argument](../notes/erasing-arguments.md#3-simultaneous-equations-with-arguments) selects bound variables, and the [earlier hidden-state test](../notes/hidden-state.md#1-operator-and-test) requires specific wrappers. Here the projection can itself be an application and the open equation is required. One fixed point with a closed zero coefficient suffices.
* The argument for §3 uses normality twice. Cutting a recursive call inside a visible argument might spoil the template. The same danger arises when replacing an inert mark. The example at n Ω found in review falsifies the second inference for general templates. It does not refute the theorem with its actual hypotheses. A further independent read-through of the note and code found no gap.

## Reproduction

Use the pinned toolchain with one Lean thread.

```sh
python3.12 experiments/nested-state/trace.py | diff - results/nested-state/check.json
cd formal
python3.12 ../experiments/nested-state/trace.py --stdin | lake env lean --stdin
```

SHA-256

* [Experiment and stdin](../experiments/nested-state/trace.py) 0554839283c430ec94ba8b951015c1a494dcdfa0923c6655c0fc5569f937fd30
* [Interning and substitution](../experiments/crossing-costs/trace.py) ccc9a09180f594e1a594dc8ea6784c8a515d31fdead90b60242174a3c641fa70
* [Output](../results/nested-state/check.json) 06f1b28bc9d77443db680bb01a1599f836da24b6008a4df09e305f19c6762f88

Python 3.12.4 PASS. Direct named substitution rejects capture. The explicit L,Xᵤ,T openings take 18,18,9 individual β-steps. The two paths from applications to fresh z reach literally identical syntax in 27 and 36 steps. An independent parallel reducer enumerates all 19,608 first-round edges from the 1,365 words through length five, allowing idle steps. Each endpoint passes the constructive completion test. Six further examples compare the packet update at two functions and three labels including a free one. No random choices.

Lean 4.33.1 stdin PASS. Does the per-letter completion property suffice to complete a reduction of any length from any finite word? Nested.cofinal proves this from the assumptions that letters are syntactically non-abstractions and every parallel reduct of a letter applied to a word can reach a word. It uses the library parallel relation and rectangle lemma and reports only propext and Quot.sound. The specific per-letter hypotheses for the two implementations, the program recursion argument, projection and template tests and all counts are ordinary proofs. The Python test uses only the explicit implementation.
