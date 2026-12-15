# Review of the two hidden streams

15 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7719253226) · [Proof](../notes/marked-answers.md) · [Trace](../experiments/marked-answers/trace.py) · [Counts](../results/marked-answers/trace.json)

## Proof and limits

The operator Z must be a zero for the orbit comparisons. Its reducts remain zeros by confluence. The two leading head contractions in [A108 §4](../notes/closed-choices.md#4-exact-control-on-zeros) can therefore be counted without losing the argument at a pending stop. The orbit test at a single x is already in A108. Independent review checked that a shared extra unfolding before comparison recovers x on different orbits and that the smaller stream comparison in a pending binder requires the induction hypothesis on open arguments. It suggested recovering G past both prefixes and the label obstruction on whole components.

A second review checked the change of representative in §4. Normalize the aligned pair only through the pending binders and retain the literal T tail. The initial D digits need not agree. Consuming one layer ensures that the subsequently copied D has a single digit. The argument works for every positive difference d, including a multiple of k. The earlier [directed proof](../notes/symmetric-proofs.md#4-an-infinite-case-missed-by-every-directed-proof-on-the-three-variables) concerned one spelling and allowed a one-way change to the anchor. No condition of closed finite exhaustion is used here.

For §3 the one-block kernel in [A105](../notes/joint-images.md#2-one-exceptional-equivalence-class) supplies the off-block inequalities. Inputs are paired by a closed constructor whose projections recover both entries. Overlap is checked by comparing the actual repeated digits, including the tester value. In the diagonal test at t = A the third clause adds B. Independent review confirmed the two queries are always in the same promised set for that exact t. Removing the third clause would violate the promise at t = A. This negative result concerns uniformity across restricted sets. For each t there is still a nonuniform classifier. We have no closed operator exhausting the two classes globally.

## Finite falsification

On Python 3.12.4 run `python3.12 -B experiments/marked-answers/trace.py` from the root. No packages or random inputs. Source SHA-256 `cc5799eb84c7e97b6fb8ab82ece986608ec31953ec2c1293bf4555eb477a13a0`. Output file SHA-256 `e4dd0824f1e6467f3386b59c5c5f6bbeb6cc4e87ec1e87dcb9e5c3d65a9ec3db`.

* 16 joins for the two tests, Z in Ω and Ω I, x in I, Ω, Ω I and I Ω, and G constantly x. Six readings of unequal digits with G constant at a different value. The values I, Ω and Ω I are pairwise distinct by confluence and their literal reducts.
* Nine pairs of open pending contractions with different D decorations allowed. Four initial exponents, eight stream increments and five moduli give 160 residue checks. Across the path checks all 500 β-steps are replayed with independent fresh names using [E004](../experiments/regular-separation/probe.py). The reduction code was also read separately.
* The finite model of §3 uses three classes for t and x and seven offsets −3 through 3. At common depth four, all 63 words have a constant suffix starting by digit eight. Checking all 3,969 ordered pairs gives 24 different words. This models the projected stream digits under the kernel hypothesis. It does not execute the classifier construction.

The trace is supplemental to the ordinary proofs. No new Lean or TeX work.
