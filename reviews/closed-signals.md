# Review of fixed-point tables and closed signals

18 December 2026 · [Argument](../notes/closed-signals.md) · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7825571837) · [Program](../experiments/closed-signals/trace.py) · [Output](../results/closed-signals/check.json)

## Question and result

Could the assumed finite classification, substitution on actual terms and simultaneous operations on every label alone yield two recursively inseparable signals with guaranteed fixed answers? The signal argument would exclude finite counts above one. An arbitrary nonterminating history need not be fixed. The model here is an obstruction to arguments valid with the stated additional equations. In particular it gives no contradiction in pure β. There is also a pure β obstruction for the indicated attempt to represent the model by list labels.

The new count is simultaneous for every nonempty word, including when its transformations do not share a fixed label or are noninjective. The predecessor in [Literal exits](../notes/literal-exits.md) has one letter acting as identity. The earlier [two interpretations](../notes/fixed-portfolios.md#two-coordinates-give-an-enumerable-theory) concern a subalgebra of a square. Neither the extra contractions here nor identification of two ground data by a signature are β rules.

## Falsification and repairs

* Rigid operation letters with saturated ground equations admit alignment on open exits as in [Exit diamond](../notes/exit-diamond.md#4-symmetric-proofs-and-several-exits). Allowing all rigid-headed equalities true at the actual closed interpretations would already include h t = h(h t) for every fixed answer t. That shortcut assumes the information being sought. The construction instead gives rules from the prescribed tables, without testing all λ-terms for membership in a completed theory.
* Counting a terminal occurrence only at the starting colour fails. With 1 and 2 exchanged take t = h b₁ and the join there with h² t. The value is 2 but the only terminal occurrence is b₁. A table output with nonzero colour can also contain a zero-colour argument of infinite depth. Stop at the first permanent root of the terminal application, before entering that argument.
* An arbitrarily long display at the input is insufficient to approve a stream with the proposed default. The distinct defaults and compressed joins of §3 pass the counterexample check. Moving the cut to the common reduct removes the need for a computable bound on suffix lengths restored inside names.
* Stripping by all inverse functions is not uniform on an infinite alphabet. Two constant transformations already defeat unique inversion. Certifying a sequence of suffix values handles that case. No test for injectivity is made.
* A projection in the tables must require even its ignored input to be named. Valuation alone cannot show this since a failed history has the same infinite word as a successful one. Certification by S excludes bare saturated g at the root. Confluence and the literal g step then require both names.
* A literal distinguished representative in each block does not imply the earlier singleton test on all its members. The universal printer in §6 uses [compileRed and decodeRed](../formal/FrontierResearch/Generator.lean#L52) rather than reduction to an unspecified representative. The newly tested invariant persists through arbitrary finite paths of rigid constructors and through the infinite leaves.

Independent read-only checks covered the restoration at hidden infinite operands, the multi-letter cut and suffix construction, the polynomial argument, and the history with nested pending supplies. Another reader reviewed the assembled argument, including the independence of the two stops and the absence of a pure β count. The review led to the explicit suffix annotation in §4 and the stopping convention in §3. These are ordinary proofs conditional on the cited earlier interval, mask and list results where used. No proof that all of these operations admit the same realization without the extra equations is offered.

## Reproduction

From the repository root with the pinned Lean toolchain available use

```sh
python3.12 -B experiments/closed-signals/trace.py | diff -u results/closed-signals/check.json -
cd formal
python3.12 -B ../experiments/closed-signals/trace.py --stdin | lake env lean --stdin
```

The finite checks use de Bruijn terms with a separate named check of β substitutions. On the sample of three names the two nonzero names are exchanged. A direct reader of the tested syntax independently predicts the result of contextual reductions. Only the explicitly justified seed contraction is installed for S on that graph. Search uses six steps on the first side and six plus the period on the second. The graph includes undefined rows, an ignored undefined operand, duplication and a hidden infinite prefix. Absence of a bounded join alone would be inconclusive.

Python 3.12.4 passed 186 period queries with 256 common endpoints, including 109 nonzero comparisons. It checked 540 histories with pending binders, 360 unequal-parameter drift readings, 156 polynomial evaluations, 1,020 words for the rotation and suffix equations, 180 literal word actions and 15 joins with different intended defaults. The clone counts enumerate finite truth tables and restrictions. They are not a search over all λ-programs. The earlier single-letter interval experiments were not counted again.

Lean 4.33.1 through stdin passed `ClosedSignals.cut` and `ClosedSignals.exhaust`. Both print only `propext`, `Classical.choice` and `Quot.sound`. The former checks the length bound from noncrossing of translated intervals and the initial unit-prefix condition. The latter proves exhaustion from backwards transport of depth, the strict drop implication, growth on the word arm, preservation of namedness towards sources and a threshold rule. The extraction of the trace, all syntactic hypotheses, the extra theory, the history and the transfer obstruction are **not kernel checked**. No library expansion, full formal replay or publication build was performed.

**Next test.** For a moving list token a true shift of the first disagreement must retain the same external argument visits up to its entry on both paths. Different first slots and a computation continuing out of a nonclosed site would each invalidate the interval comparison used here. The full question stays open.
