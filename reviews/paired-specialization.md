# Review of the test at changing arguments

18 December 2026 · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7844277909) · [Argument](../notes/paired-specialization.md) · base d4884950548d59aa4b07041897e0db5a27994422 on `codex/tlca-25-20261214`

## Proof dependencies

The starting points are [relative variables](../notes/relative-variables.md) for a stationary parameter and [the two fillings](../formal/FrontierResearch/Recurrence.lean#L181) for ordinary open perpendicularity. The tree proof has a separate input at every branch word. A packet includes the whole tuple of arguments and must survive arbitrary work before the last supply. A state may itself contain an opposing packet.

* One reader checked the pending arities and the containment issue. Use d ≥ 1. After supplying t the first child still contains it under w. The number of operands of the final bound head distinguishes that head from U and I. Advance the **actual** state copies, including unsupplied operands. The same reader checked the strengthening with 2m−1 copies and divergent states. Confluence transfers cofinal avoidance to any spelling. Absence of short occurrences persists, while absence of a long run need not.
* A second reader checked the replacement and erasure equations. Bound all addresses encountered on both paths, including those later erased. Distinct words of the same state may have different W values. Only genuine copies of a given word must use the same variable. A single W_N with preimages at every greater level suffices. This need not follow merely from unbounded depth at the root.
* A third reader checked the auxiliary calculus. At an action looking inside a mask, extend the mask over the action. This requires the extra case [g] L in the mask grammar. Looking only at ordinary variable spines would miss this crossing. The two reductions on a triple of symbols agree by associativity. Ordinary β substitutions act only in the variable parts of the action rules and can replay after duplication.

The original idea of specializing to increasingly slow inverse pairs would have had to control the prices of the supplied proofs too. The direct test in §§2–4 uses ordinary β and requires no delay bound. The separate cancellation test in §6 uses confluence and purity to reflect inequivalence of the tags. The operator and its solutions use no new constants. The count-one control in §7 uses the earlier normal-generator list with the old variable retained and opposite prints equated. The new result uses this list only for illustrations and a counterexample to dropping the state condition.

## Reproduction

Use Python 3.12.4 from the repository root.

```sh
python3.12 -B experiments/paired-specialization/trace.py | diff -u results/paired-specialization.txt -
```

The [experiment](../experiments/paired-specialization/trace.py) constructs both children of the swap example with literal normal code and checks the pending prefixes with I, K and Ω as tags. It holds the exposed calls opaque to check the surrounding B, then checks each actual state argument by reduction. The quotas in the run test are 1 and 0, so only the first parameter is counted. A term of the form K a (opposite packet) supplies a deliberately dirty state. At the last two stops there are five copies under the binder to clean. All checked paths return the corresponding clean terms. De Bruijn substitution is compared at each step with the independent fresh-name calculation of [Regular separation](../experiments/regular-separation/probe.py).

The [record](../results/paired-specialization.txt) has 830 β steps. It includes 58 finite action graphs for the group of order three with 229 branching vertices. The test checks all successor steps to terminal forms in each of these finite examples, including duplication and erasure across a rule. The identity symbol remains a bare atom. There are also controls for actual supply of an expanded head, a bare occurrence, Ω states and the constant update I. The tests do not search arbitrary joins or assert normalization in general.

For the question whether a short occurrence can be created from a fully supplied term, use the pinned Lean 4.33.1 and the existing FrontierResearch library, with one thread.

```sh
cd formal
python3.12 -B ../experiments/paired-specialization/trace.py --stdin | lake env lean --stdin
```

`SupplyTest.redGood` checks preservation for the library's parallel β reduction closure with an arbitrary quota on each free variable, including nested binders and simultaneous substitutions. `cutLevel` checks the final substitution in the scalar result of the two vector equations assuming the indicated perpendicularity instance. Both report no axioms. The second check does not prove perpendicularity or construct the packet equations. These are focused checks of the ordinary proof, with no new library files.

[Q001](../research/problem.md) remains open. After external names are forgotten at a recursive call, even a complete arity test on the initial application may say nothing about the count.
