# Finite systems, comparisons and surviving classes

28 December 2026 · [First question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8147197980) · [Extension](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8147833561) · [Plan](system-plan.md) · [Review](../../reviews/commands28/controls.md)

[All finite systems](systems.md) shows that the one-row classifier law plus simultaneous solvability of any finite collection of recursive definitions does not force survival. [Equality tests](comparisons.md) adds comparisons on arbitrary inputs and a classifier row for each individual polynomial function. There are exactly two old solutions and one new solution in these algebras. Neither has the full application and abstraction operations of the [problem](../../research/problem.md). In particular no new β count is claimed.

The construction answers a question left by [the missed-lift test](feedback.md). A λ argument would have to use stronger properties than the listed ones. In the other direction, implementing these algebras with actual closed terms would have to account for every other closed input. The [review](../../reviews/commands28/controls.md) records the weaker finite tables and a dispatch obstruction involving genuine closed readings.

## Reproduction

Base main `2d6fe3160a8816a06a16f183d0a870122a509a89`, parent draft #196 `62fb06e5c55c26df491cd718e66771b41040e2c1`. Python 3.12.5 and Lean 4.33.1. From the repository root run

```sh
LEAN_NUM_THREADS=3 python3.12 -IB experiments/commands28/treechecks.py --build
python3.12 -IB experiments/commands28/treechecks.py --extract Real
```

[Replay](../../experiments/commands28/treechecks.py) · [Manifest](../../results/commands28/systems/checksums.tsv) · [Outputs](../../results/commands28/systems)

The first command compares the outputs below byte-for-byte, verifies source and transcript hashes, runs Lean with warnings as errors, compiles each final input outside the tree and checks it with leanchecker. Finite is the earlier version of [Tables](Tables.md) before the bad_parameter extension in FinitePlus. The other final inputs are [Real](Dispatch.md), [Rank](Rank.md) and [Redirect](Redirect.md). The last checks preservation of every finite tree observation under simultaneous collapse, and persistence through later rounds. It does not formalize the construction of the carrier, existence of the initial graph, termination or the range proof. Extract any named input to read the complete Lean source.

| Test | Scope |
| --- | --- |
| [Atoms](../../experiments/commands28/atoms.py) | Close the three-letter table under unary terms and compare with the nine proposed operations. |
| [Systems](../../experiments/commands28/systems.py) | In the first factor, generate one solution per system and verify every defining equation using partition refinement independent of the solver's graph comparison. Check the six review cases, H, 64 decorations on each of three residuals and four deliberately corrupted solutions. |
| [Independent depth observations](../../experiments/commands28/depth.py) | A separate reviewer used 9 hand-written systems, plus 1,000 each of sizes 4,7,12,24 with seed 20261228. Check 4,009 systems from observation depths 0 through 10, plus a separate atom smoke control. |
| [Comparisons](../../experiments/commands28/redirect.py) | After flattening and fixing first-coordinate labels, test the second graph with an independent pairwise unfolding check of the final comparisons and all original equations. Verify that every old equality survives each round. The check includes a counterexample to changing only one eligible node. |

**System limits.** For n = 1,2,3 enumerate every row built from four constant choices, each of alias,J,L,R with one variable operand and P,V on ordered pairs of variables. There are 10, 400 and 39,304 complete systems respectively. The 12,000 sampled systems have 4,9,20 variables, 4,000 each, with additional constant operands and seed 2804. Together with H and the six review cases this is 51,721 proposed solutions. The script also checks that the parameter in each of the three residual examples has 64 distinct root labels on the parameter. These extra runs are outside the 51,721.

**Comparison limits.** For n = 1,2, take references to the n unknowns, marker and e₀, and rows J, P, T or one of two types of ternary D, depending on matching of the two relevant first labels. This gives 75 and 26,896 graphs. In addition take 2,000 graphs each of sizes 5,15,32 with seed 2805 and all six constant nodes allowed as references. These 32,971 cases are supplemented with seven chains of successive collapses up to length 64. Here the T and D labels are a finite test alphabet. This is a control of the redirection lemma, not a simultaneous enumeration of both tree factors.

All enumerations above refer to the displayed finite grammar. Passing the controls alone decides no universal or λ-level statement.
