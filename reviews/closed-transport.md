# Review of the reverse rate at closed actions

17 December 2026 · [Proof](../notes/closed-transport.md) · [Plan](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7806522859) · [Programs](../experiments/closed-transport/trace.py) · [Counts](../results/closed-transport/check.json)

**Status.** The λ results are ordinary proofs, including the uniform finite-family limit. TLCA 25 stays open. The question left by [Open transport §5](../notes/open-transport.md#5-where-closed-substitution-still-matters) is answered at linear scale. An unbounded difference below that scale on the reverse side remains possible as far as these arguments show.

## Attacks and dependencies

* The [open-label construction](../notes/open-labels.md#1-necessary-open-equations) and [guarded stage argument](../notes/erasing-arguments.md#2-guarding-a-variable-gives-a-closed-injection) supply the earlier method of cleaning a join. Three independent attempts confirmed the literal two-path argument here. In particular one cannot infer (1) by substituting an arbitrary zero once and restoring its name everywhere, since the surrounding program can produce copies of that same syntax. The two histories and the cumulative check address that problem. All stages can return the same raw output even when a certificate mentions a stage past the first success. A decoder giving only the right β-class would leave an extra price in (4).
* An attempted list counterexample to reverse invariance had a repeatable anchor and a bridge at its actual input. Those literal links themselves permit simultaneous substitution in every layer and give a bounded price on the other side. The general theorem permits a different bridge for each block length, so repeating the attempt with costlier emitted aliases cannot create a positive rate gap either.
* Review of §§1–3 checked the lower bound by taking repeated letters, the zero-price transfer, arbitrary words and the lag in the two compositions. The comparison with identity in §3 was narrowed to agreement on all **fixed** classes of H. The example has proper cycles on which identity and H differ. [Moving cut §§5–6](../notes/moving-cut.md#5-changing-the-operator-on-open-inputs) controls the forward direction at a particular family and gives both rates at open cuts. The new comparison allows pointwise laws throughout in the reverse direction.
* An independent review of §§4–5 checked the selected-coordinate converse, failure of open equality at the normal-generator list, and the first-binder calculation at a nonnormal pair. The serial lower bound applies to the literal operator with the initial wrapper round. The template alone costs 3n. The opposite-direction divergence control uses only the increasing minimum size of reducts. Its rate calculation uses uniqueness on **every** power. It does not infer zero forward rate from uniqueness on the first power alone.

## Checks

From the repository root run

    python3.12 experiments/closed-transport/trace.py | diff - results/closed-transport/check.json
    cd formal
    python3.12 ../experiments/closed-transport/trace.py --stdin | lake env lean --stdin

The finite model for the waiting stages uses two selectors for failure and success, with all 25 ordered pairs of five sample terms including open redex bodies under binders and divergent terms. It checked the 50 transitions, 550 head steps, 590 selected guard steps and 50 literal outputs. An initial trace took four steps to expose the program instead of three. The corrected trace isolates application to I and strips only the added guards. The separate nonnormal serial control follows 924 developments for n = 1 through 24, with a sample divergent field. These controls implement neither an unbounded proof search nor the self-referential interpreter.

Lean stdin checked the direction and accumulation of the charges in (4) against the repository's parallel β relation. The initial version used unavailable library declarations. The final version proves substitution on both kinds of path and uses an explicit list relation. In `blocks`, X is the tuple, Y is G(X), the rows of U have open paths at budget c to the corresponding rows of P, and each P applied to X is reached from Y. If each component of Y compares to X at b then the whole composition on X compares to X at c plus the list length times b. The printed dependencies are propext, Classical.choice and Quot.sound. The code checks this implication, leaving the supply of the paths and the limiting argument to §§1–2.

**Next test.** Seek a pooling of the open paths for different powers in (4). The admissible rearrangements must keep the uncharged endpoint of each component available at the same spelling. A common β-class on the periodic promise is weaker than the hypothesis used here.
