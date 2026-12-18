# Review of the two weights on a route

18 December 2026 · [Argument](../notes/release-balance.md) · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7842346547) · base 8564dbc28ead9e2fd843c99afc90bceb4b24d95c on `codex/tlca-25-20261214`

## Dependencies and checks

The question is whether the succession of departures suffices to authorize all fixed inputs except the protected one. Compare three uses of weights.

* The original negative trial in [Meeting prefix](../notes/meeting-prefix.md) excludes an infinite agreement with the route of that **proof**. The strict split estimate also uses the normalization allowance in [Nested cuts](../notes/nested-cuts.md). An independent reader suggested extending both routes through the disagreement. This avoids needing uniqueness for paths to the same redex. Use labelled confluence to check the application mark before applying the ordinary box estimate.
* The original decoder pays at each immediate operator child. The stronger decoder pays at every node. The proof for the latter does not apply the three-choice estimate to that decoder. A second reader checked the accounting on the old continuation and the other displayed slots. An auxiliary path starts at an actual raw print. Its reset reading could be higher even though it was already on display.
* An independent test found that a zero initial assignment refutes growth at successive back steps. The result increment at an application does not charge the q occurrence substituted by g. The corrected proof compares positive assignments across arbitrary finite zigzags, giving one factor for all sibling measurements. The separate descent on the tag can still start from zero on raw prints.

## Replay

Run from the repository root with Python 3.12.4. No random choices or downloads are needed.

```sh
python3.12 -B experiments/release-balance/trace.py | diff -u results/release-balance.txt -
```

The [experiment](../experiments/release-balance/trace.py) uses de Bruijn and independent fresh-name checks in [Regular separation](../experiments/regular-separation/probe.py) and the additive labels of [Gate intervals](../experiments/gate-intervals/trace.py). Both unweighted endpoints must agree. For the measurement it uses literal D, f, g with constant I test payloads. It never needs to run a payload. These test payloads do not satisfy the fixedness specification. It covers the four-step back block, two recursive head steps, movement through two fronts and the weight of the retained application. The first ten columns through row four are checked at speeds one and two, and eleven columns through row three at speed three with weights cycling from one to seven. The control has zero weights. Three closed terms are decoded with two guard lengths. The [result](../results/release-balance.txt) covers 997 contractions, 270 under binders and 134 paid nodes. It does not run the trial recursion or exhaust the proofs.

For the isolated arithmetic and descent questions use the pinned Lean 4.33.1 with one thread.

```sh
cd formal
python3.12 -B ../experiments/release-balance/trace.py --stdin | lake env lean --stdin
```

The initial strong induction identifier was unavailable. Ordinary induction with a strict upper bound suffices. PASS on all five declarations. `noRun` and `noMonotone` use no axioms. `isolation`, `strictExit` and `separate` list propext and Quot.sound. They test the maximum at the split, the strict exit bound, descent given a cheaper successor, failure of column monotonicity after a suffix and a constant factor, and the different-speed comparison. None implements λ syntax or supplies the hypotheses.

[TLCA 25](../research/problem.md) is open. Infinitude here is for the indicated extra conditions. Unrestricted trials have a different control program.
