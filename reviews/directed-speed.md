# Review of exact prices of literal returns

18 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7834258842) · [Counterexample](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7835046091) · [Graph](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7835368132) · [Argument](../notes/directed-speed.md). Branch `codex/tlca25-captured-arguments-20261217`, main base b93cc680, following [0afdc581](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/0afdc5810d489ec002e8822c24158ebbad551415).

## Boundary checks

1. A literal weak-head return can have arbitrary internal pushes. A directed β-proof P→*f P can also include internal reductions under binders or in arguments. The former is the hypothesis. For the latter a deterministic head prefix can leave a different tail which reduces to P. Using the original price proof with this weaker hypothesis would lose the upper bound. The example with a hidden state in [rate transfer](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/c96808be1085dd0556df81d029c97b856ac1ab28/notes/rate-transfer.md) illustrates why an unspecified β-equivalent tail is insufficient.
2. Projection is from the chosen trace over a given finite path to a reduct. The common descendant of arbitrary terms need not match histories on the way back. The [five-step failure](../notes/captured-arguments.md) still applies. For (2) the end of the chosen path is literally fⁿ P, so projecting it over complete developments gives a forward path on the free side of the price. The argument does not require the same short proof length on both sides.
3. A program can store an operand, discard it, use it more than once, or pass its proper reduct to a later event. The proof of the address lemma reads out the unshared environment only at the designated push that supplies the displayed operand. It needs equality at that time, and the persistent token on the inserted root before looking inside it. A later operator can have advanced by any number of contractions. A token which has reached a **consumed** lambda does not pass through that consumption. Propagating through it would give spurious edges.
4. A program with intervening pushes need not feed back through the pop found by the syntax lemma. Section 5 records a three-pop failure, with extensions of arbitrary length. Independently, a finite graph with arbitrarily low positive rate is possible even with all weights integral. The [queue](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/c96808be1085dd0556df81d029c97b856ac1ab28/notes/open-acceleration.md#6-why-the-chain-alone-does-not-prove-the-general-bound) contains just such a slow ray. Thus neither the finite computation nor the address lemma should be used to infer the general lower bound yet.
5. In the shortening regime the initial stack is exhausted without a new push between pops. A projection may hand off to an argument which has already been popped, since the actual argument is still a literal closed piece of the initial syntax. At a spine prefix one needs Uₕ₊₁ equal to the whole prefix to apply the size contradiction. Equality in β would not suffice. At a stored binder one must include v=0 and account for its dynamic entrance by projection. For v>0 one must use indices relative to the new binders inside S. Merely counting lambdas above the leaf could pick an unrelated binder.
6. A maximum score edge can involve a gap of several layers. At n a multiple of q, the crude bound in (4) can be exactly nr even at nonmaximal speed. The extra adjacent crossing fits because in the only remaining case the chosen source is the **last** slot. No assertion about the simultaneous scheduling of multiple independent tokens is needed. Each concatenation is one path with its actual endpoint as the source of its successor.

## Reproduction

From the branch root with Python 3.12.5 and Lean 4.33.1 run

```sh
set -eo pipefail
python3.12 -B experiments/captured-arguments/speed_check.py | diff -u results/captured-arguments/speed.json -
cd formal
LEAN_NUM_THREADS=2 lake build FrontierResearch
python3.12 -B ../experiments/captured-arguments/speed_lean.py | LEAN_NUM_THREADS=1 lake env lean --stdin
```

The [finite experiment](../experiments/captured-arguments/speed_check.py) reuses the de Bruijn syntax and independent literal substitution in [directed_check.py](../experiments/captured-arguments/directed_check.py). The first test computes the raw closure address and the selected binder, compares actual arguments with literal weak head, and runs unshared tokens on 716 returns with 172,464 pops. The one-layer colour calculation gives 7,608 earliest edges in total. Its price prediction agrees with 15,686 prices from the longer traces. Complete developments distinguish 425 already displayed and 2,039 still pending prefixes. The six padded failures have no path from the selected pop to its shifted copy. An initial fixture nested a block of pending operands instead of flattening them on the stack. The arity test caught this and the generator was corrected.

The separate spectrum test runs all 1,114 maps at widths through four and 294 requested fractions including nonreduced pairs at selected widths up to 17. It compares 165,596 further pops to the claimed suppliers and checks the closed price formula at 8,334 positive indices. These are [bounded controls](../results/captured-arguments/speed.json).

The [Lean stdin experiment](../experiments/captured-arguments/speed_lean.py) gives 20 axiom reports using at most propext and Quot.sound. `Corner.corner` proves the address lemma on de Bruijn syntax with arbitrary addresses and capture-free closed fillings under binders. `prefixBound` checks the self-containment contradiction given the nesting implication, and `blockBound` checks the index arithmetic. `Speed` takes an explicit graph, with hypotheses on consecutive edges, translated crossings, scores, and price as appropriate. It proves the upper and lower path estimates, pumping with spare layers, and nonattainment `strict`. The test `sequence` proves the exact formula given the recurrence. These checks do not formalize the machine simulation, projection theorem, extraction of the graph from β, or the entire classification.

SHA-256

```text
b38a0cdfc49d65923d14dd848183267d0e3adab67ff52b3c3896b498e888abd6  speed_check.py
eaa242d097fc894d3a64569882311d34a30d83579aac3a9d4b4129564591605b  speed_lean.py
1a0a6ce4ae7806b73a0305d10e688eb4223481914c2f442350fe47c5f5619c6b  speed.json
```
