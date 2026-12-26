# Rotating two calls into a known infinite family

26 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/190#issuecomment-8089779209) · [50 inputs](../../results/size15-transfer/two-calls.tsv) · [24 certificates](../../results/size15-transfer/pairs.tsv) · [Lean](../../formal/FrontierResearch/Size15Audit/Pairs.lean)

## What worked

Among the 50 terms with two unary calls, 24 have infinitely many closed fixed classes under pure β. Three of these had UNKNOWN in the NEED column. No conclusion follows for the other 26 from this search. These 24 prefixes are disjoint from [the sixteen earlier transfers](../../research/claims/C033.md).

The important choice is where to split the operator. Move **both calls together** into B, abstracting any surrounding local names the calls need. Use A to supply those names at their original positions. This gives F =β A after B. Now try to prove infinitude for G =β B after A. If G fixes t, then F fixes A t. Applying B to A t recovers t. This one decoder works for the entire input, even when the two copies have different roles. Neither identity requires η. The [rotation lemma](../../formal/FrontierResearch/Size13Audit/Cycles.lean) handles all closed fillings.

### Example with unknown NEED

Row 2 uses δ = λu.u u and S = λz.δ. Set

    F x y = y (x (y (x S)))
    A t y = y (t y)
    B x y = x (y (x S)).

Then A (B x) reduces to F x. In the reverse order, (A t) S reduces to δ by discarding t S. Thus

    B (A t) y =β (A t) (y δ) =β y δ (t (y δ)).

The second copy still supplies t. The reduced body uses t and each abstraction uses its binder, so [Guard.infinite](../../formal/FrontierResearch/Guard.lean) applies. Merely marking either syntactic copy without checking the rotation could have selected the erased one.

## Evidence and bounds

For each candidate the [script](../../experiments/size15-transfer/pairs.py) cuts one subtree containing both occurrences under at most three local binders. It tries ordered subsets of those names containing every required local. It examines the starting expression and up to 15 complete developments in each direction, stopping when unchanged or when a successor exceeds 256 nodes. Each reported composition in Lean starts after the initial substitution. The TSV lists the remaining rounds, counting zero when the desired syntax is already literal. A, B and G use the same prefix notation as F. Each row number refers to the 50-input file, excluding its header.

Lean checks the actual pair of compositions by definitional equality after the indicated developments. The proof that a development preserves β-equivalence uses the parallel reduction theorem. Sixteen rotated terms satisfy the [head test](../../formal/FrontierResearch/Head.lean) and eight satisfy the guard test. The tests can overlap. We report only one certificate per prefix. The search is deterministic. A missed decomposition, a timeout or a rejected proof would give no negative verdict.

```sh
python3.12 -IB experiments/size15-transfer/check.py
python3.12 -IB experiments/size15-transfer/pairs.py
cd formal
lake build +FrontierResearch.Size15Audit.Pairs
lake env leanchecker FrontierResearch.Size15Audit.Pairs
```

The remaining task for these 26 is to find another proof or disproof. For example, when a necessary local parameter blocks the guard test, can a second rotation remove it while preserving both identities? Enlarging the scan alone cannot settle the spectrum.
