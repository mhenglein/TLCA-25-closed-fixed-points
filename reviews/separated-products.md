# Review of products and open substitution

18 December 2026 · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7853354321) · [Proof notes](../notes/separated-products.md) · [Replay](../experiments/separated-products/replay.py)

Base 9e46c72bd55931f8ba2dcd94ec911536f13d4e1c on codex/tlca-25-20261214. The product and open-substitution arguments are ordinary proofs. Neither supplies a count above one on all closed terms.

## Independent checks and changes

* A first challenge to the infinite product gave an alternative counter to reindexing using tests which distinguish streams by Booleans. The final test 2 handles different programs with **all** numeral outputs the same. The optional Boolean count in §3 compares multiple occurrences.
* A separate review of the permanent-wait case checked self-reference, marks in operands, reverse orientation, the finite expansion, and cancellation at a common index. It pointed out that test 1 is exact without commutativity by two-sided multiplication and that a fresh tail excludes zero for any word. In §3 we minimize over all slots together. The second construction uses a nonunit from the first one.
* The open proof was checked separately for the shifted recursive input, open operands reaching a join, and realization versus extension. The initial idea to use a cut for q was replaced by a least endpoint, using the actual last head supply. Both reviews caught the same imprecise description of (1). Only one constant-function argument is inserted in each open arm before the reply. The calculation in §1 now displays those arms explicitly.
* In (4) no substitution for y is made before the collision test. A comparison involving local binders gives an equation with extra free names after those binders are opened. Closing the extras still leaves y free. In (9) there is no argument for this equation at a free y from its closed instances.
* The Boolean conditions are chosen **before** T. The test can preserve any given such list, in a separate extension for each V. A theory can acquire extra equalities. The specific exhaustiveness clauses prevent extra closed fixed classes. They give no conversion back to β for arbitrary equations.

## Executed checks

Python 3.12.4, deterministic. From the root run

```sh
python3.12 -B experiments/separated-products/replay.py
```

PASS for 25 direct-key packet and shifted recursion tests, with supplies at open and closed terms including Ω, and 125 instances of the precomposition and constant-anchor equations. Each β step uses indices and an independent named contraction. These paths check the displayed contractions, not an unrestricted normalization claim. On words of length at most two with three letters, three stream tags and initial offsets from 0 to 2, independent stops through index 4 agreed with simultaneous expansion there on 8,281 ordered pairs, with 1,714 inclusions. Two stream tags have identical data. The support and length control confirms loss of a multiplicity. This is a finite test of the comparison of formal words only.

The Lean question was whether the open recovery excluded in §5 really would transfer to two **closed** solutions and then contradict their distinct label values. From `formal/`, using the pinned toolchain and one thread, run

```sh
python3.12 -B ../experiments/separated-products/replay.py --stdin | lake env lean --stdin
```

PASS with Lean 4.33.1. `FrontierResearch.SeparatedProducts.noRecovery` reports only `propext`, `Classical.choice` and `Quot.sound`. It uses the direct key, [Generic.transfer](../formal/FrontierResearch/OpenFixedEquations/Generic.lean) and [Compact.same](../formal/FrontierResearch/OpenFixedEquations/Compact.lean). For any tuple of closed dᵢ and any term m in corresponding slots, g(S z) cannot equal m with S(dᵢ(S z)) in those slots openly, assuming the library's ¬ Infinite F, closed fixed a,b and g a ≠ g b. In §5 use g = T u and dᵢ = T uᵢ. The check assumes the separation at g. It does not certify the wait, the arbitrary-label reading theorem, the extension, or either counting alternative.

SHA-256 of the checked inputs

```
b5290b152f467520181feca339acba8a0f6b5950ccaa764107582f4e6c53095d  notes/separated-products.md
9d05020428e1bcbba8a34de8c8c1f50883e8a655210d0a886f3e1660200d67e4  experiments/separated-products/replay.py
```
