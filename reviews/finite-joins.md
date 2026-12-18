# Review of Counting fixed points of products

18 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7835984218) · [Note](../notes/finite-joins.md) · base `f44ffc1a341fdbaf5d37d414993083ad5d6110c3`

## Independent readings

* One reader checked the finite idempotent argument, the domain restriction in the tuple fixed point theorem, the first varying component and recovery of the scaling factor. They gave the shorter absorption proof with fixed translations and pointed out that all coordinates in a branching component have a common local identity. This last observation allows the group partition. A group of units can be infinite.
* Another reader checked the divisibility test and supplied the stronger construction for arbitrary computable partial orders, including the finite induction justifying an interruption, and the maximal exponent test. They suggested the inverse row in place of squaring in each smaller corner. For ordinary words without commutativity one cannot simply cancel common factors or rearrange the required factors. The stronger product formula uses commutativity.
* A third reader checked the finite partial tables, A115 with a second binary constructor, the impossibility of collective return and the comparisons outside the coded image. They also recovered both inputs on every comparison outside the product of the image with itself. The note now states that stronger conclusion.

The empty multiset and the separate zero are distinct in every finite instruction table. The identity and zero in the genuine closed image are therefore distinct by reflection, which uses the comparison at the **literal** nested label. Changing a literal label to an arbitrary convertible spelling during the descent would require a new comparison bound. The extra pairing is relevant only for the nonreturn assertion. There is no claim that an arbitrary coding of the monoid supports it.

## Replay

Python 3.12.4 and Lean 4.33.1. Deterministic, no seeds. [Source](../experiments/finite-joins/trace.py) · [Output](../results/finite-joins/trace.json)

```sh
python3.12 -B experiments/finite-joins/trace.py | diff -u results/finite-joins/trace.json -
cd formal
python3.12 -B ../experiments/finite-joins/trace.py --stdin | lake env lean --stdin
```

**Lean stdin.** Read back in `FrontierResearch.CornerRows`. The question was whether a retracted monoid calculation suffices for the existing unrestricted count theorem. `Realizes` gives a β-invariant projection from all closed inputs, a choice of representatives splitting it and one closed term implementing the product of the projections. Such a term is obtained by precomposing both arguments with the retraction. The compiled expression for a row evaluates (x a) x via this same term twice. `read` equates the actual fixed predicate to equality with a representative satisfying the algebraic equation. `spectrum` applies [Spectrum.every](../formal/FrontierResearch/Spectrum.lean#L117) under the distinctness, right unit, absorbing zero and idempotent hypotheses. Both report only `propext` and `Quot.sound`. `absorb` assumes the two constant product choices and left and right fixed translations. `inverse` checks both inverse equations for a nonzero solution. These two report no axioms. This check supplies no monoid or retraction. Finite range, the choice arguments, graph decomposition, order construction and coding remain ordinary arguments.

**Finite controls.** These are bounded tests on tables and exponents. No enumeration of all λ-terms or decision of inequivalence is inferred.

* All 122 labelled associative tables through size three, including 70 commutative ones. There were 160 tests of the inverse rows with arbitrary inputs to a corner. A first control falsely omitted fixed translations when inferring absorption from constant products. The two-element group with table (0,1,1,0) has constant inverse products at its identity and no absorbing zero. The corrected control checks both translation hypotheses. It records 23 counterexamples on dropping them and 65 constant choices with both hypotheses.
* For the commutative tables, direct enumeration of solutions against the group partition and the corner scaling test. All 37,310 strongly connected branching two-row systems with exponents 0 through 2 and an optional coefficient per row gave 49,390 solutions in total.
* All 1,728 partial instruction tables on three letters with outputs up to length two, including 1,422 with cycles. Following paths to detect repetition agreed with iteratively evaluating available definitions then collapsing the residue. There were 34,560 idempotence tests on words of length at most three.
* On the 40 strict orders consistent with one linear extension on four vertices, use interruption stages 0 through 4. For all differences in −2 through 2 and all choices of positive maximal entry the projected exponent difference remained that entry in 119,920 checks.

SHA-256

```
258974d8c1a155c1c44cd463884c2dea955c490791cf9aec81117158a3be2466  experiments/finite-joins/trace.py
658355d5ae86a58c2531f200ab53799f27a3d60b9ed2aefb21165944ebdfae55  results/finite-joins/trace.json
```
