# Review of the exceptional parameter and nested lists

17 December 2026 · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7799671211) · [Proof and resumption](../notes/nested-lists.md) · base `bf7fc5a2d9c1fa402a5e71996f1edd3e04fff511`

## Checks of scope and dependencies

1. The tester denotes equality to a specified term. It does not implement a branch on the truth of β-equality. In §1 neither q nor the component R reads the syntax of an argument. The link verifier operates externally on finite syntax. The two rows for [C027](../research/claims/C027.md) require an additional solution different from the ordinary choice.
2. Independent review broke the first construction even with the key tested at its literal spelling. A packed premise can state that this spelling equals the exceptional key. A second check recovered the same obstruction even for simple contractivity, by using the tester on one guard premise. The proof in §1 only uses the entire row as a map. Section 4 covers arbitrary independently chosen finite words.
3. The §2 injection uses [both types of certificates](../notes/relative-contraction.md#1-what-can-be-enforced-by-cancellation) when additional ground rules are specified. No rule concerning the newly constructed r is assumed. Equality of one pair of J outputs already implies **all** parameter equations through a single finite cell replacement. The witness for the tester in that replacement is a β-equality, even if the equation authorizing the replacement only holds in a larger theory. Injection is only needed for the specified tester construction.
4. The minimal pair in §3 is chosen from the nontrivial principal theories of actual fixed points. If a smaller theory identified two distinct fixed classes their principal theory would be strictly smaller as well. The proof needs the ability to discard one equation over **arbitrary** background theories. The finite controls test the failure of a weaker assumption. The criterion would still require a way of reaching distinct, actual fixed targets.
5. Independent review checked §§1–4 and recommended specifying in (6) that every map fixes both chosen points at K. The proof now says this explicitly. The further characterization by maximal theories uses finite support and the maximal principle. The Lean check below verifies the elementary deduction for the largest relation defined by the removal condition.
6. The §5 control was obtained and checked independently. The second coordinate is tested only at two fixed list values. For all closed periodic terms the first coordinate must be stationary. A common left inverse on the two moving paths need not take the stationary point to itself. The weak-head distinction works against that fixed endpoint at **every positive power**. At a list binder followed by an argument, substitution keeps the infinite head run of its open body. This uses the actual stage implementations.
7. Review of §6 confirmed that linking on actual fixedness proofs gives uniqueness away from K without the packed-premise hypothesis. The last kernel check additionally uses [A123](../notes/finite-without-return.md) and projection of the numeral and key in each tuple. R always has an abstraction reduct, including at divergent arguments. The proposed exceptional fixed point P has no proof of separation. The general spectrum is open.

## Reproduction

From the checkout root with Python 3.12.4, the pinned Lean 4.33.1 on PATH and the previously built repository dependencies available. No random inputs.

```sh
set -o pipefail
python3.12 experiments/nested-lists/trace.py | diff - results/nested-lists/check.json
export LEAN_NUM_THREADS=1
python3.12 experiments/nested-lists/trace.py --stdin | (cd formal && lake env lean --stdin)
```

The [driver](../experiments/nested-lists/trace.py) enumerates every binary table of sizes 2 and 3 and every pair of unary tables on four points. The 19,699 and 65,536 inputs give 312 congruence diagrams after grouping equal diagrams within each size. Over 1,843 unordered pairs, direct tests of extension by each equation agree with intersection using all maximal separating congruences. In 726 cases the relation strictly contains equality. All 2,617 changed pairs generate the required principal congruence. In 238 diagrams two individually harmless extensions of the **empty** theory, both below the given principal congruence, together collapse a pair. These are finite algebra tests of the implication, with no assumption that such tables are λ-models.

The [record](../results/nested-lists/check.json) also covers 36 exact prefix comparisons in the recursion of §1. The sample J is a triple constructor. The two keys and two final inputs each include Ω as an option. Four head contractions per level give the next call at the actual successor of the numeral expression. Compare the complete nested result to that built by unfolding the call separately, for depths 1 through 9. Each of 864 steps was checked by both [indexed and fresh-name substitution](../experiments/regular-separation/probe.py). This verifies finite syntax only. The trials in §6 and the distinction of P from the default have not been simulated.

The Lean stdin source imports [Equations](../formal/FrontierResearch/Equations.lean). The relations in `ParameterTest` use the project's raw closed terms, β, [Theory and Gen](../formal/FrontierResearch/RawChange/Ground.lean). `safeTheory` checks closure under β, symmetry, transitivity and application for M. `transfer` checks the equivalence at any theory for two changes admitted by M. `protect` checks preservation of all fixed targets from the explicit minimality hypothesis in disjunctive form. Each reports **no axioms**. Existence of the required choices, the list construction and the full count arguments are ordinary mathematics. No full formal build was run.

SHA-256 checksums

* Driver `575560c7b92d33f7bb0e55fcc1e534601e4c8cecbea640c0f1ec22acac63b865`
* JSON `d9048162888a7378763c9462b1a83ccf62bd88f8b1cd2054cacf164a607b124a`
* Lean stdin `758d180718ca4496295862a6196be8273e6c7846b98f7d0a71cc8b127ca94aef`

**Resume from §6.** Distinguish actual fixedness from congruence to a fixed endpoint at every time. The moving control settles only the case in which neither endpoint is fixed. Do not retry ordinary contractivity at a success level.
