# Review of What the product equations force on raw closed inputs

18 December 2026 · [Notes](../notes/raw-products.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7837087014) · base `cf59f380f1675135f853763ecabdf2b7ad4f2cf2`

## Adversarial review

* One reader checked the two projections and the word test against [A149](../notes/congruence-feedback.md#3-self-reference-and-exactness). The special letter must be distinguished from every ordinary argument. The empty premise matters. The unit test permits a zeroth power. The only contexts on raw equations are word contexts. In particular a word quotient need not be a λ theory.
* A second reader checked the diagonal argument. A single list of witnesses suffices for arbitrary finite demands, including across the two kinds of probes in §4. Stage h must be included at position h. This reader strengthened the degree comparison to the back-and-forth in §3. Even an inconsistent transcript permits total compilation of coordinates. Partial computations in this construction wait for a finite infeasibility certificate. They are never assumed to halt when building the list of queries. The existence of a computable split on the fixed promise in §4 is a hypothesis.
* The first reader observed that a single pair of evaluations at 0 and 1 covers arbitrary finite tuples in the observation argument. The direct printer proof arose while trying to falsify its converse. A further independent check examined the structural application at the very end of the simulation. A comparison only by size of the exterior would be inconclusive when both slots have size one. Keeping the same head stop first gives a structural root and the two smaller arguments. A pending binder preserves the old operand in its body and the previous tail as a separate operand. Freezing the selected print at a β-equal presentation suffices.
* None of these checks removes the alias problem. In the proof from literal numerical fields every comparison crossing a product boundary sees two prescribed labels. A raw letter between two such comparisons can reduce in different ways. The earlier size argument does not transfer. Also, even the empty word has a circular presentation. A cycle by itself does not force zero.

## Replay

Python 3.12.4, Lean 4.33.1. [Source](../experiments/raw-products/trace.py) · [Result](../results/raw-products/trace.json). The input is deterministic, with no package dependencies or repository Lean files added.

```sh
set -e -o pipefail
python3.12 -B experiments/raw-products/trace.py | diff -u results/raw-products/trace.json -
cd formal
python3.12 -B ../experiments/raw-products/trace.py --stdin | lake env lean --stdin
```

**Lean stdin.** The question is whether a variable Boolean bit really detects a third idempotent when arbitrary zero divisors and nontrivial units are possible. The three declarations in namespace `RawProducts` use equality in an abstract commutative associative product. `bitsOfIdem` checks multiplicativity of the divisor predicate at an idempotent. `forcing` equates divisibility there to implication for all multiplicative predicates, without conditions on the constants. `variableBit` assumes a unit and an absorbing element. For an idempotent it checks equivalence between being distinct from both and admitting two multiplicative predicates that respect the constants and disagree there. All three pass with no axioms reported. An exploratory version with inferred section hypotheses triggered a Lean elaboration failure. The replay uses explicit hypotheses on every theorem and requires a successful exit.

**Finite controls.** For four letters including zero, take two distinct unordered pairs among the 15 commutative words of length at most two, together with the zero laws. Compare closure against all Boolean evaluations permitting even the all-ones assignment. There are 5,460 tables, 645 collapses and 81,900 starts. A separate test checks the premature choice at an idempotent. Then enumerate all labelled commutative monoids of orders two through five with different specified zero and unit. The counts are 1, 3, 19, 255. Check divisibility by direct iteration of powers and inspection of multiplication rows for 1,362 starts. Compare the two idempotent tests against all characters, including 341 cases with a third idempotent. These are finite controls, with no inference to the count for an infinite presentation.

The checks do not formalize the list, β observations, effective topological argument or construction of a nontrivial monoid. Neither separation nor exhaustion has been verified.

SHA-256

```
452da3ec01d5cebfd005d5c82b61759a8ab6d767bd0dfc5532a3c69a680694d6  experiments/raw-products/trace.py
c45c4e866c488cefe3aa4610e43cec15c7c9bd2eb461b490238a4b0e6e4b4a73  results/raw-products/trace.json
```
