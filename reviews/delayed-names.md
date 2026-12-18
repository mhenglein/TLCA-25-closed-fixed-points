# Review of Closed operations on a monoid with two idempotents

18 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7836342288) · [Proof](../notes/delayed-names.md) · base `3225e683995d71a8cd4d155c40b27b64ba591e7c`

## Adversarial checks

* The first reader tested the timing argument and pointed out that two old inputs can meet the **same** print end. A comparison using a split would still need to pay for it in that case. A second reader found a simpler argument by stopping the entire list on a first report. The price argument in the [initial exploration](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7836698913) is unnecessary here. No timing claim is a dependency.
* Two readers checked finite stopping, including the positive proof that the very printer used in the test realizes the finitely many premises on that branch. A row must use one coherent finite cycle for all its requests, and the stop has to come at least as late as the last position used. Checking the premises as unrelated entries at each position would be invalid. The proof now specifies this. The optional swap adds a special tag with a numerical pair index. If two exposed tags agree at that index, any two different submitted rows are each other's reversals, so comparing their inputs already compares the outputs. This remains true with an incomplete table.
* Two readers checked the point argument, including overlaps under pending binders in a stream and the smart reference tag T(I). An unrestricted edit of a tag containing just one copy of M might damage it. An edit in the protected stream only affects an old field. The stream can still release a fresh M. On simultaneous tests one must supply the finite menu at **every** surviving mark, since a particular occurrence could still be erased. A constant F is a control against claiming unconditional image avoidance.
* A separate reader checked the shared test tuples, the treatment of named zeros and the all-rows conclusion. The first interpolation test used an alphabet of permanent letters only. An entry can reach every letter on such a list, so disjointness of the spellings at the start would not justify independent substitutions after taking finite proofs. The present schedule uses at most one assignment per name and arity. The tuple of exponents is forced using two different surviving hits, without any bound on divisibility of the coefficient. A program known to map the whole domain into B admits the additional effective test using an ordinary divergent letter. No procedure for deciding the surviving indices is assumed.

The obstruction to any F extending this table with finite count above one uses the cofinal field structure. Preserving just the abstract monoid would not supply that structure. The operation table theorem does not make every partial program monomial. Section 5 gives a concrete counterexample to dropping the hit hypothesis.

## Replay

Python 3.12.4, Lean 4.33.1 at 819816b2. No external packages or random input. [Script](../experiments/delayed-names/trace.py) · [Result](../results/delayed-names/trace.json)

```sh
set -e -o pipefail
python3.12 -B experiments/delayed-names/trace.py | diff -u results/delayed-names/trace.json -
cd formal
python3.12 -B ../experiments/delayed-names/trace.py --stdin | lake env lean --stdin
```

**Lean stdin.** Does the exact two-axis comparison give equality with both names free, and does interpolation at just three rows suffice once two independent tests are fixed? Both checks pass.

* `FrontierResearch.DelayedNames.openCross` uses the repository term and substitution definitions. The hypotheses fill just one name at a time in a two-name term, each with a closed term, giving the same closed answer in open β. It uses the masks, confluence and substitution uniqueness of [Recurrence](../formal/FrontierResearch/Recurrence.lean#L181) and concludes β-equality of the open term to that answer. The axioms reported are propext and Quot.sound.
* `fitThree` uses a commutative associative product with absorbing zero and cancellation by nonzero factors. For power evaluations p the hypotheses are nonvanishing at the first test and independence of the two tests by cross multiplication. If the domain contains the second test and each hit together with the two tests admits one coefficient and one exponent parameter, one such choice fits every hit. This is a proposition, using classical case analysis, with propext, Classical.choice and Quot.sound reported. No decidable comparison on the monoid is assumed.

**Finite controls.** These do not formalize the stream, the self-reference, the literal list or the count proof.

* For the identity decoder with R = K and Q = I, check an actual mixed-seed step, change the nested call in an old stream cell and inspect the stream grammar. Use a small constant printer exposing a seven-binder seed. From three small starting streams take all single contractions through depth six with deduplication. Compare each contraction with [independent fresh-name substitution](../experiments/fixed-descent/control.py). Among 532 states through that depth there are 2,245 step checks. At 213 seven-binder steps, check the redex lies in an old field and replacing it by a fresh name preserves the grammar. The first hand fixture incorrectly used the old index in the continuation of an existing cell. Parsing rejected it. The continuation now uses its successor. A broader exploration inside both nested stream labels was interrupted for cost. The final control does one direct change with both labels present, and uses smaller old seeds for exhaustive finite depth. There is no result inferred from the interrupted run.
* For all 5,832 choices of two rows on three names and subsets of the three basic equations compare forward closure with the intersection of all respecting partitions. In 354 cases the output equation is new. Check 104,976 ordered comparisons for the additional swaps.
* Two disjoint pairs of free letters distinguish all 513 different formulas in the test, with coefficients 0 or products of subsets of five letters and exponents through 3. The first pair alone gives only 201 different answers. The 528 written choices include sixteen spellings of the zero function.

SHA-256

```
7ea839c802a8bae6c9fa689891178e55ee7ddafe010212cd4e08158d5c6bf9eb  experiments/delayed-names/trace.py
e36cb1265652391ab7854438de23965513ff22f3b0b8fe07205fe74c7cc6f409  results/delayed-names/trace.json
1c03f70510886297db14587b6895ff2f92c82421b957fd85aa470a9b2366ec0f  experiments/fixed-descent/control.py
```
