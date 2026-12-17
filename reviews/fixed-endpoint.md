# Review of the fixed endpoint

17 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7800340078) · [Proof](../notes/fixed-endpoint.md) · base `16c96db5dab83aaefc0496166c1f613cd81bee55`

## Adversarial review

* The earlier example in [Nested lists §5](../notes/nested-lists.md#5-a-single-periodic-class-and-an-inverse-on-moving-orbits) has a normal initial clock and an unsolvable terminal one. Its principal theories against the actual fixed point change immediately. Here the stationary endpoint and every moving endpoint are labels under the very same list. The reversal term is furnished by table links. It fixes the stationary endpoint too.
* Independent review of the dispatch required the side information before consuming the final tag. There are two **different dispatchers**. The tag serves only to separate unfinished applications. The cost to normalize the raw spine index is one round on each raw arm. Each such normalization adds at most one to the other budget. This explains the net k+2−b saving after at least k+3 forced rounds and b forward decoding steps. Both first binders must be reached by budgeted factorization before either forward advance to literal syntax. Review of §§2–3 verified this order.
* The guarded computation uses the accumulator to give literal numeral syntax under the first binder. The eventual packet is an actual pair, so applying it to the newly bound variable before abstracting back is justified by a β step. The estimate would not follow from an arbitrary conversion of a dispatcher to a term. The instruction is fixed before padding. A certificate tester can compute and inspect the list text without executing the list it describes.
* Independent review first checked the one-sided shift by allowing (i+1)c extra when confronting a certificate at position i. For a bi-infinite shift that formula is unavailable. The general allowance counts all small fees among the ancestors. Each contributes at most once on any backward path because there is no cycle. The least syntax indices are used for the estimate only. Larger actual codes may pay larger fees.
* The full argument for the partial graph, tables and kernel was reviewed separately. Two tokens of different colours cannot be two copies of the same raw end. An old certificate phase gets no charge of its own. New phases have the full quadratic charge. Distinct table answers require disagreement between some corresponding inputs by the consistency promise. In using this, differing input **colours** supply a new proposed collision, without any prior assumption of separation.
* Every periodic point has a finite reversed certificate, by confluence, regardless of whether it normalizes. The full count and the kernel on tag 0 use distinctness of the names and the independent periodic coverage argument. The kernel ensures exact preimages, without an assertion classifying every unnamed orbit. Integer positions are represented by a computable bijection with normal numerals.

## Reproduction

Python 3.12.4, no random inputs. Pinned Lean 4.33.1 on PATH. Run from the checkout root.

```sh
set -o pipefail
python3.12 experiments/fixed-endpoint/trace.py | diff - results/fixed-endpoint/check.json
export LEAN_NUM_THREADS=1
python3.12 experiments/fixed-endpoint/trace.py --stdin | (cd formal && lake env lean --stdin)
```

The [driver](../experiments/fixed-endpoint/trace.py) enumerated all 1,441 acyclic partial maps on one through five vertices. On each, direct undirected reachability with two spellings per state, one outsider, the anchor and a partial binary table agrees with the proposed kernel, preimages and table domain. It checked 68,461 input pairs and as many calls. These graphs model the links **after** separation and periodic coverage. Separately, at certificate bounds 1, 3, 4, 7, 11, 23, 47 and 83 the checks covered 56,280 new and 37,168 old phase estimates. In 15,927 old steps the fee alone is at most the certificate bound. On the two-cycle with codes 0,1 and c=10, adding the strict inequalities would give 20 < 13. This exposes the cycle problem for those fees. It does not prove that the given syntax has an unintended equality.

The 32 dispatch controls use actual indexed λ-terms with [fresh-name verification of each head step](../experiments/regular-separation/probe.py). At indices 0, 1, 5 and 17 with four Scott counts and two sides, the check normalizes the open-successor tower by one full development. It verifies the untouched last tag and unique redex through each charged prefix, then compares the first binder to the literal guarded continuation on the canonical numeral. The sample continuation includes either I or Ω in the eventual packet. The [record](../results/fixed-endpoint/check.json) counts 1,568 head steps of which 280 are charged prefixes. The address-to-code search and the full interpreter are replaced by finite fixtures. Neither the infinite enumeration nor inequivalence of terms is decided by this calculation.

Lean stdin checks (3) for characteristic functions of ancestor index sets, assuming inclusion and the additional index i for the new target. The sum ends before c since larger indices have zero contribution. `Histories.bounds` uses `propext`, `Classical.choice` and `Quot.sound`. `Histories.old` uses `propext` and `Quot.sound`. No new axioms. The compiler, projection, separation, preimage and count arguments remain ordinary proofs. No full formal build.

SHA-256 checksums

* Driver `3d30c9ef6006eaec5331abf376d5fe5dcb058626351e66acce1d1c14d39dc8e9`
* JSON `6c8cfcd33159374dab142e7ecbbb03ea27b5786afb358ebe8e87215b4c065666`
* Lean stdin `5f3045e02bc1d57fc580007c08749a17e0a5c30615eaa5c497538bda8b516d48`

**Resume.** Test recognition at an actual named cycle. A certificate at a protected fixed name can have arbitrarily high cost and the current construction would send it to p. Adding more operations on the moving positions does not address that issue. TLCA 25 remains open.
