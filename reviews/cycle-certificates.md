# Review of marked positions under open substitution

17 December 2026 · [Proof](../notes/cycle-certificates.md) · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7811996449) · codex/tlca-25-20261214 from 2dd8de960091380f50d3a1ca1afb3dff88dcafce. Clean reproduction and release recorded on [#150](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150).

## Dependencies and adversarial checks

* The original budget attack would need a saving through a proof used more than once. The independent check supplied the shared subspine of §5. Zero extra work for all copies under projection does not give the same accounting from another spelling. This is a falsifier for adding individual charges after changing the source. It leaves open a minimum argument with another cost.
* An independent interpolation attempt gave the first obstruction at closed zeros and its extension to unsolvables. A different review checked the weak head and tail cases. For a covered left prefix enlarge the mark over all pending arguments. Every such enlarged mark still has an unsolvable instance. The block argument rules out a damaged exterior on the current label, without first assuming the same about every nested label. Only the selected child has to support the next open equation.
* The quantitative version uses [parallel cofinality](../notes/finite-without-return.md#cofinal-finite-forests) at the **named** spelling. The price is insensitive to the length of the other calculation and to which open preimages were supplied. A second derivation checked the birth time k+1, then k+3 guard waves. It would be incorrect to charge for a final release on all unsolvables. A whole label can be the terminal argument. With a closed zero, even inside an applied spine, the original unextended mark stays a closed zero and requires a release.
* Independent checks of the final argument covered the least sensible theory, closing local names at replaced occurrences, and the realization using [the alternative schedule](../notes/moving-phase.md#3-protecting-all-the-cycles-by-a-rate-test). The theory assertion is about inputs to one deep template. The proof never cancels an arbitrary β-injection in that theory. At B > 2 the literal open family of §4 passes the forward rate test on every closed evaluation. The alternative schedule allows fixed names to survive but already has infinite count. For the full schedule, the only fixed class of F is p and the survival question is for the proper cycles. No count for its square is established.
* A tempting extension replaces any solvable input by a finite part of its Böhm tree. An active insertion can supply part of a normal generator. Restoring that generator on a finite approximation can change the masks of whole unsolvable spines. The proof covers arbitrary replacements of unsolvable subterms and the finite-tree case. It has no general finite observation bound.

## Reproduction

Run with the pinned toolchain.

```sh
set -e -o pipefail
python3.12 experiments/cycle-certificates/trace.py | diff - results/cycle-certificates/check.json
cd formal
export LEAN_NUM_THREADS=1
python3.12 ../experiments/cycle-certificates/trace.py --stdin | lake env lean --stdin
```

SHA-256

* [Script](../experiments/cycle-certificates/trace.py) 4e68d835e17972f6034ca1be87b2c8b1d4c3f6e2e1cb308e90397f7fc48b2ce7
* [Evaluator](../experiments/crossing-costs/trace.py) ccc9a09180f594e1a594dc8ea6784c8a515d31fdead90b60242174a3c641fa70
* [Output](../results/cycle-certificates/check.json) f6eef228cebd6dfac5c85e194a717287097107593221340b335af4d38c2a29cf

Python 3.12.4 PASS on 32 guard addresses and 592 individual forced steps. Checks head normalization throughout those finite prefixes. The copying example uses genuine normal generators on a stub returning a pair. It checks 36 pairs of distinct levels and 192 common prefixes, including the empty paths. A first attempt continued down the child containing the first print and lost its earlier address. The correction inserts a fresh sibling and follows the old print at its new position. The abstract schedule records 5,020 words through wave 52 with actions at levels 0, 2 and 3. This tests earliest birth, allowing arbitrary choices at the next level. It does not run the full enumeration, certify a periodic class or decide any β-inequality.

Lean 4.33.1 stdin PASS. Does the local wave bound imply the sum with a possible terminal cost, and can one fixed h work for every length? CycleCertificates.bound and CycleCertificates.noFiniteBound use propext and Quot.sound. They check the numerical implications conditional on the local steps. The λ arguments remain ordinary proofs. Full formal build not run.
