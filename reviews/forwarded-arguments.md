# Audit of the carrier count

18 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7839570460) · [Initial test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7839686011) · [Proposed amplification](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7839825734) · [Limitation](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7839971814) · [Two bands](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7840195370) · [Proof](../notes/forwarded-arguments.md). Branch `codex/tlca25-captured-arguments-20261217`, main base b93cc680, following [5aa00891](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/5aa00891cf66e1c19633edb9f54b8687567b32af/notes/renewed-arguments.md).

## Attempts to break the proof

1. **What exactly has a closed reduct?** Knowing the leading binder of a prefix does not suffice. For example (λx.λq.x) U I reaches U and can expose a fresh name in it. Nor can one infer syntactic absence from (λb.D) y → D. An independent objection raised both problems and the possibility of an alias kept in an ambient environment. We colour just one occurrence **after inlining all environments**. The comparison on three separate components gives a forward reduction of their whole application. With normal labels it eliminates that colour completely. All residual copies are included. No surrounding term has it. With arbitrary labels the only possible remaining colour is under the two guarded halves in ignored payloads. The proof checks this separately. No restriction on other terms or ambient frames is used.
2. **Could the chosen copy be erased?** A different copy can be the first one reaching the colour. That already contradicts the projected access test. A weak-head divergence may hide arbitrary redexes. Either changing the input first changes that divergence by consulting the colour, or it leaves the chosen permanent frame permanent. A path descending at a permanent frame in a *different* filling is not automatically available. Section 1 specifies the continuation required for the first-query corollary.
3. **Cost of literal layers.** Reading every suspension as S and charging a fixed number of rounds per change of cut without handling exterior layers would be incorrect. The term read at p has a literal prefix of length p−g when g<p. The proof pays for the accumulated decreases of p. The one-frame result with no later activation uses the stronger bound on the generation of **selected** pairs in the one projection. It does not use the cost argument (3) with zero budget.
4. **Five-step test.** An arbitrarily high incoming event can still move when its end aligns. In §5 every incoming vertex used after a match survives on the strength of its own incoming length. The proof drops c vertices before each move. It never selects a predecessor from a common recipient. In particular crossing from a low ordinary vertex to an administrative d can occur. At such a move the whole retained insertion path is administrative, and the next move must be ordinary. This is why we allow 2k moves.
5. **Can all images use one frame?** The first proposal did not separate images from different parents. A lower frame can cover an entire row. An independent test proposed even a single frame shared by all columns. At a slot with high pop this would require that pop to be fixed by a match that must move it to another level. At an exterior slot the frame at v really is fixed but **has no mark**. At an intermediate slot the test is valid and is charged once per last column. The actual row and the ordered-frame model in §7 test these distinctions.
6. **Can two columns meet after the first shift?** Yes for general increasing partial correspondences. On 0,1,2,3 shift by one with parents 1,3. The earlier paths 1,0 and 3,2,1,0 meet. The first move from 3 would have to give a low pop at 2, between the parents. It is precisely the exterior gap in the higher comparison which rules this out. Orientations of two columns need not agree.
7. **Arithmetic.** The bound for two bands is N+bD≥b²+2b. One cannot infer D>b just from N<b². The corrected estimate sums over disjoint pairs before cancelling b. It gives 2N≥b²+2b. The quadratic conclusion has no uniform numerical coefficient over all operators.

## Reproduction

From the branch root, Python 3.12 and Lean 4.33.1.

```sh
set -eo pipefail
python3.12 -B experiments/captured-arguments/forwarded_check.py | diff -u results/captured-arguments/forwarded.json -
cd formal
LEAN_NUM_THREADS=2 lake build FrontierResearch
python3.12 -B ../experiments/captured-arguments/forwarded_lean.py | LEAN_NUM_THREADS=1 lake env lean --stdin
```

The [Python control](../experiments/captured-arguments/forwarded_check.py) reuses the de Bruijn parallel reducer in [directed checks](../experiments/captured-arguments/directed_check.py) and the named environment machine and independent substitution evaluator of [the initial check](../experiments/captured-arguments/trace.py). In 32 cases it checks the exact four rounds to F Xₜ and all redexes of a half. The 90 terms with rows include divergent labels, copied aliases and nested shadowing. At 945 selected states the inlined calculation colours the three portions separately and returns exactly the expected one. The environment run supplies actual frame identities. These are local controls. No deep run with a finite-count operator is claimed.

The same check exhausts all 17,576 increasing partial bijections on sets of size one through eight. It checks cancellation of meeting paths and finds the four-position failure without the gap. For six ordered arrays, it verifies strict order on both the endpoints and distinguished visits, frame nesting, alignment of exterior entries, both directions for high entries, and disjoint carrier intervals. With eight bands and one shift there are 255 selected positions and only eight carriers. One is used 128 times. See the [results](../results/captured-arguments/forwarded.json). This part checks only an order model.

The [Lean stdin test](../experiments/captured-arguments/forwarded_lean.py) answers whether the ordered orbit and charging steps hold under explicit assumptions. `merge` and `separate` use strict order of the partial correspondence, a low first image and the gap. `uniqueRow` allows stationary slots and proves nonrepetition when a carrier at the start must move. `interval` proves the multiplicity estimate given a list of observations with the two multiplicity bounds. `square` derives the summed inequality using the disjoint count bound. All 18 axiom reports use at most propext, Classical.choice and Quot.sound. The λ-calculus, extraction of the array and verification of those hypotheses on it are ordinary arguments. This is not a certification of the full result.

SHA-256

```text
c628be78da874b9818e5a506919fe0f754cff3ee7f085b6e992471a5ac7e4ab7  forwarded_check.py
c518c1007e13a99eacf1a8cc337a204a435648bcc2d2a68d4ee2db411fd1a0ec  forwarded_lean.py
8c607a5082f631edb243bb9590e4a243589d0d373ea4b2f49f90eb0320dc51d1  forwarded.json
```
