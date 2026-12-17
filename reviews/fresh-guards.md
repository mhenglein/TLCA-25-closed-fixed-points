# Review of the stored key obstruction

17 December 2026 · [Argument](../notes/fresh-guards.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7809272475) · codex/tlca-25-20261214 from de2f94bcf67a07327c24832d8e7df90956bf6c7d. The release and clean reproduction are on [#150](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150).

## Checks of the proof

The question was whether the repeated projections can do enough work to defeat the bound in the restricted printer. Sections 1–4 give an unconditional count for that printer in pure β. Section 6 demonstrates enough work to defeat the same bound in the unrestricted program. It does not prove cost savings in comparisons to the protected point. [TLCA 25](../research/problem.md) remains open.

* Independent checks of the earlier [register proposal](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7809674680) identified two separate requirements. The target must grow at its **thread**, and a pending stop must not be confused with a guard. The simplified proof uses Ω t at both controllers and reads the parameter without making a choice of an auxiliary slot. For Z, fixedness uses β between successive registers. A literal reduction to the exact F layer is unnecessary.
* The new drivers, extraction at a minimum and varying ranks had independent checks before and after drafting. At the special pair compare first fields. At ordinary releases the initial root thread bound gives a drop by at least one. Free exterior work does not remove that drop. In the induction, a replaced payload need not be equivalent to the original raw term. Only its own one-step comparisons are used. The rank assigned to a departure can be arbitrarily large. The combined bound along a subsequence applies to the root thread.
* A check against [Key projection §4](../notes/key-projection.md#4-uniform-bound-on-the-projected-return) gives the requisite bound at **all** sites for the graph and open tests with the stated padding. A separate sufficient condition using the length of b requires the same initial bound for all sites. We made this explicit on review. An initial bound alone still allows §6.
* Two attempts at unbounded advance by translating an open numeral instead proved the neutral head bound. The [joint origin test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7809605258), its two-register check and the actual projections in §6 received a separate read. In the three-split test the register indices start at one. The right and left steps on the old argument are the opposite sides of the specified projection. No assumption of prior separation occurs in the negative tests.

## Reproducible controls

From the checkout with the pinned Lean available, run

```sh
set -e -o pipefail
python3.12 experiments/fresh-guards/trace.py | diff - results/fresh-guards/check.json
cd formal
export LEAN_NUM_THREADS=1
python3.12 ../experiments/fresh-guards/trace.py --stdin | lake env lean --stdin
```

SHA-256 checksums

* [Script](../experiments/fresh-guards/trace.py) 64ccb7fdf8fe1b7d58516a168114f23c89e70ea505dc180a3c49ba79d5b40f1e
* [Imported evaluator](../experiments/crossing-costs/trace.py) ccc9a09180f594e1a594dc8ea6784c8a515d31fdead90b60242174a3c641fa70
* [Output](../results/fresh-guards/check.json) 0bb7bc21797cc7b60c68a4bf3a0807faa7cfb2e3a1a783d28a853eb154e2641d

Python 3.12.4 PASS, deterministic. Replayed controller openings at L from 1 through 5 and j from 0 through 6. One explicit link uses a normal tuple for Q, an Ω back and stubs in J. The common key at depth m+1 is the front expansion with the key at m inside the printed Q. The script replays m+1 fronts from B and m+1 backs from W, checks both sides of each register update, the guard releases, and the two paid redexes of the swapped example. The first counts for opening the tuple and releasing the guard were respectively one too large and one too small, and failed. The repaired counts are eight steps and k+7 steps. There are also 3,367 numerical controls on the first impossible repetition. The script does not implement the general enumerator or prove the claims about residuals or all joins.

Lean 4.33.1 stdin PASS. Does the induction force the contradiction at arbitrary finite replacement ranks, including unbounded ranks on the possible auxiliary departures? The script emits `FreshGuards.Prices` with predicates W r i p and Z r i p for the two price bounds. Its premises are the base bounds and the two alternatives from the matched-slot and repeated-comparison proofs. `loss` uses propext and Quot.sound. `cost` and `escape` also use Classical.choice. The first two establish (4) under the abstract premises. The last excludes a starting comparison with those alternatives and the infinitely often condition. These are kernel checks of the numerical implications. The λ-calculus hypotheses, including the forest and projection arguments, have ordinary proofs. No new formal files or full builds.
