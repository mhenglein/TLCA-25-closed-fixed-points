# Review of feedback through several layers

17 December 2026 · [Argument](../notes/feedback-levels.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7824529164) · branch codex/tlca-25-20261214 from bb4256a335a16ddfaebb80a9b999ee0456a185f9. The revision and release are on [#150](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150).

## Proof obligations

* An independent check of §§1–2 and 7 confirmed the use of cancellation in both orders, cofinality through the pending applications, and the assignments to auxiliary slots. Taking arbitrary new letters at each zero is allowed only inside the existential test. Uniqueness on zeros and the actual lifted parameter terms give the uniform programs. The last use of zero avoidance tests an equality with a variable kept free, separately for each closed input. The changing-letter control excludes transferring a negative condition on letters from zeros alone.
* The generators in a pending call must be restored separately. After exposing the first one its old slot contains **two copies of the second**. The open old packet in each is normal and uses local names which never occur in the closed prints. Applying the second test to another copy of the first generator would leave a gap. An arbitrary closed zero may replace the original rigid test parameter if its surviving marks are first advanced to their particular endpoint reducts.
* The independent checker of §§3–7 verified the four possible final operands, the eight-step charge, passage at a binder under exact factorization and the cycle offsets. A left variant after the opening is already an open reduct. Charging its path from the literal word would invalidate the price estimate. The proof uses (4) on this variant with a free position, and uses literal syntax on the right. At a raw opponent the left budget inherited from before the additional decoding pays only for work in the marked operand.
* A full-program exit implies a fixed default by joint cancellation round the **actual** cycle. The implication does not reverse the cheap-word argument. The constant single-row family at K with all letters K gives collapse of these uniform fixed probes. A fixed default for an arbitrary feedback operator does not by itself imply that every probe collapses.
* [Earlier feedback](../notes/exceptional-feedback.md) treats a single C021 list with a specified bound on comparisons at each fixed end. Here the layers have nested R calls and different letters, and it suffices to have one cheap mixed return per trial, at a price that can be arbitrarily high. The cut at a word boundary of a different length in §6 is needed to get exact periods. No statement about arbitrary closed operators without (1) is inferred.

## Reproduction

Run from the checkout with the pinned toolchain on PATH and LEAN_NUM_THREADS=1.

```sh
python3.12 -B experiments/feedback-levels/trace.py | diff - results/feedback-levels/check.json
cd formal
python3.12 -B ../experiments/feedback-levels/trace.py --stdin | lake env lean --stdin
```

* [Script](../experiments/feedback-levels/trace.py) SHA-256 fc7812fe0848ed0093101b5c271398f1fe9851f5b86880c889953cf5c57ed4ac
* [Layers and grid](../experiments/level-proof/trace.py) d51e864da534c270aa3041cfaa9e3783cb38b878186d15b3795be21316813561
* [Named terms](../experiments/crossing-costs/trace.py) ccc9a09180f594e1a594dc8ea6784c8a515d31fdead90b60242174a3c641fa70
* [Output](../results/feedback-levels/check.json) db08c4de8cb1740f391db07b94289e51150f21d2528f7ebbd672dba1a69e5e26

Python 3.12.4 PASS. A second implementation with de Bruijn indices checks the named weak head computation at 6,720 stops of 240 terms, including independent pre-openings and four labels, two divergent. The lengths are 1 through 5 with H in {2,3,7}. The script checks the 45 credit transitions and compares the sets of distinct ordinary one-step targets at unpaid stops on six controls, summing 4,382 targets. For A and R₁ at I it checks 3,441 reducts through four ordinary steps with the operand free. Literal constant stub prints are inherited from the layer experiment. No randomness, full dispatch or test of the general theorem by sampling.

The first exploration of all single contractions triggered the named substitution helper's rejection of possible captures under binders. The de Bruijn implementation handles them by lifting. Independent review found that counting the self-loop in the tag only through another Ω left an uncovered case. The regression with both letter and label I isolates the self-loop and gives 180 targets across its ten stops. The first Lean input had a malformed existential binder. Only the corrected source is counted.

Lean 4.33.1 stdin PASS. The question was whether charging a delay at only one phase of a word can exclude **all** trial exits using one cheap return per end. Level.noHit and Level.allWords check the minimum argument and the all-length estimate over the repository's parallel rounds. They take Advance and Cheap as hypotheses and report only propext and Quot.sound. The exit estimates, program properties, lifting, equality reflection and counts are ordinary proofs. No full formal build.
