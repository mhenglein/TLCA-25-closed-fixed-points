# Review of private markers and timing

18 December 2026 · [Note](../notes/marker-pairs.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7850944998) · [Walk](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7851096139) · [Clocks](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7851252191)

Base 0319c6105f7b82c10d16d638e87ac6634fc60bb2 on `codex/tlca-25-20261214`. This is an ordinary argument in pure β with targeted controls. [Ordered links](../notes/ordered-links.md) gives the split criterion for β-classes and finite price projection. [Paired readings](../notes/paired-readings.md) studies the common cap on the active slots when every back is dark. [Moving phase](../notes/moving-phase.md) excludes a prescribed rate strategy by a delayed family. The new tests concern arbitrary interleaved subdivisions, **exact** simultaneous budgets including all surrounding steps, and the effect of differing tails **before** separation. No change to the underlying library or earlier claims.

## Independent objections

* An independent reader checked §§2–3 by expanding intervals at both ends. A segment repeated inside a partial interval gives two traversals of its whole edge, forcing a complete cheaper path between them. Retain the order induced by the actual minimum, and count only the selected comparisons. Extra diagonal matches are not preserved.
* One reader checked necessity in §4, first with a bound losing one group per level and then with both exact clocks. All groups on the old tail must be retained. The second supply is needed before fresh g heads can act, the third before a print can act. Only normal Scott syntax is used. In the (0,1) shortcut a second front's penultimate step covers the entire first front. Comparing the bodies over a fresh tail variable does not consume the actual argument.
* A different reader checked sufficiency. With one and two fronts, the first front's tail supply shares a round with the second front's wrapper supply. A child may likewise begin before the parent has all its operands. The program below fires selected redexes without consulting the calculated times.
* The reader for §5 checked both inequalities and the base i=1. The external thresholds there are 6 and 9 before any active payload cost. The two seed links do not assume a successful trial. For §6 the direct guard calculation was checked separately. Retaining the marker guard under an unfinished head cannot save time because of the different final operands and arities. For §7 a separate check covered the two endpoints Tᵢ and A′, the charged side in the rectangle, and the unbounded constant in (11).
* A final check of §8 simplified the injection argument. The first proof removed guards on both sides, costing up to four on the paid path. Keeping the right source and using the stripping lemma directly works at every positive r. The claim for ancestors in an early draft was too strong. An unrestricted path from a predecessor into u cannot be pulled back through the p path for free on the other arm. Only the reduct statement and the stated paid allowance are used. Every nondefault approval must meet the test for the last corollary.

## Controls

From the repository root on Python 3.12.4 and pinned Lean 4.33.1 with one thread, run

```sh
python3.12 -B experiments/marker-pairs/replay.py
cd formal
export LEAN_NUM_THREADS=1
python3.12 -B ../experiments/marker-pairs/replay.py --stdin | lake env lean --stdin
```

[Script](../experiments/marker-pairs/replay.py) SHA-256 `fc1ab67aa6ff84ccd873bbd0d5a1f4b6e29653759145bb6437a77fda1e5c5442`. No random inputs.

* The wire test checked all 120 interleavings and orientations encoded by the five segment numbers of two paths of lengths 3 and 2, over all oriented visits of length at most four. All 40,920 comparisons agreed on the interval test, including 2,520 passing ones.
* Independently enumerating pairs of ordered trees with two available levels and at most two children per node gave 1,821 matches of shape. The minimal directed comparison requirements, retaining the order of the old positions, were the same 19 as for direct interval words. This test uses six distinct names and allows arbitrary further reflexive compatibility.
* At up to three addresses the walk recursion gives 903 cases including the empty one. Add four deeper single links and try both constant identity prints and a Scott test reducing to identity. In 1,814 cases, 31,660 parallel steps altogether, the scheduled contractions finished in exactly the predicted time **for the chosen payload schedules**, with equal terms and the two marked old positions related as claimed. The erased replay shares substitution with the marked run. This does not enumerate all faster paths. In particular two raw terms might agree before both have reduced to identity.
* Separate literal checks used b in 0,1,4,13 with the guarded S constructor for the default, using the allowed free d. They checked the three back steps, the forced prefixes followed by the three or four parallel guard rounds on 28 front instances, and 16 delayed call openings at r in 1,5,14,23. These do not test a program reading its own code.
* The Lean question was whether the two overlapping final contractions in the one-front versus two-front construction require consecutive rounds. `FrontierResearch.MarkerTest.tandem` verifies one parallel round with arbitrary reductions of the indicated arguments and body in that round. Lean reported only propext and Quot.sound. This checks that step, not the extraction, the interpretation of a walk, or an exact count.

**Resume.** The fixed marker clock at one program has now been tested both for the desired upper bound and against delayed calls with divergent tags. Even arbitrary replacement tails do not rescue this proposal. A varying-rate test would need to preserve the same closed comparison through its changes. The unrestricted spectrum remains open.
