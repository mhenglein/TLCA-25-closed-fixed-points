# Review of arbitrary factorizations

15 December 2026 · [Proof](../notes/arbitrary-factors.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7726260686) · base `4f8ec4a56fd61e1158f0c4920ba09111218cc216`

## Dependency and falsification checks

These are ordinary proofs and bounded computation. The only cost inputs are the unshared machine and local β replay from [the earlier comparison](../notes/long-arguments.md#1-a-configuration-preserved-by-conversion). The partial classifier conclusion also uses [precompleteness](../notes/marked-answers.md#2-what-a-classifier-can-see). No pointwise equation is silently abstracted on the free inputs.

* The first attempt used two I fields and one rotated choice. It did not exclude a different chain of factorizations, nor several programs supplying independent rates. The present P,G test counts every visit to a system block, for an arbitrary finite dependency graph. One fixed stream now accommodates any finite number of separate rate tests. The missed classes need an additional observation under a binder. The proof supplies both.
* One independent reader checked the marking argument, the split and its extension to several coordinates. Distinct inert markers cannot overlap properly. Copies are read by original coordinate and position, without claiming an individual bijection between syntactic residuals. The slow condition must be used at a **fixed** field r across the entire sum. A bound just for a varying diagonal of fields would not suffice.
* A second reader checked productivity of all child programs as the hypothesis on the inserted prefixes, the no-terminal requirement, both visit formulas in §5 and tag recovery. A later source review checked the template indices and rotations. The initial split check took the union of visited depths. It now checks the individual multiplicities in the first I binder segment, including j = s, independently of the union.
* A third reader checked the written proof of the two visit rules, the extra I at a split, the growth calculation and attainment. In the s+1 depth estimate the earliest block can have interior visits while its root is unused. The measurement excludes work from the preceding descent.
* The ordinary choices in the introduction satisfy the simultaneous promise for one coordinate. Taking M,N in opposite orders gives inverse maps on fixed classes. The stronger theorem uses only one slow image. Omitting that hypothesis would fail by constant P. A solution with no finite system representation **under this condition** is consistent with infinitely many actual classes. No exclusion of all finite counts follows.

## Reproduction

Run `python3.12 -B experiments/arbitrary-factors/trace.py` with Python 3.12.4 from the checkout root. The [script](../experiments/arbitrary-factors/trace.py) compares [these results](../results/arbitrary-factors/trace.json). No random input. The script and result SHA-256 digests respectively are

    3f81459ae6cfed1222e1f49f5afde90a0780d2bb0d8b16615f3c0d0d2d027988
    ee611b530b727ba3f13c6a56e8aad24f235054b09e526447853f338fd2fc831e

Helpers for term formation and contraction are unchanged from the base. The unshared machine operates on de Bruijn closures without β-normalizing states. Each display is limited to 300,000 visits. A cap would leave the run unknown. No cap was reached.

1. At I and Ω tags, check the fixedness joins using both de Bruijn substitution and named contraction. At j from 0 to 12 check all four setup pushes and the tag position, then the profile of the 16,356 w pushes. For j through 7 run the 494 stored operand closures separately to the bare fresh variable. The initial implementation looked for index 2, missing the outer pair binder. The observed (3,0) application is the index after that shift. All w counts are computed from the latter syntax.
2. For lists of rates (1), (2,3), (4,2,3), through layers 11,8,6 respectively, test each designated field and one beyond them, both segments. The reference is V in each coordinate. The cost check reads the open driver with f rigid. Its overhead includes the application supplying u, which had been omitted in an initial check. The dispatch recurrence counts from **dispatch of u**, whereas the full overhead is 5+j+tⱼ. The 158 comparisons with the separate ordinary unrolling and (5) cover 153,073 actual visits and 252 block-root visits.
3. The coupled control uses two operations returning ⟨I,second input⟩ and ⟨I,first input⟩, respectively. In P take the first two entries in order and swap the two tail streams on recursion. For j from 0 to 8 test both segments at three fields. The ordered block words agree through 828 visits over 54 measurements. The simultaneous choice uses d d projected at the two selectors, where d returns the pair of the two operations applied to those projections. This tests prefix insertion by length and does not infer the general obstruction from the control.
4. The five splits each use thirteen j starting at s, fields 0,1,3, both segments. All 390 normalized words satisfy the shift prediction. All s possible root depths appear exactly once at the first binder measurement. The terminal in these finite ordinary runs is Ω.
