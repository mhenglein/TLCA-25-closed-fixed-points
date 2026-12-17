# Review of repeated comparisons at fresh prints

17 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7792833581) · [Proof](../notes/repeated-splits.md) · base `fc19028314fe5ff38ee63e2d9121eda1003a6cc3`

**Result.** In the control with a stream, the price from a stored key to the first field of Pₖ falls from k+1 to max(0,k+1−i) after i passes. The same is true of the auxiliary and Pₖ themselves. The target varies, the second list is diagonal, and the first list has an extra argument. The [unrestricted question](../research/problem.md) remains open.

## Attempts and checks

* The first attempt used the open register in [Stored keys](../notes/stored-keys.md#4-a-register-that-advances-the-stored-keys) at the spine numeral. Its projections can add levels while retaining a free numeral base. The new guard of [Key projection](../notes/key-projection.md#3-replaying-a-comparison-at-a-free-base) then stays blocked. We found no controller achieving these prices for that original guard. A separate construction used the datum in [Serial projection](../notes/serial-projection.md) to read a different cell at each address. That gives unbounded advancement within the same unreleased print after birth.
* To test the saving itself we needed separate fixed targets. In a first design an auxiliary with divergent second coordinate kept the targets apart, but could never agree with them. In the final test the auxiliaries are the targets up to conversion. An independent review checked the normal syntax, arities and tree reading. The correction counts a child **at its parent level**, including children created at the back. The same proof on arbitrary labels follows by developing the tag with the initial seed.
* A separate review checked the exact price, including work before duplication, free exterior normalization, restriction at closed payloads, and the comparison with a whole auxiliary. Ordinary Church successor would require care at its second contraction under binders. The successor used here prevents that charge. The last K blocks the entire mandatory prefix. No numerical step bound on the other arm is used.
* Another review checked the two pushes, the order of the turns, matching a front with deeper children already present, and projecting onto the remaining identity contractions. Opening one pair to read its first field costs zero. Advancing the datum with a turn costs one. The chosen paths implement the latter. No review established a bound or a counterexample for an actual minimizing negative trial of the unthreaded construction.

## Replay

Python 3.12.4, deterministic. From the repository root run

    python3.12 experiments/repeated-splits/trace.py | diff - results/repeated-splits/check.json

The [control](../experiments/repeated-splits/trace.py) builds the five literal normal programs. The two pair openings (one with Ω), eight blocks in the generators, six successors and five front releases used 255 steps replayed by named and de Bruijn substitution. In the separate reader check, for each k from zero to five take the distinct i among 0, floor(k/2), k+1. Project the turns over the early read of the selected cell and peeling of its pending applications. Across 16 readers the ordered history checker compared the two endpoints of 4,972 residual squares and checked the exact positions of the 33 surviving identity contractions. These finite checks omit the surrounding list during the projection and do not test closed inequivalence or minimize costs.

**Lean stdin question.** Can we project a round costing zero over an arbitrary parallel round without losing the simultaneous specialization condition under a binder? From `formal/` with the pinned toolchain and one worker run

    python3.12 ../experiments/repeated-splits/trace.py --stdin | lake env lean --stdin

Lean 4.33.1 accepted `FrontierResearch.Test.swap`, with axioms `propext` and `Quot.sound`. It uses [the repository definitions](../formal/FrontierResearch.lean#L4) of substitution, β and parallel reduction. The added Boolean grade gives an upper bound for a single round. At false no root rule can have a simultaneous closing to the identity. At true every root is allowed. Given two rounds from one term, the other two edges of a diamond exist with the respective same bounds. The check includes the pullback through general substitution and reduction of both components. It does not formalize the history annotations, list construction or the unbounded price result. No formal library changes or full build.

SHA-256

    3715306243c094bb6fbaae9650c11fb1943aac21ffa846a2514ee39ef722b08c  formal/FrontierResearch.lean
    c4a2bfde3c5a21b0aee57a577b269a425d8ad7b24f2229b2a77a02c0cfd9e54f  experiments/repeated-splits/trace.py
    28e3a92d0d6ba09a6c7f7eb9b3f18a55c645a1ba2927fd3dc61d9e127586d4ff  results/repeated-splits/check.json
