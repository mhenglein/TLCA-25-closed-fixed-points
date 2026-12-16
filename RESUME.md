# TLCA 25 · Morning handoff, 16 December 2026

[The original question](research/problem.md) is open. Can one closed operator have a finite number of closed β-fixed classes greater than one? Two examples of fixed points for an operator establish a lower bound only.

The [main revision](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/b93cc680c04d4a13bb734b0ee6239fb62a97c00c) is b93cc68. This archive extends [5e9286c](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/5e9286c0fd4cf6e4715e7c22deca195ad635d92b) with three released research checkpoints. Its base predates the reset. Keep it off main and follow the Global Attack Board on main.

## [Issue 150](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150) · Can there be a third class?

The [candidate](notes/overnight-coupled-r2.md#94-forcing-the-entire-program-and-a-copy-of-the-fixed-point) from [17d16f1](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/17d16f16c92004b8d452559516f180c16d493237) gives two distinct classes. Sections 94–95 constrain any third. Section 96 remains a draft.

1. [Forward tracking](notes/labelled-cut.md) at [2ec44f8](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/2ec44f81fa3331d3efd6de0d020d4a7bd8f9f7e9) gives a labelled cut on a supplied route with sufficient margin. A common reduct alone is insufficient. [Controls](reviews/labelled-cut.md) cover duplication, buried marks and a finite test on reachable histories. The missing step is to force such a comparison from an arbitrary third solution.
2. [Persistent labels](notes/masked-returns.md) at [40aaf03](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/40aaf0379784e929b05fa48fcde7496e03fa9035) give a necessary escape condition under the stated printer and display assumptions. Distinct open terms may still specialize to one closed class. See the [review](reviews/masked-returns.md).

**Next test.** Try the [growing register control](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7767420435) on the known class S. If it supports that same escape, identify what distinguishes it from a third solution before strengthening the condition. This test is pending at the recorded revision.

## [Issue 149](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149) · Periodic returns

The [protected-class argument](notes/protected-class.md) at 35fc2a5 concerns one classifier. The [period argument](notes/period-roots.md) at [8dc6b29](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/8dc6b292fa389d6daf0f81936648dd1e1b938803) lifts rotations to genuine closed cycles under the open reader laws, without bounding surviving copies. [Review and controls](reviews/period-roots.md) distinguish the ordinary argument from its formal iteration lemma.

**Next test.** Replace the open laws by observations of actual fixed inputs. Check whether a hidden child or substituted value can be called before the required prefix is exposed. Two arbitrary fixed classes alone do not supply the open laws.

## Checks on the three added checkpoints

All three Python traces matched their recorded JSON byte for byte. Lean 4.33.1 checked the four conditional statements in the reviews through stdin. They cover abstract iteration, two arithmetic implications and the quantifier step for persistent labels. The general lambda calculus argument, the printer hypotheses and the total count remain outside these checks.

## Checks recorded at the preceding handoff

* The combined draft passed 43 infrastructure tests. The protected-class trace matched the fixture byte for byte, including 410 contractions.
* The Lean 4.33.1 stdin block in the protected-class review passed using the existing compiled imports. It checks three conditional lemmas, with only `propext`, `Classical.choice` and `Quot.sound` across the reports. It does not certify the general fixed-point count.
* [Program gate](experiments/overnight-coupled-r2/program_gate.py) and [recursive call](experiments/overnight-coupled-r2/clean_call.py) passed their finite controls. No full formal build or independent verification of section 96 was performed.

Respect the exploration freeze. Use stdin for focused Lean checks. Keep the pre-reset library, this resumption file and speculative proofs off main. No new Lean files, LaTeX or PDF builds.
