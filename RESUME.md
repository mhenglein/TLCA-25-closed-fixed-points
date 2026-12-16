# TLCA 25 · Morning handoff, 16 December 2026

[The original question](research/problem.md) is open. Can one closed operator have a finite number of closed β-fixed classes greater than one? Two examples of fixed points for an operator establish a lower bound only.

Main reference [b93cc68](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/b93cc680c04d4a13bb734b0ee6239fb62a97c00c) at `b93cc680c04d4a13bb734b0ee6239fb62a97c00c`. This extends [the previous draft](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/6f96d92a4a2e829346b9c42b200e3b8a780a6392) with the [protected-class assignment](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7763096788) through `35fc2a5dc881652f784ea81eae800623fb695de9` and the separate [coupled-equations branch](https://github.com/mhenglein/TLCA-25-closed-fixed-points/commit/17d16f16c92004b8d452559516f180c16d493237) at `17d16f16c92004b8d452559516f180c16d493237`. The earlier draft used a different base from current main. Follow the board on main and keep this archive separate from main.

## Issue 149 · Last completed test

In [one implementation of a classifier](notes/protected-class.md) the named solutions share one open proof of fixedness. If two remain distinct, there are infinitely many fixed classes. The special form of the first defining links matters. This does not apply to all classifiers. See the [review and inputs](reviews/protected-class.md).

## Issue 149 · Unfinished argument on periods

The [question about taking roots](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7763136863) is whether an operator can keep its fixed points and suppress all longer cycles. The [simultaneous reader test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7763277471) produces observable rotations. The [history example](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7763366716) explains why such observations need not give actual periodic terms. The [bounded occurrence argument](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7763426600) proposes a lift under an extra bound on surviving copies. Those three comments are working arguments. There is no completed source or verified proof for this part.

First test the case without a bound. For each finite set of readers, record the finite portion of the Böhm tree that the readers inspect. Check whether the reader equations preserve this portion when the remaining subtrees are supplied by recursion. A successful construction must give a β-return of the term itself. Use the history example as a control.

## Issue 150 · Separate released draft

The [handoff](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7763863339) covers the [candidate and the leaf test](notes/overnight-coupled-r2.md#94-forcing-the-entire-program-and-a-copy-of-the-fixed-point). Sections 94 and 95 constrain a hypothetical third class. They do not exclude it. [Section 96](notes/overnight-coupled-r2.md#96-draft-checkpoint-on-ranks-at-an-intermediate-input) is unverified. Test whether the proposed low cut must be a labelled reduct of the chosen early input. Try duplication and a copy inside another payload. A common reduct alone cannot justify the rank comparison.

## Verification at handoff

* The combined draft passed 43 infrastructure tests. The protected-class trace matched the fixture byte for byte, including 410 contractions.
* The Lean 4.33.1 stdin block in the protected-class review passed using the existing compiled imports. It checks three conditional lemmas, with only `propext`, `Classical.choice` and `Quot.sound` across the reports. It does not certify the general fixed-point count.
* [Program gate](experiments/overnight-coupled-r2/program_gate.py) and [recursive call](experiments/overnight-coupled-r2/clean_call.py) passed their finite controls. No full formal build or independent verification of section 96 was performed.

Respect the exploration freeze. Use stdin for focused Lean checks. Keep the pre-reset library, this resumption file and speculative proofs off main. No new Lean files, LaTeX or PDF builds.
