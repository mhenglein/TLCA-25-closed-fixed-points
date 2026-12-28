# Review of the closed-probe construction

28 December 2026 · [Argument](../../notes/keys28/probes.md) · [Final proof input](../../notes/keys28/ClosedKeys.md) · [Replay](../../notes/keys28/probes-replay.md)

## Readback

`Conclusion.closedProbes` constructs one pair of operators F, a common operator H and a class D. In `Spectrum`, F is a Lean function on two Bool values with closed λ terms as values. It need not program a branch on a live input. The surrounding H is itself a single closed λ term, and its equation at both keys is checked. `Available` uses one closed supplier to realize both coordinates before asking for their independent positive periods. The quantifiers permit every closed term. The reverse implication constructs the default supplier. `allH` counts all periodic H classes. `fibre` describes the preimage of D, without assuming that each supplier is itself a periodic H program.

## First objections and resolutions

* [The first height audit](Height.md) correctly observed that a positional classification cannot turn a child into a periodic value. Its two constant operators demonstrate this for an unrelated pair. The final proof requires a returning predecessor or a returning printed endpoint on the **same right operator**. `oldPair` supplies equality to one of them. `Back` and `returns` verify closure under β and under a preceding phase. The probe projection deliberately drops the auxiliary state. Separation reads that state from an unconsumed operand of a pending application.
* [The marker audit](Marker.md) rejected shape alone. Its permissive relation examples are not counterexamples to the actual lists. `Ink.hit` carries a reduct from a specified closed source. `Ink.pulls` checks the substitution case and `Ink.cross` preserves the old bound before arbitrary further comparison. The unequal lists in `Passage` need no relation between their printers. The key exclusion does need the right prints to return. The later comparison of two local histories uses the *same static list*.
* [The independent clock](Clock.md) passes the projection and symbolic transition tests. Its failed general Scott substitution remains a recorded diagnostic. The final proof uses [the verified cyclic packets](../../formal/FrontierResearch/PeriodAmplification/Packets.lean). `cargoClean` permits arbitrary hidden values. In particular it does not depend on normal forms of their tags.
* [The graph audit](Links.md) rightly rejected deriving whole program equality from closed applications alone. `Loom.raise` proves equality in the free body. `Installed.one` uses actual cancellation on the periodic part of H. [The intermediate readback](Installed.md) correctly identified the outstanding assumptions at that revision. Its warning about distinguishing suppliers from tuples is addressed by stating `Available` and `Fibres` separately. Coordinatewise equality of a tuple is precisely the count needed here.
* The early graph used a separate b(c). Its phrase “period-0 witness” refers to the Lean index zero for a return after one step. All periods here are positive. The final fallback is the common self-application term D. This makes its availability immediate. `Make.examIff` tests positive powers on the exact operator template. `Make.hits` uses interpreter coverage up to β. `Make.compile` constructs a program table that meets the relaxed coverage requirement. This supersedes both the literal syntax requirement and the preliminary external compiler assumption.

Earlier reviews are retained as source records. Their provisional verdicts refer to the indicated stage of the proof. The result above depends only on the final input and the library identified in the replay instructions.

## Final checks

[The completed-source reread](FinalA.md) independently replayed the exact input and confirmed the compiler, both directions, the tuple interpretation and the cycle phases. The readback counts the five fields of Installed. Table supplies four ingredients and the evaluation law comes from specialization. The [public statement](../../notes/keys28/probes.md) makes no assertion about equality of arbitrary programs on the basis of two closed tests.

The [machine transcript](../../results/keys28/probes/ClosedKeys.txt) reports the expected foundational dependencies only. The deciding statement `closedProbes` is existential, with no supplied printer or proof of coverage as an argument. No project axiom was introduced.
