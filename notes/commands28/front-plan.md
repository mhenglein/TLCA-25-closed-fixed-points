# Raw one-round test

28 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8158419240)

Can we prove Exterior on the actual C021 syntax for all data without assuming a translation to a typed calculus? This is the flagged gap from [the rank review](../../reviews/commands28/finite-stage.md). Do not use any erased syntax in the new proof. If successful, the proof of [unbounded prices](finite.md) will need only the ordinary numerical listing and compiler.

Normalize A and B inside the two recursive binders while keeping each literal Y fixed. In a single round from that shape the only head changes are at visible Y occurrences. Structural parameters of K and J must remain arbitrary open terms under their binders. Try to falsify preservation of the shape by substitution, a strict opening of Y, and a change inside a binder. Do not prescribe global selection of Y, or assume a trace uses only head steps.

Use a semantic upper bound on the number of permanent applications on the right edge after every further schedule. Its source at a G call is zero. Show it increases by at most one per paid step, and at most two at a stage. Test the positive branch of the free-step rule on all binders. Follow just one old payload, either visible or in one of the permanent cells in the tail. Each paid step can place at most two additional edges on the path to it. Normalize a selected opening after each step by ordinary reduction and transport any remaining steps by the checked rectangle, without charging work to the old argument. Then build a Pattern large enough to include **all** results at a given budget and prove Complete. Test the actual unbounded conclusion and the overestimate without Exterior as an assumption.

Use Lean 4.33.1 on the [Positive input](finite-replay.md). Save successful and failed inputs and distinguish diagnostics from counterexamples. Stop at success, refutation or five inconclusive approaches to the same issue. The numerical compilation and selection arguments remain ordinary. No publication or change of the problem.
