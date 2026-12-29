# Independent review of the one-print injection

29 December 2026 · [Proof](../../notes/moves28/once.md) · [Lean fragment](../../notes/moves28/Once3.md) · [Tests](../../notes/moves28/once-replay.md)

Two separate reviewers read Once3, SHA-256 `f380557b9ac2860e7169f618a296106636f9abe7a81540590c66af27cbd69ac3`. Both accept the stated specialization. The [first review](../../results/moves28/once/OnceRead-archive.json) checked the role of the two travel lengths and independently recompiled the input. The [second review](../../results/moves28/once/OnceAudit-archive.json) traced the generic table proof and revisited the earlier one-link objection.

## Issues checked

* **Are there hidden cases at the variable?** The body renaming can identify names, but it leaves application count unchanged and still gives a reduction to the specified target. An item applied to its tail cannot become a variable. It keeps both components available after reduction. This is what permits the last-item comparison.
* **Must the two programs have advanced equally far?** No such assumption is made. Inside a pending operator the terminal variable forces agreement of the two lengths. In the outer tails both positive lengths are compared until a mismatch would violate the front exclusion. The case of no advance on one side uses the operator view directly.
* **Does selection hold on open arguments?** The proof assumes selection on closed terms. The two closed probes give the open stream behavior by the result in [Veil20](../../notes/moves28/Veil20.md). The lifted comparison uses substitution on raw syntax and the stated compatibility field.
* **What if the wrapper identifies old arguments?** On supplier values the selector applied to the wrapper recovers the raw term up to β. This suffices to reflect equality for that family. The proof does not assume global injectivity.
* **What is counted?** `Once.all` quantifies over every closed h satisfying `Chooses h` and every closed parameter z. The supplied sequence of pairwise distinct fixed classes proves infinitude of the full set. Exhaustion by that sequence is unnecessary. There is no conclusion about arbitrary other fixed-point equations.

Both reviews apply to the particular table. The extra Sync premise in the generic interface remains a separate obligation in other applications.
