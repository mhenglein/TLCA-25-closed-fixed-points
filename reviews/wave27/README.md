# W27 review record

27 December 2026 · [Scope and replay](../../notes/wave27/README.md). These are independent agent readings and a coordinator follow-up. They do not constitute human review or a verification of Q001. References in the first verdicts to temporary Lean filenames correspond to the same stems in the archived Markdown sources. The checksums refer to their actual inputs.

## Complete histories

The [web review](web-review.md) left the interpretation argument pending. It asked for the actual finite pool, the projection needed for a closed iterate, the first-hit induction and the truth-token transfer. The [response](../../notes/wave27/bridge/support.md) constructs the pool as the legal subsets of a finite closure under clauses. The proof uses the full argument at application and projects each selected closed witness separately. The [stage](../../notes/wave27/bridge/Stage.md) and [finite-pool](../../notes/wave27/bridge/Carry.md) checks have narrower scopes. Independent verification of the full response remains pending.

The [first index review](coding-review.md) objected that changing a supplied history could invalidate the triggering machine trace. The [second verdict](coding-second.md) withdrew this objection after clarification that the one fixed program returns literal syntax. Its suggested β test had no computable negative branch. The [trace argument](../../notes/wave27/bridge/indices.md#why-a-certified-computation-cannot-change) spells out the step bound, both positive certificates, fixed index, finite prefix induction and use of the exhaustive list. The argument still depends on ordinary computability theory.

## Simultaneous readings

The [initial diagonal review](diagonal-review.md) correctly identifies the need for a missing pair, a single open return and a range law on all inputs. Its final conditional calculation assumes every reading is already fixed. That premise fails here, since constant programs give every diagonal. The right invariant is S(D) ⊆ D. This suffices to identify Fix(S ∘ R) with **D ∩ Fix(S)** for a retraction R. The [application](../../notes/wave27/example/diagonal-application.md) supplies the omitted pair using the joint test at periods one, proves both directions and explains the two-coordinate specialization. The initial reviewer assessed [three inputs](../../notes/wave27/example/Diagonal.md). The [two-input strengthening](../../notes/wave27/example/Two.md) was a subsequent Lean experiment. Its extension to the chosen operator family uses the ordinary paired-spectrum result.

## Other checks

The coordinator found duplicated cycle visits in the first count and repeated constant controls in the gate experiment. The [subset check](../../experiments/wave27/periods/cycle_sets.py) uses powers to test transitivity on every nonempty subset of each finite map. It agrees with the corrected traversal count. The [gate note](../../notes/wave27/coding/report.md) corrects the missing finiteness requirement in the terminating case and separates the general syntactic argument from the particular Ω proof. There is no independent proof review of the extension to arbitrary closed G with no abstraction reduct.
