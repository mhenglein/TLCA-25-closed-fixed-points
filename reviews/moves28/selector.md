# Audit of fixed-point selection on literal rows

29 December 2026 · [Proof](../../notes/moves28/selector.md) · [Replay](../../notes/moves28/selector-replay.md) · [Controls](../../notes/moves28/selector-limits.md)

## Independent checks

The [Sail9 review](../../results/moves28/selector/SailAudit-archive.json) independently checked the full 1,414-line input with SHA-256 `50287201ec29a3ebd69f2c339fcbf94a032668c5450374504082ab81d4c3ccd5`. It checked that the two lists may have independent data, that the size used is the actual common endpoint, that the link and W kernel hold for the literal terms, and that Curry and both recursions discharge their premises. It accepted the infinitude result in scope.

The [choice control](../../results/moves28/selector/PickRule-archive.json) checked row infinitude and both directions under explicit β-congruence and selector hypotheses. It gives a two-class external rule. Its attempted cancellation is superseded by `common` and `uniqueRow`. The [omission test](../../results/moves28/selector/Picked-archive.json) keeps a surviving branch and correctly leaves exclusion undecided.

## Integrator checks

* In `selectors`, h ranges over closed terms, and the premise applies to every closed input. The anchor premise is separate. Only `criterion` can dispense with both. For the concrete test, `currOk` proves the selector law and `pinEq` proves the anchor equation.
* Cancellation uses one fixed value at two rows. Injectivity of W alone does not permit that cancellation. The two orientations of the list lemma and the special value at z are essential.
* `readRows` preserves the endpoint when removing the identity or constant wrappers. `deepHalf` compares the opened prefix and `deepOut` uses the actual final argument. `uniqueTag` recurses on a strictly decreasing natural number with a separate start case.
* The exceptional value has tag I, distinct from every pair ⟨I,x⟩. `couriers` gives fixedness, separation from the exceptional value and the exact kernel for arbitrary labels. `many` instantiates these with the repository witness sequence. Infinitude requires only this injection.
* `Protect` states the first result for W(z,z). Transfer to P(z) uses the [existing link](../../notes/moves28/fresh.md). The external two-class construction and its use of a choice on classes are ordinary mathematics. They are outside the claim of the Lean replay.

Verdict within this scope is PASS. The general problem, omission test and realizability of the external choices remain open. No paper or library change.
