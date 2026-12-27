# H27-0828 follow-up on `central/late.md`

I reread `central/late.md` against the marked-`E'` stress case in
`traceaudit/review.md`.

## Updated verdict

The late-supply objection is substantially repaired, under the stated
restriction that the recipient was already activated by a strictly positive
number of fixed successors. For `R(S^k(y))` with `k >= 1`, the first outer
successor uses `y sigma` only in its second component. A mark in `y`'s `E'`
component is discarded by that projection, while the successor's own `E` is a
clean constant. Repeating the argument leaves only marks in the numeral
operand, where the existing dispatch/fold lemma applies. The two paths in the
displayed square start at the same decorated source, and `Path.supplied` is the
right transport law for copies. This resolves my earlier specific objection to
part (B) for genuinely late supplies.

The raw test's first-activation counterexample remains relevant only to the
excluded case `k = 0`. That case is handled separately by part (A), which only
needs to rule out a deep host in the numeral operand. A mark in the first
pair's `E` can survive, but the claimed right-depth bound of at most three
outside `m` would prevent it from being the deepest member of the long paid
chain. This should be stated explicitly as the reason no first-activation
`E'` mark is needed.

## Remaining condition

The repair still depends on the origin invariant asserted in `late.md`: every
active recipient that receives a late index must have a path from
`R(S^k(t))` with `k >= 1`, and the only free pending index must be the `t` in
that successor chain. That invariant is not formalized here, so the global
result remains conditional on the prior exterior-grammar/linearity argument.
If that origin statement is accepted, I withdraw the earlier claim that the
late `E'` case itself breaks (B).

No builds, repository changes, branches, or external writes were made. Scope
is released.
