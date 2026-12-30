# Guard27 scoped review

## Verdict

**PASS, conditional on the reviewed v2 list/linearity results, for exactly the
distinguished `s s` continuation and the local 8-step activation law.** I found
no loss or duplication before the `s` supply in the literal core. This is not a
verdict on the first-switch argument, the repair/noncrossing step, or Q001.

## Readback

The literal path after the first `B B` and `B M` has the decoder applied as

`D I (M M) B D I P`.

Thus the selected decoder has `j=I`, its `r` argument is discarded, and its
`s` argument is one closed normal `B`. In `prot`, the old hole is the sole
literal `s s`; every other application in the translated pair/list is headed
by the bound `outerJ`. After the `j=I` substitution the marked pair application
is schematically

`(I (I h K)) (s s)`,

where `h` is the pair binder. Removing the two identity guards leaves
`(h K) (s s)`. The guards are created by the `j` contraction, so they can be
selected from the following round (alongside the `r` supply); they are not
silently fired in the same round. The marked outer application is a surviving
constructor, not a redex: before `s` its right child is headed by the variable
`s`, and its operator after guard removal is headed by `h`.

The reviewed heights §4 linear `Y/T` invariant applies to this old packet:
the hole occurs once, `prot` only adds unary/application wrappers and does not
copy it, and the outer list binder is not supplied in this continuation. Hence
an exterior list step or an unfinished identity guard transports the marked
application once; it cannot erase or duplicate it. The unused `r,t,u` binders
also leave the body once. At the `s` contraction, substituting `B` for the two
occurrences in `s s` creates exactly one new `B B` occurrence. It is new and
cannot fire in that same parallel round. It may fire under pending `t,u` or
remaining identity guards in the next round, so those guards add idle work but
do not alter the selected lineage.

Consequently, on the selected lineage, the compulsory sequence is exactly

`B B, B M, i, l, d, j, r, s`.

For a residual square, a bit means that the next compulsory redex on this
lineage is selected. If both incoming bits are `1`, they select the same
unique residual and the second projection is empty; if exactly one is `1`,
that residual transfers once; if both are `0`, no phase changes. Therefore
the outgoing bits are `e && !f` and `f && !e`, and the projected count obeys
`count(F/E)=max(0,count(F)-count(E))`; a complete opening needs eight such
bits. The generic cube/square result is applicable once the reviewed
linearity premise is supplied.

## Limitations

This is an ordinary proof readback, not a formal verification of the
materialized v2 table. The private replay/tiles logs are finite abstract
controls and do not establish this instantiation. The verdict assumes the
reviewed list results (old-wrapper uniqueness/linearity, guarded restoration,
and the exact literal v2 constructor). It does not establish that the chosen
continuation exists through every repair, that all earlier marks reach the
common endpoint, or any global separation/finite-count conclusion.
