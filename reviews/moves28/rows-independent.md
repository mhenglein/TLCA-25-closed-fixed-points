# Surface13 independent review

## First verdict

`Surface13.src` is a strict, axiom-clean (apart from `propext`, classical
choice, and `Quot.sound`) Lean development of a real two-key row/profile
construction.  The replay is `PASS`, and the central local statements about
the compiler, printer collision, indexed movement, and row cycles are
mathematically supported by their displayed hypotheses.

It is **not yet a solution of TLCA 25**.  The final theorem constructs a
single closed term

    family op r = lambda x. op (r x)

and proves only the pointwise equation

    family op r x =beta h (r x).

The `Unique`/`Infinite` alternatives are properties of the row operator
`h (r x)`, not of the closed operator `family op r` at its fixed points.  No
theorem states `Fixed (family op r) (h (r x))`, nor a coverage/separation
theorem identifying every fixed point of `family op r` with such an output.
That is the decisive remaining gap.

## Evidence and replay

- Reviewed source: `lead/Surface13.src`, SHA-256
  `3740a807efd370f3bc5d0473f00d6ec8783c03c04a9f5fc7924a5347a39c87fe`.
- Supplied log SHA-256:
  `e08d8aa88cf5a24144ec00f687b33ffd9d6aa14e8d77f103eb4a6b66aeec65fa`.
- Base checkout: `2d6fe3160a8816a06a16f183d0a870122a509a89`.
- Command: `LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true -j1 --stdin`
  from `formal/`, with the source on stdin. Exit status `0`; replay output
  hash equals the supplied log hash. No `sorry`, `admit`, `axiom`, or `unsafe`
  marker occurs in the source.

## Anchor and searchable predicates

`Gate.test` is chosen as an exact classifier for
`agrees x := Beta (fst x) (snd x)`, and

    anchor := test (box I I).

`testPair` proves

    Beta (test (box x y)) anchor <-> Beta x y.

This is a valid classifier reference, but it does **not** prove
`Fixed test anchor`, i.e. `Beta (test anchor) anchor`.  The theorem only
controls applications of `test` to boxed inputs; it gives no fact that
`anchor` itself is a box or that its two projections agree.  The fact
`Beta anchor anchor` is just the reflexive unfolding of `anchor`, not a fixed
point statement.  Thus any prose calling `anchor` an unconditional fixed
pair is unsupported.

`Gate.allPredicates` is genuine for its stated scope: from
`Histories.Search P` and `ClosedUnder P` it constructs `r` with
`P x <-> Beta (r x) anchor`.  This is an existential, beta-saturated
classifier theorem; it is not a computable universal classifier for arbitrary
predicates and it does not require `anchor` to be fixed.

## Compiler, marks, and printer collision

The replacement mark is explicit:

    label f z = judge (box f z)
    stamp f z v = o (label f z) v.

`TagA.atKey` collapses all payloads when the first field is either rigid key;
`TagA.off` and `otherMark` rule out the required `I`-row collision when the
payload differs from `core`.  `pairKernel` gives the exact general collision
condition: either the whole pairs are beta-equal, or both first fields are
on-key.  Therefore “impossible printer collision” is correct only in the
off-key use actually made by `missed`/`distinguishOff`; it is not a global
no-collision claim (key collisions are deliberate).

`Loom.atKey`, `raise`, `spec`, and `installed` are checked structural beta
proofs.  `Make.compile` supplies an actual `Program` witness via the finite
interpreter/quotation constructions, and `build` turns it into a `Table` and
then `Installed`; these are not left as free compiler assumptions.  The
recursive `rise`/`trail` equations are likewise proved by `load`, `send`, and
`one`, not postulated.

## Counts, movement, and what is actually exact

`Installed.uniqueH` and `Installed.one` give an actual unique fixed class for
the base `high (raw E)`, with representative `memory E`.  `offInfinite` gives
an injectively indexed infinite family of fixed points for every switched row
`switch c z` with `z` off `core`; `switchRows` proves the exact row-level
equivalences `Unique (switch c z) <-> Beta z core` and
`Infinite (switch c z) <-> not Beta z core`.  Since closed syntax is
countable, these row counts are 1 or aleph-zero.

`Rotor.allPeriods` and `Spin.exact` genuinely provide one separated family
for each requested finite period and preserve the cross-row barrier.  They
do not claim that the displayed cycle witnesses exhaust all cycles; the
`Infinite`/`Unique` row statements are the exhaustive claims that are proved.

`Conclusion.closedProbes` genuinely packages the base two-coordinate
`Spectrum`; `Switch.switchRows` genuinely adds the parameterized row profile.
But `Answer.tests` stops at

    family op r x =beta h (r x)
    Unique (h (r x)) <-> P x
    Infinite (h (r x)) <-> not P x.

For a fixed point `X` of `family op r`, all that follows is
`X =beta h (r X)`.  Nothing in `Profile` turns that equality into
`Fixed (h (r X)) X`, and nothing forces every row output to be a fixed point
of `family op r`.  A decisive repair would need an additional diagonal
equation (or an explicit fixed-point coverage theorem) connecting
`family op r`'s own fixed set to the row outputs; without it the result is a
parameterized family of row operators, not a single operator with the
claimed total count.

## Status

PASS for the local Lean and row/profile claims.
OPEN for the TLCA-25 global implication; the family-to-own-fixed-set bridge
is a precise, non-cosmetic missing premise.
