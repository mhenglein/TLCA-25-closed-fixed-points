# D26-2108/A follow-up on scoped transport

## Verdict

I could not refute the repaired transport. I sign off on it as a sound route
under the conditions below. My earlier objection is therefore downgraded from a
counterexample to a missing ordinary lemma. The one-binder grouping remains
conditional until the weak-head replay and common-reduct construction are
written out, but the specific binder-capture concern is repaired.

## Checked evidence

I read the original LA note at
`$SOURCE/notes/s26/la/2026-12-26-cuts.md`
and the sibling transport file
`direct/transport/scopes.lean`.
The latter is SHA-256
`9b1d154d08860e32701b11ffa0bd9ac4a843759d404452e8e0a7f87aee84e2b3`.

The narrow command

`python3.12 swarm/lean-slot.py < scopes.lean`

returned code 0. `D26.both` depends on `[propext, Quot.sound]` and
`D26.boundary` has no additional axioms. No `sorry` or repository change was
used.

## Why the repair handles the original concern

`D26.both` proves the scoped substitution identity under a fresh binder. The
`put` operation uses the old binder as `some e`, and the theorem reduces both
readings to the same capture-avoiding `sub (plug ...)` expression. This is the
correct version of the earlier example `o (lambda x. h x)`: the transported
hole is represented as `q x`, with `q := I`, rather than as an ordinary free
`q` under the lambda.

`D26.boundary` covers a hole-filled operator redex. It constructs a new hole
whose true side is the contracted body and whose false side is the untouched
application. The theorem gives both exact readings and records that the inert
replacement is the fresh variable. This is the local fact needed when a redex
exists on one filling but not the other.

## Conditions required for the global replay

1. At every hole occurrence, store the complete enclosing-binder list and use
   `move`, `liftP`, and `fill` to lift it. A free marker must remain fresh under
   every surrounding lambda.
2. The union pattern must have disjoint outermost holes. A hole created by
   `boundary` must replace the whole application and is treated as a new
   outermost hole. Old holes inside that application are carried in its two
   side terms, not left as nested pattern constructors.
3. Prove a head-spine induction before entering the first union hole. Until
   that point, the union inert reading and each original inert reading have
   identical exposed syntax. If the spine entered a union hole, the original
   inert reading belonging to that hole color would reach its fresh variable
   at the same step, contradicting its activity. This establishes activity of
   the union inert reading.
4. For an operator-hole redex, use the `boundary` replacement only after the
   preceding active reading has been shown not to enter that application. The
   local fact `inert e q = var e` does not prove activity by itself. Activity
   follows because reaching the new hole would first have reached the old
   hole/operator in the active predecessor.
5. The induction must separately handle copying and erasure under a beta
   substitution. `D26.both` gives the binder calculation, while the proof must
   state that each copied side retains its full binder list and that an erased
   side is removed from both the ordinary and inert readings.
6. To use one filled coincidence, orient both conversions to a common reduct
   by confluence, carry the two colored hole sets to that reduct, and then
   erase their union. The result must be related back to each original open
   body, with all `v,y` occurrences retained as parameters. A single endpoint
   equality alone is insufficient without this residual construction.

Under these conditions, the proposed replay closes the gap I identified. The
Lean file proves the local substitution and boundary equations only. It does
not formalize the head-spine activity induction, the colored union invariant,
or the transitivity/common-reduct step, so the LA reduction should still be
labelled conditional until those ordinary arguments are recorded.

## Release

Only this follow-up was added. The prior report is preserved. All private
paths under this binder review are released to the parent coordinator.
