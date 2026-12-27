# Coupled synchronization still inherits extra fixed points

Date / author / session: 27 December 2026 / W27 example lane
Approach ID (`Axxx`): W27 exploratory construction, linked to Q001 and A010/A018
Base commit: `2d6fe3160a8816a06a16f183d0a870122a509a89`
Status: **completed, obstruction for recoverable synchronization**

## Exact question

Can two finite-answer tests be enforced by one closed operator using a
Church-pair state or a shared hidden input, so that the resulting operator
has only the intended finite set of answers?

## Construction and assumptions

For arbitrary closed programs `P` and `Q`, let `box x y` be the Church pair
with projections `fst` and `snd`. Define the single closed operator

    Pair(P,Q) z = box (P (fst z)) (Q (snd z)).

The Lean source implements this as `pairOp P Q = step (const P) (const Q) I`.
All terms are closed and all equalities are pure β.

For the genuinely coupled case, let `E` encode a hidden state, `D` be a
decoder with `D(E t) =β t`, and suppose a closed operator `H` satisfies the
intertwining equation

    H(E t) =β E(G t)

for one closed operator `G`. This is the mild representability condition of a
synchronization machine that carries its state through a recoverable encoder.

## Result and evidence

**PASS.** `pairFixedIff` proves, for every closed `X`,

    Fixed (Pair(P,Q)) X
      iff ∃ x y, X =β box x y ∧ Fixed P x ∧ Fixed Q y.

Thus componentwise pairing has exactly the Cartesian product of the complete
fixed sets. It cannot remove a hidden extra solution in either component.

The new coupled theorem `Wave27Sync.liftInfinite` proves that if
`G` has an infinite separated fixed family, then `H` has one too, using the
encoded family `E u_i`. Separation is recovered by applying the closed decoder
`D` to a proposed equality. The theorem needs no injectivity assumption beyond
the displayed β left-inverse equation and no η conversion.

It also gives `liftOne`, which transports each individual `G` fixed point to an
`H` fixed point. The decoder is used only for separation in the infinite case.

The bounded finite-state script verifies the product law for every pair of
endomaps of sizes at most three. It checks 1,024 map pairs and prints a
two-by-two example with the four product fixed points.

See [pairing](pairing.md), [recoverable state](sync_lift.md),
[finite control](../../../experiments/wave27/example/pairing_control.py) and
[output](../../../results/wave27/example/pairing_control.txt). The Lean
inputs are checked by the [replay script](../README.md#replay).

Both passed. The pairing declarations use only `propext` and `Quot.sound`.
The synchronization declarations use no axioms in Lean's report.

## Comparison with previous work

Canonical spectrum reports finite answer sets on selected fixed-point
combinator families while every constructed operator has countably many other
closed fixed classes. Paired spectrum records the same gap for two periodic
tests. The product theorem identifies the failure in the direct attempt to
combine those tests. Pairing transports every extra component solution to an
extra solution of the single combined operator, with the other component held
at one fixed point.

The synchronization theorem goes beyond independent coordinates. It says that
any coupled implementation which carries a recoverable hidden state and
intertwines one operator `G` inherits all of `G`'s separated fixed families.
A finite count for H would imply a finite count for G on **all** closed terms.
One could in principle establish that implication and the bound together.

This is consistent with the recent paired-spectrum record. Its finite answer
claims are conditional on periodic tests and do not classify arbitrary closed
solutions. A shared input can coordinate the selected rows, but it does not
remove a recoverable unlisted orbit.

## Limits

This does not prove that every possible one-operator construction has
infinitely many fixed classes. It only rules out componentwise products and
coupled machines satisfying the explicit recoverable-state/intertwining
hypothesis. A genuinely non-recoverable coupling might evade the theorem.
Such a construction would still need β separation and exhaustive coverage of
every closed solution, including divergent terms.

The finite-state script is a sanity check over ordinary finite maps. The Lean
theorems are the formal λβ results. Neither uses the script as evidence about
the cardinality of arbitrary λβ fixed sets.

## Next question

Can a finite candidate avoid every recoverable encoder while still forcing two
separated closed solutions? The first falsifier is a third fixed term produced
by a partial decoder or by one unobserved coordinate. If every successful
coupling admits such an encoder, the recoverable synchronization theorem would
close this route. Otherwise the missing feature is precisely the non-recoverable
state that a finite counterexample would need.

The [return test](diagonal-application.md) follows up without assuming a recoverable hidden state.
