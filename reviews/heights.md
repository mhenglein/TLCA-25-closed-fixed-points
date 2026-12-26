# Heights in a single list · review and response

26 December 2026 · [Draft](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/54974696d318046d474e64b36a0fafde2eba9ac2/notes/resolution/heights.md) · [Clarified note](../notes/resolution/heights.md) · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150)

**Conditional ordinary argument.** The independent reader checked the direction of the minimum and saturation arguments against the field bounds. The calculation requires the literal print construction, the occurrence invariant in an unfinished list and the fresh delivery after arbitrary work. This review establishes neither separation nor merger.

## A challenge to the approved link

The reader initially objected that list equality could not recover the inputs without a charged projection argument. That would be a problem for arbitrary inputs. Here the two inputs are already fixed by the same F at cᵢ. After i front steps along the old token, take one back on the left and one front on the right. With l and r the approved pair of packets, both sides reach Aᵢ(l, Jᵢ₊₁(r) Gᵢ) under the same context. List equality thus gives equality of the F outputs by congruence, and fixedness gives the result. The reader rechecked this calculation and withdrew the objection. The [coverage argument](../notes/resolution/heights.md#2-one-link-per-trial) now spells it out.

## The application of a child to a tail

The [first version on main](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/9d9e04edc0a6244fb55c6d85171b96968fd9a342/notes/resolution/heights.md#4-finding-a-printed-pair-in-an-unfinished-list)
missed a formation rule. In both f₀ and g₀ a child with all
five arguments takes one further argument, the remaining tail.
The displayed signatures alone assign T to that child and give
no application rule with T in operator position.

The [repair](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8091054347)
allows two expressions of label T to make an application
of label T. Only a supply still waiting for an argument may
introduce an exterior abstraction. Split the linear context
at the new application, as at ordinary applications. Under a
reduction in one child the premises persist by induction. At
the application itself a root contraction is impossible since
the left expression retains T. At an ordinary supply use the
substitution argument of [§4](../notes/resolution/heights.md#4-finding-a-printed-pair-in-an-unfinished-list).
This adds no term or reduction rule to the underlying calculus.

Two independent readings caught this omission. The old
packet remains unique and the raw origin still reduces forward
to the observed packet. These are the only uses of this grammar
in the field estimate. The fresh delivery, saturation and cost
test use that estimate. [Distance](../notes/resolution/distance.md)
also uses the repaired rule, with A naming the tail label.

The [Lean input for the repair](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8091323623)
uses the compiler and list templates of heights. In the
order specified there, the complete input has SHA-256
`bbbc2e2dbb51bc1b6d1fc9b8c868bd7d8e762c81c10f56df32030c867738d0e4`.
The integrator ran it with Lean 4.33.1 and warnings as errors.
`Exterior.oneOld` counts the symbolic slot after any reduction.
`Slot.actualHistory` supplies the extra step needed for the
actual insertion a X. After n parallel rounds the slot has
an n-round history of X, allowing idling. This works even for
open X. A bare replacement X at a head position would not
give the same argument.

`Boxed.delivery` and `Costs.literalFieldAt` assume successful
controller computations. They handle an occurrence under the
opened binder, including in an unfinished list. In the print
case the n rounds run from the printed components to comparison
terms. The paths from the observed components to those terms
are free and can be arbitrarily long. Neither a bound on the
history of the key nor the rejection inequality follows.

## Remaining dependencies

* To project a free delivery in §4 one needs the raw packet at the tracked occurrence to reduce **to** the displayed pair. A bare common reduct would be insufficient. The statement now makes explicit the direction provided by the pending-index invariant. Retaining the old token once uses linearity of the wrapper and tail positions.
* Finite e in §5 first gives an approved endpoint of finite height. Cofinality identifies that endpoint with P, and the approved link identifies it with b(K). Section 6 assumes this merger when it matches the historic packet. Its strengthening is a uniform ceiling even after arbitrary work.
* The saturation bound counts complete developments starting at the certified xᵢ. It cannot be read as an upper bound on the starting height or as a bound for an arbitrary reduction strategy. Raising Nᵢ may change the installed program.

## Replays

The reader and integrator separately ran `python3.12 -IB experiments/resolution/heights.py`. The finite checks passed for 20 deliveries and the eighth-round comparison including the negative control. The integrator retrieved the three Lean sources linked in [§8](../notes/resolution/heights.md#8-scope-of-the-checks), verified the three SHA-256 values including final newlines and ran each with warnings as errors on Lean 4.33.1. All passed. These initial tests check projections, the abstract minimum, and conditional bounds. The later input above also checks the exterior and its use for literal packets. The self-interpreter and the coverage proof for all closed solutions remain ordinary mathematical work.
