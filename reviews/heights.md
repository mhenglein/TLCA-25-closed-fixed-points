# Heights in a single list · review and response

26 December 2026 · [Draft](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/54974696d318046d474e64b36a0fafde2eba9ac2/notes/resolution/heights.md) · [Clarified note](../notes/resolution/heights.md) · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150)

**Conditional ordinary argument.** The independent reader checked the direction of the minimum and saturation arguments against the field bounds. The calculation requires the literal print construction, the occurrence invariant in an unfinished list and the fresh delivery after arbitrary work. This review establishes neither separation nor merger.

## A challenge to the approved link

The reader initially objected that list equality could not recover the inputs without a charged projection argument. That would be a problem for arbitrary inputs. Here the two inputs are already fixed by the same F at cᵢ. After i front steps along the old token, take one back on the left and one front on the right. With l and r the approved pair of packets, both sides reach Aᵢ(l, Jᵢ₊₁(r) Gᵢ) under the same context. List equality thus gives equality of the F outputs by congruence, and fixedness gives the result. The reader rechecked this calculation and withdrew the objection. The [coverage argument](../notes/resolution/heights.md#2-one-link-per-trial) now spells it out.

## Remaining dependencies

* To project a free delivery in §4 one needs the raw packet at the tracked occurrence to reduce **to** the displayed pair. A bare common reduct would be insufficient. The statement now makes explicit the direction provided by the pending-index invariant. Retaining the old token once uses linearity of the wrapper and tail positions.
* Finite e in §5 first gives an approved endpoint of finite height. Cofinality identifies that endpoint with P, and the approved link identifies it with b(K). Section 6 assumes this merger when it matches the historic packet. Its strengthening is a uniform ceiling even after arbitrary work.
* The saturation bound counts complete developments starting at the certified xᵢ. It cannot be read as an upper bound on the starting height or as a bound for an arbitrary reduction strategy. Raising Nᵢ may change the installed program.

## Replays

The reader and integrator separately ran `python3.12 -IB experiments/resolution/heights.py`. The finite checks passed for 20 deliveries and the eighth-round comparison including the negative control. The integrator retrieved the three Lean sources linked in [§8](../notes/resolution/heights.md#8-scope-of-the-checks), verified the three SHA-256 values including final newlines and ran each with warnings as errors on Lean 4.33.1. All passed. These tests check projections, the abstract minimum, and conditional bounds. The entire self-interpreter, the invariant for all unfinished lists and the quantification over closed inputs remain ordinary mathematical work.
