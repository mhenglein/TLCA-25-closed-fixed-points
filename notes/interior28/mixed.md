# One nonperiodic value rules out periodicity at every test

28 December 2026 · [Plan](certificates-plan.md) · [Decoder and comparison](certificates.md) · [Strict input](ShotDigit.md) · [Review](../../reviews/interior28/certificates.md) · [Checks](certificates-replay.md)

Use the closed guarded operators Fᵢ of the [comparison theorem](certificates.md), with `Supplies` for their actual list data. All equalities are pure β. An output V has **arbitrary depth** at F when for every n≥0 some closed U satisfies V = Fⁿ U. These witnesses can vary with n. A positive period means Fᵖ V = V for some p≥1.

Let X and Y be arbitrary closed terms. With free f put

    S t = Ω Ω t,      Δ = λd n.f (d d (S n)),
    R(d,k,Y) = fᵈ (Δ Δ (Sᵏ (Ω Y))),
    A(d,k,Y) = λf.R(d,k,Y).

Here d,k≥0 are integers. Fix ONE i and suppose

    X Fᵢ = A(d,k,Y) Fᵢ.                                                  (1)

Then the following hold.

1. **For every j, X Fⱼ has no positive period at Fⱼ.** This includes i. No assumption on X outside (1) is necessary.
2. Suppose j≠i and X Fⱼ has arbitrary depth at Fⱼ. Then X (λu.f u) is β-equal to a display R(d+l,k+l,y) at free f, with l≥0. The payload y may still use f. More exactly there is a reduct x of the weakened Y with `Clash i none x y`.
3. If, in addition, Y has a β-normal form, then **for every closed abstraction B**, X B = A(d,k,Y) B. This last assertion fails for arbitrary Y, even at a second guarded test satisfying the depth premise.

Statements 1 and 2 are `excludesAny` and `matchAt`. The kernel checks the normal case of 3 as `liftNormal`. For the normalizable case replace Y by its normal form using congruence in both places. No η is used. On an arbitrary argument B the free calculation uses X (λu.B u). For B a literal abstraction that argument reduces back to B.

## Why depth is enough

One step on Δ Δ followed by a step on its argument gives R(d,k,Y) →* R(d+1,k+1,Y). Substitution shows

    A(d,k,Y) F = Fⁿ (A(d,k+n,Y) F)

for every F and n. In particular (1) gives arbitrary depth, even a coherent history. A positive period also gives arbitrary depth, by taking a sufficiently large multiple. The kernel proof `Deep.cycle` uses cancellation, which is available here.

Now suppose j≠i and the second value has arbitrary depth. Prepare X f by using λu.f u for f. Its instances at Fᵢ and Fⱼ are unchanged up to β. A first outer call on these two values forces the prepared term to reduce to f U. Indeed lifting the first interpretation through a guard gives either a free f call or a literal Zᵢ head. The latter remains that same head at j, where Zⱼ is required. A bare abstraction could not match the guard application. See `P28Free.expose` and `peel`. Cancel the first call in each closed interpretation to retain arbitrary depth for U. Induct on the requested finite depth. Thus the prepared term itself has arbitrary f-depth (`freeDeep`), with no choice of an infinite reduction strategy.

By (1) the comparison theorem gives `Near` from the open display to this prepared term. Replay a reduction to a display on the left. The right is productive by the preceding paragraph. No prefix, first half or second half can be lost. This gives exactly 2, including the identical l on both indices of the display. For normal Y, x is the weakening of Y by rigidity. In a clash starting with that term, no f call occurs on the left, and the literal guard needed to introduce one on the right would contain a redex. Ordinary constructors therefore agree recursively (`Clash.clean`). Hence y=x. Removing the l common advances proves 3.

Finally a positive period for X Fⱼ gives `Near` at j between the prepared input and its own positive f-iterate. A display there would have to have the same offset after a nonzero shift. This is impossible by `Near.positive`, even when the payload is open. If j≠i, statement 2 supplies exactly such a display. For i use the direct offset calculation on (1). This proves 1.

## A counterexample to unrestricted recovery

Choose any closed W and two distinct indices. Let

    X = λf.R(d,k,f W),           Y = Fᵢ W.

At i equation (1) holds after opening the binder. At j the value has arbitrary depth, with payload Fⱼ W. If the same Y could be used there, the offset classification at j would give Fᵢ W = Fⱼ W. Their distinct rigid heads contradict this. See `varies` and `limits`. The all-default family in `Keyed.available` gives concrete data satisfying every premise even without a self-referential decoder.

The values excluded by 1 lie outside **every** periodic test at the other index. This is stronger than observing that the designated emitter itself is nonperiodic. It applies to every possible spelling of a program agreeing at i. It gives no upper bound on the undesignated fixed classes of a single operator and no new total fixed point count.
