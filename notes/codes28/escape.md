# Recovery restricted to inputs outside the code image

28 December 2026 · E28 · [plan](plan.md) · [Q001](../../research/questions/Q001.md). Ordinary proof. Assume 1–3 of the [probe test](rigid.md). A periodic value has a positive return, with equality modulo β. Observations here are by closed terms.

## Two conclusions

There is a computable sequence z₀,z₁,… of closed terms with these properties.

1. Each zᵢ is outside the entire image of C and has no abstraction reduct. All Hⁿ zᵢ are pairwise distinct as the ordered pair (i,n) varies, including n = 0.
2. Choose any finite tuple of the zᵢ, allowing repetitions. For any closed program R on that tuple, suppose that C(R w … w) is periodic for **some one code** w repeated in all positions. Then no Hⁿ zⱼ equals C applied to its output at the chosen tuple, for any n,j. A program may form arbitrary finite observations internally, including H at independent times. The condition applies to the whole program including those observations.

There is also a sequence with the nonrepetition property made of **complete H-histories inside the image**, with computable T-preimages forming complete T-histories. Here code membership is intentional. The second assertion holds on their terms with the calibration at the fixed code C U. This extends the failure from a finite probe to terms with predecessors of every depth.

## First obtain an omitted term

At free x, weak head reduction of C x either produces an abstraction, continues forever, or reaches x with k arguments. In the first case every C y has an abstraction reduct and Ω is omitted. In the second no C y has one and I is omitted. Indeed until x is demanded every weak head step survives any substitution. Weak head normalization finds an abstraction if one is reachable, and confluence makes this test invariant under β. See the [project sources](../../sources/README.md#exact-weak-head-factorization).

The last case is impossible. At k = 0 it contradicts condition 2. At k > 0 substitute the abstraction W which ignores k arguments and returns C Z. Then C W = C Z implies W = Z by 3 since Z is not T-fixed. The abstraction W cannot equal Z. Thus one may fix an omitted term b for each encoder. No uniform algorithm choosing which of I or Ω works is asserted.

## Outside the image

Use the [syntax totalizer and program recursion](../../research/approaches/A019.md#a-general-waiting-argument) as in [the simultaneous waiting test](../resolution/default-histories.md#a-simultaneous-test-even-for-switches-on-codes). All programs watch one deterministically ordered, dovetailed search on the actual finite texts zᵢ of their waiting terms. Each event below is c.e. Search for the first event and issue these instructions. Unspecified columns may return Ω.

* A zᵢ lies in the code image. Instruct that column to return b.
* A zᵢ exposes an abstraction. Return Ω there.
* Two distinct pairs of indices and times agree. In one column at different times instruct it to return C Z. In different columns return C Z in the first and the fixed C U in the second.
* A proposed equation Hⁿ zⱼ = C(R zᵢ₁ … zᵢₛ) has a diagonal calibration as above. Instruct **all** columns to return C Z. Enumerate R, the witnessing reader for the calibration, the positive period, and all finite conversion proofs. For s = 0 just use a constant unary expression.

Each instruction contradicts its own event. For the last case abstract a single variable replacing all tuple entries. Its diagonal calibration survives, and the proposed equation contradicts [the one-input test](rigid.md). The other cases use the omitted class, confluence, and the nonrepeating probe orbit. Thus no event occurs. Computing zᵢ requires only writing the waiting syntax, never a successful termination. In fact the last test alone also rules out periodicity by using a constant reader whenever that periodic value is a code.

## Inside the image with a complete past

Use integer times t, with H xᵢ,ₜ = xᵢ,ₜ₊₁. Produce closed texts pᵢ,₋ₘ for m ≥ 0 using the same simultaneous specialization. For t > 0 write pᵢ,ₜ literally as Tᵗ pᵢ,₀. Set xᵢ,ₜ = C pᵢ,ₜ. The events now are an equality of two distinct positions or an equation xⱼ,ₜ = C(R xᵢ₁,ₜ₁ … xᵢₛ,ₜₛ) with the same diagonal qualification. For this part require the diagonal calibration **at a fixed code** C U. This allows different time offsets in the test.

At depth m search for m machine steps, ignoring events whose mentioned times are less than −m. Use a single deterministic enumeration independent of depth, and choose the first eligible event if one is present. Every column uses the identical bounded decision. In the absence of an event return the text T pᵢ,₋ₘ₋₁. In its presence use Z in every column, except that in a collision between distinct columns return U in the second. Syntax formation never evaluates the referenced programs, so all these bounded programs return.

If any event exists take the least triggering depth m. All positions used by that event are now T-iterates of the chosen terms, with exponents m+t ≥ 0. For a collision the same argument as before applies. For a recovery equation form one closed unary program that supplies its argument at the specified H-iterate offsets to R. Its calibration at C U is unchanged, since H fixes C U. It contradicts the probe test at depth m+t. Thus no event exists, all recurrences hold, and we have the claimed histories. This is a bounded test on enumeration **steps**, even if no events are ever enumerated.

## Limits

The outside terms are only certified outside at time zero. We did not prove that their orbits never enter the image, that they have a complete past, or that the histories in the second construction ever leave the image. All these points are nonperiodic by construction. None is an additional fixed point. A closed H could still have only two fixed codes if it avoids all extra fixed terms without supplying any recovery of the kind tested here. In particular a separate constant for each desired output would evade the diagonal qualification on nonperiodic outputs.

## Precision after the independent objections

Here are the missing compiler details for the two searches. They are separate uses of recursion. In each, fix the syntax and the ordering of a proof enumerator first, including its step convention. It enumerates finite tuples of naturals, signed integers where indicated, closed λ texts and finite certificates for β chains or reductions. It checks finite data, with invalid records ignored. Enumerate, for example, by increasing string length and lexicographically within a length. This requires neither negative β tests nor a live evaluation of the candidate terms.

Let s(e,a) specialize machine e at address a as a program ignoring its argument. Let h be the total syntactic constructor of [A019](../../research/approaches/A019.md#a-general-waiting-argument). Put P(e,a) = h(s(e,a)). This is a finite closed text even when the program does not halt. It is β-equal to the output term whenever that program returns a closed text. The texts are available uniformly before running the search. Construct a machine description from a proposed e using **only P(e,a)** for references to unknown terms. By the numerical recursion theorem choose e with the same partial function as the resulting machine. It is equality of computed partial functions that is needed. A bounded simulation below always times the same fixed proof enumerator using the same proposed e, never the running time of the fixed-point machine itself.

* Outside, the address is i and zᵢ is P(e,i). On every address simulate exactly the same enumeration until it emits a verified event. If none occurs, run forever. The first accepted record determines a total function of i giving the instruction for that column in the list above, with Ω in every unspecified column. The program returns the syntax of that instruction. Since the enumeration and its order are independent of i, a first accepted record forces all of its finitely many referenced columns to have the specified values. A collision record tests every i,j,m,n in ℕ with (i,n) ≠ (j,m), including two time-zero values in different columns. A recovery record includes a closed q, a positive k and a proof Hᵏ(C(R (C q) … (C q))) = C(R (C q) … (C q)). Set S = λu.R u … u. Any code of an observation or hidden constant inside R stays exactly as written. The same proof gives periodicity at C(S(C q)) by β. After instructing every column to return C Z, the claimed equation becomes Hⁿ(C Z) = C(S(C Z)). This contradicts `calibrated`. No identification of the witness C q with C Z is used.
* Inside, the address is (i,m) for time −m. Use P(e,(i,m)) in generating the terms tested by the enumerator. Include all distinct (column, integer time) pairs in the collision tests. For an address of depth m take exactly the first m computation steps of the common enumeration, then filter the records already emitted for ones with every referenced time ≥ −m. This filter is outside the simulated budget. Select the first eligible record if any. If a valid record is emitted at step b, it is eligible at every depth at least the maximum of b, zero and the negatives of its times. Thus any true event has a least triggering depth, possibly caused by a different event. Each shallower program returns a T application at the next depth. Induction therefore gives pᵢ,ₜ = T^(m+t) pᵢ,₋ₘ for every t ≥ −m, using the literal definition also at positive times. No synchronized termination time for different programs is assumed.
* At an inside recovery record the unary program is S = λu.R (H^(m+t₁) u) … (H^(m+tₛ) u), with s allowed to be zero. All these exponents are nonnegative. At C U each argument equals C U because H(C U) = C(T U) = C U. The recorded positive-period proof therefore supplies periodicity of C(S(C U)). At C Z the arguments are the values forced by the common instructions through that depth. Again `calibrated` applies. Repeated tuple entries and arbitrary closed constants in R do not affect either substitution.

This supplements the [original audit](../../reviews/codes28/audit.md). The effective syntax construction remains an ordinary proof.
