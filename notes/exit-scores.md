# A single contraction can change the exit count by an undecidable amount

16 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7772301825) · [Construction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7772405200) · [Checks](../reviews/exit-scores.md)

A first exit is a path to a chosen literal recursive call P, stopping at that call. In the list construction, count all the paths in a given expansion, with weight q per field descended. Subtract a common correction for each extra child as in the [forest score](finite-without-return.md#reading-a-finished-forest). Could one read the resulting change from a fixedness proof, ignoring the cost per level in the [interval test](gate-intervals.md#6-an-instruction-usable-before-separation)?

**Result.** Fix any N ≥ 0. There is one closed operator, with two distinct closed fixed classes P and S, for which all printed ends are fixed and equal to P. The first possible exit on a printed end has depth N. For a computable table of bits b(e,j) of our choice, we give closed terms with fixedness proofs and a single specified β-contraction between them. Both belong to P. On the specified expansions their difference in first-exit scores is

    q^(N+1) (1−q) Σ_{j≥0} b(e,j) qʲ.                                   (1)

The terms, contractions, fixedness proofs and expansions are uniform in e. Every coefficient needs just finitely many levels. Even when the difference is promised to be a **polynomial**, deciding whether its value at 1 is zero can be as hard as the halting problem. For one choice of table the existing limits as q approaches 1 from below are precisely all limits of computable rational sequences in [0,1]. Some rows have no limit.

This is an obstruction to using these scores on arbitrary fixedness proofs **before** establishing separation from all prints. It uses a printed gate, with a separate surviving fixed class. It does not counter the recognition theorem for an unprinted protected gate after separation. Nor does it give an upper bound of two. Everything below is an ordinary argument in pure λβ. [Q001](../research/problem.md) stays open.

## 1. The closed operator

Use I = λx.x, Ω = (λx.x x)(λx.x x), Church numerals and the inlined successor σ(n) = λu v.u (n u v). Choose closed terms l,r decoding numerals onto all pairs (e,j), with every pair reached at a positive index. Use a closed selector b for the table so that b e j x y at the indicated numerals returns x on one and y on zero. We also use e,j for numeral terms.

Here is the syntax as templates in two parameters f,g. Pass the wrapper variable a explicitly to the generators, keeping it fresh in the payloads. In displays below it stays free under its original binder.

    Gₙ = g g f n a,          Hₙ(x,v) = f f g n a (a x) v,
    B(x) = λa.H₀(x,G₀),      C(x,y) = λa.H₀(x,H₁(y,G₁) G₀).

Use σ(0) as the literal index 1 in C. Write Bᵐ for m nested literal fields. Define

    D = λd.B(d d),           P = D D,        Pₘ = Bᵐ(P),
    A = λd t.B(d d t),       S = A A Ω,
    Y = λy e j t.b e j (λv.C(t,   y y e σ(j) t I))
                        (λv.C(P_N, y y e σ(j) t I)),
    X(e,j,t) = Y Y e j t I.

The dummy v is fresh and unused. We specify the two closed terms for f,g now. A superscript [u,w] means use the templates above with f := u and g := w, avoiding capture. All references on the right are to templates in the bound variables, so this is finite ordinary syntax.

    f = λu w n a z v.u u w n a (a P_N^[u,w])
                     ((u u w σ(n) a z (w w u σ(n) a)) v)
    g = λw u n a.(u u w σ(n) a
                     (a X^[u,w](l n,r n,P_N^[u,w])) (w w u σ(n) a))
                   (w w u n a).

The operator is F = λx.B(x). As in [the earlier closed forest](first-disagreement.md#2-premature-openings-on-a-shortest-route), the generators need not be normal. A finished stage is Hₙ(x,v), where v is a tail. A tail is Gₙ or a stage at the next index applied to a tail at the current one. Indices need only be convertible to the requisite numerals. In six or four head steps respectively,

    Hₙ(x,v) →* Hₙ(P_N, H_{σ(n)}(x,G_{σ(n)}) v),
    Gₙ      →* H_{σ(n)}(X(l n,r n,P_N),G_{σ(n)}) Gₙ.                      (2)

In particular B(z) →* C(P_N,z). At the indexed field Hₙ(z,Gₙ) the first expansion with z = X(l n,r n,P_N) and the second expansion with z = P_N give the identical term. Equality at level n propagates back to level zero by the front expansion at each earlier level. Thus

    B(X(e,j,P_N)) = B(P_N) = P                                            (3)

for every e,j. The equality holds before any appeal to fixedness of X.

At X(e,j,t) the head computation chooses the front t or P_N and exposes the field C with child X(e,σ(j),t). At t = P_N both branches therefore give the same expression. Hence

    X(e,j,P_N) = C(P_N, X(e,σ(j),P_N))
                = B(X(e,σ(j),P_N)) = P.

The last step uses only the **next** instance of (3). Thus all printed terms are fixed and equal to P, without an infinite induction on answers. We have P → B(P) and S →* B(S) directly. Fixedness proofs can be found uniformly by these equations or ordinary proof search.

## 2. The second class survives

Here are details to exclude a collapse of the controls. We use the [two-position argument](fixed-traces.md#2-two-positions-inside-one-output) in the following form. At a join of two exposed fields, follow the old input on the first side. There is a join at strictly fewer nodes with an original payload of the second field or a printed end. Keep actual indices in the printed terms, allowing reducts via the path.

To verify this version, factor both reductions below the common binder by [exact head factorization](../research/claims/C019.md). At a stage every full block has the effect (2), with internal steps postponed. In an unfinished block the last operand is the tail. Until the penultimate contraction the immediate operator is an application ending in the wrapper a x. After that contraction it is a binder, with the wrapper now in the first child of the next stage in its body. The restricted suffix retains these alternatives. When both operators are applications one can read the two front payloads at smaller subterms. For binders compare the bodies at a common fresh name, allowing that name as pending tail. A selected old tail can be followed in the last operand. After whole blocks the selected input may have moved down into such a tail, but (2) keeps it intact. A stage never reaches a binder. Thus an application in a tail reduces in its two children separately. An opposing G must have finished its four steps, since earlier the operator can still reach a binder. A pending tail name cannot match this application. Continue in the appropriate proper subterm. The argument allows internal steps even in f,g. The fresh names do not enter the designated old payloads.

If S = P, minimize the node count of a common reduct of S against any of

    Pₘ   (0 ≤ m ≤ N),         X(e,j,P_N)

allowing any closed numeral-convertible indices. A common application is impossible.

* Before S exposes a binder the last argument remains Ω, even through arbitrary internal reductions. At P the last argument until exposure is D up to reduction, an abstraction. Every positive Pₘ starts with a binder.
* At X the last argument stays I until the dummy binder fires. Indeed on fresh branch names the selector has the selected variable as its weak head with no operands, by confluence and head factorization. The same steps run with the two actual branches. Firing the selected dummy binder gives the literal C. This prevents a late stop inside a computation of the bit from creating a spurious match.

A common binder therefore allows the two head exposures first with the same endpoint. The S side starts with B(S). On the other side the possible old payloads are P, Pₘ₋₁ at positive m, or P_N and the next X. Every added print is also in the minimizing set. The smaller join above contradicts minimality. Thus S ≠ P.

A finite exit path may first reduce to literal P and stop, or expose a finished field and choose any of its wrappers, counting one for entering its payload. The least depth available among all literal prints is N. To check this, reduction between finished stages preserves the boundary of each full block. A finished stage has six pending arguments, forcing whole blocks before the inner suffix. Induction on the tail as above shows every payload comes by reduction from an old input or print. The X outputs cannot reach literal P at the root since I is not convertible to D, which has two initial binders. After the first choice one enters a print or an X with numeral-convertible indices. For P_N the N initial binders require N choices along the old inputs. A departure into a new print or a step from an X at a minimum below N would give an even shorter exit among the same candidates, allowing arbitrary numeral-convertible indices for X. The old path at P_N attains N.

## 3. Two readings across one contraction

Compare X(e,0,P_N) and X(e,0,P_{N+1}). They differ by contracting the **one** supplied P inside P_N, leaving Y untouched. Thus even the second term is fixed and equal to P.

In both readings use the head steps just specified at X. At C take both payloads without additional expansions at the stage or the tail. In each displayed B take its sole payload and at P stop. This rule specifies the calculation on the generated terms, with the supplied register retained until it is needed. It is not an optimization over reduction orders. Each node has at most two children and every finite truncation is computable.

Give each P exit weight one, each B a factor q, and at C add both scores, subtract the same correction for its extra child and multiply by q. For instance the correction can be the score of the printed front, qᴺ. Only the difference matters. Even arbitrary common corrections at the corresponding C nodes cancel. The continuing X child lies one field lower. At index j the front scores differ by qᴺ−q^(N+1) on a one bit and by zero otherwise. This proves (1) coefficient by coefficient. No convergence or rearrangement of infinite integer sums is required. The additional delay N can be chosen before the table is given.

Constant one bits give the polynomial q^(N+1). Thus reduction modulo two and evaluation of the **simplified polynomial** at 1 still see a change. In formal power series 1−q is invertible. It would be invalid to substitute 1 directly into the unsummed expression. Alternating bits instead give infinitely many nonzero coefficients.

## 4. What can be computed from the change?

Use one computable table with the following disjoint modes.

* Return one just when machine e has halted within j steps. The difference is zero if it never halts and a single monomial q^(N+1+d) if the first successful stage is d.
* Use the same condition and also require j even. The difference is a polynomial exactly in the nonhalting case. Indeed after the initial shift the coefficients are b₀, b₁−b₀, b₂−b₁, …, eventually zero precisely for eventually constant bits.
* For a machine printing rational numbers take the most recent valid output up to step j, initially zero, clamped to [0,1]. Call it uⱼ. Put U₀ = 0, Uⱼ₊₁ = Uⱼ+uⱼ and return ⌊Uⱼ₊₁⌋−⌊Uⱼ⌋.
* Include one sequence of alternating zero and one blocks with boundaries nₖ = 2^(2^k) for k ≥ 0, using zero before the first boundary.

This is one operator. All machine simulations for a requested bit are bounded. The first mode proves the claim about evaluation under the polynomial promise, even modulo two. The second shows that deciding that promise itself is impossible. Supplying the two proofs of fixedness and the location of the original contraction does not affect the reductions from halting.

**Limits.** On real 0 < q < 1 formula (1) converges absolutely. If the third mode reads a sequence converging to α, the means of its bits converge to α by telescoping and a total rounding error below one. In fact the normalized sum (1−q)Σ bⱼ qʲ has the same limit. Write it as a weighted sum of the averages of the first n bits with weights n(1−q)² q^(n−1), n ≥ 1. These sum to one and the mass of each fixed finite prefix tends to zero. The extra factor q^(N+1) tends to one. Every limit of a computable sequence of rationals in [0,1] arises, by printing successive terms of that sequence. In the other direction, take q = 1−1/m for m ≥ 2 and use only the first m² terms of the normalized sum. The missing part is bounded by q^(m²) ≤ exp(−m). Thus any existing limit is the limit of a computable rational sequence in [0,1].

For the last mode take 1−q equal to the reciprocal of the geometric mean of two successive boundaries. The mass before nₖ is at most nₖ(1−q), tending to zero. The mass from nₖ₊₁ onward is q^(nₖ₊₁), also tending to zero. Alternating blocks give subsequential limits zero and one.

## 5. Limit of this route

Even a finite list correction tied to the *same class* on every print cannot by itself make the first-exit score insensitive to reduction of a stored argument. In the example the two compared expansions have identical extra-child positions. The ambiguity comes from when a single stored gate opens in all its copies.

If the gate is already known to be **outside** a sole printed class, the classical class indicator of §1 of [the stream argument](printer-prefix.md#1-a-list-with-an-arbitrary-stream) together with the [forest offsets](finite-without-return.md#reading-a-finished-forest) has a different consequence. At a fixed input outside the printed class, every finished field has just one payload of that input's class, with all other payloads in the printed class. The printed class only has children in itself. Consequently only one branch can lead to the gate. No appeal to this fact is justified while trying to prove that very separation. The controls do not disprove the existence of a different certificate using the origins of the branches.

Freeze the additive first-exit test. The next question is whether one can decide a single **unprinted** route without the inference that all possible competing exits already have zero contribution.
