# Infinitely many fixed classes at every ordinary price above a chosen cutoff

28 December 2026 · [Question and first attempt](discount-plan.md) · [Replacement](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8153578833) · [Lean suffix](PricesByTag.md) · [Review](../../reviews/commands28/discount.md) · [Replay](discount-replay.md)

For a closed operator F and a closed fixed class x, define its **ordinary price** as the least h for which there are a representative y of x and a term T with

    y ⇒ʰ T ←* F y.

A round ⇒ is simultaneous parallel β, allowing no change. Both children of a selected redex can do parallel work before substitution. The right reduction is arbitrary and finite. The price exists by Church–Rosser. There is no bound on spelling size, right length or target size.

**Result.** From a total computable sequence s of natural numbers one can effectively construct syntax of a closed operator C, injective on the whole closed β quotient. The table counts **all** its fixed classes of each exact ordinary price.

| Exact price | Bounded stream with b = 1 + max s | Unbounded stream |
| --- | --- | --- |
| 0 | none | none |
| 1 | one | one |
| 2 through b | none | none at any price ≥ 2 |
| h > b | countably infinitely many at each h | none at any price ≥ 2 |

The middle interval may be empty. Every b ≥ 1 occurs by taking s constant. The unbounded conclusion has total count one. Every bounded conclusion has total count ℵ₀ by finite syntax. **No finite count above one follows.** The [previous construction](ladder.md) printed receipts in a cheaper metric, with a two-round uncertainty for the ordinary price of a witness. Here the printer reads ordinary receipts. A family of different metrics applies only inside the proof, with one and the same C.

The existence of a numerical table and the implementation of its numerical worker below are ordinary mathematics. The Lean input starts from their specifications. See Stream.spectrum for the checked implication, Scope.multitude for the local separation theorem and [the review](../../reviews/commands28/discount.md) for what was tested.

## 1. Which receipts to print

Use the literal [C021](../../research/claims/C021.md) classifier C = λx.L(x) for closed data c = (e,S,d,t). Here L(x) denotes the actual body after substitution, an abstraction. Use t₀ = t, tᵢ₊₁ = S tᵢ and the two **raw** endpoints e tᵢ and e (d tᵢ). Put A = Δ Δ for Δ = λx.C (x x). One ordinary round gives C A.

At address i decode a proposed quadruple of a stage r, closed term y, left derivation and right derivation, with the common target recorded or read from the proof. Check the displayed comparison on this spelling with ordinary cost ≤ s(r)+1. Use A with its one-round proof at r = 0 on any failure. Thus each left print is certified at some stage. Every certified spelling occurs at some address. The right print is always A. This works for **every** c. Finite syntax and the total computation s(r) suffice. No test of minimality or of inequality occurs.

Once the indicated endpoints really deliver those terms, a printed y satisfies

    y =β C y =β C (e tᵢ) =β C (e (d tᵢ)) =β C A =β A.

The middle equality uses realization of the listed pair. Consequently all raw endpoints are equal to A, and C021 gives injectivity. This reasoning does not use injectivity as a premise. It gives the upper count through every attained cutoff and everywhere when s is unbounded. The [no-zero lemma](ladder.md) Ladder28.Preserve.positive applies to this literal classifier. It rules out C y →* y for any y by following an old proper descendant of a smallest reduct of y. This is the only use of the zero-price conclusion.

## 2. One printer for all the comparisons

In every auxiliary metric a paid round is ordinary. There are also free rounds. Select only redexes whose **operand at the start of that round** is one of

* π = λu v.u,
* box(z) = λu v.z with both binders unused,
* one selected closed β-normal term P, weakened into the ambient context.

Arbitrarily many free rounds may occur before, between and after paid rounds. The proof may change P between comparisons. The printer never learns P. Write Dₖ(X,Y) for a join using k paid rounds on the left and ordinary reduction on the right, with P fixed.

Here is the small change to [the actual syntax generator](price.md#3-generating-actual-syntax). Write tr for the compiler x ↦ x π π, λx.M ↦ λx.tr(M), M N ↦ tr(M) box(tr(N)). Use the same normal syntax code encode, handlers ar and br, Scott naturals sc and successor inc as there. For a closed program J use the following literal c(J).

    t = box(tr(sc 0))
    d = λu.box(tr(inc) u)
    S = λu.d (d u)
    e = λu.tr(J) u box(ar) box(br)

The indices tᵢ reach box(tr(sc (2i))) freely, and d tᵢ reaches the analogous odd address. First reduce the index inside the application if necessary. Unboxing a variable uses π twice. Simulating a substitution uses boxed arguments. The reader decodes a literal encode(y) under the two handlers to y. Copy.leftJob and Copy.rightJob check the full free delivery for any P, provided J on the indicated addresses reduces to the requested normal codes. In particular these steps need neither the old general double-binder rule nor the selected P.

Fix an effective numbering of closed syntax. Use a numerical worker K on two Scott numerals num(x), j. By text manipulation it forms Jₓ = x (sc (num(x))) and c(Jₓ), without evaluating x. For even j = 2i compute and encode the selected y at i for these data. For odd j = 2i+1 encode the A for this same classifier. Each such computation terminates. The compilation argument of [Price §3](price.md#3-generating-actual-syntax) applies unchanged to these finite tree operations. Simulate a register machine on Scott data, then fold the finite output syntax under the two constructor binders with a list of the currently bound variables. This yields a forward reduction to the normal code, including under binders. Apply the worker specification at x = K and set J = J_K. No need to evaluate the terms named in the submitted derivations. In Lean the assumptions are Stream.Table on every c and Stream.Program on every x. Stream.install checks their specialization and the uniform deliveries.

## 3. One normal seed per index at a prescribed height

Fix a ≥ 1 with all cutoffs ≤ a. Target h = a+1. The following construction uses the same C for all a and all indices i. Write I = λx.x. Write v I^k for v applied on the right to k consecutive copies of I. Put k = ⌈a/2⌉. Let eᵢ be I under i unused binders. Set D = box(tr(encode C)), A₀ = box(ar), A₁ = box(br). Let Sₖ on k+6 arguments select the (k+3)-rd, counting from one. The selector is k unused binders around box(λu v w z.u). Define

    Wᵢ = λx.x I^k Sₖ eᵢ D A₀ A₁ (x I^k x)
    add(0,w) = w
    add(1,w) = λz.w
    add(n+2,w) = λz.z add(n,w)
    Nᵢ = add(a,Wᵢ)
    Xᵢ = Nᵢ I^k Nᵢ
    Gᵢ = Nᵢ I^k Sₖ eᵢ D A₀ A₁.

All binders added around a closed term are fresh. Wᵢ, Nᵢ and the arguments used to build Wᵢ are normal. In particular only the **code** of C is supplied. Each two-round layer consumes one I, first yielding I applied to the next seed, then the seed itself. An innermost one-round layer consumes one I directly. The resulting Wᵢ Nᵢ gives **literally** Gᵢ Xᵢ in one step. Also Gᵢ →* Wᵢ Sₖ eᵢ D A₀ A₁. In Wᵢ Sₖ the selector receives k identities followed by Sₖ, eᵢ, D, A₀, A₁ and the last recursive expression. It returns D. Thus D eᵢ D gives tr(encode C) and the two handlers recover C. This uses a reduction Gᵢ →* C. No early intermediate term is assumed to be a reduct of C.

It follows that Xᵢ is fixed and has ordinary price at most h. To see the price bound, if y reaches F y in h positive rounds and F ⇒ H, use the equivalent spelling F y. Reduce F to H during the first round on y, then finish the given rounds inside the argument, arriving at H (F y). Iterate along the path Gᵢ →* C. This works even for an arbitrarily slow decoder. The same shift works with free rounds if at least one paid round remains, by idling the operator until the first paid round.

## 4. Discounting just one last step

To distinguish i from j take P = Nⱼ. For Xⱼ use the a ordinary layer rounds, then a free last supply. The mixed shift from §3 works since a ≥ 1. Some spelling in the class of Xⱼ therefore has a comparison to C applied to itself at mixed price ≤ a.

For i ≠ j, every non-idle round of Xᵢ until Gᵢ Xᵢ is forced and paid. A two-round layer uses I and then its inner seed as operands, a one-round layer uses I, and the final supply uses Nᵢ. None is π or a box. In the one-round layer the second binder is used. Each two-round layer has a variable-headed application as its body. Equality between any layer around Wᵢ and the chosen seed would force equality of tags by peeling matching layers and comparing the distinct remaining shapes. I is excluded separately. See chargeI and chargeSeed.

One must also preclude a comparison ending **before** the last payment. During the layers the outer expression has an application as operator. Immediately before the final step its operator Wᵢ has one binder with an application body. Every reduct of C U either still has a pending operator with at least two binders or is itself an abstraction by weak head factorization. Neither case permits such a stop. The last supply has normal children, so that round cannot overlap later work. Clock.charged proves that a comparison of Xᵢ to C U costing m leaves a comparison of Gᵢ Xᵢ to C U costing exactly m−(a+1), with m ≥ a+1. This is why the [two-binder attempt](discount-plan.md) was replaced.

## 5. Lower bound on every spelling and separation

The free predicate survives renaming, substitution and internal parallel reduction. This uses closed normality for π and P, and the unused binders for boxes. Recheck the [mixed residual rectangle and projection](price.md#2-why-infinitely-many-survive-in-the-bounded-case) with this predicate. One may advance the left input of Dₖ arbitrarily without increasing k. Dₖ(X,Y) and Dₗ(Y,Z) give Dₖ₊ₗ(X,Z). Projection of Dₖ(L(X),L(Y)) gives Dₖ(X,Z) with Z literally Y or a raw endpoint. The factorization and projection here use actual β syntax. No bound on a chain of unpriced equalities is presumed.

The local hypothesis Printed(c,a) says each raw endpoint E has a spelling y with D₀(E,y) uniformly in P and an ordinary comparison of y with C y of price ≤ a. Sections 1–2 supply it. For the chosen metric let B contain the literal raw endpoints and all spellings y with Dₐ(y,C y). For every Z in B there is U in B with Dₐ(Z,C U). For a print use its free delivery followed by the ordinary receipt padded to a. For the other members take U = Z.

Suppose Xᵢ is equal to any member of B. By confluence choose a least d with D_d(Xᵢ,Z) for some Z in B. Compose to get D_{d+a}(Xᵢ,C U). Strip the a+1 payments using §4. From the remaining left input Gᵢ Xᵢ advance to L(Xᵢ). The literal abstraction there forces exposure of L(U) on the other side. Apply the mixed projection to obtain D_{d−1}(Xᵢ,V) with V either U or a raw endpoint. Both belong to B. The stripping step itself implies d ≥ 1, so this contradicts minimality.

For the ordinary floor use any other j, since every ordinary spelling of cost ≤ a would belong to B. For separation use the discounted spelling of Xⱼ from §4. Hence all Xᵢ lie in different classes of exact ordinary price h. This proof includes h = 2. Its lower bound covers **any** equivalent spelling, even with arbitrarily many right steps. It needs no distinction by finite observations.

## 6. A question with supplied higher-price answers

Fix h ≥ 2. Given a machine and input, take s(r) = h−1 if it has halted by r, and 0 otherwise. C is always injective and has infinitely many fixed classes. There exists even one class of exact ordinary price h precisely on **nonhalting**. Equivalently on this family there are two classes of price ≤ h precisely on nonhalting. In both cases the input may also supply the entire computable sequence of representatives at exact price h+1 from §3, with their fixedness derivations. They are distinct in either case by the uniform upper bound s(r)+1 ≤ h. Their availability does not decide the question.

More generally the least sufficient budget for two classes in this family is 2 + sup s, with infinity allowed. This realizes every such sequence of thresholds given by uniform increasing computable approximations starting at two. The [earlier one-query result](price.md#4-consequences-and-comparison) concerns even a nonminimal bound. These are ordinary consequences of the spectrum theorem. They neither give a new total cardinality nor rule one out.
