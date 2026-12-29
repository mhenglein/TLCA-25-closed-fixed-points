# Exact mixed prices and a two-round bound for ordinary reductions

28 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8152818472) · [Plan](ladder-plan.md) · [Lean](ClassMin.md) · [Replay](ladder-replay.md) · [Audits](../../reviews/commands28/ladder.md)

Use the closed classifier C of [the moving threshold](price.md). For each closed fixed class x of F define its **ordinary price** by

    min { i | y =β x, y ⇒ⁱ T ←* F y for some closed y,T }.

The notation y =β x means membership in x. Each parallel β-round may idle. For the **mixed price**, allow any finite number of additional free rounds selecting only redexes with a two-binder operand. Neither spelling, target nor right arm is bounded. These minima exist by confluence for fixed classes.

**Result.** For any computable bounded stage stream s let b = 1+max s. The actual set of mixed minimum prices of C is exactly

    {0} ∪ {h | h > b}.

There is just one class of mixed price zero. It has ordinary price exactly one. Every other class has ordinary price above b. For each h>b we give a class with mixed price h and ordinary price between h and h+2 inclusive. These classes are distinct for distinct h. If s is unbounded, the sole class has mixed price zero and ordinary price one. See also the [separate ordinary-price question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8153342533). These results use the same Table and Worker assumptions in Lean as the [ordinary construction](price.md#3-generating-actual-syntax).

## 1. Saving a round in the descent

The earlier proof used a charged step to turn C U into L(U). Leave that step pending. Every reduct of C U is a binder or has a binder as its immediate operator by weak-head factorization at the first step. In particular it cannot be a left-associated application with two or more arguments still pending on the spine. Call this condition Surface.

Write Q = tr(encode C), using the translation and two handlers ar,br in [the compiler](price.md#3-generating-actual-syntax). For height h define, with fresh variables and left association,

    W = λv q.(q box(ar) box(br)) (v I^h v q)
    N = W under h unused binders
    X = N I^h N Q.

Here I^h on a spine means h arguments, each the normal identity. Q, W and N are normal. In particular a code may contain the syntax of a redex while having no redex itself. The h identity applications take h paid rounds before the endpoint can satisfy Surface. The remaining call W N Q reduces freely to C X. Both of the last operands N,Q have two leading binders even for h=0. Thus there is a receipt at h itself. This part applies to **any** closed operator in place of C, so every closed operator has a mixed-price-zero class.

Fix h>b. Let B be all raw endpoints together with all spellings with a mixed receipt of cost strictly below h. Every fixed member Y of B compares at cost j<h to C U for some U in B. For an endpoint use free delivery and the printed proof. For a receipt take its own comparison. No assumption that Y itself is a canonical spelling is needed.

Suppose X compared to any Y in B at minimum cost i. The comparison makes Y fixed. Compose to C U at cost i+j. Its endpoint satisfies Surface. Delete the h paid supplies. Advance W N Q on the left to L(X) with no increase of the residual budget. Now the common endpoint is a binder. The reduction from C U to this endpoint must have used the opening contraction, so it is also a reduction from the literal L(U), by weak-head factorization. The [mixed projection](Moving.md) gives a comparison of X against U or a literal endpoint at cost i+j−h<i. This contradicts minimality. The argument also covers an initial i+j<h, which cannot reach Surface.

Thus X has no equivalent spelling with a cheaper receipt. Together with [coverage of all short proofs](price.md#1-literal-records) and the height-zero witness, this proves the formula for mixed minima. In [the Lean input](ClassMin.md) the main steps are Exact.reached, exposeBoth, exactBill, reduce, noHit and tablePrices. The descent is valid for any list satisfying Exact.payable. In particular it does not need injectivity.

## 2. Passing through an arbitrarily long decoding with no extra price

**Elementary lemma.** Let k≥1. Suppose Y ⇒ᵏ G Y and G →* F. There is a Z =β Y with Z ⇒ᵏ F Z. For each parallel step G ⇒ H use the new spelling Y′ = G Y. In the first of the k rounds do the operator step in parallel with the first round on Y. Complete the remaining k−1 rounds in that argument. This gives

    Y′ = G Y ⇒ᵏ H (G Y) = H Y′.

Iterate over the finite path. This construction may increase the size of the spelling considerably. It only preserves the number of rounds.

Apply it to X above. In exactly h+2 ordinary rounds it reaches G X where G = Q box(ar) box(br). This G reduces to C regardless of how long the decoder takes. Hence some spelling in the class of X has ordinary price at most h+2. Its mixed lower bound implies the ordinary lower bound. See Ladder28.cascade, margin and lower.

## 3. Invariance for positive budgets

For any class and k≥1, having ordinary price at most k is invariant under β-conversion of the operator. If G ⇒ H, take Y ⇒ᵏ T ←* G Y. Then Y′ = G Y is equivalent to Y, with

    Y′ ⇒ᵏ H T ←* H Y′.

The reverse implication follows immediately by reducing the operator on the unrestricted arm. Confluence gives the assertion for equivalent operators. This argument makes no assertion about the price of an individual spelling.

It even suffices for G z and H z to be β-equal on one **open fresh variable** z. For a literal abstraction λx.M one may test Y ⇒ᵏ T ←* M[Y/x] in the class. To remove the pending abstraction step take Y′ = (λx.M)Y as before and contract its root in parallel with the first round on Y. Thus Y′ ⇒ᵏ M[T/x] ←* M[Y′/x]. The converse uses the opening step on the unrestricted side. Applying this to λx.G x and λx.H x proves the open-action version using only β.

Finally rotating a composition λx.F(G x) to λx.G(F x) preserves the same positive-budget test along the bijection X ↦ G X on fixed classes. On the literal body, apply G to both sides of the comparison. The reverse uses F and the fixed equation. See sameOperator, applies, sameAction and turn. No η is added to the problem.

## 4. No ordinary receipt at zero for any literal list classifier

Every reduct P of C X supplies a strictly smaller reduct of X. A pending application still has a reduct of X on the right. After opening use the left-hand half of [the payload proof](../../formal/FrontierResearch/Payload.lean). A visible old input yields the smaller term directly regardless of the other side. With a pending binder use descent into the corresponding smaller comparison as in the original lemma. This argument needs no exclusion of listed inputs because only one side must be recovered. The Lean adaptation retains the original paired comparison internally and uses it against itself.

If C X reduced to X, every reduct of X would therefore have a smaller reduct of X, contradicting least node count. A zero-round ordinary receipt would require exactly that reduction. See Preserve.less and positive. In particular the ordinary one-step proof for the anchor is optimal, even on the singleton branch.

**Limit.** None of this yet separates two classes of the *same* exact price, controls the total count for arbitrary F with two given fixed points, or establishes a general additive comparison of the two prices. The [tag review](../../reviews/commands28/tag-test.md) explains why eliminating the remaining two rounds requires more than choosing a literal last argument.
