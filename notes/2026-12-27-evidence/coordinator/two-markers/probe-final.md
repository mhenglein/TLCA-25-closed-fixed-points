# A recursive call inside the old wrapper

27 December 2026. C0. Use spec.md and plan.md for inputs and statement. This argument tests an attempt to enforce separation with a free replay of every approval. It gives an obstruction to covering all closed solutions. The initial single-list question without a charge restriction is not answered. The stream with costly later entries considered during exploration would require control of changes of route through arbitrary new prints. A direct construction in the old **wrapper**, before its variable head is exposed, avoids that issue.

## 1. Normal call and trigger

We give a closed map of the whole quotient into the fixed points. Use variable letters in lower case. All auxiliary binders are fresh. Write

    R_v[p] = Ω(λv.Stage_v[p])
    H = λq r s t d.I                    Q(w) = w H I I I.

Here R_v binds precisely the indicated v in p. S from spec.md is normal and Q(S) reduces to I without a charged step. In S H I I I, the first three supplies start with at least two binders and the last uses I, not S. The result I(H I H I I I) reaches I using I and the constant H.

Construct L₀(k) as follows. In R_h[w k t h w], leave the indicated old argument w k t h w untouched as one atom. Replace every other application M N recursively by Q(w) M' N', translating under binders too. Call the result C(w,k,t). Put

    L₀(k)       = λw b t v p.C(w,k,t)
    L_{j+1}(k)  = λw b t v p.w L_j(k) t v w
    K           = λw k t v p.C(w,k,t)                  if g=1
                  λw k t v p.w L_{g−2}(k) t v w        if g≥2.

Every p is unused. The letters b and k in second position have different roles. L ignores b. K takes the copy k for use at the next recursive call. In particular K is finite and normal. L_j(K) is normal. After w=S the translated applications can be restored by Q(S) →* I and I M' → M', leaving each original application intact. The operator I cannot be A up to beta. This is free delivery to the **literal** recursive call, including an unchanged tag.

Define

    Z(t) = R_v[S K t v S].

At each stage, writing c for K or one of its continuation instructions, the spine is

    S c t v S  →³  (λw.v(c w c t v I)) S  →  v(c S c t v I).             (1)

For g>1 the first c S c t v I reduces to S L_{g−2}(K) t v S, thereafter the index j decreases until zero. At the final activation its tail reduces to C(S,K,t), then Z(t). Hence Z(t) →* F(Z(t)). This is an actual reduction on an open tag too. Abstracting t gives a single closed map. Every Z(t) is a zero since Ω always keeps the displayed operand.

## 2. Every comparison must pay, or identify the tags

The cost here is deliberately small. A counted redex may be a reduct or a specialization of a redex in a different proof. The converse requirement is what is used. If a surviving residual counts, then its source counted. Both parts have undergone the same enclosing substitutions, and independent internal reductions which can be replayed after substitution. A closing substitution witnessing the test on the residual composes with those substitutions. Renaming and opening surrounding binders preserves the test. Thus projecting a free round over any parallel round gives a free residual round, with ordinary parallel rounds in the other direction. This also follows by the parallel substitution proof with the free condition only on surviving source selections. Ordinary rectangles give the following three rules.

1. d satisfies the triangle inequality. If L →* L' then d(L',R) ≤ d(L,R). Advancing R may cost work on L. If R →* R' is free then d(L,R') ≤ d(L,R).
2. At a rigid head and through an abstraction take a subcomparison with no greater price. All external names of the redex are still available to the test.
3. At a stage use the old reading of spec.md. A justification is in §4.

In (1) the last S cannot be consumed before its operator has become a lambda. At its consumption every possible operator is a reduct of λw.v(c w c t v I) allowing a reduct of the tag. Substituting λu.P for the external v makes the operator A modulo beta, regardless of earlier work. Its argument S is normal. Hence this particular supply costs one.

The restriction on literal chronological order in line 43 of the first draft was false. R1 found the early step c w under three binders just after the first supply of S, even before t and v are supplied. Here is the repaired argument. For a single spine W(c,t) = S c t v S, take any path consuming the last S, and factor the **entire** reduction of its operator S c t v just before consumption. Its deterministic weak head path by three supplies reaches λw.v L, with L = c w c t v I. By exact weak head factorization (WeakHead.factor and head determinacy), every lambda reduct of that operator has body a reduct of v L. Include also the interior body selection in the round consuming S. The result is still v b with L →* b. CommandsCheck.pending in the independent check proves precisely this statement, with the specialization of the preceding operator. This accounts for reductions under unsupplied binders, which need not wait for t or v.

For the resulting reduction from L, w is free. Only a prefix of the five command supplies and steps on t are possible. Indeed after each supply w is still neutral, the copy of K can only become an operand of a neutral w, and all translated applications have neutral heads Q(w). With all supplies made the resulting spine is one of

    w L_j(K) t' v w,             C(w,K,t'),

with t →* t'. This includes K's own first instruction with the second argument k set to K. In an earlier partial body the same assertions use the still bound k or t. The tag is never in operator position.

In the actual round consuming S the selection inside the operator is still made before substitution. Immediately afterwards we therefore have v T, where T can be advanced **for free** to

    W(c',t') for the next command c',              or   Z(t') at the last command.

Use the remaining suffix of the five supplies, then decode in the last case. Through the fourth supply the operator starts with at least two lambdas, excluding A since P is a zero. The last operand I is not S. No work on the tag is needed. This is why the otherwise unused p and I matter.

Given a comparison to v^r y where r is the number of commands remaining, the last S of the current W must have fired. Otherwise it remains the final operand of an application whose operator has an abstraction reduct. A v-headed application has a variable operator. Drop the charged round and all earlier rounds on the left. Peel v at the common endpoint. Apply the advance on the **left** of the remaining comparison, using the rectangle. This restarts from the next literal W with at least one unit less. At r=1 it gives Z(t') against y. The argument works even if the remaining path from T had interleaved all the waiting supplies with other work.

For a comparison W(c,t) against W(c,u), the last S must have been supplied on both sides or neither. If neither, equality of the operators implies equality modulo beta of t and u. Supply through the three parameters, open the waiting w binder and reduce c w c t v I and its companion to the two spines above. Both are instances of the **same normal context with an inert tag hole**, containing the hole exactly once. Confluence and projection give t =β u. For the last spine this is the argument t in w K t h w, not the output of the decoded program. If both supplied, strip v as before, and use the free advance on the right as well as that on the left, taking a rectangle. Therefore a comparison at price n either identifies t,u or gives Z(t'),Z(u') at price at most n−r. No assertion about a universal contraction order is needed.

## 3. Count all the solutions

Take the stock M consisting of P, B and every literal approved x_i. A comparison from Z(t) to a raw at price n gives one to M at price ≤n, or is impossible. Indeed the free delivery on the right costs nothing by §2. I,D cannot meet Z(t). B is in M. From N_i use x_i →* N_i directly on the unpriced arm. Against A S the root on that side must fire, because its operator remains an abstraction until then whereas Z has rigid operator Ω. Any result after firing is a reduct of P. Thus **the raw does not cost even one extra unit in this direction**.

Suppose some Z(t) is beta equal to a member of M. Minimize the directed price n over those comparisons, allowing arbitrary closed tags. For P use its literal spelling F(I) and for B use F(D). For x_i the triangle gives Z(t) against F(x_i) within n+g−1. By the old reading, W(K,t) has a comparison within that bound to v^g y for y the indicated old input or a raw. Section 2 yields Z(t') against y at cost strictly below n. Again I,D are impossible and a raw gives a stock hit for no additional cost. Contradiction.

Now suppose unequal tags have equal outputs, minimizing the price n over all such pairs. The old reading on the first gives W(K,t) against a raw wrapper or W(K,u). The former gives a stock hit as before. In the latter case the two-spine argument gives either equality of tags or another pair of unequal tags at price ≤ n−g. Both are impossible. Hence Z reflects beta equality on all closed inputs, and preserves it by congruence. Since closed terms are countable and there are infinitely many distinct normal tags, the total count is exactly countably infinite. This proof includes nonnormal and divergent solutions. No finite classifier is inferred from the number of marked solutions.

## 4. Checking the list prerequisites

Only a **one-sided** reading is needed. There is no charge for a chain of switches here. Strip the Ω and λv. In the proof of Inner delay §2 for two arbitrary open old arguments replace the four generator data there by the normal five/three data in spec.md. In spellings with arbitrary index expressions the literal births use the iterated next, before normalization. At each full front expansion the old argument goes into the next first child unchanged, once. A back expansion adds an item with v^g times its back raw. Thus at every matched position the allowed right argument is q or v^g times an actual raw. A charged path factors into unpriced weak head work and internal rounds with no larger total charge on those internal rounds. For a single parallel selection split off head contractions using the development index as in Free delivery §2. The remaining selected sites are residuals, hence a free round leaves free internal work. To postpone an internal round past a later head contraction, that new contraction is first, and the internal work projects over it by substitution. If the enclosing operator has reached a binder it was already a binder or has performed a head step. Repeat one round at a time. This uses only residual stability, not stability of **charged** status under reduction.

For the resulting stage comparison follow the marked left argument by the usual induction down proper subterms of the common endpoint. At the final supply the operator either retains the marked argument at its end, or is a lambda waiting for the tail. In the former case project the marked argument. In the latter open the lambda on both sides, using the same fresh tail name. The old argument is then in the next first child. A nonempty tail has a child as operator, which cannot reach a lambda. Thus the application persists. Compare its two children separately, keeping the side that carries the mark. Allow a child applied to a tail as in the review of Heights. A bare tail letter cannot face a nonempty tail, and a back generator facing one must open, since an earlier stop has an operator which reaches a lambda. The root item, child and pending cases are just those of the open reading. Restriction, opening names and projection over head work preserve the bound. The old argument need not yet have a variable head. The starting p,q are precisely the unsupplied arguments, not hypothetical reduced values.

For delivery use Heights §3 literally, not its blanket definition of free. The actual operands contracted in the translation are boxes with two unused leading binders, π, σ, the two-binder handler E, and when projecting the coded level the components E and tr(numeral). Neither a box nor these closed normal words can be S. In particular tr(numeral) has a two-binder Scott head, not four. The successor and code handlers use the same boxes and projections. If a translation redex uses the two-binder operator instead, that excludes A as well. This gives free delivery of the raw at the iterated index to the specified closed word, stopping before any work on the delivered word. For g>1 the extra v's are outside raw computation. Changing the number of wrapper occurrences does not change head expansions, and the two ordinary expansions realizing a link still agree exactly.

These checks are ordinary lambda arguments. The baseline C021 kernel alone does not give a time bound or this projection for arbitrary newly chosen old wrappers.

## 5. A sharp bound for every spelling

For this same installation let n≥0. If y =β Z(t), then

    d(y,F^n(y)) ≥ n g.                                             (2)

The displayed spelling Z(t) attains equality. Indeed a comparison Z(u) against F(x) gives one Z(u') against x with price reduced by at least g and u' =β u. At the old slot a raw alternative is impossible by §3. Iterate n times. Minimize d(Z(u),y) over all u with Z(u) =β y, including t. If this minimum is j and d(y,F^n(y)) is i, the triangle and the n readings give a price ≤ j+i−ng to y. Hence i≥ng. At the displayed Z(t), the g last S supplies cost one each. All other supplies in §1 are free, including the first three with at least two binders. Repeat inside literal F frames for the matching upper bound, since the incoming closed subterm is not captured. The proof includes n=0. It uses no cancellation of a beta conversion with its own cost.

In particular **no equivalent spelling of any one of these fixed points** can satisfy the strict price cutoff, even with arbitrary work on the other arm. The obstruction applies to any subset of approvals with the bound, including unbounded numerical addresses, many distinct declarations for one class, and other tests or conservative implementations in addition. It does not settle a numerical cutoff on key equality with unbounded activation prices. No claim follows for an installation that uses price ≤g, with equality allowed.

## 6. Evidence boundary

Price.lean proves residual rectangles and the triangle rule from the literal simultaneous-substitution test on untyped terms. Its Gate takes only prefix information on an operator with a normal final argument, including a free restart for each possible body premise at consumption. The earlier order assertion is absent. Gate.read, Gate.advance and Gate.sync prove the path and join statements including early stops. Setup.next assembles g such commands, Setup.read is the charged old reading, Rules.rawToStock, dead and step are the stock and marker properties above, and openZ and lift are literal opening and context closure. Under these hypotheses Lean derives avoidance, reflection, Infinite, (2) and the upper path. It does not verify the numerical installer, the concrete five/three projection or all command template facts. In particular openZ by itself does not assert minimality. R1's separate pending.lean proves the factorization needed for the correction. The review preceded the additional statement (2), which has the separate Lean check.

pending.py reuses the tied-key de Bruijn operations and builds independent finite templates with I on both print channels, two different closed normal tags, and g=1,2,3,5,8,13,21,34. For every command and tag, enumerate all intermediate states before the final S is supplied, by all single contractions except that supply. This is finite in the tests with normal tags. Check a concrete common specialization at every payable state and restart by literal beta steps at every such state. Detect early work under binders, reject intersections of the two pending sets and check the whole opening by a second head path. The earlier driver tried to take a head step through the exposed v and failed. The corrected driver strips that head and takes the remaining five steps inside. The test does not implement the full numerical list or decide arbitrary beta equality.

The closest existing result is the projection and bounded-price argument in Inner delay §2 and Free delivery §§3–4. Their costs differ. Here neither a delay at a closed weak head nor any blanket price for ordinary lambda calls would prove a bound for one specified pair of substituted operator and operand classes. The contribution is putting the recursive call **in the old wrapper before its head has appeared**, with one activation specializing to that very pair at every level.
