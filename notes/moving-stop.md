# What a stopped printer can identify

18 December 2026 · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7829767851) · [First test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7835507850) · [Word test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7835835207) · [Checks](../reviews/moving-stop.md)

Suppose a list stops assigning new links as soon as a merger is detected. Can the two sides of the merger be made to stand for many different tagged calls after a stop? This would require a bound on the identifications possible with the remaining links, using a family of calls chosen **before** the search.

* For one such family W, if each relevant raw print has the sequence of presentations in §2, K active links can involve at most 2K tags in collisions. The presentations can keep changing forever. There is no timing bound. The bound is sharp, even for K = 1.
* Without this presentation hypothesis, finitely many relevant raw sources can still see only finitely many rigid tags at any bounded depth. There is no bound on the number of positions in any field.
* An independent test uses **any nonempty finite stack of closed pairs returning the identity**, including divergent terms. For a finite fixed count some fixed raw print must force the whole word in order in **every** comparison of its first weak head binder against the list on that print (§4). For each letter prescribe also how often the operator must use each of a finite number of initial binders. These counts can be zero or arbitrarily large. One augmentation of the comparison must exhibit the full stack and use its original rounds. The class of the print can be chosen before the test, the spelling afterwards. The test also applies to periodic counts. Failure gives a closed injection into disjoint cycles at the specified period.

The last test works whether or not there is a stop. In particular even infinitely many sequences of the kind in §2 cannot exhaust the fixed points through this printing rule. Compare the [delay chosen after the stop](stopping-printers.md), [nonstationary pairs](diagonal-test.md), [price on individual contractions](stored-keys.md) and [ordered histories](slow-targets.md). We do not know that a single closed merger gives all the requisite tags. Nor do we have a uniform depth bound before a collision. These are ordinary arguments in pure λβ. [TLCA 25](../research/problem.md) remains **open**.

## 1. The observations

Write = for β-conversion, →* for forward reduction, and use fresh binder names. A zero has no abstraction reduct. Use the [six and four argument list](nested-cuts.md#1-the-list-and-the-new-terminal). For definiteness use Church zero o and s(t) = λu v.u (t u v), with t₀ = o and tᵢ₊₁ the expanded s(tᵢ). At free p,q,a put

    G(t)       = q p q a t
    H(t,x,T)   = p p q a t (a x) T
    f = λp q a t y v.p p q a t (a E) ((p p q a (s(t)) y (G(s(t)))) v)
    g = λp q a t.H(s(t),D,G(s(t))) G(t).

E,D can depend on p,q,t and must be normal with these free. Install p=f, q=g. At t=tᵢ they give the two **raw sources** at level i. They are closed terms. Define J(x) = λa.H(o,x,G(o)) after installation and F = λx.J(x). For calculations keep J inlined. Every link E — D gives J(E) = J(D) by taking one back against one front at the indicated level, going down through earlier fronts. This also works with the additional a argument and with the installed p,q in the raw terms.

Here are the reading facts we use.

1. A stage has no abstraction reduct. Its head steps cycle through six down to one pending arguments. Its last argument at every stop is a tail, a zero, even when the underlying input is divergent. The four head steps of G give a stage one level down applied to G, a permanent application. In a finished field the stages, indices and terminal tails have their full presentations. The payloads in the wrappers a x may be completely arbitrary. A front step moves the old wrapper into a new first child, introducing E at the old root. A back step appends a last child with D. The indices can be normalized independently.
2. From J(x),J(y) reducing to a common V we obtain a join of x with y or with a raw source at a **strict subterm** of V. All exterior names are kept free there. In particular J(x) →* J(y) forces x →* y. The target tail G(o) cannot have acquired a child, since its immediate operator has an abstraction reduct and that of a nonempty tail does not.
3. One can continue any reduct of a finished field to another finished field. Every old wrapper persists once, separately, with work allowed in its payload. Every added payload comes by reduction from a raw source.

For 2 use the [unfinished comparison](ordered-links.md#2-actual-joins-including-unfinished-reductions). Explicitly, factor to the given endpoint by [weak head factorization](../formal/FrontierResearch/WeakHead.lean), also under opened binders. A complete block records one expansion, inserting the unnormalized successor before any internal work. At equal stage stops with at least two operands, compare the front wrappers and tails separately. With one pending operand, compare the last arguments and then the two binder bodies at a fresh tail variable. These bodies have one more front and the previous payload in the new child. Graft the separately compared tails at that variable, which has only one occurrence. At a nonempty tail compare the separate operator and operand. Against such a tail G must finish its four steps by the operator test above. The terminal variable matches only itself, and two terminals may be left alone. This is induction on the common size, including the smaller bodies at the one-argument stop. The extra a supply changes the lengths of the two blocks and leaves the last two operands and the graft unchanged. For 3 take [cofinal waves](finite-without-return.md#cofinal-finite-forests) completing the blocks of all old stages and terminals after a full development. Each wave extends that development. In counting widths we charge one wrapper to every stage, including each stage in a child. Between finished presentations the six-operand stop forces whole blocks and the permanent applications give the reading recursively. In all these arguments reducing in p,q after a partial supply causes no problem since factorization takes the head steps first.

## 2. One possible tag on a changing sequence

Write Ω = (λx.x x)(λx.x x), t = Ω n̄ for the rigid tag of n, and πⱼ for the j-th four-argument projection. Put rⱼ(s) = s πⱼ and

    V    = λs a.r₁(s) r₁(s) r₂(s) a o (a (r₃(s) s)) (r₂(s) r₁(s) r₂(s) a o)
    Q(t) = λk.k f g V t
    W(t) = r₃(Q(t)) Q(t) →* V Q(t) →* J(W(t)).

V is normal and independent of the tags. On supplying Q(t) the last reduction finishes just the selectors for f,g in the outer field. All earlier stops are applications with Q(t) last and an operator reaching V. Even an internal reduction at such a stop only performs a selector step or stutters inside a tag. Thus any common application reduct with W(t) can be continued to **literal** V Q(t).

An allowed step in a presentation is a β-expansion or the contraction of a redex with the following property. Under any substitution for its free names and reduction in its abstraction the binder still has at most one use. For instance selectors on this tuple are allowed. In Q(t) the k heads a neutral body with a single k. After the first step each selector binder either supplies one component or is unused, with no opportunity for an internal contraction to duplicate its uses. The requirement is on surviving copies. Merely counting one use before reducing the body would not justify it.

For a closed Y admitting a binder let H(Y) denote its **first** weak head abstraction. A presentation sequence from Y is any finite or infinite sequence starting with Y in which for each consecutive pair Yᵢ,Yᵢ₊₁ one can go from H(Yᵢ) to J(Yᵢ₊₁) by finitely many allowed steps. Only infinite sequences are required of sources below. In particular H(Yᵢ) may already be a reduct of J(Yᵢ₊₁).

**Projection through allowed steps.** Given a reduction to N, projecting one such step leaves an endpoint reducing from N of size no larger, also reachable from the result of the step. For an expansion just prepend. For a contraction use the residual square, contracting surviving copies. Their binders have the stated property by substitution and internal reduction. Each actual contraction decreases size. This applies also to nested residuals by contracting inside out. Iterate for any finite path.

### Uniqueness at a state

A single term Y can reduce to V Q(t) for at most one rigid t. First, with z fresh, W(z) has no reduct losing z. At pending application stops the final Q(z) keeps z. For a binder reduct, factor through the first binder and project the allowed selector steps to J(W(z)). A smaller reduct of W(z) occurs by §1 inside the resulting endpoint, using the same field on both sides. Minimizing size rules out loss of z. In particular V Q(z) cannot convert to a closed term.

Suppose now that t,u differ. Factor reductions of Y to V Q(t), V Q(u). At the two stops there is just one pending argument, since the restricted suffix preserves arity. The same stop is impossible by confluence on that argument. Take the earlier one to be (λs.M) B with λs.M →* V and B →* Q(t). With s free, M reaches a binder. Its weak head path therefore reaches a binder without consulting s. The later stop has form (C D)[B/s] on this very path, reducing in the two parts to V and Q(u).

First replace B by Q(t). The same reductions of the two parts to V and Q(u) are available by confluence, since V is normal and Q(u) only stutters. Mark the supplied t's in Q(t). They are zeros and can only stutter, so the reductions replay when the marks are replaced by z. No mark survives since neither V nor Q(u) contains t, using t ≠ u and normality of f,g,V. This gives V Q(z) = V Q(u), the contradiction. Here it matters that the joins were taken in the two parts separately.

### Propagation and counting

If Yᵢ →* V Q(t), also Yᵢ →* J(W(t)). By factorization H(Yᵢ) reaches that literal target. Project the allowed steps to J(Yᵢ₊₁) through it. At J(W(t)) neither f f nor g f has an eligible binder. Both use p more than once. The only reductions available to the residuals are on the selector for V. Indeed the tag redex duplicates, and the V binder also duplicates. These selector steps leave the field empty of children with a payload reaching V Q(t). The empty-field reading of §1 therefore gives Yᵢ₊₁ →* V Q(t). Thus **at most one tag ever occurs** at these application hits along any chosen sequence.

Suppose for every fixed raw source R we have such an infinite sequence. Choose one per source. Say a tag is involved in a collision if W(t) = W(u) for some other rigid tag u. Then every involved tag occurs on one of the chosen sequences.

In fact for that t minimize common endpoint size for W(t) against a different W(u) or any state on any chosen sequence. At a binder, factor to the first weak head binder on both sides. Use the allowed steps of the two presentations successively, projecting each through the current endpoint. This gives a joint endpoint no larger for J(W(t)) and J of the next state or of W(u). Reading the old input now gives a smaller comparison with that input or a raw source. A raw hit is fixed since W(t) is fixed. This contradicts minimality. At an application a different W(u) cannot meet, by the last argument. So we have the claimed hit. Conversely a hit gives equality of that source with W(t) since each step back applies J. A single such hit by itself need not be a collision.

Consequently K active links with all other sources nonfixed allow at most **2K involved tags**. This concerns the number of tags, even when the finite set of printed classes is much smaller than the number of sources. The bound does not require returning literally to any state. An earlier design used a partially supplied self-application with a tag last, in which the operator could already unfold the next field before the tag was supplied. The normal V and the last tuple avoid any assumption of this kind about internal work.

### Sharpness by ordinary closed terms

Prescribe K disjoint pairs of natural numbers at the first K addresses. At each end select its assigned n and print W(Ω n̄). Use I elsewhere. Here are details of implementing the presentation condition, which need not follow from mere convertibility of a compiler output. With free p,q,t a selected branch has syntax

    (t I I V) (λk.k p q V (t I I δ δ n̄)),                  δ = λx.x x.

This expression is normal. At tᵢ, head computation gives V Q(b) with b = tᵢ I I δ δ n̄ →* Ω n̄. For selection use a normal-at-t finite index test applied to the separate branches as arguments. It has the required projection as normal form at a supplied index, using the [application guards](finite-without-return.md#2-normal-generators) inside the test. With branch variables its head computation returns the exact chosen variable with no operands. Thus it chooses the literal branch before the first binder. There the selector steps give J(W(b)), and W(b) itself repeats that presentation. The selector argument b can reduce freely in this reasoning. It is closed and does not contain a bound selector name. At I the field equation is impossible by the body head. The K links equate the two W values of each pair by fixedness. This realizes the bound. In particular a stop after one explicit pair is compatible with a merger of any specified two rigid tags.

## 3. Arbitrary sources at bounded depth

Here we drop the presentation hypothesis. A display of depth d from Y reduces to d nested finished fields taking one wrapper in each and ending at **literal** W(t), with d=0 allowed. The width of a field is the total number of its wrappers outside their payloads.

**Bound.** Fix one β-class U containing W values, and suppose only finitely many raw sources, as terms, belong to U. For fixed Y and finite D there are only finitely many rigid tags attainable at depths ≤ D with every selected payload in U. There is no width restriction. All levels here refer to a single finite display, with names left free. One can drop the class restriction if only finitely many sources can have such a continuation at all, for instance with I or zero fillers outside a finite list.

First bound the width by B ≥ 1 at every level. The base of induction on d is the uniqueness of §2. For the induction step take the first weak head binder. We show there are only finitely many possible **early** payloads for the first selection, from which one can continue the display by reduction. This does not assert a bound on reductions inside payloads.

Consider any stage input M having some reduction in h parallel rounds to a finished stage H. Among deterministic head prefixes of M that can still finish at width ≤ B there is a finite length bound. Project this head path along the h rounds to a head path of H, retaining an h-round reduction from each earlier stop to its image. The projected path advances unboundedly. For one round mark the redexes to be contracted. A marked head step is skipped on the image, carrying the remaining marks by substitution. An unmarked one is the corresponding head step there. The rest still gives a parallel round by substitution. Infinitely many successive skips are impossible. For example use positive variable weights, cost one plus the body at weight one for an abstraction and one plus both costs for an ordinary application. Give a marked application (λx.M) N cost

    1 + cost(N) + cost(M) with x weighted by cost(N) in the last summand.

This interpretation obeys marked substitution, by induction with fresh names, and each marked contraction strictly decreases it, also in contexts by monotonicity and the separate operand summand. Iterate the one-round argument h times. All stage inputs here have infinite head runs since they reach a stage with that property.

After 6N projected head steps, N = B·3ʰ, the H side has at least N new wrappers above the old ones. Suppose the corresponding stop on M can still reach some finished H′ of width ≤ B. By the parallel rectangle H′ has an h-round advance reaching a reduct of that advanced H. Continue from that common reduct to the h cofinal waves from H′. These waves have at most B·3ʰ wrappers, since each old stage adds one front and each old terminal one back in a wave. Yet every finished extension of the advanced H has more than N, by §1. This proves the prefix bound, also for the unnormalized indices of the head run.

Now factor a reduction to any such finished stage. Only the finitely many six-operand stops before this bound can matter. For each, take the front by the first head a Z of its wrapper operand, giving the early Z. For a selection in a nonempty tail, factor the tail up to the first application whose immediate operator has no abstraction reduct. This stop exists for a path to a permanent application. Indeed at every earlier stop retaining the application would make an operator with an abstraction reduct reach the target operator which has none, contrary to confluence. At the permanent application the parts reduce independently. Recurse on its child and rest with the remaining width budget, reserving at least one wrapper for each intervening stage. Empty tails supply no selection. This gives only finitely many early payloads. The induction on the number of levels proves the bounded-width assertion. It is enough to consider branches admitting a completion. We have not given an algorithm for rejecting all the others.

Now allow the first a levels arbitrary width followed by any finite number of width-bounded levels. Induct on a with the remaining length and width bound arbitrary. For a > 0 choose any finished first field H reached from Y in h rounds. Project a competing display across this path by the rectangle. Continue on the displayed side to h waves, developing each of its selected fields as above, taking a full development in unrelated payloads, and opening the last W(t) to J(W(t)) once per wave. This extends full development since the last term initially has only the selector redex and stutters. Thus the resulting display is reachable from H. Previously bounded widths have grown by at most 3ʰ and the new levels have width at most 3ʰ. The first selected payload is a reduct of one of the finitely many payloads of H or a raw source in U. From each such source there remain only a−1 unrestricted levels. Prepend its reduction to that remaining display and apply induction. This proves the bound by taking the union over depths. The alternative hypothesis on possible continuations works in the same way.

If Y = W(t), confluence and these same waves from W(t) give a display with all chosen payloads in that class. So infinitely many tags in one class with a finite source set there would require **unbounded depth from every fixed spelling**. This is compatible with a finite join for each tag separately. No computable uniform upper bound on the indices of successful tags exists even at d = 0 for *unpromised* Y. A program can wait for a machine halting at time n and then give W(Ω n̄), with no binder on failure.

## 4. A prescribed stack in every proof

Take any nonempty finite word of closed pairs (Aⱼ,Bⱼ), j = 1,…,d. For each supply a finite, possibly empty, list Zⱼ of closed arguments such that

    Aⱼ Bⱼ Zⱼ = I.

Here and below a list in operand position means that many separate operands. This includes arbitrary divergent Bⱼ. For example for any prescribed counts n₁,…,n_L choose

    A = λu₁ … u_L h.h u₁^[n₁] … u_L^[n_L],
    Z = I^[L−1] (λv₁ … v_k.I),                  k = sum nᵢ.

The superscripts mean separate copies. Use I itself for the last argument at k = 0. This A is normal and A B Z →* I for **every** closed B. Thus the test can prescribe exactly how often each initial binder in the operator's normal form must be used, independently at each letter. More generally, if A B has head normal form λx₁ … xₙ.xⱼ M₁ … Mₖ, supply I at the other arguments and the k-argument constant I at xⱼ.

### What counts as a reading

Use parallel rounds contracting any subset of redexes present at the start, inside first. Call the rounds of a supplied path **original**. Permit finitely many operations of the following kind, including none.

* At any boundary insert a finite β path in parallel rounds. Project the remaining suffix of the current path across the insertion by the ordinary residual squares. Retain the distinction between original and inserted rounds. In particular a projected original round can be empty. This gives a longer path on the same source.

Call a result an augmented path. At a time in it look for a closed subterm with the following left-associated spine

    A₁′ B₁′ Z₁′ … A_d′ B_d′ Z_d′,                                           (1)

where **each entry** is a closed spelling of the stated entry, including those of every Zⱼ. Follow this occurrence through the path. Require the application edges supplying B₁′,…,B_d′ to be contracted in that order in distinct **original** rounds, allowing other contractions between. If copied, follow one surviving copy. The interval starts with the subterm and ends just after the last indicated contraction. Consecutive intervals may share a boundary, never a round. Before then the whole subterm is still an application. In particular an outside redex cannot consume it as an abstraction. One can mark the root as a container allowing work inside, erasure and copying, stopping at the last indicated contraction.

At each required contraction the operator and operand are closed and convertible to Aⱼ and Bⱼ. Indeed earlier blocks give I and the remaining arguments wait for the preceding edges. We require the **same** actual path and stack for the entire reading. It implies that on the original path the indicated rounds can each supply a redex whose operator and operand are jointly convertible to Aⱼ,Bⱼ under some closing substitution. Indeed a residual has as its two parts reducts of simultaneous substitution instances, so any such witness pulls back to the original step. This weaker condition allows unrelated substitutions at the different steps. A path avoids the test if none of its augmentations permits such a reading. No decidability assertion is being made.

**Theorem.** For ℓ ≥ 1 suppose only finitely many closed classes satisfy F^ℓ x = x. Choose **one** such class before specifying the word or the Zⱼ. It is possible to choose the class so that for every test some raw source R in the class forces a reading on the left of **every** join

    H(R) →* U ←* J^ℓ(R).                                                     (2)

Here H(R) is the first weak head binder. It exists since J^ℓ(R) is an abstraction. Individual β contractions are allowed as single rounds. For a finite menu of tests we can require one and the same R, outside any prescribed finite set of spellings. The augmentation and reading can depend on the proof and test. The fixed count case takes ℓ = 1.

Conversely if for some test every raw R satisfying the period equation has an avoiding join (2), there is a closed injection of all closed classes into disjoint cycles of least period ℓ. We prove this sufficient condition in a stronger form. Take any set M of closed spellings containing all raw sources satisfying the period equation. For every Y in M satisfying it, require some Y′ in M and an avoiding join

    H(Y) →* U ←* J(Y′).                                                      (3)

For (2) adjoin Jᵏ(R) for 1 ≤ k < ℓ to M and use their literal presentations. The spelling Y′ matters, as in §6.

### Counting complete readings

Write c(P) for the maximum number of disjoint successive reading intervals in **one** augmentation of a path P. Each requires at least d original rounds, so the maximum exists. We need three properties.

1. Projecting P across any path from the same source cannot increase c. Indeed prepend that path as an insertion and do the proposed further augmentations in the projected suffix. The inserted prefix carries no original rounds.
2. We have c(PQ) ≤ c(P)+c(Q)+1. To see this, maintain a cut in an augmentation between the parts originating from P and Q. The first part is an augmentation of P. The second part is the suffix of an augmentation of Q after a prefix of inserted rounds only. An insertion in the second part plainly preserves this. An insertion in the first part projects the second over the residual path arriving at the cut. This amounts to another insertion in the augmentation of Q just after its inserted prefix, and dropping this longer prefix. An insertion exactly at the cut can be put on the second side. At most one interval crosses the cut.
3. If the actual P contains b disjoint successive readings without augmentation, c(PQ) ≥ b+c(Q). Just make the extra insertions in Q. The analogous lower bound using c(P) instead of b can fail.

For example take the one-letter test A = B = I with no extra arguments. Start at (λx.I x) I. Let P contract inside the binder and Q contract the resulting I I. Inserting the outer contraction before P makes the inner operand I, so c(P) = c(Q) = 1. But c(PQ) = 1. To read at P the outer step must already have been taken, removing its original round's residual. Without that insertion the inner operand x is open.

Let p(X,Y) be the minimum c on the left of a join, infinite if there is none. Advancing X cannot increase p by property 1. A join of price k on the right can be appended at extra cost at most k+1 by properties 1 and 2. These arguments use ordinary rectangular tiling. In each elementary square of two chosen sets of redexes, project each set by contracting the surviving copies after the other. This is again one parallel round, by induction on the term using substitution at a contracted ancestor. A shared contraction has no residual. The two targets agree by the same substitution calculation. Only existence of these squares and concatenation of rectangles are needed.

### Reading at the same price

A bound p(J(x),J(y)) ≤ v gives p(x,z) ≤ v for z literally y or a raw source. Here x,y are closed. Take the left path P of such a join. Insert exterior work **between** its rounds as follows. Start at the finished field on x. Keep the old wrapper distinguished.

At a finished field one original or projected round can act inside the old payload, independently of all other chosen steps. The only redexes outside payloads are the first generator redexes at stages and terminal tails, disjoint from that payload. Complete each old stage and terminal block, including any not started, normalizing the new indices. Use no more reductions in the old payload. These are inserted rounds, projecting the remaining original suffix. This restores a finished field with its one distinguished wrapper. Iterate through the original rounds, allowing this completion also after the last. The final term reduces from the original endpoint by the rectangles. The other arm, by §1, gives a reduct of y or an actual raw source at the distinguished payload.

The path P₀ inside that payload has one round per original round, allowing idling. **Every augmentation of P₀ lifts** to an augmentation of P. For details, first group the inserted exterior completions with the rounds they follow. Insert any proposed extra payload path just before the next original round, after the previous completion. Project through the next round. On the payload this is the chosen residual square. All other chosen redexes are disjoint. The residual payload path through the exterior completion is identical at the new position. Indeed at each completed block the wrapper or the tail carrying it is passed once and never inspected. If a child needs work too, complete children before the enclosing stages. The same commutation holds through the normalization of the index. Continue across the remaining groups. Further insertions, including between two steps of an earlier payload insertion, lift in exactly the same way. Trailing payload work can be inserted after the last completion. This proves the assertion by induction on insertions without requiring that any two choices of residual squares agree globally.

A closed stack being read inside the payload stays closed and travels whole through those intervening exterior steps. Thus c(P₀) ≤ c(P), as required. No restriction on what the exterior steps themselves can offer is needed. Merely choosing a different supplemental reduction to witness each separate letter would not prove this statement.

## 5. A delay under the first binder

Let eᵢ be distinct normal projections for 0 ≤ i < ℓ, with phase indices taken cyclically. Write T for the **flat list** of all the given entries in order, including the Zⱼ, and N = ℓ+3+length(T). Make one tuple Q with N entries. For a tuple parameter r, write f(r),g(r),vᵢ(r) for r applied to the respective N-place projections. Let T(r) be the list with each entry replaced by r applied to its projection. Put b = N+3. Below T(r)^[b] means b successive copies of the entire list on **one left-associated spine**, with the first item as head.

    Q(t) = λk.k f g V₀ … V_{ℓ−1} T t
    mᵢ(r) = λk.k eᵢ r
    Xᵢ[r] = λa.T(r)^[b] vᵢ(r) a r (mᵢ(r))
    Vᵢ = λa r w.f(r) f(r) g(r) a o (a Xᵢ₊₁[r]) (g(r) f(r) g(r) a o).

All Vᵢ are normal. No V occurs in the template X at variable r. Allow arbitrary closed representatives of each entry of T and of t in Q. Write Xᵢ(t) for Xᵢ[Q(t)] with the original entries. Each block in the prefix returns I under application and I I → I. For any permitted tuple we obtain

    Xᵢ[Q] →* J(Xᵢ₊₁[Q]).                                                    (4)

Indeed finish the projections, reduce the prefix to I by confluence, take the three supplies to Vᵢ and finish just the six projections for f,g in the outer field. Thus F acts by the inverse rotation on the classes, subject to proving distinctness.

**Pending or exposed.** Call the entire repeated prefix P. With z fresh, P z reduces to z. Its deterministic weak head path reaches the bare z. It cannot consult z earlier with extra arguments since the free head and arity would persist. Substituting vᵢ(Q) and appending the last three arguments therefore gives the literal head stop vᵢ(Q) a Q (mᵢ(Q)), followed by Vᵢ a Q (mᵢ(Q)). At every stop before that last packet is consumed the last argument has an abstraction reduct. Thereafter it is a zero. Indeed the projection supplying f leaves the tail in place until the ordinary six-step cycle takes over. The projected tail reaches a tail by finishing its selectors and is a zero by confluence. This argument concerns the last operand, even though the whole body has no head normal form.

**Mandatory readings.** To meet J(Y) the last packet must go. In the actual left reduction the application to vᵢ(Q) must first contract. Until it does so the remaining application edges above it cannot fire. Similarly every application edge in the prefix must contract in order, on separate rounds, since before each edge is consumed the next operator is still an application. Each copy of T therefore gives one reading. Start it immediately before the first B₁ supply in that copy. The operator there is closed and convertible to A₁ since all earlier copies return I. All remaining arguments of that copy are still separate closed spellings of the requisite entries. Its remaining B edges are eventually consumed. This gives b disjoint intervals on the original path. Work inside a divergent entry is unrestricted.

Cut immediately **before** the application to vᵢ(Q) contracts. Its operator can still be advanced to I, the operand to Vᵢ, the separate tuple argument to some permitted Q′. The packet is discarded by w. Finish to J(Xᵢ₊₁[Q′]). From a comparison of price v the suffix has price at most v−b by property 3. Advance the left and use §4. Thus

    p(Xᵢ[Q],J(Y)) ≤ v
        ⇒ p(Xᵢ₊₁[Q′],Z) ≤ v−b  for Z = Y literally or a raw source.            (5)

In comparing two X's, factor the body paths at their head stops. Pending against exposed is impossible by the last operand. Two pending stops give equal phases by eᵢ and equal tags by the last tuple component, since the pair of arguments to k remains visible. So for different phases or inequivalent tags both packets must go. On the unpriced right arm factor through the body immediately after the last supply, with arguments as initially given. From there to the literal field on the right of (4) finish the six selectors for f,g in parallel. This takes N+1 rounds, one for the tuple and N for the projection. The number of copies in the delay has **no effect** on this length. Append the path at cost at most N+2, using the round count as an upper bound on its price. The b mandatory readings on the original left arm give a strictly cheaper comparison of the next phases or a hit on a raw source. For the left deduction we used the actual path, not the cost of its factored version.

**Descent.** Suppose an X agrees with an element of M. Take a least price v on such hits over all phases, tags and permitted tuple spellings. Since X starts with a binder, the right arm can pass through H(Y) at no change of price. Y satisfies the period equation by (4). Append (3) paying at most one. Apply (5). A raw hit again satisfies the period equation, so either result is in M at price at most v+1−b, impossible. A minimum over the comparisons between different phases or unequal tag classes is now impossible by the preceding paragraph. Conversely equal phase and equal tag class suffice by congruence. Abstract over t at phase zero to give the promised closed injection.

**One class for all tests.** Concatenate any finite menu. A reading of the combined stack contains the reading of each consecutive subword. Start just before the first indicated B supply of that subword, using the preceding blocks returning I, and read only as far as its last required contraction. If each periodic class in a finite set failed some test, combine one failed test per class. The injection argument rules out avoiding joins on every raw source. The source obtained must force its own class's missing test, a contradiction. Thus a single class works for all tests. Concatenating again forces any finite menu there. Append enough further letters to exceed the length of a chosen proof on each of any finitely many excluded sources. This gives the assertion of §4.

**The presentation case.** Take the one-letter word A = λx.x x, B = I with empty Z. Every surviving copy of an allowed contraction of §2 still uses its binder at most once under all further substitutions and reductions. Its operator cannot convert to A by confluence. Projecting through the allowed expansions and contractions gives (3) with just such steps on the left. Indeed, prepend an expansion on the right arm, and project a contraction across the right arm by residuals, appending these residuals to the left. Augmentations still cannot read the word. Hence even infinitely many presentation sequences as in §2 suffice for the injection if they cover all raw sources of the stated period. Bare counts of uses at the start, without stability, would not give this conclusion.

## 6. Why the spelling and the stop matter

Do not allow an arbitrary predecessor Y′ in (3) without requiring the condition there too. Use two prints at every level. Both start with ten literal J fields at the formal p,q, using those variables in the outer generators of each field. Inside, use the [normal controller and compiler](nested-cuts.md#5-a-computable-test-for-the-threshold) giving a further padded power on a chosen x. The default is S = A A I with A = λl v.J(l l v). Always use it on the back. On the front try **every** finite proof F x = x on closed syntax, using S for failed checks. These are finite tests on the installed syntax, obtained by program recursion on the checker index exactly as in the cited construction. One can use Church indices throughout, representing the numerical part on Church numerals with the t I I guards. No inspection of a λ argument is required.

Every raw term is fixed, since it represents its chosen fixed x. The two ends of each link are equal by fixedness and realization. Every fixed class occurs by the finite proof enumeration, so there is exactly **one** class, including all possible nonnormal solutions. Yet H(R) is literally J(Y′) at the nine-field predecessor on every raw source. The empty comparison avoids every nonempty stack.

For a finite menu of fixed raw terms after a stop, avoid a sufficiently long word by taking one finite comparison (2) for each, so the injection of §4 applies at ℓ = 1. This recovers the infinite count after a stop and pinpoints a difference between delaying externally and inside a field. A long computation up to the first binder of each raw term costs nothing here. In the count-one example the obstruction persists after reaching that binder.

**Resumption.** Freeze the inference from a stop to separation of any particular two tagged answers. Even the sharp finite bound on a single family in §2 requires control of the raw programs. For an arbitrary finite set in one fixed class, does every rigid tag meeting that class admit a display of uniformly bounded depth from one of those sources? A positive answer would give finiteness by §3. A negative answer would have to realize unbounded first depths on one fixed finite menu. On the other side of the problem, the necessary word in §4 depends neither on the specific approval algorithm nor on a stopping time. The open question is whether an approval rule with two intended classes must have an avoidance test, or can force the required words while keeping the classes distinct.
