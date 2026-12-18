# Two maps squaring to the same constant

**Update, 18 December 2026.** [A constant diagonal §4](switch-perturbation.md#4-all-cycles-of-the-switching-system) settles the raw case in §§3–4. The negative test holds for arbitrary controls, including all positive return times. Together with the positive test this gives a full dichotomy for the family of §2. The unrestricted reduction of §1 is separate.

15 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7752149738) · [External switching](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7752184574) · [Graph criterion](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7752214070) · [Reduction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7752258081) · [Interpolation](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7752293275) · [Review](../reviews/switching-rows.md)

Work on all closed terms modulo β alone. Write ST for composition when discussing a product of maps, so (ST)(x) = S(T(x)). The following conditions on two closed maps U,V and a point k are compatible with **every** periodic action of a closed term on the product UV.

1. U² and V² both have constant value k. Each map takes precisely its own image to k.
2. Outside that common answer, equality of two outputs determines **both** the map used and the input up to β.

One explicit closed binary term J realizes the same conditions simultaneously for every two distinct rows x ↦ J(a,x), with an exact one-or-infinite test on products. Even with state-dependent row choices we can obtain a dichotomy for entire finite systems. The construction gives infinitely many classes inseparable by any partial computable invariant total on fixed inputs in the infinite case. The two maps in the unrestricted reduction provably cannot be rows of a single such family. Whether the full [counting question](../research/problem.md) has a finite example above one remains open.

## 1. Preserving everything on one product

**Construction.** It is uniform in the closed operator G. Use triples (u,v,w) = ⟨u,⟨v,w⟩⟩ of Church pairs, with L,R the **first two** projections. Choose a = Θ G with Θ any fixed point combinator. Use two distinct normal tags 0,1. Write C(G,i,x) for C applied to a triple. Set

    c = C Ω,                   k = (a,a,c)
    U x = (G(R x), a, C(G,0,x))
    V x = (a, L x, C(G,1,x)).

By [A149](congruence-feedback.md#3-self-reference-and-exactness) choose one contractive C with exactly one block of identifications besides β. Include Ω = (λu.u u)(λu.u u) in the block. For all closed G include the triples

    (G,0,x) for x in the image of U,      (G,1,x) for x in the image of V.

Use β-saturation. This prescription depends on C. Given a proposed C the displayed terms U,V are already finite templates. Block membership is c.e. by search for an input, a tag, a base operator and finite conversion certificates. This defines a β-stable rule, including in C. Apply A149 with all pairs from this common block. Thus the auxiliary contractivity instructions add only β-equalities, leaving precisely the advertised kernel. Ω cannot equal a triple by confluence. The tags and the G-field are recoverable under equality of *inputs*.

The field equations give U² x = V² x = k for every x, and hence U k = V k = k. Conversely an output k must have third field c, placing the tagged input in the block. Consequently each map's fiber of k is its own image. At any other output the third field determines the tagged input. This proves both conditions. Even the base G is determined by such an output since the third field then differs from c.

**Periodic points.** The product has first projection G(L x) and remaining pair

    ⟨a,C(G,0,V x)⟩.

This pair is guarded by C. It is a constant together with one call of C on a closed function of x. Hence the [one free coordinate theorem](congruence-feedback.md#5-leaving-one-component-free) gives a bijection by first projection between the periodic classes of UV and G, intertwining their actions and preserving every positive return. In particular this includes **all** fixed points. Existence above a return at p is by solving the remaining field after p steps with the first coordinate specified. Uniqueness compares two periodic points with equal first coordinate at a common return, using contractivity for the guarded part. It does not presume arbitrary inputs are tuples.

On the periodic part of UV the map V transfers to VU. In the opposite direction use U and advance to the original phase, using a common multiple of return times for cancellation. Equivalently the two maps intertwine, and their composites on the respective periodic parts are permutations. Thus the same periods occur there. Every word with an internal repetition of a letter is constant k. An alternating word of odd length has square constant k. Even alternating words give powers of these two products.

### Why the two maps cannot be reached from each other

A closed family Z(s,−) containing U and V would have to give up the common fixed point k somewhere. In fact even a chain of such families, with common maps at the intervening endpoints, cannot join them if each map fixes k.

Take the observation

    M(s,y) = R(Z(s,(y,a,c))).

For every s, M(s,a) = a. At the U endpoint M is constant a, and at the V endpoint it is identity. Suppose a family has one endpoint passing the two identity tests y = Ω,I. Run M with s,y free by weak head reduction. An abstraction would miss Ω and divergence would miss I. An s-head followed by r arguments would make M(Ω,a) and M(Ω I,a) rigid Ω spines differing in length. Those cannot be equal by confluence. So the head must be y. At Ω there can be no further argument, giving M(s,y) = y openly. Thus the tests pass along the entire chain, impossible at U. For a single family it suffices to require k fixed at the two parameters Ω,Ω I and the indicated endpoint tests. A constant square k implies fixation of k automatically.

## 2. One family on all modes

Use a [C021](../research/claims/C021.md) list. Let B(t) be the literal output abstraction after inserting t. Put

    J(a,x) = B(⟨a,x⟩),           k = B(Ω).

The letter k now refers to this family. Link the following inputs to Ω, for every closed a,x, and use no other links.

    ⟨a,k⟩,                       ⟨a,J(a,x)⟩.                            (1)

Here J written inside (1) must be literal. The following specifies the printing, including the feature needed for strict descent.

Use the [A127 dispatch](diagonal-test.md#the-list-and-the-stopping-test) with Church indices starting at zero, successor and constant-zero partner. The address of value zero selects a dummy branch ignoring its final argument and returning Ω. At positive addresses enumerate both forms in (1), using closed decoders of the address enumerating all pairs of terms up to β. Use the same decoder expression for the two copies of a in the second form. With recursive parameter e for the endpoint program, write B with this e in the enumerator position, keeping the other list parameters fixed. The branches are literal pairs with the already bound address in their decoder expressions, ignoring the last dummy argument. Use Turing's Θ on the enumerator body so the recursive parameter unfolds to exactly the original enumerator. The selector computation depends only on the address.

As in [Dispatch.select](../formal/FrontierResearch/LiteralReturn/Dispatch.lean#L18), on fresh branch variables the selector head calculation reaches the designated variable. Replaying with the branches and consuming the final argument reaches the indicated **literal** pair or Ω. All earlier outer stops are applications. By weak head factorization any reduction to an abstraction thus factors through that pair, with its original second field, and the dummy cannot reach an abstraction. This applies also at unreduced partner addresses. It does not constrain reductions inside the two copies of a to agree.

By the exact kernel, J(a,k) = J(a,J(a,x)) = k. Conversely J(a,y) = k implies y = k or y is in the image of row a, by projecting the listed pairs. Since k belongs to that image the inverse image of k is exactly the row image. Other output equalities recover both a and y. This is a simultaneous realization of conditions 1 and 2.

### What a join supplies

Given any join of J(a,x) with a literal B(t), the [ordered certificate](../research/approaches/A027.md#1-the-ordered-certificate) gives a strictly smaller join of ⟨a,x⟩ with t or with an actual list end. Use the first leaf. For a pair on the other side, the pair components have joins on proper subterms. Thus for t = Ω or t = ⟨b,y⟩ one has at least one of the following.

* For t = ⟨b,y⟩ one has a = b and a strictly smaller join of x with y.
* There is a strictly smaller join of x with k or with literal J(u,v) for some u = a.

Equality of modes in this statement is by β and need carry no cost bound. In the second case the current answer equals k. The dispatch condition matters because the **same** second-component reduct has to be reached from the specified literal term. No intermediate confluence bound at two different reductions of u is used.

## 3. Finite systems with arbitrary controls

Take a nonempty finite index set with a successor function s on it. Let Hᵢ be arbitrary closed terms taking one tuple. Write K for the tuple with every entry k. Define a closed operator T by

    (T X)ᵢ = J(Hᵢ(X), X_{s(i)}).

Use ordinary Church tuple construction on output and projections on input. Every periodic point is a tuple up to β since it is an output. In particular the fixed equations on tuples are exact. Test the **modes at K** around the cycles of s.

**Positive test.** Suppose at least one cycle satisfies

    Hᵢ(K) ≠ H_{s(i)}(K)    at every vertex of that cycle.                 (2)

For every d ≥ 1 there is a closed injection of all labels into pairwise disjoint T-cycles of least length d. For d = 1, no partial computable β-invariant classifier total on all fixed inputs distinguishes any two points in this image. Indeed composition with the injection gives a total invariant on all closed terms. The [waiting argument](marked-answers.md#2-what-a-classifier-can-see) makes that invariant constant. This also applies on the promise of least period d to a chosen phase of the constructed family.

**Negative test under a guard.** Replace each Hᵢ by A ∘ Hᵢ with A one fixed [contractive injection](congruence-feedback.md#1-the-condition). Condition (2) is unchanged. If (2) fails on every cycle, the **only periodic point is K**. This gives an exact dichotomy for the guarded systems. The test is mathematical, since equality of arbitrary closed terms is not decidable.

To prove the negative test at fixed points, let X be a solution. Work in the theory D(A,X,K) generated by β and the equations A(H X) = A(H K) for all closed H. There the modes of X agree with the tested ones. On each cycle there are two consecutive equal modes, so substitution of the next equation into the current one and the row square give k there. All predecessors then have value k. This reaches every vertex, hence X = K in this theory. By contractivity X =β K.

For an orbit returning at d take the tuple of all d phase tuples as X and compare with the corresponding constant tuple. In each generating equation for a mode, H can first project the required phase. The new successor moves to s(i) and one phase back. Each of its cycles traverses an entire cycle of s, so again has consecutive equal modes. Contractivity on these larger tuples gives the assertion. No mode need be an injection or a function of a single field before the guard.

## 4. Why arbitrary labels survive

Take a payload u = ⟨eⱼ,t⟩ consisting of a phase j modulo d, given by a finite selector, and any closed label t. Let S advance this phase by one cyclically, leaving t unchanged. It suffices to act correctly on such pairs. Include in the following argument **all** closed expressions β-equal to such a payload. Unequal phase-label pairs remain unequal under S.

Take selectors bᵢ for the vertices. Define Yᵢ(u) = R R bᵢ u by the following single finite term, with fresh bound variables. Parentheses below denoting J signify literal insertion of the abstraction in §2.

    R = λr b.b (λu.J(H₁(W),W_{s(1)})) … (λu.J(Hₙ(W),W_{s(n)}))
    W = tuple of the expressions r r bⱼ (S u).

Indices 1 through n enumerate the vertices. In each branch W uses its own u. Then, writing Y for the tuple of Yᵢ, the weak head run gives

    Yᵢ(u) →* J(Hᵢ(Y(S u)), Y_{s(i)}(S u)).                              (3)

All stops before this abstraction are applications with last argument the payload u. In particular selection of the branch finishes **before** that payload is consumed. An arbitrary reduction to an abstraction factors through (3). At an application stop the final argument is still a reduct of u, by [weak head factorization](../formal/FrontierResearch/WeakHead.lean#L284). Thus T(Y(S u)) = Y(u) and each Y(u) returns at d.

**Total collapse is impossible.** If Y(u) = K, all phases for this label give K, since T K = K. Use the cycle in (2). Among its vertices and these payloads minimize the size of a join of Yᵢ(u) with either k or some J(b,y) with b ≠ Hᵢ(K). There is at least the comparison to k. The endpoint is an abstraction so use (3) with this very endpoint. Direct comparison of the two classifier inputs is impossible since a pair cannot reach Ω and the other option has the wrong mode. By §2 there is a strictly smaller join of Y_{s(i)}(S u) with k or with a J whose mode equals Hᵢ(K). This mode differs from H_{s(i)}(K) by (2). Thus both cases contradict minimality.

**Separation.** A non-k coordinate in one phase has a non-k successor in the next payload phase by (3). If two tuples with unequal phase-label pairs agree, take a coordinate with a common non-k value. Minimize join size among comparisons of non-k coordinates at the same vertex with unequal phase-label pairs. A join at an application would identify the payloads by the final argument. An abstraction join factors through both displayed outputs. Neither can meet a listed end, as that would give k. The direct alternative in §2 therefore gives a strictly smaller join of the successor coordinates. Their values are non-k and their phase-label pairs still differ. This contradiction proves separation, hence least period, disjointness and the claimed closed injection by fixing a starting phase. No normal form of a label, mode or competing fixed point has been assumed.

### Products and the remaining question

In particular for a nonempty cyclic word of **external** modes one equal neighboring pair, including across the join of the word, makes the product or its square constant k. If all cyclic neighbors differ, the product itself has disjoint cycles of every exact length d with the stated label injection. Apply the construction on the single word cycle using payload phases modulo d times the length of the word. All coordinates are non-k. If one coordinate were k the join-minimization proof above could start there without assuming total collapse, since the modes are external. A whole traversal gives the product at one coordinate, and the separation proof works for that coordinate alone.

For a raw single row choice x ↦ J(H x,x) the only fixed class is k by repeating its equation. For arbitrary raw systems failing (2), a periodic tuple other than K would need a cycle of the phase-expanded successor graph with unequal modes on **every** edge. At least one equality present at K must therefore fail there. Guarding the modes rules this out. With no guard a comparison to a repeated-mode link could compare both candidate modes to independent reducts of one source. The proof of §4 works only when it can use actual inequality of the modes at the comparison. Neither the two separate maps in §1 nor a periodic word with externally chosen modes gives such a solution. Can one obtain a finite nontrivial fixed set in a raw system failing (2), or force an infinite family from any second solution?
