# Can two readings of a raw letter conflict?

18 December 2026 · [Plan](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7844880565) · [Finite test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7845183694) · [One intervening term](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7845289225) · [Checks](../reviews/stopped-products.md)

**Update, 18 December 2026.** [Tree presentation §4](tree-presentation.md#4-the-raw-product-and-the-stop) proves that the actual fair printer must stop. Its finite support therefore does contain a shortcut by the test below. The argument uses the full return rule in the hypothetical case of no stop. The original investigation follows.

In the [raw word construction](raw-products.md#1-a-ground-presentation-with-a-closed-return) with only the monoid rules, stop adding links at the first proof that the empty word and the zero have equal labels. Can we exclude such a proof by evaluating the finite table?

* One can compare two labels through **one arbitrary intervening program**, even a divergent one, at two different reducts. At price k the two lists still match using letter comparisons at strictly smaller prices. We synchronize expansions from a common source. Just forming a new common target loses the bound.
* In a finite table, collapse needs a chain of such comparisons through actual letters from the table with smaller maximum price than any such comparison of its two displayed ends. The test allows interactions, aliases and cycles.
* With **two** intervening programs chosen freely, every true label equation has a comparison at the initial price, even equations requiring a link. We give a pure β example with a single active link.

These are ordinary arguments. Whether the needed chains can be ruled out, and whether the only idempotents would then be the zero and the unit, remain open. So does [TLCA 25](../research/problem.md).

## 1. Terms and the test

All terms are finite. Equality of terms means pure β without η. In a word an ordinary letter [X] contains a closed term X, and z is a separate letter. Use literal packets

    P(1)       = ⟨0,I⟩
    P(z u)     = ⟨1,P(u)⟩
    P([X] u)   = ⟨2,⟨X,P(u)⟩⟩.

Use Church numerals and ⟨l,r⟩ = λs.s l r with s fresh. Write D(u) = J(P(u)) for the literal abstraction of the [list](moving-stop.md#1-the-observations). Print these links in arbitrary word contexts.

    b c  —  c b            z b  —  z            [D(w)]  —  w              (1)

Here b,c are letters. Use application trees over normal S,K,I for all raw arguments in b,c,w and in the contexts. Every closed β-class has such a spelling by bracket abstraction without η. On the left of the last rule D(w) itself has literal label syntax. Call it a displayed letter.

Take a finite selection of these instructions. At other levels print the empty packet at both ends. Let V be the finite set of ordinary letter spellings used, including those in w. Add D(1), D(z) to V. Let B consist of the displayed terms, including these two.

For L,N use diagrams

    L →* R ←* X →* S ←* N .                                               (2)

X may be any term. Extra free names can be closed by substitution when R,S are closed. The cost is the larger of m(R), m(S), defined below. Write d(L,N) for the least cost, or ∞ if L,N are inequivalent. A usual join is allowed with X = R = S. The cost of a nonempty path is the maximum of its edge costs.

**Finite test.** If D(1) = D(z), there are distinct L,N in B and a path in V between them of cost **strictly less** than d(L,N), with all internal vertices outside B. Thus it suffices for separation to rule out such shortcuts on this finite support. We make no decidability claim about d.

The stronger ingredient is a projection. Assign arbitrary bits q(X) on V, with 0 for z and product 1 for an empty word. Suppose every printed link has equal products. In (2) with L = D(u), N = D(v) displayed and cost k, suppose q agrees on all pairs of letters in V of cost < k. Then

    product(u) = product(v).                                             (3)

We prove this by comparing individual packet positions.

## 2. Paying for one expansion

Use Church zero o and s(t) = λu v.u (t u v). Let E,Q be print programs normal with p,q,t free. Use names fresh for substitutions.

    G(t)        = q p q a t
    H(t,M,T)    = p p q a t (a M) T
    f = λp q a t y v.p p q a t (a E) ((p p q a (s(t)) y (G(s(t)))) v)
    g = λp q a t.H(s(t),Q,G(s(t))) G(t)
    J(M)        = λa.H(o,M,G(o))          after installing p=f,q=g.

Take m to count the maximum number of disjoint occurrences of this pattern up to renaming, with the three holes independent.

    λp q a t y v.p p q a t (a _) ((p p q a _ y (q p q a _)) v)

Every specified subtree of the body contains a reference to one of these binders. Substitution cannot create the pattern across a boundary. In particular substituting a term of cost 0 does not increase m. For one occurrence the increase is at most the cost of the argument. Replacing a closed subterm by a closed subterm of no greater cost also cannot increase m.

We arrange m(g) = 0. Large computations in both E and Q use guarded S,K,I, and the constructor templates below have no matching binder block. Then m(f) = 1 and m(D(w)) = 3 when w contains only raw spellings and z. Each raw spelling costs zero. Measure actual syntax even under binders. The measure need not be invariant under β.

A finished stage at level i is H with index the i-th numeral, a closed payload M and a tail L₁ (L₂ (… (Lₙ G) …)) of child stages one level down, with G at level i. A front expansion moves the wrapper a M to a new first child and installs E at the root. A back expansion appends a child containing Q. Each introduces one extra packet position. These are the six and four head steps respectively. In readings we may also end a top tail by a fresh variable instead of G.

### Printing literal packets

We require a little more than a decoder giving the right β-class. At **any reduct** of the raw print we must be able to reach a reduct of the literal packet of cost at most the larger of 3 and the cost of the current print.

Use an extra argument I supplied last. Build a finite constructor tree with nodes for S,K,I, application, the packet constructors and D. Use only the trees specified in §1. A program on the numeral computes a Church encoding of this tree. It must reduce, given free constructor variables, to the corresponding expression in them. One can for example return its finite syntax abstracted over the constructor variables by the [forward compiler](../formal/FrontierResearch/Generator.lean) and use the abstracted term on the variables. Normality before supply can be enforced by t I I guards on computational applications. Church t I I returns I. Keep the constructor implementations literal.

Use a Church fold with continuations to assemble a builder. A value is λi.N with i guarding active heads. Leaves have bodies S, K, I or the empty packet. The bodies for application, the two nonempty packet constructors and D, given builder arguments x,y, are

    i (x i) (y i)
    ⟨1,x i⟩
    ⟨2,⟨x i,y i⟩⟩
    λa.(i p) p q a o (a (x i)) ((i q) p q a o).

For example the application constructor is λL R k.L (λx.R (λy.k (λi.i (x i) (y i)))). Use the corresponding zero, one and two argument versions throughout. These are normal before installation. Use I as final continuation, then supply the separate last I.

Before installing constructors the computation reaches the right free head with exactly its arguments by weak head factorization. Each argument reduces to its own subtree. Now substitute the constructors. Induction on the tree, with an arbitrary trailing continuation, gives a weak head path to that continuation applied to the exact builder. In particular the operator of the last I has the exact builder as its first weak head binder. No prior internal work in an arbitrary path to a binder can change this conclusion up to further reduction from that binder.

With i free the only work left is passing i to subbuilders. This terminates, giving the guarded syntax in normal form. If the final supply has yet to be used, normalize this operator first, then supply and remove identities. The resulting literal packet has cost at most 3. If the supply has been used, the body at supply was a reduct of the inert builder. Removing the remaining administrative work gives a reduct of the literal packet without increasing m. Here are the details of the latter assertion.

Mark each exposed application of an unopened subbuilder to I and each guarding I U. In the former, before opening, only inert subbuilder work with the bound name is possible. On opening, mark the new such applications. At I U keep tracking any work in U. Every marked expression is closed, even the ones under the local a in the D clause. In particular the guarded operator there is i p, not an application involving a. Treat an unopened subbuilder applied to I as denoting its fully stripped syntax. Treat a guarding I U as denoting the stripped U. Then a marked step or work inside an unopened builder gives equality after stripping. A step elsewhere projects to a β step, since a mark is an application and cannot itself supply a binder, and substitution respects the closed marks. This proves the assertion on reducts by induction. Stripping is forward by the indicated steps. Binder arguments i or I have cost zero and all guarding identities are removed on closed terms. The substitution and replacement observations show there is no increase in m.

For a total computable schedule the two guarded programs therefore have the required property. The arguments for the bounds apply independently at each index. Stopping after a first detected merger is such a schedule by bounded simulation at each address, using [literal self-reference](congruence-feedback.md#3-self-reference-and-exactness). The D constructor needs only p,q, and the simulation can obtain the exact program syntax. No input term is quoted by a λ-term.

### Finishing the exterior of a reduct

For R a reduct of D(u) complete it to a finished forest, leaving each packet position at a reduct M of its intended literal packet. We can do so with

    3 + Σ m(M) ≤ m(R).                                                   (4)

The sum includes the old position. Use the following refinement of the usual [completed expansions](ordered-links.md#2-actual-joins-including-unfinished-reductions).

Track exterior blocks separately from work inside the payloads. Record a start as soon as f f or g f contracts. At a start put in the new block with the remaining supplies still pending, five for f and three for g. Work under the pending binders with their names as placeholders. Apart from work inside payloads or indices the following describes all steps.

* A stage uses f f. A terminal uses g f or has the first g still a placeholder q. After a start the new stages and terminals have these same forms, possibly under pending binders.
* The pending q,a,t carry g or a placeholder, a name, and an index possibly over earlier placeholders. The y slot is a wrapper or earlier placeholder for one. The v slot is a tail or earlier placeholder for one. Substituting these fills the indicated positions. In particular each pending y,v occurs once. The old wrapper is moved whole and a previous tail remains a suffix. Neither enters a print.
* These facts persist inside a partly supplied block. In its body a new block can start, a remaining supply can be consumed or one can work in the indicated parts. A wrapper has variable head, and in a nonempty tail the operator is a stage, which cannot expose a binder. With placeholders one can also see the latter by filling them, since a binder would persist. Thus there is no further crossing step. The index expressions from s have only administrative work, using no occurrences of f.

Initially the exterior has three disjoint copies of f. Each start replaces two by five or one by four, respectively, ignoring every copy in a payload. All other steps preserve those exterior copies. They are normal. Counting also disjoint patterns inside actual payloads, after A starts we have

    m(R) ≥ 3 + 3A + Σ m(current payload).

For a pending wrapper count its payload at the actual argument, once. Finish the remaining supplies from the outside, with no more starts. The substitutions have cost zero arguments or are affine. The sum on payloads cannot increase since only the former substitutions can enter a payload. Normalize the exterior indices. The resulting payloads are reducts of the original packet and of the A raw programs at the appropriate levels. This follows also by replaying each work step under the completed supplies. Use the printing bound at each of the A new positions, paying at most 3 extra per position. This gives (4). With no starts there was only the original stage and its terminal.

## 3. Two finished readings from one source

Call two terms related here if **some one term reduces to each**. We need this relation with no transitive closure. Work under the outer binder a. Suppose two finished stages at the same level are related. Each payload is closed, but the common source can be arbitrary. Then by further front and back expansions we can obtain the same ordered tree, with the two payloads at corresponding positions related. Preserve the old payloads literally. For each added position take a literal packet of the prescribed kind.

To prove this, use two facts about [weak head factorization](../formal/FrontierResearch/WeakHead.lean). A path to a binder goes through the first weak head binder with the same target. A path to a stage can begin with a deterministic weak head prefix ending at the same number of operands as the target, with the rest of the path in the operator and operands separately. At a free head the operands likewise descend individually. We only use the form of the standard six-argument stop at a finished stage.

### Cutting the earlier tail

Take the two prefix stops for the common source, putting the earlier one first. At that stop the term has form

    P Y T,          P →* f f g a tᵢ,      Y →* a M,      T →* V

where H(tᵢ,M,V) is the first finished stage. Neither Y nor T can reach a binder, by confluence. A terminal G reaches a nonempty tail, a permanent application, and a variable terminal also cannot reach a binder.

On the way to the other finished stage replace Y,T by fresh b,c. Work in their copies can be omitted. No contraction uses a copy to supply a binder. At the other endpoint this marks disjoint reducts of Y,T, possibly with different internal work. We claim that b occurs exactly once as a wrapper and c exactly once as a suffix of the top tail. Here and below b temporarily takes the place of an **entire** wrapper.

For the position claim, a reduct of Y must still contain free a and must be convertible to a term headed by a with one argument. In a finished stage these positions are just the wrappers. For T ending in a fresh variable it must still contain that variable. If ending in G, it must still contain free a since all reducts from the finished tail retain it. Such tails cannot be buried in closed arguments. Nor can they match a proper generator prefix reaching a binder, a wrapper or a bare a. They cannot match a stage. A nonempty tail is an application with an operator having no abstraction reduct. A stage always has a binder available at its immediate operator, even at an unfinished stop. Use the [stage decomposition](moving-stop.md#1-the-observations) and confluence. An empty G can be advanced to a nonempty tail. Thus T can only correspond to a tail, including a possible bare terminal variable.

A tail ending in G must be at the same level as V. Expand empty terminals first. Equal nonempty tails have equal first children by their permanent roots. Equal stages have equal levels. Indeed finish a common reduct on one side and use head factorization on the other to that same six-operand stop. Every such stop retains the original index up to β. Distinct numerals are normal. Thus the tail must occur at the top level, where all the suffixes are. With a free tail variable, it occurs only at the end of the top tail.

The two open stages, the first with b,c as its wrapper and whole tail, the second with the marked occurrences replaced, have a common source P b c. All such b and c occurrences persist once per occurrence under further reduction, by the block description of §2 with bare placeholders. Confluence gives one occurrence of each on the second side. The ending c now forbids any back expansion at the top. With j children preceding c on the second side, b must be in the front if j = 0 and in the rightmost such child if j > 0. Indeed at a common finished extension every further top front prepends a child and takes the old front to the new child. From the first side the first move puts b in the rightmost child, where it stays. To use the same finished extension, finish from a common reduct on one side and read its finished shape from the other by head factorization, recursively through permanent tail applications and wrappers. Bare placeholders are distinct from wrappers and G. This reading is the ordinary [ordered expansion](ordered-links.md#1-where-the-old-input-can-go) with those placeholders.

### Synchronizing the fronts

The two concrete readings of the cut suffix are both reducts of T. Save that tail comparison separately. If j = 0 the concrete wrappers at the fronts are reducts of Y. At the first free head a the single operand is therefore a common source for the two payloads.

If j > 0 the later weak head path must have consumed the application to T. Otherwise its entire last operand would have been marked c. Keeping Y concrete, take the first weak head binder λw.L of P Y. By the earlier reading P Y reduces to the canonical five-argument prefix and thence to

    λw.H(tᵢ,Eᵢ,H(tᵢ₊₁,M,G(tᵢ₊₁)) w).

Here Eᵢ is the front program at i. By factorization L reaches this body. Also L[c/w] reaches the second stage with just its marked suffix replaced by c, by the later reading lifting only T. This gives a new common source for the two stages with terminal c, after one actual front on the earlier side. We can decode Eᵢ to the literal packet.

Their top lengths are now 1 and j. With a common variable at the end, the earlier stop can never have more top children than the later one. Indeed its entire tail is read as a suffix of the later one, and two readings of that suffix have equal top length since the last variable rules out top backs. Thus each further use of the preceding step decreases the absolute difference of the two top lengths. At equal length the fronts match as in the j = 0 case. We have a fork on the remaining tails. Restore the saved suffix comparisons at their original positions.

For related tails, equal empty endings require no work. A bare variable cannot meet a nonempty tail. If just one side is an empty G, expand it by one back and decode the new packet. For two nonempty tails factor the common source at the first application on its weak head path whose operator has no abstraction reduct. This point is forced on both paths, since both endpoints are such applications. All later work preserves the split. Hence the children are related and so are the remaining tails.

For termination induct on the sum of the two original stage widths, counting all packet positions. Cutting off the suffix precedes measuring the difference of top lengths. The top front alignment is finite as just proved. Tail comparison strips one child per side, supplying a singleton by back expansion if necessary. Thus every recursive child comparison uses either existing proper children or a singleton in place of one. When a singleton is needed, at least one original stage had a child. The child width sum is strictly smaller in every case. This proves the synchronization claim.

## 4. Projection and finite equations

In (2) factor X at the first binder. After §2 we have the two finished readings from that binder body. Use §3. At corresponding positions the two packets, possibly reduced, are related. Factor their common source through its first pair binder. The free head reads both operands separately. Distinct normal tags cannot agree. Continuing through the packet gives the same word shape with corresponding ordinary letters having a comparison (2). For original positions the endpoints on that letter comparison are subterms of the finished payloads, of cost ≤ k−3 by (4). Added positions have literal letters of cost at most 3. Whenever §3 needs to add a position, at least one side had a child already, so k ≥ 6 by the count of starts. Thus all these comparisons cost strictly less than k.

It follows that corresponding packets have equal products. Sum the products over **all** positions. Each child at level i+1 cost one added packet of the common product of the two ends at level i. This holds whether the expansion put the packet at the front or in the child. The same final tree has the same number of such charges at each level. Subtracting them proves (3).

For the finite test impose, for each displayed term, the equation

    q(D(w)) = product(w).                                                 (5)

The left variables are distinct for different literal w. These equations imply equal products across (1). Initially keep all other bits as free variables. Process edges between different spellings in V by increasing finite d, allowing ties. Keep components of the processed graph. A component with a displayed term has no free root. Every other component has one, initially its only vertex. At a merger involving a free component set one free root equal to a chosen variable in the opposite component. This uses up just that free root. The retained equations always have a solution. Each dependent variable has just one defining equation with a monotone right side, so after fixing any remaining free bits iterate from all zeros on the finite cube of dependent bits. This works even with cycles.

Suppose the shortcut in §1 does not exist. We claim the retained equations imply equality within each component. For a merger between two components already having displayed terms, there is a path between two displayed members of price at most the current k with no internal displayed term. Take the nearest such members on the two parts of a simple path across the new edge. Thus their own d is at most k. By (3) and (5) their bits are already equal in every solution, since all strictly cheaper edges have been processed. There is no new equation to add. In the other cases the equation on a free root suffices. No earlier equation is ever removed. This proves the claim, including within ties. If D(1) and D(z) were equal they would be in the same component, contrary to (5). This proves the finite test.

## 5. Two intervening programs

Define a translation by

    x' = x           (λx.M)' = λx.M'           (M N)' = I (M' N').

It reduces to the original. It commutes with substitution, as I is closed. Each β step is simulated under the translation, removing the identity at the relevant application and contracting there. In any translated term m is zero. The body following six consecutive binders cannot have the specified application spine headed by the outermost binder.

Hence whenever A →* U ←* B there is a diagram

    A ←* A' →* U' ←* B' →* B .                                           (6)

For displayed terms the largest cost of the three common targets is 3. Even requiring the intervening programs to have raw S,K,I spellings does not help, by compiling A',B' with forward reduction. This does **not** put the intervening programs in a given finite table.

For a strict example use one link 1 — z at address zero, outside (1), and trivial links elsewhere. A = D(1) and B = D(z) meet at cost 6 by one back on A and one front on B followed by decoding. In (2) no cost below 6 is possible. Neither side could have a child, so by §3 the packets would have related reducts, impossible by their tags. Thus d(A,B) = 6, whereas (6) has price 3. The example tests the projection, without asserting a collapse for (1).

## 6. What remains

The stop makes the support finite but does not supply the no-shortcut hypothesis. In particular each end of a relation in (1) can use the same raw spelling at two positions with unrelated reductions. A proof by signed sums alone must still handle a change between two different sources of the same reduced raw term. The two-source example above rules out just composing the bounds. Ordering links, changing the common-target price to the number of generator occurrences alone, and allowing one arbitrary intermediate per comparison do not justify that composition.

Freeze the unconditional inference from stopping. The next question is whether a proof of collapse using the actual instructions of (1) can be made to **supply its own** two intervening sources as in (6), without first assuming the collapse. For a full positive construction one must also control all idempotents as in [the marking tests](raw-products.md#2-two-finite-tests-at-an-idempotent). The [monoid reduction](finite-joins.md#2-from-finitely-many-idempotents-to-every-count) alone gives no example.
