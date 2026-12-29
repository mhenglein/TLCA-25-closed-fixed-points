# One fixed value lifts once or infinitely often

28 December 2026 · [plan](plan.md) · [Lean proof](Power.md) · [question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8145384179)

## Statement

All terms, including commands and solutions, are finite closed untyped terms. Equality means β-conversion only. Write ⟨x,y⟩ for λs.s x y and L,R for the two projections. Let S(H) be the set of all closed fixed classes of H. A predicate on closed terms is saturated if replacing a term by any β-equivalent one preserves it.

There is a single closed marker k with the following property. Take any saturated predicate P with a search for positive finite certificates, and any closed binary G. There is a closed binary Q, all of whose rows are injective. For a command u and an old value z put

    D(u,z) = { x | Q u x = x and L x = z }.

Every fixed class of Q u projects to one of G u. For **each** z in S(G u),

* if P(⟨u,z⟩), then D(u,z) consists exactly of ⟨z,k⟩,
* otherwise D(u,z) is countably infinite.

There are no unaccounted solutions outside these fibres. For all u,v,x,y we also have

    Q u x = Q v y   iff    x = y and
      (u = v or (Q u x = x and Q v y = y and P(⟨u,L x⟩) and P(⟨v,L y⟩))).

The two calls can share a value at different commands only at a common fixed value with both tests positive. Every such common value is shared. These assertions are [checked in Lean](Power.md) for the repository's [Search](../../formal/FrontierResearch/Histories.lean) predicate on syntax. Ordinary computably enumerable predicates can use the same proof with [C021](../../research/claims/C021.md) to realize their comparison. The conversion of general computable enumerators into Search objects is not needed for the finite applications here.

In particular, at one specified command a single missed old fixed value forces an infinite total, irrespective of how many other values are accepted. If every fixed value is accepted, the total is preserved. This gives no new finite count from a row with one or infinitely many fixed classes.

## The reduction to a comparison

Use the equation lemma of [JointImages.Main](../../formal/FrontierResearch/JointImages/Main.lean). Choose closed a,b with

    a t = b t  iff  P(t).

For example, add a dummy tag to make a one-block predicate inhabited. Choose two distinct closed normal tags e₀ and e₁. Count a term X as a member if L X = e₀ or P(R X). Connect each member by a C021 list to the fixed dummy ⟨e₀,I⟩. The classifier applied to ⟨e₁,t⟩ agrees with its value at the dummy precisely for P(t), as the arguments cannot coincide by projection. This works even for an empty P. No computation returning a Boolean was assumed.

Use the [fixed one-block test](../../formal/FrontierResearch/JointImages/Test.lean) with

    t(u) = ⟨u, ⟨λr.a⟨u,r⟩, λr.b⟨u,r⟩⟩⟩,
    packet(t,h,x) = ⟨t, ⟨h,x⟩⟩.

For any w use t = L w, h = L(R w), x = R(R w). Accept w precisely when

    h x = x,                L(R t) (L x) = R(R t) (L x).

This is a fixed search for two conversion proofs using only projections and application. It contains the dummy w₀ = packet(⟨e₀,⟨I,I⟩⟩,I,I). Form a single literal C021 list C collapsing all accepted terms into one class and making no other identifications. Concretely, enumerate candidate pairs of a closed text and a finite certificate. On success put that text at the left of the link. On failure put w₀. Every right endpoint denotes the same accepted entry, for example use the level-zero address for each partner. [Block.menu](../../formal/FrontierResearch/JointImages/Block.lean) supplies the required literal data with every accepted term represented, both ends accepted, and every partner convertible to entry zero. The least-equivalence calculation of C021 then gives

    C w = C w′    iff    w = w′ or both are accepted.

Set k = C w₀. This choice precedes P and G. At our packet t(u), acceptance of packet(t(u),h,x) means exactly h x = x and P(⟨u,L x⟩). Keeping u in the first component is essential. Even when two tests give identical answers, their tags still determine the commands.

## The lift

For fixed u define Q u by ordinary self-application to satisfy

    H x = ⟨G u (L x), C(packet(t(u),H,x))⟩,          H = Q u.

Explicitly use point(λh x.⟨G u (L x), C(packet(t(u),h,x))⟩) and abstract u. Here point(B) is (λs.B(s s))(λs.B(s s)). The implementation in [Injective](../../formal/FrontierResearch/Injective.lean) uses the same fixed point with a partially applied packet constructor. The classifier and the search in its construction are already fixed. There is no recursion on syntax indices involving H. No equation about H has to hold to define t or C.

1. If x is fixed, projecting its display gives G u (L x) = L x. Conversely let G u z = z. Take a fixed point w of the map w ↦ C(packet(t(u),H,⟨z,w⟩)). Now x = ⟨z,w⟩ satisfies H x = x and L x = z. This uses the whole equation on w and requires no knowledge of the test. In Lean this is the length-one case of the C010 existence argument, which holds for any classifier.
2. If P(⟨u,z⟩), every such x gives an accepted packet. Its second component is k, and the full fixedness equation gives x = ⟨z,k⟩. Step 1 supplies at least one x. Thus the literal pair ⟨z,k⟩ is fixed by congruence. Merely writing the pair into the classifier without step 1 would risk assuming the very fixedness being proved.
3. Suppose P(⟨u,z⟩) fails. Then **for every closed w** the packet packet(t(u),H,⟨z,w⟩) fails acceptance. This applies even to terms that do not solve the second component equation. Write J for the literal output abstraction of C and form the one-hole template

       M(w) = J(packet(t(u),H,⟨z,w⟩)).

   Any common reduct R of M(w) and M(w′) for different input texts contains a strictly smaller join of w and w′ in the node measure. Indeed the C021 chain between the two literal packets has a first edge departing from the first packet. That packet is an abstraction, unlike the program applications, so departing requires a comparison. It cannot meet an endpoint program since every program is accepted and acceptance is saturated. It must meet the other literal packet at a smaller reduct. Extract the right component three times, each time at a strictly smaller common reduct. This compares the original second components. No new proof assembled by transitivity needs to preserve size.

   Apply [Shorten](../../formal/FrontierResearch/Shorten.lean) to the literal template. Its tagged self-applications provide a sequence of mutually inequivalent wᵢ with M(wᵢ) = wᵢ. Thus ⟨z,wᵢ⟩ are distinct fixed points in D(u,z). Countability of finite syntax gives the upper bound.
4. Suppose Q u x = Q v y. From equality of the second components either the original packets are equal or both are accepted. In the first case project the tags and payloads to get u = v and x = y. In the second, both calls are fixed with the required positive tests, so equality of their outputs gives x = y. Conversely congruence suffices when u = v, and otherwise equality holds because both calls return the same argument. In particular every row is injective.

## Two consequences

For any searchable saturated set E of commands, take P(w) to mean E(L w). On E the entire fixed set of each G u is reproduced by z ↦ ⟨z,k⟩. Outside E each G u has a fixed point by self-application, so each Q u has infinitely many. Membership of E need not be decidable. Taking G constant at an operator F with a given finite count n realizes exactly that count on E and infinity elsewhere. The case n = 1 is unconditional.

The [two-command equivalence](two.md) uses this construction with just two coded commands. It explains why such a sharp joint law is possible even though it initially looks much stronger than the original row criterion. The construction above preserves every old class. Without a starting operator with multiple but finitely many fixed classes it cannot provide one.

## Comparison with previous lifts

[C010](../../research/claims/C010.md) gives an injective replacement preserving the fixed set. [Two coordinates](../two-coordinate.md) studies moving controls and cyclic counts, including the case with a common underlying operator and no missed values. [Joint images](../joint-images.md) controls intersections of two fixed sets while keeping the individual rows infinite. Here the old operator itself may vary with the command. The condition on both the command and its old fixed value controls the number of lifts of each value in a single row. The new comparison across rows is what lets us apply this to C027. No argument about the number of simultaneous solutions to two different equations is needed.
