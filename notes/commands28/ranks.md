# Bounded work below the last unrestricted field

28 December 2026 · [Main argument](finite.md) · [Lean condition](Positive.md) · [Direct check](../../experiments/commands28/ranks.py) · [Review](../../reviews/commands28/finite.md)

**Earlier attempt, superseded.** The following was the proposed ranked construction. [The independent audit](../../reviews/commands28/finite-stage.md) requested further proof for the untyped residuals, substitution and assembly of a Pattern. This route is no longer an assumption. The [direct argument](front.md) and its [Lean proof](Exterior.md) give Exterior for all c,F, without a type erasure or any exact size formula. Keep the tests and attempted proof below for comparison. Their claims about the ranked representation are not required for the theorem.

## 1. What must be preserved

Fix either F, any c and any p. A tight path has at most p ordinary parallel steps interleaved with any number of steps with the strict positive test in [§3](finite.md#3-a-stricter-suffix). Start at

    item c 0 (X(F,u))

in the open context of its one free name a, with u =β t. By a marked item we mean the argument a X at its original site. We need a single finite arrangement of stages and tails, depending on p, such that **every** endpoint of such a path can be further reduced to this arrangement. The old site must now contain a term still reached from X(F,u) by a tight path of budget p. The further reduction to the arrangement is on the unrestricted arm of a comparison. It must leave the term at the marked site alone.

Here is why this is sufficient. In a tight comparison starting at W(F,m) W(F,n) with both tags convertible to t, either the root survives or it is released by one paid step. In the first case [surface finiteness](surface.md#2-a-finite-set-of-actual-tags-at-one-root) applies. In the second, discard earlier work and use the actual right tag after the root was released. Advance freely **in the sense of moving the starting vertex** to F X(F,u), then expose the classifier and the outer abstraction. The parallel rectangle preserves the remaining word. This argument does not assume the decoder's steps satisfy the stricter test. In the coated case the remaining comparison is over Ω applied to the classifier result. All reducts there have permanent root and the same Ω on the left. In either case the path inside the abstraction starts exactly at the item above, with at least one fewer paid step than the original.

Induction on that budget thus reduces the next step to finitely many possible sources for the marked payload. It is important that **both** halves of the lower-budget comparison can have different spellings. That is the quantifier used in Tight and Label.

## 2. A typed exterior with opaque fields

Use the [literal definitions](../../formal/FrontierResearch/Stages.lean) of D, Y, fixF, fixG, auxA and auxB. D is λx h.h (x x h) and Y is D D. In the following auxiliary calculus use three distinct ground types I, P, T for indices, wrapped payloads and tails, respectively. Abbreviate

    ftype = I → P → T → T → T
    gtype = I → T.

A stage has type T → T. In the exterior, every **complete** data argument of type I may be replaced by one constant i, including an index variable used as a value. Replace a wrapped print a (E x) or a (E (d x)) by a constant P₀ of type P. The wrapper containing the original argument is represented by P₁. Thus both i and P₀ have many possible realizations. One must retain the actual terms at those positions in a lift. A data argument may use the surrounding index variables. It never uses the recursion, wrapper or tail parameters. We never replace a variable indiscriminately in the raw term.

With ordinary lambda syntax for the remainder the erased templates are

    A = λf g x u v. f i P₀ (f i u (g i) v)
    B = λf g x.     f i P₀ (g i) (g i)
    f(g) = Yf (λl. A l g)
    G    = Yg (λg. B (f(g)) g)
    S    = f(G) i P₁ (G i).

Yf and Yg are separate occurrences of the same raw Y, at types (δ → δ) → δ for δ=ftype and gtype. In A the original first index is x and the two further ones are s x. In B the first and second are s x, the last x. Replacing the complete expressions by i has no effect on a function position. The open name a is never supplied inside the item.

To verify this representation through **arbitrary** interior work, keep a record of the brackets replaced by i, P₀ and P₁. At I allow any expression in the index variables with no other free variables. At P₀ allow a applied to any expression in the index variables. At P₁ allow a applied to a lifted closed reduct of the original X. All terms here can also have the surrounding bound names at the appropriate lifted depths. Initially this follows by inspection, including the code inside the lambdas of both auxiliary templates. Under a binder for an index the occurrences of its variable as an argument can be bracketed individually. Supplying that variable substitutes an I expression in each bracket, which keeps its permitted form. At a binder of another type the corresponding variable is absent from every bracket. Such substitution therefore just moves, copies or discards the brackets with the surrounding term. Under renaming lift their permitted free names. These statements follow by induction on the exterior, with the three cases above at bracket leaves. In particular supplying an I cannot smuggle an unmarked occurrence of the old argument out of a higher-type redex.

Any β-step wholly inside a bracket leaves the erasure unchanged. In a P bracket the head a cannot contract. Outside the brackets, a reduction has only the ordinary structural β rule and the opening of Y. No bracket can be a function supplied by the exterior, since I and P are ground types in every intermediate exterior. Actual D is closed and normal, so the two D halves cannot vary internally. A free step cannot open Y, by neverD. For any one ordinary parallel step the projected structural contractions and Y openings are selected on the original exterior. This can also be proved directly by induction on the four parallel rules. At a contracted structural application apply the induction to body and argument before the preceding substitution rule. If the root is inside a Y there is just the rule below. At an application which is not contracted act independently on the two subterms. These cases include simultaneous contractions under a binder which is itself being supplied.

For every surviving P₁ copy the change of its old payload in one such step is at most one parallel step with the original flag. Inside the open bracket project under a, then send all unused surrounding names to I (the identity term) to undo weakening of a closed input. The strict test is stable under that substitution. At an exterior substitution every output copy of P₁ has one input copy with its own projected path. Insert idle rounds for untouched copies. We do not have to postulate a unique preceding diagram for the whole item.

## 3. Complete the ranks

Initially give every Y rank p, including copies under the binders of G. An opening of a positive rank has exactly the following result, by supplying D to D.

    Yδ,j+1  →  λh.h (Yδ,j h).

Rank zero is treated as an inert free constant for the completion. Ordinary structural β substitutes the annotated terms. After r paid rounds every remaining Y has rank at least p−r. A paid contraction can decrease the rank of an existing copy by one, and cannot also select its newly created residual. Duplicating the argument of a simultaneous contraction duplicates the annotation after its inner step. These facts give the lower bound by induction on the path. Arbitrarily many strict steps do not change it.

In any residual exterior expand every positive rank to zero before normalizing structural β. This expansion is finite, including for λ bodies, and commutes with substitution. Under full expansion a Y opening gives identical expressions on the two sides. A structural contraction gives ordinary β reductions. Thus expansion of an arbitrary intermediate exterior is a β-reduct of the expanded initial one. The expanded expressions are simply typed with i, P₀, P₁ and the two remaining Y constants of rank zero. Ordinary normalization and confluence apply, or use the explicit normalization in §4 and confluence alone. We get **the same structural normal form** for every residual.

Every step of this completion lifts to a raw step. Open the recorded D D for a chosen positive rank. At an exterior β-redex the function is a literal abstraction and the structural supply acts on the recorded brackets as in §2. Choose no work inside any bracket and never open a remaining rank-zero copy. Therefore each surviving selected payload has its original tight budget, even though no limit is imposed on the number of completion steps. The reasoning also works from a fixed completed stage with r additional ordinary rounds, after reassigning rank r to all its remaining Y occurrences.

## 4. Shape and location of the old argument

Normalize the expansion explicitly. A finished stage has the form

    Yf,0 K i U R

where U is P₀ or P₁. Its tail R is either Yg,0 J i or H R′ with H a finished stage and R′ a tail. This grammar describes only the live tree. K and J are normalized structural functions whose interiors do not contain the selected P₁. The function K has exactly the shape

    λf x u v. f i P₀ (f i u T₀ v)

where T₀ has type T and does not depend on f,u,v. In raw syntax each i and P₀ position retains its current data and T₀ can depend on the index x. The variable f itself stays at the head at both displayed positions. The G continuation J applied to g and the index first creates a stage on the left and a terminal g i on the right.

Here is a direct verification. For a supplied g, put K(g)=λl.A l g and normalize with g left as an input or its already normalized value. β-normalizing the A supplies gives the displayed K with T₀ the normalization of g i. Denote by Fₙ(g,U,R) the result of applying the n-level expansion of Yf to K(g) and then to i,U,R. Omitting i in the notation,

    F₀(g,U,R)     = Yf,0 K(g) i U R
    Fₙ₊₁(g,U,R)   = Fₙ(g, P₀, Fₙ(g,U,g i) R).

Normalize g i when it occurs. For the expansion in G, keep the F rank fixed at p throughout. Its functional argument J is λg x. Fₚ(g,P₀,g i) (g i) after structural normalization with g variable. The zero G-rank application is the terminal Yg,0 J i. Each next G-rank application is a tail consisting of Fₚ at the previous g with P₀ and g i, followed by g i. This follows by one expansion and supplies to B. The F ranks inside the functional argument are copied, not decremented, when the G rank decreases.

These recursions prove the grammar by induction, including for stages nested inside tails. In the initial expression G has no P₁. The F recurrence passes the supplied U **once** and keeps R once. Thus the single P₁ appears in exactly one live stage. Its position depends only on p. Directly, the F tree at rank n contains 2ⁿ+(2ⁿ−1)b nodes besides its external tail if g i has b nodes. The G tree starts with b=0 and iterates b ↦ 2ᵖ+(2ᵖ+1)b exactly p times. The final live tree has 2ᵖ(2ᵖ+1)ᵖ stage nodes. The proof needs only finiteness and the one surviving position. See the [substitution and tree check](../../experiments/commands28/ranks.py).

## 5. The head barrier for any of the stage positions

Use the set R(t,m) of realizations of one fixed finished stage pattern having its indicated P₁ payload at the required tight comparison to t. At each recursive use keep the **same normalized skeleton** at that position, including the recorded K and J shapes. Only the data and payloads may vary. Complete this definition by taking the indicated subtrees of realizations in §3, or allow all brackets with the permitted scopes. At the single selected site allow a closed x satisfying Tight(F,p,x,t). Every surviving P₁ after §3 satisfies that condition by using the projected path with a reflexive right arm.

A term is inert when it cannot reach an abstraction. A tail is tall by n if it has n successive application nodes along its right edge, each with inert operator. A stage is long by n if it is an application whose **last argument** is tall by n. Tall is preserved under all reductions. At its first cell the inert operator forbids root contraction, and induction gives preservation on the rest. The last supply at the stage itself may contract. We must establish persistence through that operation too.

*Growth.* The raw head Y K i U reaches a lambda by the two steps for Y, the supply to K and the two further arguments. Supplying the last argument R then returns a stage of the same head family with tail

    ((Y K i′ U) T₀′) R.

Only index substitutions are suppressed. Every expression (Y K i′ U) T₀′ is inert. Its deterministic weak-head path performs another complete front whenever it consumes its last argument. At a proper prefix of such a block the whole expression is still an application. Induction on any finite path length and weak-head factorization exclude a reduct to a lambda. This is precisely Loops.full and Loops.inert. Hence each front pushes a permanent application in the last argument. After n fronts, every later weak-head prefix retains at least n of these cells, including if it stops at a pending binder before consuming the current last argument. Factoring an arbitrary further reduction leaves only internal reductions after that prefix. Preservation of tall therefore proves Growth, including persistence for **every** reduct. See Loops.kept, persistent and growth.

*Ceiling.* For each r there is an N such that any r-round ordinary advance from a member of R has some further reduct which is not long by N. Assign rank r to the remaining Ys at this fixed stage position and complete as in §3. The final exterior is independent of every opaque choice. It is still a stage with finite tail. For clarity, an already normalized F head retains the displayed K shape when its internal ranks are expanded again. Only the tail T₀ inside K may expand structurally. Each further F rank adds one direct child to the top tail by the F recurrence. For a terminal G, each further G rank adds one direct cell, since the template still ends in g i with a single stage on its left. Expansions within that stage do not change this right edge. Thus from an initial direct tail length w the completed length is w+2r. The weaker existence of a bound would suffice. The raw last terminal is Y J i. Its operator Y J reaches a lambda by unfolding and supplying the function parameter of J. Consequently the terminal cannot count as a permanent cell, whatever the raw index contains. Take N=w+2r+1. The [additional check](../../experiments/commands28/rerank2.py) tests this at nested positions too.

*Only finitely many stops.* Fix any source M, with no bound on its own reductions. If it has a hit on R choose one in r ordinary rounds, M ⇒ʳ s. Take the ceiling N for those r rounds. From s follow a weak-head path to a term whose every reduct is long by N. Lift that path back through the r rounds, obtaining M →head* V ⇒ʳ s⁺ with that same persistence at s⁺. One round lifts by [weak-head split and postponement](../../formal/FrontierResearch/WeakHead.lean#L262-L282). Iterate backwards through the rounds.

If V could reach another member s′ of R, the [parallel rectangle](../../formal/FrontierResearch/Directed/Budget.lean#L45-L56) would give an r-round advance of s′ which is also a reduct of s⁺. The ceiling at s′ allows further reduction to a term which is not long by N, contradicting persistence at s⁺. Every hit from M must therefore factor at a stop **strictly before** V on the deterministic path. These are finitely many, with no effective stopping oracle asserted. The proof only needs the ceiling after a possible continuation, as expressed in Barrier.Ceiling and cutoff. No bound on unrelated paths from M is used.

## 6. Extracting a payload ancestor

Each stage has the form l U R. At a fixed stop, a reduction below the head to that form supplies fixed source arguments for U and R separately. The application clauses of WeakHead.Below give these. If the mark is in U continue to the wrapper. Otherwise continue down the tail.

For a hit on a tail H R′, its operator H is inert. From any fixed term reaching an application with inert operator, the two children at the first permanent application supply fixed sources for **all** such hits. Indeed, factor one hit by weak head. At its stop the operator is already inert, since it reduces to an inert term and confluence would contradict a lambda reduct. Choose the first such stop. Any earlier factorization would force an earlier inert operator by the same reasoning. All later reductions stay in the two children. This proves firstPermanent and singlePermanent. Follow the selected stage on the left or the remaining tail on the right. The branch and all later choices are in a fixed finite tree. These applications of the barrier to child stages use their own fixed skeleton and their own arbitrary source.

At the selected wrapper a x use the same permanent-application argument with operator a. Close that name by the identity. The resulting single closed source reduces to x, since x is closed. A tight comparison with x is also a tight comparison with this source. By the induction of §1, this gives only finitely many β-tag classes. No other wrapper needs to meet a prescribed payload.

Formally assemble the fixed path using Pattern.payload at this wrapper and Pattern.empty at an unused branch. Reading through a cell uses Pattern.cell and reading a stage uses Pattern.front with the two properties from §5. Section 3 gives Complete for its root. This is Exterior. The formal theorem Pattern.finite propagates the finite support to the top. The initial lambda uses the unique first weak-head lambda, and the optional Ω cover uses firstPermanent. Thus Barrier.bottom obtains Bottom for either head. This was the proposed way to obtain the previously missing hypothesis of [the finiteness argument](finite.md#5-from-a-bounded-suffix-to-the-whole-result).
