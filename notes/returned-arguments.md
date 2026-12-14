# Tracing an argument through repeated returns

14 December 2026 · [A132](../research/approaches/A132.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/138#issuecomment-7706270964) · [Checks](../reviews/A132.md)

## 1. Results

All classes are closed β-classes. Reductions may go under binders, and inputs need not have normal forms.

* A fresh-variable test proves **countably infinitely many fixed classes** for a family including operators that repeatedly consume and return their last argument. It does not need to see an application in the Berarducci tree.
* The [A131](hidden-demand.md#1-results) path tests extend to these returns with the restrictions in §3, and to **either hidden slot** in a raw two-slot application. At a jump the outer label of the chosen argument can change. Proper interior labels must be retained.
* At a proposed [A118](finite-interpolation.md#1-result) representative, the minimum size of a common reduct of two distinct tagged states equals **32 plus the sum** of the corresponding minima for the two readers. This identity is exact for arbitrary nonnormal arguments. It also applies to a finite family, and there is an obstruction to recovering the recursive input at one common position in the reader outputs.
* The latter tests apply even under **finite coverage** with no ordinary representative. They must hold for arbitrarily chosen finite lists after selecting a suitable map. See §§5–6 for the quantifiers.

The direct infinite count, the two endpoint comparisons, and the size identity for two tags are checked in Lean. The labelled extension, finite test construction and the argument about competing positions are ordinary proofs. The [unrestricted problem](../research/problem.md) remains open.

## 2. The last argument may be consumed

Say P returns its last argument if for fresh x

    every reduct of P x is Q x with x absent from Q.                     (1)

The requirement includes intermediate steps. A reduction back to P x, by itself, would not suffice. If P satisfies (1), then so does every reduct of P. Further, whenever P reduces to λx.M, the body M is itself Q x with Q satisfying (1). Indeed apply the exposed binder to a fresh variable. Each such Q x is a reduct of the initial P x up to renaming.

Now replace x by an arbitrary N. An internal reduction can change P or N separately. A step consuming N gives Q N, with no change to N. Thus every reduct of P N is Q N′ for some Q satisfying (1) and N →* N′. In a weak-head computation N′ remains literally N. [Last.red and path](../formal/FrontierResearch/ReturnedArguments/Last.lean) include parallel contraction inside the body before the root substitution. In particular P reflects β-equality of arguments. For two projected histories as in A131, [Last.meet](../formal/FrontierResearch/ReturnedArguments/Last.lean) gives the very same argument at both endpoints.

### Separating actual fixed points

Here is a direct proof for any closed F with F X =β P X for every closed X. It uses no finite-count premise. More generally take an open expression b(x) with F X =β b(X), and use

    eᵢ = λt.t(t(…t))    with i+1 occurrences of t,
    D = λr p.b(r r p),          Yᵢ = D D eᵢ.

There are two head contractions to b(Yᵢ). Thus every Yᵢ is fixed. By [weak-head factorization](../formal/FrontierResearch/ReturnedArguments/Read.lean), every reduct of Yᵢ either ends in the literal argument eᵢ or is a reduct of b(Yᵢ). Before either contraction, internal reductions leave the last argument untouched since it is normal. The two alternatives need not be exclusive.

Read the rightmost leaf by following the final argument while the current term is an application, stopping at a variable or binder. If b(X) = P X literally and (1) holds, every reduct of b(Yᵢ) has a reduct of Yᵢ as its last argument. This is strictly smaller in nodes. Induction on size therefore gives eᵢ as the rightmost leaf of **every** reduct of Yᵢ. Confluence and literal distinction of the eᵢ separate all the classes. See [End.left](../formal/FrontierResearch/ReturnedArguments/End.lean).

It suffices, even just on the displayed states, that each reduct R of b(Yᵢ) give some smaller reduct of Yᵢ with the same rightmost leaf. No fixed depth is required. This condition composes by transitivity. It differs from the [stable position test](../research/claims/C009.md) because a binder may consume the argument and put it back. It also removes the initial binder requirement of the [smaller reduct test](../research/claims/C019.md) for this particular measurement.

### Controls

Put J = λu x.u u x and P = J J. Then P N → (λx.P x) N → P N. The loop also satisfies (1) for arbitrary reductions. All its operator states are obtained by iterating M ↦ λx.M x with x fresh, starting at P. In a parallel reduction of such a state applied to the fresh variable, one outer layer may be removed, or an internal state advanced, while the same variable is still last. [Cycle.returns](../formal/FrontierResearch/ReturnedArguments/Cycle.lean) proves closure under all such reductions. [End.cyclic](../formal/FrontierResearch/ReturnedArguments/End.lean) gives the infinite count. The count for P was also known by [C017](../research/claims/C017.md). A131 could not enter this argument at all.

In contrast (λx.I) N may erase N outright. Even the requirement that a variable stay last with an arbitrary left term would allow (λx.x x) N to use N as the operator. With N = λy.I that computation erases its argument. Absence of the variable from the left term in (1) rules this out.

### A more general reading test

A different predicate Pᵢ on syntax may be used for each i. Require it at every application with last argument eᵢ. At any reduct R of b(Yᵢ) either it holds or there is a smaller reduct S of Yᵢ with Pᵢ(S) ⇒ Pᵢ(R). This just exposes the size induction, so the useful step in an application is to supply an independent rule for passing to S.

If F has finite fixed count, every finite list of such predicates holds **on all reducts of a single common term**. Indeed D D t is fixed for every closed t, so all those values coincide by the finite range theorem. Confluence gives a joint reduct for the finite list and size induction applies on every continuation. See [Read.together](../formal/FrontierResearch/ReturnedArguments/Read.lean). A uniform bound k on the number of predicates one term can satisfy would contradict the test on k+1 distinct indices. A bound depending on the size of that term need not work.

## 3. Two more moves for the path test

Write

    B(t) = λz.z t,     W = λu a b.B(u u b a),     T(a,b) = W W a b.

The following are additional permitted moves in the ordinary [A131 theorem](hidden-demand.md#1-results). They are taken only at the **whole current term**, with no exterior arguments.

1. At P N with P syntactically free of the terminal z and satisfying (1), enter N. Other free variables in P may remain free.
2. At the literal T(a,b), enter either a or b. This needs no hypothesis on the two entries, which may even coincide.

The chosen child starts a new segment alone. The quantitative conclusion uses the probe with the padding modification below. In particular no path to a bare z is possible at sufficiently large depth under finite count.

### Exposing the intended syntax

In the A130 probe, change just the translation of F inside D(t) = t F°(t). Insert t before an abstraction **only when it is the immediate operator of a redex**. Do this recursively throughout the original syntax. The translated term is still normal for t a variable, since every original redex is blocked. The outer t prevents a new redex in D(t) applied to the guard. Filling with I recovers F modulo β. All other parts of the probe, including the translation of the prescribed argument, are unchanged. The normal halves, generation dates, transfer and finite layer replacement in A130–A131 use just these facts about D(t).

On completing a block, immediately remove the outer I on the active head. This extra step projects to no raw step and cannot score. At the remaining inserted applications the wrapper I (λx.M) is always the operator of an application until the wrapper contracts or the whole occurrence is erased. Indeed its parent application cannot be contracted while it has that operator. Substitutions outside the pair keep or copy both nodes together. This invariant persists under arbitrary reduction away from the special calls. Erasing the wrappers commutes with substitution. A wrapper step projects to zero steps and any other step to an ordinary step. In particular a subterm projecting to a normal form cannot contain a whole padded redex. A possible wrapper on its own root with its parent outside is dealt with separately.

As in [A131 §2](hidden-demand.md#2-passing-an-argument-to-the-next-segment), first expose the required exterior applications on the tagged side, expanding complete calls as necessary. A z-free operator P contains no remaining calls since the raw projection of each such call contains z. If its root is wrapped clear that wrapper on the head. For the internally padded operator, test against fresh x. Every reduct erases to Q x as in (1). In the padded term the outer application still exists and the argument must literally be x. A wrapper cannot enclose an expression erasing to a variable, and erasure drops no free variables. Thus the actual operator still satisfies (1). [Last.meet](../formal/FrontierResearch/ReturnedArguments/Last.lean) now supplies the common child.

For the second move the normal W's contain neither suspended calls nor any padded redex. A possible wrapper on the left W can be removed on the head. The right W is an argument so cannot bear one. Thus the term is a raw T with the two actual entries.

### Recovering positions and labels

Use [Slots.Shape](../formal/FrontierResearch/Slots.lean). Each reduct of T(a,b) records the two current payloads, reducts of a,b. They remain exactly the same through a weak-head step by [Slots.head](../formal/FrontierResearch/ReturnedArguments/Slots.lean). Thus the two maintained reductions project to the same pair of payloads by [Slots.meet](../formal/FrontierResearch/ReturnedArguments/Slots.lean), even at different endpoint lengths.

For labels we need actual positions. In the four shape cases the exterior argument counts are respectively 3, 2, 1, 0. In the first two cases use the last two arguments. In the one-argument case the last argument is the second payload and the first is read from the second position inside the pending body, undoing the shift. Under a displayed B interchange the positions and recurse. This gives unique positions independently of equality between payloads. Each completed substitution for a slot moves its argument exactly once. A step inside the designated payload acts on that payload alone. The other steps transform the surrounding shape or move the payload as a unit, possibly changing **its root label**. These assertions follow also by tracing the four clauses of [Shape.move](../formal/FrontierResearch/Slots.lean) on a single contraction. For (1) a root substitution inserts the payload once at the last variable, again possibly changing its root label.

Thus the extra weak-head steps between the two projected endpoints may change the common payload's root label. The proper interior labels are identical. This distinction is harmless only because we resume on a standalone term. Changing the root label cannot change a contracted abstraction name. At a root contraction the old application label goes to the new result root. At a proper contraction it remains at the root. A root abstraction is never applied while standalone. Entering a child discards the root. Neither a tested component at a head step nor its proper labels sees that change. We can therefore compare extracted terms modulo the root label. The restricted maintained paths have the same contraction names and proper endpoint labels as before. Keep all inherited label substitutions on proper nodes. Equivalently reset the irrelevant standalone roots to fresh common letters of date zero. No loss is added to c. Starting the child with an extra argument would invalidate this justification.

This proves the two moves. In particular for F x = T(x,x), iterate the literal abstraction, take one head step and enter a slot at each level. This recovers z with no pending arguments at every depth. Neither child is reached just by following the usual tree of binders and variables. The direct argument of §2 already suffices for the first move applied to F = P.

## 4. The cost of two readers

Fix closed U,V. Use §2 with

    b(x) = B(T(U x,V x)),        Y(t) = D D t,        Yᵢ = Y(eᵢ).

For a finite nonempty list of β-equal terms let μ be the least number of syntax nodes of an actual common reduct. Each variable, application and abstraction costs one. Confluence gives existence. For a finite set S with **at least two distinct indices**, if the states Yᵢ for i in S are β-equal then

    μ(Yᵢ : i ∈ S) = 32 + μ(U Yᵢ : i ∈ S) + μ(V Yᵢ : i ∈ S).              (2)

This uses actual readers on the given syntax. There is no charge for finding a reduction or choosing the indices.

Indeed, any joint endpoint must be reached through the two initial steps of §2 on every side, in the sense that it is a reduct of each b(Yᵢ). Two pending states could not have the same final normal argument. A pending and an exposed state would give an application and a binder at the same root. This explains the lower bound on the number of indices.

The outer B in b contributes exactly three nodes and persists. For T(a,b), W has 13 nodes, giving overhead 29. Every reduct with current entries a′,b′ has size at least 29 + |a′| + |b′|. This follows by induction on the slot shape. A displayed B adds three and interchanges the entries. At two pending binders, the inside shape carries the two variables and both actual arguments are present outside. At one pending binder it carries a variable and the shifted first entry, with the second outside. Shifting does not change node counts. Entry uniqueness therefore gives the lower bound in (2). For equality take independent minimizing joint reducts inside the two **raw** slots after the initial steps, before any W contraction. See [Mass](../formal/FrontierResearch/ReturnedArguments/Mass.lean) and [Split.exactCost](../formal/FrontierResearch/ReturnedArguments/Split.lean) for pairs.

Any finite fixed count for a closed function acting by b forces the equality premise for **all** tags by §2. [Split.reversed](../formal/FrontierResearch/ReturnedArguments/Split.lean) takes an explicit finite cover of the fixed classes and the action on every closed input. In particular, even just proving a lower bound on the **sum** of the two reader costs exceeding the state cost minus 32 for two indices would exclude a finite count for that presentation. One need not recover the full input cost from either coordinate separately.

## 5. Comparing histories at an anchor

Suppose U and V each distinguish two slots. For a nonempty finite list of indices suppose the Yᵢ all represent one and the same symmetric datum S₀ = T(c,c), and U S₀ =β V S₀ =β c. The following proof does not require the behavior of the readers on any other input except for the indicated nonconstancy.

Look at **mixed** joint endpoints R. For each i choose either U Yᵢ or V Yᵢ independently and reduce it to R. Such endpoints exist. On each side track the input Yᵢ. At every endpoint at least one marked position survives, and each such position is of one of the following kinds.

* A pending reduct of Yᵢ ending with the literal argument eᵢ.
* A shape with a reduct of U Yᵢ and a reduct of V Yᵢ as its entries, in either order.

For the first assertion keep the whole input marked until it crosses an application boundary or is copied or erased by an exterior step. Inside it use the alternatives of §2. Exposure gives B(T(U Yᵢ,V Yᵢ)) up to reduction, which is a shape with the entries reversed. A pending application cannot cross as a binder. An exposed marked binder has the form B(t). On applying it, pass the mark to t and switch order. [A062 §3](open-labels.md#3-two-histories) gives the replay argument for the slot part. In detail, replace a pending mark by an arbitrary T(a,b) and replace exposed marks with that same slot or its reverse according to the number of crossings. Internal steps need no change in that replacement. At a crossing use T(a,b) P =β P T(b,a). Ordinary steps commute with the marking by substitution. If all marks vanished, the starting reader would take every slot to the same value. This contradicts the hypothesis. The same reasoning on the reader applied directly to T(c,c) shows c has no normal form, since each surviving slot shape contains W W. In particular the entries of the exposed marks have no normal form.

**No common marked position.** Suppose the list contains at least two different indices. Take a smallest mixed R over both the choices of reader and all reductions. There is no position in R which can be marked for every index, even allowing different histories to that R. Two pending marks at one position would identify their tags. A pending mark cannot coincide with an exposed one. In the application cases of a shape the last argument is a reader value, which has no normal form. In the binder case the outer constructors disagree. If all marks at the position are exposed, the first recovered entry is literally the same in every marking. It is a strictly smaller mixed endpoint, a contradiction. This argument works below binders as well, since the payloads are closed and undoing a shift preserves size.

**All tags occur.** For each i every reduct of either reader at Yᵢ contains a literal eᵢ as a right argument. Use size induction. A pending mark suffices. An exposed mark gives two disjoint smaller reader reducts to which induction applies. The eᵢ have no proper abstraction subterms. In particular the different tags in any one mixed endpoint occur disjointly. From (2) we get

    μ(Yᵢ : i ∈ S) ≥ 32 + 2 ∑ᵢ∈S |eᵢ|                for |S| ≥ 2.        (3)

For a singleton, take a minimum reduct of U Yᵢ. No exposed mark is possible since it would contain a strictly smaller reduct of U Yᵢ. Hence there is a pending mark, a reduct of Yᵢ. Both individual reader minima are thus at least the state minimum, by the same reasoning for V. Formula (2) would be false for a singleton under these hypotheses.

## 6. Applying the tests before an ordinary representative exists

Use an exact [C016](../research/claims/C016.md) classifier at n = 1, with data D and anchors A = Z(I,I), B₀ = Z(I,δ). They are inequivalent by the specified partition and slot recovery. In particular, no argument identifying the anchors is allowed. Recall the [A118 tests](finite-interpolation.md#1-result). Passing at w asks for Q w in D and Q (P w) =β P w, for P the parametrization of D. A return is a map into D fixing D pointwise.

For an ordinary return Q, [C016](../research/claims/C016.md) gives Q x =β T(U x,V x) openly, and L after Q acts by b of §4. Its only fixed classes are A and B₀, including among all nonnormal inputs. Both readers recover the corresponding common entry of each anchor. Thus they are nonconstant on slots. All the Y(t) have the same anchor by finite range. These statements are conditional on the return. By [A118 recovery](finite-interpolation.md#recovering-an-ordinary-operator), one representative of the stated kind would supply one.

Here is the stronger finite assertion. Given an external list of k tests and m specified tags, coverage at **k + 2m + 5** positions suffices to get one Q passing the external list with the above open split, fixing both anchors, for which the m states agree at one of them. In fact each tag can be computed from the written Q and its chosen split. Require termination on candidates passing the preceding tests. Even an untested tag cannot give the opposite anchor. There is no claim about a third value outside the two anchors at untested tags.

* Use three positions to pass at Ω and at raw names of the two anchors. In particular Q Ω is a slot. By C016 this gives the open split. Find a specific split by positive search, using a fixed tie rule. Fixing the anchors gives the two reader values there by slot recovery.
* Prepare a single closed waiting tag w. For every closed h, if h w is one anchor then no h t is the other. In the [waiting construction](equivariant-numberings.md#1-setting) search all written h,t and finite β proofs of opposite answers to h w and h t. On a success return t. That success would make the answers equal by congruence, impossible. This w depends only on the anchors.
* For each specified tag t and also for w require Q Y(t) ∈ D and require Q to fix L(Q Y(t)). These require at most two further positions each by [A118 §2](finite-interpolation.md#2-asking-about-the-map-itself). First ask to pass at the computed state. Then find a raw name for its reversed answer, which is in D by reversal, and ask to pass there. A single map meets all the requests. The waiting argument for adaptive requests works on exactly the written maps which passed the previous requests.
* Since Y(t) =β L(Q Y(t)), it lies in D and Q fixes it. Thus L fixes it, forcing an anchor by exactness. Apply the property of w to h = D D from §2, using here the recursive half D for this **same** chosen map. The m answers must all agree with Y(w).

Consequently (2), (3) and the position obstruction apply for any finite set of at least two distinct eᵢ tested together this way. They do not require finiteness of the actual fixed count of L after this Q.

### What one fixed label must contain

If all finite tests can be met, **one of the two anchor labels c** has the following property. For every finite set of closed terms t, some reduct of c has the property that every further reduct contains, for each t, a closed application β-equal to T(c,c) whose last argument is a reduct of t.

To prove this, use the finite assertion on longer and longer initial segments of an enumeration of all closed syntax. Choose the anchor occurring for unbounded segment lengths. On any chosen segment consider U Y(t) for each t. The retention proof in §5 still works with an arbitrary tag t, including a nonnormal one. A pending endpoint now ends with a reduct of t by weak-head factorization. It is a reduct of Y(t), hence has the class of the anchor. In the other case use induction inside the smaller reader reducts of the exposed shape. For this assertion one does not need to distinguish the two mark types by a normal tag. Thus every reduct of U Y(t) has such a closed pending subterm. Join the finite list of these expressions with c by confluence. All further reducts satisfy every requirement on this segment. The argument is about the fixed actual label c, although the selected readers can change with the segment.

Arbitrarily many disjoint occurrences for each t can also be required. Take a reduct R of c satisfying the preceding assertion on a desired list. Use as a new single tag λs.s R … R with as many copies as required. The property at the same c supplies a pending occurrence containing a reduct of that tag. Its binder and variable head keep those copies disjoint, each a reduct of R. This argument avoids assuming that a chosen marked position could never be erased by a later exterior step.

The conclusion is stronger than generating a term in some reduct in that it requires a prescribed surrounding class and all further reducts. Size growth alone is no contradiction. [A048](duplication-groups.md#result) already warns that permanent occurrence of many recursion terms can coexist with other fixed classes. Can one fixed label satisfy this property while **both readers** at arbitrarily long finite tests keep the two anchors distinct? This is still open.
