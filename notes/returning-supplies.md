# How many calls must reach the same result?

17 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7807708243) · [First test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7807844692) · [Return paths](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7808046562) · [Review](../reviews/returning-supplies.md)

Suppose a closed untyped λ-term F has finitely many closed fixed points modulo β. In any context run the unrolling F(F(…)). Track how a contraction supplies values to later contractions. Also follow the pending stack at its **variable lookups**. This gives a graph in which one can climb only a bounded number of recursive levels, even over arbitrarily long paths through successive observations. The stack in fact gives a second way to compute the same reachability.

What if a path runs **down** from deep recursion to a particular earlier level? A return across n levels forces exponentially many incomparable starting points reaching **that very same end event**, with isomorphic graphs of future uses. In particular if just one step supplies a binder from n levels deeper, that same binder needs exponentially many direct suppliers. In successful segments the width of the graph alone bounds the largest level logarithmically. Failure gives a closed injection of all closed β-classes into the actual fixed set.

These are ordinary proofs in pure λβ. The comparisons apply even to computations that never produce a result. We do not know a bound on the width in general. Even bounding the depth of all observable computation would still leave the case of invisible β-distinctions. [TLCA 25](../research/problem.md) is open.

## 1. A graph on the ordinary computation

Use the [call-by-name machine](continuing-query.md#1-what-is-being-compared). At level j ≥ 0 put the application and F of

    Uⱼ = F Uⱼ₊₁.

Start with U₀ in a finite context at level −1, possibly in several places. This is a prescription for allocating ordinary finite syntax on demand. Each visit pushes an operand and enters the operator, pops an operand at a binder, follows a bound variable to its closure, or displays a bare binder or a rigid variable with its pending arguments. Call the first three kinds push, pop and lookup. A segment starts with the empty stack. Follow any path with descents into the body of a displayed binder with fresh variable, any argument of a rigid head, or the saved operand of a permanent push on an infinite segment. At a descent start a new segment with the saved environment. Height is stack length before the visit. Level is that of the visited node, unchanged on copying.

Use pops as vertices. Attach to each pop e its paired push, and **all lookups** of the binding allocated at e, even in later segments. Distinguish repeated uses of one syntactic binder by the actual pop. Use these edges out of e.

* **Supplies.** In the calculation with environments inlined, on contracting at e mark the result root with one token and the roots of inserted copies of the operand with another. At each contraction take unions with the marks on the old application root for the result, and on each replaced variable for its replacement. Preserve marks on surviving nodes, discarding those on the consumed binder. Put an edge of each applicable kind from e to any later pop whose binder carries that token. Both kinds can hold, as at an identity returning an abstraction.
* **Pending frames.** At e and at each attached visit take every frame on the pending stack. Include an edge to the pop of that frame if it is consumed, omitting e itself. Keep which visit and stack position gave the edge. A frame below the one consumed at e, or pending at its paired push, can only pop later than e. Its lookups are later too. Thus every edge goes strictly forward.

The **cone** of e consists of e and all vertices reachable by finite paths, with the edges just given and the attached visits. Keep total visit order, kinds, heights and segment numbers. In particular one sees which stack positions have no pop. Use only the chosen path, even if other descents are possible. For the vertex records one may also keep the binder and ordered operand stack modulo β after reading unfinished unrollings at a fixed class S specified in §3. Keep fresh variables free. Cone comparison does not require matching levels or elapsed times.

## 2. The bounds

Under the finite count hypothesis take one integer c ≥ 1 depending only on F. The same c works for every context, path and segment.

1. From a pop at level l one can reach only pops of level ≤ l+c. More generally if any pop or attached visit is exterior at a cut p, meaning its level is < p, then **all** pops and attached visits in its cone have level < p+c.
2. Suppose a pop e at level n reaches a pop b at level l < n. Put p = l+1 and k = ⌊(n−p)/c⌋. In the segment of e there are at least **2ᵏ starts at or before e and 2ᵏ at or after e**, all with isomorphic cones to that of e, taking b to itself. Distinct starts in this union are incomparable under reachability. In particular every path of specified edge types from e to b occurs from each such start to b. For a single result edge, or a single insertion edge, the bound holds on the direct incoming edges of that kind.
3. In a finite segment take any pop of level n ≥ 0. The same two bounds apply with k = ⌊n/c⌋ and without specifying b. Thus if the segment has width w, the maximum size of a set of incomparable pops, every such n is less than c(1+log₂ w). The [visit bound](continuing-query.md#2-the-two-lists-of-calls) then bounds every visited level by adding c, including segments with no pop if one replaces w by max(1,w).

For the last sentence, a high visit has a pop at a level within c below it by cutting at n−c for that visit. The graph inequalities without β records refer only to the ordinary trace. Failure for every c of **any** of these conditions implies the injection by §3. A single collision suffices for all three bounds, including the version with β records at the class of that collision.

## 3. Matching a whole cone

Use the [gates and projections](continuing-query.md#3-marking-all-the-visits) with empty extra tuple. For an arbitrary closed label a let

    K = λa t.t,        G(M) = g a M,
    [x] = G(x),        [λx.M] = G(λx.[M]),        [M N] = G([M] [N]),
    Dₐ = λd g.G([F] (d d g)),                     Xₐ = Dₐ Dₐ K.

Names are fresh. Two steps and removal of the gates at g := K give F Xₐ. Assume Xₐ =β Xᵤ for inequivalent closed a,u. Under finite count such a pair exists among normal labels. Failure of all such collisions, allowing arbitrary labels, gives the closed injection λa.Xₐ. Use S = Xₐ and choose c positive bounding the lengths of two paths to a common reduct in single β-steps.

For any cut p ≥ 0, leave levels < p literal and put Xₐ or Xᵤ at the new frontier. In both traces each level ≥ p begins by supplying d and g. Each ordinary visit of that level has an extra gate, a call to K with two arguments, ignoring the label and delivering the node. Calls and gates are internally balanced and consume no ordinary frames. The ordinary visits agree with §1 in order, heights, pairing and lookup incidence. Setup lookups and the lookup returning a gate operand are administrative. Read the two ordered traces on the same index set. None of their visits examines a label.

Project both traces through the fixed reductions at the cut. Use the [survival and alignment properties](continuing-query.md#4-what-survives). Each projection deletes some visits in order. Heights of kept visits agree. Pops correspond with componentwise reduced binders and operand stacks after inlining environments. Exterior visits align, meaning both projections keep them at the same position. This gives a strictly increasing partial match between the two sources, from visits surviving on one side to visits surviving on the other. It respects segments and compares at the same descents. These facts include permanent descents and can be applied on each finite part of a divergent run.

### A high ordinary pop has an ordinary match

Call levels ≥ p+c high. The first K pop at a high visit survives as in the cited proof. Its rank is at least c under the inherited rank rule. Its result raises the second binder's rank and the identity step then raises the returned root's rank. In particular **the ordinary pop at a high abstraction survives as well**. In its binder the body starts with the applied gate K a′ M, with a′ =β a on the first side. The K there too was supplied by the high setup. No comparison step, including residual steps through the head calculation, can consume it since comparison ranks are below c.

This literal body cannot match a gate binder or its suffix, whose body is an abstraction or a variable. It cannot match the d binder of setup, whose body is an abstraction, or the g binder, whose body is headed by that bound variable. A high ordinary binder of the other trace has the opposite label in its intact gate. So the match is an **ordinary pop in [p,p+c)**. Exterior alignment excludes a lower level. This reasoning works in both directions. An ordinary visit of any kind at a high level cannot align by the [first gate argument](continuing-query.md#5-alignment-through-a-chain).

### What a matched pop carries along

Start with any pair of matched ordinary pops.

* **The paired push and all lookups match.** In a single machine projection the only deleted lookups use the deleted binding. A retained dynamic binding has all its lookups retained at the corresponding binding, with no new ones. This follows by carrying the binding in the environment, including closures in saved frames. Substitution for a deleted binder replaces its lookup by entry to the same operand with the old environment. A lookup through a retained binder still uses that binder. This remains true if the operand itself is a variable. Iterate over the comparison. All lookups at ordinary bindings in the two sources are ordinary visits, since the administrative variables are fresh.
* **All pending edges match.** A push and its pop can be deleted only together and when adjacent in that projection. A frame pending across a kept visit therefore survives, using the matched pair itself for the pop at that visit. Match frames by stack position. Permanent frames remain permanent. At ordinary visits all pending frames are ordinary and all pops consuming them are ordinary.
* **Both supply relations match.** Apply the [stack characterization](#5-exactly-which-supplies-occur) below to the ordinary sources. The top frame after the pop and the top frames at its lookups are exactly those already matched. This gives both directions, including the case when the two kinds meet. One can alternatively follow the tokens through setup and gates. A mark on a whole call passes to the root of its result and a mark inserted inside a gate stays on the delivered operand.

Apply these facts repeatedly, in both directions, from the initial pair. Every finite path out of either vertex is matched. The unique visit correspondence preserves sharing between paths, all attached visits, their order and the indicated records. For β records erase administrative work and use S for suspended whole calls. The result agrees with the ordinary reading since F S =β S. Thus the restricted map is an isomorphism on the entire cone. This works also if the cone is infinite.

If a pop aligns, its paired push, all lookups and every recipient align, by correspondence in order of exactly the same lists of visits on both sides. All its pending edges align too. An aligned push with pop or an aligned bound lookup conversely determines an aligned pop by pairing or by its allocating binding. Iterating proves assertion 1 of §2, since exterior visits align and high visits cannot. For the level bound use p = l+1.

## 4. Many paths to one event

At any high pop both the match and its inverse are defined, with ordinary images in the lower band [p,p+c). One image is strictly earlier and one strictly later, by strict order and absence of alignment. For each direction the corresponding map on high pops is strictly increasing, being a pointwise minimum or maximum of two increasing maps. Each such image preserves the entire cone up to isomorphism. If b is exterior and in the cone, the isomorphism fixes that exact pop by alignment.

Fix e and b as in assertion 2. Start with just e. For i from k down to 1 use the cut p+(i−1)c. All currently selected pops have level at least p+ic, so have distinct earlier images in the next lower band. These are disjoint from the selected set. Adjoin all of them, doubling the number of starts and keeping them at or before e. The isomorphisms continue to fix b. Repeat separately with later images. For assertion 3 the same calculation works starting at p = 0 with no b.

For incomparability in assertion 2, the entire set of predecessors reaching b is finite. Indeed b has finite index in its segment. On earlier finite segments take all visits. On any earlier infinite segment take only the finite prefix through the permanent push chosen for descent. The saved operand and environment then contain no binding or token from after that push. Later pops in the same segment cannot reach the next segment by pending frames either. These prefixes suffice by induction back along the finitely many descents before b.

Consequently in each cone we may count the vertices reaching b, including b itself. The count is finite and identical. If one distinct start reached another, its count would be strictly larger, since edges go strictly forward and the first start would count as well. For assertion 3 count instead all reachable pops of the starting finite segment, including the start. The same strict inequality proves incomparability.

## 5. Exactly which supplies occur?

[An attempted separation](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7808046562) of the lookup and supply bounds was [incorrect](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7808148904). For F = λx a.a x, starting at Uᵢ Uⱼ, two steps give Uⱼ Uᵢ₊₁. The insertion mark of the a pop goes on Uⱼ. This is a whole application, so the next x pop puts the mark on its **result**, a binder. Hence the successive a pops already form an unbounded supply chain from U₀ U₀.

In fact in the machine of §1 the following rules recover the two relations for **any** term.

* Just after e, take the top remaining frame. Its pop, if any, is the sole result recipient.
* At every lookup of e take the top frame. The pops so obtained, when they exist, give exactly the insertion recipients. Take their union, allowing the two kinds to meet.

To verify the rules, defer the insertion tokens until lookup. Compare to inlining the environment at any time. An inserted closure in the syntax carries its token at its root. Entering it at a variable combines the mark with any marks already present on that variable. Further substitutions inside the unevaluated syntax only copy closures with their environments. Thus one can keep the mark at the binding and add it at each dynamic lookup, including along a sequence of aliases. More explicitly, inlining a closure substitutes the marked operand at every occurrence referring to a binding, recursively inlining the stored operand with its earlier environment. This finite operation commutes with entering either child at a push and with extending the environment at a pop by capture avoidance. In particular multiple visits to a copied closure use the same earlier marks.

What remains beyond those stored marks is a set on the active root, and a set on each pending application. A push saves the active set on that application and starts its operator with empty active set. A pop reads the active set, discards it, then restores the set on the consumed application together with its own result mark. A lookup adds the binding's insertion mark. These are precisely the root unions in §1. On descent the old spine marks disappear, with the saved environments still used in the new segment. A token added at the active root therefore survives all work above the then pending stack and reaches exactly the next binder consuming its top frame, if any. This proves both rules.

All further consumptions down that same stack are reached by successive result edges. Thus the extra pending edges do not enlarge reachability on pops. They and the attached visits still record the **precise uses**, even with no recipient. For example in (λa.U₀ a) Ω for the same F, where Ω = (λv.v v)(λv.v v), the exterior binding has no recipients. The lookup of a through the user binder has a new permanent frame for U₁, as computation diverges at Ω U₁.

### A direct reading of the return bound

If two pops are joined by a result edge, the first is a child of the second in the ordered nesting of completed pushes. A return across n−l levels as in §2 by such an edge requires at least 2ᵏ⁺¹−1 **separate children of the very same push**. With an insertion edge it requires as many different bindings looked up with that frame on top. In either case there are that many incomparable suppliers with isomorphic cones. For a path consisting solely of result edges the starts are at the same distance below that one push. These statements also hold in finite prefixes of divergent segments ending at the specified recipient, in the sense that the required pops already occur there. Their complete cones can extend beyond the prefix.

## 6. Why not align an incoming supplier directly?

Take I = λy.y, Jᵢ the left-associated application of i copies of I, and write a row [a₁,…,aₛ;t] for a₁(a₂(…(aₛ t))). Let L(p) list p applied to j separate copies of I, in order j = 0,…,k−3 for k ≥ 4. Write rev for reversing a list. Set

    Mₖ = λt.(λp q.[I,L(p),Jₖ,rev(L(q)),I;t]) (I I) (I I).

Run Mₖ I I. The first exterior I supplied to t will itself pop the second. The central Jₖ has k pops including its final pop on the rest of the row. The final one has rank at least k−1 by successive deliveries of an identity. It supplies the pop at the first exterior I by the result rule. So does every row-final pop.

Reduce Mₖ in two ways **before** running it. Contract the first I I operand for p, the leftmost pair in Jₖ and the initial row identity. Supply p and q. On the other path use the second operand and the last row identity, again shorten Jₖ and supply both bindings. Each path uses five contractions including the two bindings. Both yield a row of lengths

    1,2,…,k−1,k−1,…,2,1

under λt. The two projections of the final pop of Jₖ survive at **different** positions, the first and second central cells respectively. The exterior recipient aligns. Thus incoming order and arbitrarily high rank alone cannot prove backwards alignment. These projections are on actual λ-terms. They do not give a collision of the two gated programs for an operator with finite fixed count.

**Next question.** Can a closed operator support the repeated copies of an entire cone at a deep return if we also fix where the operand captured at each matching push came from? In the row the same binder is supplied from many positions but there is no recurring unrolling or common fixedness requirement. A bound just on the number of visits, or just on upward jumps, does not control the width used in §2.
