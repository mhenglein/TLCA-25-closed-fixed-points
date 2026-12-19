# Products along paths of closed terms

19 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7858188400) · [Partition](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7858217157) · [Limit](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7858336277) · [Review and checks](../reviews/product-paths.md)

A closed retraction onto a monoid with just two idempotents would give [all positive finite fixed counts](finite-joins.md#2-from-finitely-many-idempotents-to-every-count). We strengthen the [closed associativity test](closed-associativity.md#3-three-arguments-at-a-join) without a bound on copying, assuming the product at free arguments has no abstraction reduct. For a reflexive symmetric relation compatible with application, any two elements of a **subgroup** connected by a finite path must already be adjacent. The path may leave the monoid. Each endpoint of such a distinct pair in a subgroup must be able to generate every closed β-class as a subterm, also after observations that preserve the generated theory.

However, shortest paths and the strengthened comparison still allow two idempotents in an ordered algebra, even with a uniform choice of solutions to recursive systems. We give one countable algebra working for all distances. It lacks the full operations of the λ-calculus. [Intrigila's question](../research/problem.md) is **open**.

## 1. A comparison with two colours

Use finite untyped terms, closed unless indicated, up to pure β. Include divergent terms. Say that a term is a **zero** when it cannot reduce to an abstraction. Use a binary program p, associative on all closed terms, such that p(x,y) for free x,y is a zero. In particular we can start with a closed retraction onto a monoid with a closed product and take p to multiply after retracting each input. If even one element is a zero then p(x,y) is a zero, by substituting this element and the unit. Use 0 for a multiplicative absorber, a logically different property.

For **any** three closed pins i,j,k there are closed programs L,R,E with

    L(x,x,c) = p(x,c),                    R(a,y,y) = p(a,y).

Write the lists

    l = (a₁,a₂,b₁,b₂,c),                 l₀ = (i,i,j,j,k),
    r = (a,b′₁,b′₂,c₁,c₂),               r₀ = (i,j,j,k,k),
    s(l) = (a₁,b₁,b₂,c),                 t(r) = (a,b′₁,b′₂,c₂).

Splice lists into argument positions. Then

    E(s(l),l,r₀) = L(p(a₁,b₁),p(a₂,b₂),c),                              (1)
    E(t(r),l₀,r) = R(a,p(b′₁,c₁),p(b′₂,c₂)).

All four equations hold at **free** variables. The programs may change with the three pins. A group of slots can be unused.

Here is the improvement over the previous comparison. In the old signs a shared b could match three of four sign pairs. Now it can only match equal colours. This uses no commutativity.

**Proof.** First use three distinct permanent clean waits i,j,k. Briefly, these are zeros having cofinal reducts with no proper closed zero subterm. They can search jointly for positive certificates involving their own texts. We use [finite choice](closed-associativity.md#2-two-ways-of-choosing-comparisons) at the end.

Join p(p(i,j),k) with p(i,p(j,k)). Follow disjoint copies of the first inner product from the left, and separately of the second from the right. Track the three supplied waits also, including within the products. None can supply a binder. Indeed substitution of zeros into the open p creates no crossing redex. At the join continue the outermost wait marks in the two histories to clean stages. A remaining shared wait mark has the same index in both histories. All other wait marks are disjoint from the opposite wait marks. Outer steps copy or erase a whole marked product, possibly under binders, and interior steps can advance its contents.

Make a bipartite graph on the remaining whole copies. Connect left and right copies when they have a shared j mark. Two such subtrees must be nested, allowing equality. A vertex with at least two neighbours strictly contains them, by disjointness on the other side. Each of those neighbours therefore has degree one. Consequently every component is a star, a single edge or an isolated vertex.

A left copy with a shared i mark cannot be inside any right copy because i was exterior on the right. Symmetrically a right copy with a shared k cannot be inside any left copy. These two kinds cannot be neighbours. In a star any left and right vertices in the same component are neighbours. Give all components meeting the first kind colour 1, all others colour 2. Thus shared i can occur only at colour 1 on the left, shared k only at colour 2 on the right, and shared j preserves colour.

Project the left path back to the outer p on variables by omitting internal steps of the products and of the exterior k. Split its product occurrences by colour, giving L. Do the same on the right for R. In the joint endpoint replace the shared wait marks by the four slots of s(l) or t(r), according to the rule just proved. Give the marks of just one history the corresponding slots of l or r. Abstract to obtain E.

In the first reading restore the right-only marks by reducing the entries of r₀ to their displayed reducts. Replay the left reductions with its wait marks replaced by the indicated variables, dropping steps internal to those marks. For each surviving whole product one can replay its internal path separately with the variables of its final colour. To see this, first keep a distinct argument for **each** product occurrence in the projection to the outer p, then fill that argument with the starting product for this occurrence. An interior step performed before copying can be repeated in every descendant separately. This gives exactly the first line of (1). The other line follows with the histories exchanged. This is the [projection argument](closed-associativity.md#3-three-arguments-at-a-join) with a different partition.

For arbitrary pins take three waits searching for programs and the four finite β proofs at their own texts. On success prescribe the requested pins. A separate first-event test for equality of two waits prescribes distinct normal numerals and hence cannot win. If the search were permanent the preceding proof would supply the certificates, so it succeeds. After the replies use just the certified equations. Constants in the programs including the wait texts need no special treatment. This also works when some prescribed pins agree.

## 2. What happens to paths

Let T be reflexive and compatible with application. Thus a closed program takes coordinatewise T-related inputs to T-related answers. It suffices that T respect application, by abstraction and application of the closed program to its arguments. Write Tᵏ for paths of length at most k. These relations are again compatible, by padding with identity steps. On a monoid as above use juxtaposition for its product.

**Commuting elements.** Suppose x,y commute and T is symmetric. If x T u T y then

    x²y T xy².                                                           (2)

Use all three pins u. Use on the left the products (y,x),(x,y) with outer c=x, and on the right outer a=y with the products (x,y),(y,x). In (1) the shared tuple on both sides is (y,x,y,x). All other changes are between u and one of x,y. Apply the diagonal laws to the two equal inner products on each side. The pin u may lie outside the monoid.

Keep T symmetric. In particular let h and g belong to any common subgroup, with its own identity f. If h,g are connected by a finite T-path, multiply by the group inverse of h on the left to obtain a path from f to d=h⁻¹g. If this has length n≥2, use (2) on f,d with the relation T^⌈n/2⌉ and a midpoint. This gives a path of length at most ⌈n/2⌉ from d to d². Multiplication by d⁻¹ gives the same bound from f to d. Iterate and multiply by h to prove h T g. This argument does not require h and g to commute. Thus T and the theory generated by T agree on each subgroup, since the transitive closure of T is already a compatible equivalence.

There is a variant without inverses, still for symmetric T. Let e be the monoid unit and suppose a=ub and b=av. Write d for shortest T-distance. If d(e,u), d(e,v) are finite then so is d(a,b) by multiplying the first path on the right by b, and

    d(a,b) ≤ max(1, ⌈max(d(e,u),d(e,v))/2⌉).

Indeed take the three pins at respective midpoints between e,u and a,b and e,v. Use left products (e,a),(u,b), outer e and right products (a,v),(b,e), outer e. The shared entries agree. The distance is bounded above by half the maximum of all three distances rounded up, giving the result.

**Arbitrary programs with a symmetric test.** Let A ≠ B be closed β-classes. Suppose for every t there is a C with

    C(A,t,B,t) = A,                        C(t,B,t,A) = B.                (3)

This applies to distinct elements of one subgroup by taking T generated by A↔t↔B. Indeed the least reflexive compatible relation containing given edges consists of pairs obtained by applying any one program to their two lists of endpoints. Here it is symmetric by the list. More generally take A=H h and B=H g for a closed H and h,g in a common subgroup when the least theory identifying A,B also identifies h,g. The transitive closure of T then connects h,g, so h T g and H gives A T B.

**All four pin positions are essential at suitable waits.** Dropping any one generating arrow in (3) makes the universal statement false. For the omission of t→A use [the three-arrow test](selector-blocks.md#1-four-waiting-programs). For omission of B→t transpose the relation and exchange A,B. For omission of A→t the remaining arrows are t→A and B↔t. If the conclusion A→B were available at every t, at t=B it would give a closed unary program swapping B,A. Postcompose all the witnesses with that swap. This would give B→A at every t from B↔t and t→A. Transpose to contradict the three-arrow test at A,B. The last omission, t→B, follows by transposition and exchange. We may fix one failing pin for each omission separately.

For example to omit t→A, it suffices to have proofs of

    C(A,t,B,X) = A,                C(t,B,t,A) = B

with free X. Substitute A at X and absorb that argument in the program. The same argument applies to the three other pin positions. Have countably many joint waits search for any such certificate at any index, replying with the failing pin for that omission. Include the pairwise safeguard as in §1. Thus all the waits are different clean zeros and none permits any such erasure.

At each of them choose a witness to (3). In **every** join of its first reading with A both supplied pin positions must have surviving marks. Otherwise replay with the corresponding position free, since a zero supplies no binder, giving a forbidden certificate. The same holds separately for both positions in the second reading at B. The survival holds after every continuation as well. Joining the histories at either endpoint for any finite set of indices, then cleaning the outermost marks, gives two disjoint groups per index. Groups of different indices cannot coincide, and the two groups of one index come from the same reading. Consequently **each endpoint has reducts with arbitrarily many independently persistent groups of closed zeros**. One may start at any representative or reduct of the endpoint and join to it.

There is also a separate conclusion about **any prescribed closed class Z**. Start with any particular reduct of A. Arrange a wait searching for a gate with proofs of (3) by joins using this reduct. Track one supplied pin position in the first arm. If a copy supplies an applied binder along the path, prescribe Ω, the self-application of λx.x x. This cannot happen since reaching a binder persists under conversion and Ω never does. If a mark survives, prescribe Z, giving a reduct of our chosen starting term containing a subterm β-equal to Z. Otherwise prescribe the failing pin for this erasure. The finite path replays with a free name at that position, contradicting the omission result. All events can be recognized on finite histories, following copies until a first crossing. The search succeeds by (3) and confluence. Exchange the arms for B. This concerns closed subterms up to β and does not require them to be literal copies of the original syntax of Z.

## 3. An exact measurement at the absorber and unit

Let T again be any reflexive compatible relation, possibly directed. Suppose the shortest T-path from an absorber 0 to the unit e has length N. Take x,y in the monoid at positions i,j on any two such shortest paths. Then xy lies at **exactly** position min(i,j) on some shortest path from 0 to e.

Indeed, by multiplying a path to x by the constant y on the right, or a path to y by x on the left, the distance from 0 to xy is at most min(i,j). Following the two remaining portions together takes at most max(N−i,N−j) steps from xy to e. The sum is N, so neither bound can be improved. For arbitrary terms at those positions apply the retraction first, which preserves the position since it fixes 0,e.

The [directed path result](selector-comparisons.md#exact-distances) supplies all positive lengths for different endpoints. One might try to shorten such a path by applying the same comparison several times, changing the active letter from a to b to c. A difficulty with this strategy is that a pin used on the first step can transmit the value of an unmatched variable to a different variable on a later step. The next construction tests the **full** equations (1), allowing arbitrary repetitions.

## 4. An ordered algebra passing all these product comparisons

The following is **one algebra**. It works at all path lengths, with all pin triples, and with arbitrary simultaneous systems in its specified operations. We do not equip it with untyped application or abstraction.

Use a bottom element 0, a top element e and elements (n,h) for positive integers n,h. Give 0 grade −∞, e grade 0 and (n,h) grade −n. Order by grade, with **reverse** order of h within a grade. Write g for the grade function. Every nonempty subset has a greatest element. Put

* product at different grades equal to the lesser element,
* (n,h)(n,l) = (n,h+l),
* 0² = 0 and e² = e.

The product of a list keeps the least grade, summing just the contributions at that grade when interior. This proves associativity and commutativity. It is nondecreasing in each argument by the ordering within a grade and the rule at a change of grade. The two idempotents are exactly the absorber 0 and the unit e. Take the identity retraction.

**Split operations.** Add operations for each fixed triple i,j,k. With m=ijk and med denoting the middle of three values in the total order, put

    L(u,v,c) = med(u,v,m) c,              R(a,u,v) = a med(u,v,m).

These are nondecreasing and satisfy both diagonal laws. We will define E satisfying (1) which is also nondecreasing. All the operations will have grades given by lattice polynomials, using min and max with constants, on the input grades alone.

**Grade of E.** At general input (s,l,r) give the shared coordinates the names s=(a,d,f,c). Write l=(l₁,…,l₅) and r=(r₁,…,r₅). In the next formula **use grades** of all the entries, writing ∧ for min, ∨ for max and low for minimum of a list.

    G = (low(l) ∨ low(r))
        ∧ (l₅ ∨ c) ∧ (r₁ ∨ a)
        ∧ ((a ∧ d) ∨ (l₂ ∧ f))
        ∧ ((d ∧ r₄) ∨ (f ∧ c)).                                         (4)

At either specified input of (1) this is exactly the grade of the prescribed output. To check, use any upper threshold on grades and read each value as one bit. On the left, if some pin is below threshold, the first factor requires every entry of l above threshold. This also suffices by the shared entries, and med with a low third input is conjunction on bits. If all pins meet threshold, the formula reduces to c and either of the two left products meeting threshold. In particular the last factor holds when c and the preceding factor hold. This is the required median with a high third input. On the right, if a pin is low, all entries of r must meet threshold and suffice. If all pins meet threshold the formula requires a and either of the two right products. Thresholds separate the grades.

**Lifting from grades to elements.** First prescribe the two readings in (1). Within each reading the prescription is nondecreasing in the input order because all five varying arguments appear as their own entries. If a left input is at most a right one, l ≤ l₀ and r₀ ≤ r. The common pivot with l=l₀, r=r₀ lies between them, including in the shared slots. Both prescriptions there give ijk. The same argument applies with the inequality reversed. Thus the prescriptions are consistent and jointly nondecreasing.

Given arbitrary input D=(s,l,r), find the **least** prescribed left input above it if any. Require r ≤ r₀, then raise each slot of l to at least the corresponding shared entry where applicable, leaving the other slots unchanged, and use the resulting left reading with its repeated slots restored. This is least by inspection. Use the analogous rule on the right. Let E(D) be the minimum of

* the greatest element of grade G(D),
* the prescribed values on those two least upper inputs, using e for an absent input.

The first bound is nondecreasing by (4). Each other bound is nondecreasing because increasing D can only increase the least upper input or eliminate it. Every bound has grade at least G(D), by (4) and its agreement with the prescriptions. Equality of grades is therefore attained. At a prescribed input its own bound is exact and the other bounds are at least as large. This proves (1) everywhere required. The three operations are chosen separately for each pin triple as allowed in §1.

### All distances and recursive systems at once

For each positive N truncate the grades below −N to −N, then add N, obtaining levels 0,…,N. Put a directed edge x→y when the level of y equals that of x or exceeds it by one. Alternatively use a symmetric edge when levels differ by at most one. Every displayed operation preserves both relations, since the truncation commutes with min and max and each of these operations preserves the indicated bounds. Both distances from 0 to e are exactly N. No system of the operations and these comparisons that uses compatibility alone can shorten them.

One may also take **uniform least fixed points**. Iterate a simultaneous monotone system in these operations from the bottom tuple. For finitely many unknowns this stabilizes since there is no infinite strictly increasing sequence in any coordinate. In fact for any set of unknowns with each right side using only finitely many entries, take the pointwise eventual values. Each entry of the next iterate uses finitely many entries which have all stabilized by some stage, proving fixedness. Every solution dominates each iterate, giving leastness. The result is monotone in parameters. For two tuples of related parameters, the iterations are related at every finite stage, hence also at the eventual value of each coordinate. Thus the selectors preserve every one of the path relations. This argument may be repeated for finite operations obtained by taking such solutions with finitely many external parameters.

This example checks a proposed inference about the product and the comparison identities. It does not have the other properties required of a closed λ-retract. For example divisibility here is total, whereas a two-idempotent monoid on a λ-retract must admit [arbitrary computable partial orders by divisibility](finite-joins.md#4-divisibility-required-in-the-two-idempotent-monoid). The choices for the split operations need not be generated by splitting occurrences of a single term in this ordered algebra. In §1 they really do come from such splittings. In particular the example does not refute a proof that uses additional relations between the different splittings of one program.

**Next question.** Can those actual splittings be made comparable at two selected probes, even when the number of persistent copies is unbounded? The [earlier antichain test](closed-associativity.md#6-a-necessary-condition-even-without-a-width-bound) gives a necessary condition on precisely these splittings. Independently, is there a pair of distinct closed terms satisfying (3) for every pin? The universal generation requirement above is necessary. We have no implication giving a monoid or a finite count from such a pair.
