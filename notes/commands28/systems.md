# All finite systems can coexist with a missed value

28 December 2026 · [Plan and question](system-plan.md) · [Earlier injection](feedback.md) · [Independent objections](../../reviews/commands28/controls.md)

## Result

Consider the following weaker problem. Use one nonempty sort, its elements as constants, pairing P and projections L,R satisfying L(P(z,w)) = z, R(P(z,w)) = w. Include an operation V of two arguments and one fixed row J of the classifier. There is a designated value k and we abbreviate

    H(X) = P(V(R X,L X),J X).

Require, for all elements X,Y,

    J X = k     iff     H(X) = X,
    J X = J Y   iff     X = Y or both H(X) = X and H(Y) = Y.

Also require for every finite family of terms tᵢ over the signature P,L,R,J,V with arbitrary parameters that the system xᵢ = tᵢ(x₁,…,xₙ), one definition per variable, has a simultaneous solution. This includes nested feedback, repeated variables, equations without a guarding constructor and the case n = 0.

**These conditions permit exactly two old solutions to V(k,z) = z with only one surviving as an H-fixed point.** There is a countably infinite algebra with those properties. It can also have both of the following properties simultaneously.

1. For each unary polynomial s with s(k) equal to the lost point, the residual equation w = J(P(s(w),w)) has countably infinitely many solutions.
2. Every polynomial map of finite arity has singleton or infinite range.

Here a polynomial is a finite expression in the specified operations with parameters from the algebra. The claims concern one classifier row at H, even on nonpairs. The language lacks general application and abstraction, the other rows testing arbitrary fixedness, and internal programs for parameterizing solutions. The construction is **not** a λ-model or evidence for a new achievable total count in [the problem](../../research/problem.md). In particular, cardinality of a parameter set does not supply the closed program in [the earlier injection](feedback.md).

## First controls and what breaks

* A two-sort table with a single rejection value can have a missed solution, but different rejected pairs can then have the same classifier value. [Independent test](../../reviews/commands28/controls.md).
* Give the three values the names a,b,d and take natural numbers as parameters. Set V(w,b)=b. On the other two values use constant a at w=0 and interchange a and d otherwise. For an injective two-sort c, take c(b,0)=0. Allocate disjoint infinite sets of positive even numbers to a and d, and take c(z,w)=w on the positive evens allocated to z. Map all remaining pairs injectively to odds greater than w, e.g. 1 + 2 times the Cantor pairing of the value index and w. Then c(z,w) ≥ w, with equality only on the indicated cases. The single residuals have solutions, but w = c(a,c(d,w)) would force simultaneous allocation to a and d. This fails a very small system.
* On eventually periodic words on a,b,d take k to be the constant b word, c(z,w) to prepend z and V as above, with k replacing 0. This repairs that obstruction. A cycle of prepended letters has a periodic solution. For equations on fixed letters this also solves any finite functional graph by propagating back along incoming edges. But w = c(a,w) has just one solution. An extra number carried unchanged by prepending except on eventually-b words allows many a-cycles. A one-sort construction needs to check both projections and all mixed equations. We give this construction directly.

## Bare trees

Use ordered finite or infinite trees with two distinct nullaries a,d, a unary constructor J and a binary constructor P, with only finitely many distinct subtrees in any one tree. Such trees are also called regular or rational. Equality means equality of the unfolded trees, not equality of chosen finite presentations. Every finite graph labeled by constructors with the specified ordered children gives such a tree at every node. Its unfolding is the unique solution of those constructor equations, since the label at each finite address is forced.

Let

    b = J(P(b,b)),            k = b.

Thus b has no atoms anywhere, and every subtree of b is either b or P(b,b). The projections L and R read the appropriate child of P, and give b at every other root. Define

    V(w,z) = b    if z = b,
             a    if z ≠ b and w = b,
             d    if z = a and w ≠ b,
             a    otherwise.

Exactly b and a solve V(b,z) = z. At w ≠ b only b solves V(w,z) = z. If H(X) = X then X = P(z,w) where w = J X. For w = b, injectivity of J gives X = P(b,b). For w ≠ b we must have z = b. Then X = P(b,J X). This equation has the unique unfolding P(b,b), forcing w = b after all. Conversely H(P(b,b)) = P(b,b). The rejected candidate P(a,b) has the old fixed value a as its left component. Injectivity of J and J(P(b,b)) = b give both classifier laws everywhere. These conclusions count all elements of this carrier.

## Solving every finite system

**Eliminate projections.** Flatten the finite expressions by giving fresh variables to subexpressions. Turn constants into closed finite constructor graphs with prescribed unfoldings. In particular keep a graph for b. Give each V node its own distinct hole and remember the nodes w,z supplying its arguments. The eventual root of any hole will be a,d or the J root of b. All three possibilities give b under either projection.

Identify a variable defined by an alias with the indicated node, dropping a self-reference by choosing b when it is a completely free variable. This includes a pure alias cycle. Resolve any projection of a constructor or hole. For P this means redirecting to its child. For all other roots it means redirecting to b. Each resolution removes a projection and each elimination of a nontrivial alias removes a variable. After saturation every unresolved projection refers to another unresolved projection. Assign b throughout that subsystem, which works because L b = R b = b. These rewrites do not depend on any hole choices. They give a sufficient choice of solutions even when the initial equations have additional solutions. Arbitrary filling by a,d,b now gives unique unfoldings at every ordinary node and respects all the aliases and projections. Only the V equations have to be arranged.

**Test equality to b without choosing the atoms.** Call a hole active if it is to be filled with a or d. At any graph node u we can test the equation u = b as follows. Compare the constructor graph with the two-state graph of b, stopping along a branch on a mismatch or at a hole. Visit a repeated pair of states only once. If a hole is encountered against P(b,b), it necessarily mismatches. If a hole j is encountered against b, it mismatches exactly when j is active. Thus there are a constant truth value E(u) and a finite set T(u) of holes, independent of all choices, such that

    u ≠ b     iff     E(u) or some member of T(u) is active.           (1)

Here E accounts for all unconditional mismatches. Any inequality of unfoldings has a finite address witnessing it. Conversely each such mismatch persists in the actual comparison along the address where it was found. This proves (1), including for cycles with no mismatch. In particular for u itself a hole j, E(u) is false and T(u) = {j}.

**Solve the flags, then the colors.** For the hole i = V(wᵢ,zᵢ), activity depends only on zᵢ ≠ b. Take the least set On generated by E(zᵢ) and the rules j ∈ T(zᵢ), On(j) imply On(i). This gives equality in the activity equations. Every member has a finite derivation, whose last rule supplies the forward implication. The converse is closure. With these flags fixed, wᵢ ≠ b is determined for every i by (1).

Inactive holes receive b. For an active hole, the answer is d exactly when wᵢ ≠ b and zᵢ = a. If zᵢ is a constructor node, whether its root is a is already determined, regardless of its children. If zᵢ is itself a hole j, every derivation of On(i) must come directly from On(j) since E(zᵢ) is false and T(zᵢ) = {j}. Use the shorter derivation to compute the atom at j. In particular j is active. This recursion determines the answer uniquely on the chosen active set. It never uses the unproved assertion that V itself is monotone. Even if wᵢ refers to i, only that first argument's already determined flag is needed.

[Lean check](Rank.md) proves the last flag and color step for any graph with the stated direct-hole invariant. Its firstActive function can be arbitrary on the final set On. The predicate dark marks the active holes to be filled with d. The check assumes the graph data. Elimination of projections, the construction of E and T and the tree realization are ordinary arguments here.

Substitution at all holes therefore satisfies the original V equations. This proves the simultaneous solution property on bare trees. At this stage the a-residual w = J(P(a,w)) is unique and V takes only three values. We now remove both limitations.

## Repeated residual solutions

Decorate every node of the first tree algebra by a natural number. Still require finitely many distinct subtrees in the entire decorated tree. Give atoms label zero. A P node takes the label of its right child and a J node that of its only child. A node whose underlying tree equals b must have label zero. Thus a subtree with underlying tree b has a unique decoration, since its only other possible kind of subtree is P(b,b), whose right child forces zero. Keep the notation b. Form P and J by the stated rules. This preserves legality even when a new J root has shape b, because its child must have shape P(b,b). Define the projections and V exactly as before. Equality to b, a or d depends only on the underlying tree.

Arbitrary constants here are legal decorated regular trees. Compare their unfoldings, including the labels, regardless of the choice of finite graph. In a finite graph solution keep the decorations of all prescribed constants, viewed as closed subgraphs. Label the remaining nodes by following the indicated child until reaching a fixed label or an undecorated cycle. In the latter case one may use zero throughout that cycle and all nodes leading into it. If the underlying tree is b, this process only visits b and P(b,b) shapes. It can reach no nonzero prescribed label. This verifies simultaneous solvability including arbitrary decorated constants. It also shows why the old uniqueness calculation is still valid. The only possible underlying H-fixed tree has shape P(b,b), which has only the zero decoration. J and P remain injective in their arguments.

Take any polynomial s such that s(b) = a. Solve

    w = J(P(s(w),w)).

The choice w = b would require s(b) = b. Thus w ≠ b. Also s(w) ≠ b, since w = J(P(b,w)) would have underlying shape b. Use fresh constructor nodes for the J and P at the root of this equation in the flattened graph. Their distinguished edges form a cycle, separate from the closed graphs of constants, even when s contains projections. Indeed neither variable is defined by a projection or a bare alias. Elimination substitutes these two nodes for referring aliases but never identifies two constructor definitions because their *values* happen to agree. Assign any natural n to this cycle and propagate as before. Neither node has bare shape b or P(b,b). No node whose bare tree is b can reach the cycle along its distinguished edges. Thus the modified decoration respects the rules, all V tests and the whole equation. Distinct n give different w. These are bad parameters, never extra H-fixed elements.

## Removing finite ranges

Form the product with the following independent countable tree algebra. Use undecorated regular trees with nullary e, unary J, binary P and a new binary constructor T. Set

    k′ = J(P(z′,k′)),         z′ = T(k′,z′),         V′(w,z) = T(w,z).

This finite graph gives a unique pair of unfoldings. L and R project P, returning k′ on other roots. This includes L(k′) = R(k′) = k′. All finite systems have solutions by the same projection elimination and plain constructor unfolding. Here V′ itself is a constructor. Its row at k′ has the unique fixed point z′, and H′ has the unique fixed point P(z′,k′), because its fixedness equations are exactly the two equations displayed above with the unknowns in place of k′ and z′. Injectivity gives the two classifier laws.

Take all operations componentwise and use the marker (b,k′). The two original fixed points are (b,z′) and (a,z′). Only the former lifts. Both classifier laws hold for all product inputs because J is injective on each factor and there is a single fixed point in each H factor. Simultaneous systems solve independently. A polynomial through the missed point induces such a polynomial in the first factor, so its residual equation has the infinitely many decorated solutions there and at least one solution in the second.

To check the range assertion, simplify a polynomial expression from its leaves upward. Projections of explicit P nodes select the corresponding argument. Projections of J or V nodes give the marker in **both** factors, because the possible roots of V in the first factor are never P. Projections of constants are constants. The only remaining projections occur in strings applied directly to a variable. Such a string is surjective in the second factor by building pairs. If no variable survives, all simplifications were valid in the product and the operation is constant. Otherwise, in the second factor all operations above one surviving occurrence are free constructors. For precision, take the address obtained by following the argument index leading to that occurrence at each constructor, stopping above its string of projections. In the second output this address always exists, and the subtree there is precisely the value of that projection string. This follows by induction from the outer constructor inward. To prescribe any value there, start with it and build a pair in reverse order for each projection with a fixed filler in the other child. Choose an arbitrary first component in this direct product. Thus that one address takes infinitely many values, even if the variable occurs at other addresses as well. This proves the claimed range property without ever comparing two arguments for equality by a polynomial.

## Boundary

The [independent audit](../../reviews/commands28/controls.md) tested cyclic aliases and objected that changing an atom to b can also change the output of V from d to b. Equation (1) is only a comparison with the b tree. In the proof all holes are independent until that comparison is complete, and no atom choice is required to persist across stages. The audit also distinguished the full frame kernel from the present slice. Even arbitrary simultaneous solvability with the above range and multiplicity restrictions does not supply the missing λ-term operations.

The test therefore excludes an inference from this signature alone. The most direct stronger test would use *other* instances of the classifier. For example C(const x,y) = k iff x = y for every x,y. This compares two live inputs, something no new operation in this control was required to do. The closed β lifting question and [Q001](../../research/questions/Q001.md) remain open.
