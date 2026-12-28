# Equality tests on every polynomial row do not force survival

28 December 2026 · [Question and plan](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-8147833561) · [First control](systems.md)

## Target and result

The [one-row control](systems.md) has neither a comparison of arbitrary live inputs nor a way of giving each operator its own row of the classifier. The following enlargement has both a uniform comparison operation and a row for each individual unary polynomial. Rows must be chosen **externally**. This distinction is essential at the end.

Take all the requirements of [the first control](systems.md), including simultaneous solvability, no nonconstant polynomials with finite range and infinitely many parameter solutions through the lost value. Enlarge the single-sorted signature by a ternary E. For all p,x,y require

    E(p,x,y) = k   iff   x = y.

Outside the marker require injectivity in the whole triple, and no collision with J. The new V will be injective as a map on pairs. In this language there is still a missed value with exactly two old solutions and one new one. Moreover one can assign to every unary polynomial function f a unary polynomial C_f so that, for all f,g,X,Y,

    C_H(X) = J X,
    C_f(X) = k        iff    f(X) = X,
    C_f(X) = C_g(Y)   iff    (f = g and X = Y) or (f(X) = X and g(Y) = Y).

The variables f and g here range over polynomial maps as mathematical functions. They are not input terms passed to a universal evaluator. In particular these assertions do not provide a λ-algebra.

## Construction

Retain the first factor A of [the previous construction](systems.md), the decorated trees with b, atoms a,d and the V rule. Use a second regular tree for each value. All equalities are equalities of unfolded trees, including their labels. Arbitrary constants must be actual elements of the stated carrier, including the decoration, matching and D conditions. No comparison depends on how many graph nodes present a given subtree. The new elements are pairs of trees, written (x₀,x₁) rather than P(x,y). For the second trees use the following constructors.

* Infinitely many distinct nullaries e₀,e₁,…
* A unary J, a binary P and binary Tᵤᵥ labeled by u,v in A.
* Ternary Dᵤᵥᵣ labeled by u,v,r in A.

Require that a Dᵤᵥᵣ node with children p′,x′,y′ has v ≠ r or x′ ≠ y′. This condition applies at **every** occurrence. Require in addition that the two trees of each element have the same P structure, starting at their roots and following any path consisting only of choices of children at P nodes. At the end of such a path both roots are P or both are not P. No matching is required beneath a non-P node. The condition makes a projection either succeed in both trees or give its default in both trees.

Use the following two mutually recursive regular trees, fixed independently of future polynomial systems.

    κ = J(P(ζ,κ)),             ζ = Tᵦᵦ(κ,ζ).

Write k = (b,κ). Pairing P and J apply their respective constructors to both factors. L,R take the respective child when possible and give k otherwise. Finally set

    V(w,z) = (V_A(w₀,z₀), T[w₀,z₀] (w₁,z₁)),
    E(p,x,y) = k                                        when x = y,
               (b, D[p₀,x₀,y₀] (p₁,x₁,y₁))              otherwise.

Brackets on T or D indicate labels. These definitions preserve all conditions. In particular a V or E output never has root P. Outside the marker E records the entire triple injectively and does not meet J. V records its entire input pair, including the first components. This recording is useful in the range proof. Attaching labels to second nodes, rather than taking an undecorated independent product, also ensures that a real child equality cannot hide a change of first component.

## Counts and rows

At V(k,–) the first coordinate in A is either b or a at a fixed point. With this choice u made, the second is the unique regular tree Z satisfying Z = T[b,u] (κ,Z). Both choices give admissible elements. At an H-fixed point the first tree has to be P(b,b), as in the earlier computation. Therefore the equations on the second components of the two projections are exactly the equations for ζ,κ above. Both are uniquely determined. The single H-fixed input is P((b,ζ),k), precisely the sole preimage under J of k. Thus the loss occurs even with injective V.

The carrier and set of polynomial functions are countable. Assign different parameters p_f to different unary polynomial functions. Use J for the particular H row and for all f ≠ H use

    C_f(X) = E(p_f, f(X), X).

Every displayed row is again polynomial. The two meanings of E prove the global row kernel. When both values are off the marker, the D label and children determine the parameter and both arguments. A J root cannot equal a D root. Within the special row use injectivity of J. This proves necessity, and sufficiency follows from the equations. No effective procedure deciding whether two functions are equal is needed for this external assignment.

## All finite recursive definitions

Take a finite system over the enlarged signature with arbitrary constants. Flatten as before, including the subterms of comparisons. Solve its first coordinates by the first construction, interpreting every E as b. Retain the answer at **every node**, including the three arguments of each E, as fixed data. The labels of T and D in the second coordinate are now known. At this stage do not use equality of the first components alone as a reason to return k.

Start the second coordinates with every E node expanded as D. The rule forbidding some D nodes is temporarily suspended. Both possible outcomes κ and D have non-P roots. Projection elimination is thus independent of which comparisons will collapse, just as in the first factor. Make exactly the same choices of exposed P children and give κ to closed unresolved projection chains. Constants may have different presentations. Matching of their P structures means that every finite projection test gives the same choice. One can share the paired graph on P paths through a constant by taking pairs of states of its two finite presentations and stopping at non-P roots. At a V node one uses the non-P root T and at J a non-P root J. This ensures the two components at each node have matching P structure to every depth. It holds already before any collapse and will not be changed by one.

The remaining graph is a finite constructor graph with designated comparison sites. Compute its unfoldings. At every site with equal second and third labels and equal second and third child trees, replace the node by κ. Do this simultaneously for all such sites in that round. Recompute and repeat until no further site qualifies.

**Why an earlier equality cannot break.** Include all subgraphs of constants in the comparison. None of their D nodes can qualify, since the argument trees there are fixed and those nodes satisfy the carrier condition. Every D node in the graph outside those subgraphs is a comparison site. If two unfoldings are equal, they have the same labels, arities and equal corresponding child unfoldings. The test for replacement has the same answer on both sides. Equal nodes are therefore either both redirected to κ or left with equal root labels and corresponding children that were equal before redirection. This is a bisimulation after the round, with identity on the new κ graph. Equivalently, induction on finite observation depth gives the same label at every address after the round. The fact that all eligible sites are treated together matters. Replacing just one of two equal sites need not preserve equality.

Every nonempty round removes a comparison site permanently. In the final graph the equalities that caused a collapse still hold at the arguments, including arguments kept as separate nodes even if no longer reachable from the replaced output. All other comparisons still have unequal full arguments. No forbidden D node remains. This proves correctness for every finite system. For the residual equation through the missed old value use the arbitrary decoration n on the first factor's fresh cycle *before* filling in the second graph. Projection and equality processing in the second factor cannot alter n. This gives the claimed multiplicity.

## Polynomial ranges, including nested comparisons

Fix any one finite polynomial. Call the nullaries occurring anywhere in the second trees of its constants the reserved letters. This is a finite set even for infinite unfoldings, because each constant is regular. Reserve the letters of k as well. Choose finitely many distinct unreserved nullaries eⱼ. Call (a,eⱼ) a token and a computed value visible if its second tree contains at least one of the chosen nullaries.

**1. Renaming.** A permutation π of the nullaries fixing the reserved ones acts by changing the second tree at every nullary and nowhere else. It maps the carrier to itself. It preserves P shape and equality and inequality of subtrees, since the inverse permutation undoes the change. In particular it preserves the condition at every D node, including those in arbitrary cyclic constants. All first components and thus all constructor labels are unchanged. The action fixes the given constants and k.

By induction on a polynomial, its value on the permuted inputs is the permutation of its old value. This holds on variables and constants. It commutes with J and P by their definitions. Each projection either finds the same P root or returns the invariant k. V retains both first arguments as labels and applies T to the permuted second children. For E the induction hypothesis gives permuted argument values. The test for equality has the same truth value by invertibility. Thus E either still returns k or still stores all three permuted arguments in the exceptional form. This includes nested comparisons. A visible value at any input therefore witnesses infinite range. Transpose one occurring fresh letter with each of infinitely many other unreserved letters. The outputs differ at the same finite address of that occurrence.

**2. Substitution without projections.** For now evaluate expressions over P,J,V,E on the tokens, without projections. Let G consist of values *generated by such expressions* from just the tokens, the given constants and k. Every visible value in G is either a token or has a unique generating operation and argument tuple in G. Indeed it is not one of the given constants. Inspect the final step of any expression generating it. A collapsed E returns the invisible k. The only other possible second roots are P, J, T, D, which specify distinct operations. Pairing and J are injective. For a generated T one recovers each full argument from its stored first label and second child. The same applies to a generated D. These claims concern visible values in G alone. An arbitrary constant with second root T may not be the V of any two valid elements, and no such decoding of a constant is used.

For each v in G form a representation R(v). If invisible, use the literal constant v. If a token, use its variable. Otherwise apply the recovered operation to the representations of the recovered arguments. This recursion is well founded. Take a shortest expression generating v, measured in nodes. Its immediate arguments have strictly smaller minimum sizes, and the recovered tuple is independent of the chosen expression. Thus equal values have the identical representation. Constants may have infinite unfoldings, but each is just one symbol here.

For *arbitrary* replacement elements at the tokens, evaluate each representation by the operations again. An induction on an original expression proves that this gives its value under replacement. The base cases are immediate. At a visible constructor the induction hypothesis supplies precisely its replacement children, even if an old exceptional comparison now collapses. At an invisible output of P,J,V or exceptional E, every child was invisible because its second tree had been stored intact. Each therefore stays constant by the induction hypothesis, so the output does too. At a collapsed E, the two argument expressions yielded the same value and therefore identical representations. The induction hypothesis keeps them equal, regardless of changes to the first argument of E. This completes the proof. In particular *every invisible result is unchanged under arbitrary substitution*. Injectivity of a token substitution is unnecessary.

**3. Crossing the finite patterns.** Simplify projections down to strings applied directly to variables. A projection of P selects a child, one on any of J,V,E returns k, and constants can be evaluated. Only finitely many resulting constants occur. Choose the reserved letters after this simplification. Let m be the maximum string length, including length zero. Split each input into P structure down to that depth, stopping at an earlier non-P root. This gives a finite pattern. In a generic instance build the specified P nodes and put distinct fresh tokens at all leaves. Replace each projection string in the polynomial by the selected P subtree expression, or by k if it descends strictly beyond a stopped leaf. The latter is correct since the leaf is non-P and L k = R k = k. This makes an expression without projections in the leaf variables. Its value for the generic instance is the original value there.

If the range is finite, this generic instance is invisible by step 1. Its expression without projections is therefore constant under every replacement of the leaves by step 2. In particular the original polynomial is constant on the pattern, because all replacements that respect its early non-P stops give the same projection evaluations as the expression. At depth m the leaves are unconstrained.

Compare two patterns differing by splitting just one earlier stopped leaf into P with two new leaves. Starting with the generic instance of the first pattern, replace that token alone by P(k,k). This gives an instance of the second pattern, since k has non-P root. Check the original projection paths one at a time. Paths outside the changed leaf select the unchanged part. Paths ending at that leaf or an ancestor select exactly the old subtree expression with the substitution P(k,k) made. Paths going **strictly below** that leaf were represented by k, and still give k because both children of the new P are k and all further projections of k are k. Thus for this particular cross-pattern substitution the old expression without projections still evaluates the original polynomial. By step 2 its value is unchanged. The two pattern constants agree. This reasoning does not assume V labels or E branches remain unchanged under arbitrary substitutions.

Finally induct on the number of missing internal P nodes relative to the full binary patterns of depth m. If positive, choose any early stopped leaf, split it as above, and decrease this number by one. All patterns therefore yield the same value as the full pattern. This includes m = 0 and zero-argument polynomials. A finite polynomial range is a singleton.

## What stronger hypothesis is still missing?

The rows are simultaneous mathematical assignments on a countable collection of functions. Each can be used any finite number of times in a system by expanding its polynomial. There is no single operation here accepting a live arbitrary function argument, computing its application and recognizing the special H row. Nor do we get a term sending arbitrary inputs injectively to the residual solutions by the counting argument. The β problem supplies these stronger constraints. The result prevents an inference using just individual rows, arbitrary comparisons, the finite-range restriction and simultaneous solutions in this specific signature. It gives no λ-term with a new count.
