# One depth for changes above a fixed tree

14 December 2026 · [A125](../research/approaches/A125.md) · [Plan](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/138#issuecomment-7703247042) · [Lean](../formal/FrontierResearch/UniformViews/Cone.lean) · [Checks](../reviews/A125.md)

## 1. Results

Suppose the closed operator F has finitely many closed fixed classes modulo β. Work with all closed inputs including those without a normal form. Let S be a fixed point. Write T(X) for the Lévy–Longo tree, using the [C004 views](../research/claims/C004.md). It shows a binder as soon as it is visible, even over divergence. Write ≤ for extension of partial trees, with bottom least. Let Ω = (λx.x x)(λx.x x).

**There is a single b depending only on F.** For every n ≥ b the following results hold.

1. If T(S) ≤ T(Y), then T(Fⁿ Y) = T(S). More generally, suppose T(Y) and T(S) have a common extension. If T(Z) contains their common part, then T(Fⁿ Y) ≤ T(Fⁿ Z). The same inclusions hold after any closed observer H. In particular a compatible Y can give **no extra observations** beyond S.
2. Take any closed J for which J Ω agrees with S on every finite view under every closed observer. In the literal expressions H(Fⁿ(J X)), changing X to any other closed term preserves **the exact minimum number of parallel β-rounds** to every view, including failure to show it. This works simultaneously for all H,J,X and views. It suffices that J Ω agree in this sense with some point of [D₂](visible-recursion.md#1-two-tests-for-infinity).
3. There is a test with a different hypothesis on J. Suppose J P agrees with a point of D₂ under all closed tests for reaching a binder. Consider G(x) = H(Fⁿ(J x)). If reaching a binder changes truth value with x, then G has a closed right inverse. More precisely, for a unique number k found in §4, G on k nested constant functions around z gives z, and **P supplied with k arguments can give every closed term**. For P with no abstraction reduct the change is impossible at every k.

The first result is an ordinary tree argument. The second and third are checked in Lean. The bounds use the same kind of collision. Violations at unbounded n imply countably infinitely many fixed classes.

Here D₁ is the intersection of the images of all finite powers of F and D₂ is the intersection of the images of D₁ under all these powers. By [A106](visible-recursion.md#1-two-tests-for-infinity), the points in D₂ all have the same tree and the observation statement there allows the depth to vary with the requested view. Here one depth controls all views on the indicated families. Whether one depth already gives the tree of S at Fⁿ Ω for arbitrary F with finite fixed count remains open. The results below show that this would suffice to give the same tree on **every** input at a later common depth. Even identical trees leave room for distinct β-classes. [Q001](../research/questions/Q001.md) remains open.

## 2. The axes and a failed shortcut

A finite count forces a collision in [C012](../research/claims/C012.md). For one resulting fixed point S₀ there is a b so that for each n ≥ b there is a two-variable term M with

    M(x,S₀) = Fⁿ x = M(S₀,x)            for every closed x.                  (1)

The anchors in the two slots can be taken equal by the collision. Equalities are β alone. All fixed points and all second-deep points have the same finite observations in all closed contexts by [A106](../formal/FrontierResearch/VisibleRecursion/Main.lean). Thus in **observations** we may use S or a term with that same behavior at either occurrence of S₀ in (1).

An initial idea was that if H applied to (1) uses the changing argument as head in both equations, the unspecialized term would need two different heads. That works for the **bare** variable in [Probes.noAxes](../formal/FrontierResearch/Probes.lean). It fails with arguments. For instance M(x,y) = x (y I) has M(x,I) = x I and M(I,y) = y I. Substituting I allows the first head to pass control to the other. This is a control for the calculation with one pair of axes. It says nothing about a collision at I.

## 3. The parameter family and its times

Fix J as in result 2. If H(Fⁿ(J X)) shows a view v, both of the following show v by (1) and the agreement at J Ω.

    H M(J X,J Ω),                 H M(J Ω,J X).

In the common context C(x,y) = H M(J x,J y), both C(X,Ω) and C(Ω,X) therefore show v. By [Time.both](../formal/FrontierResearch/VisibleRecursion/Time.lean), so does C(u,w) for every u,w. The reason is that Ω never supplies a binder. Lift each occurrence of Ω in the two indicated argument positions back to a free variable. The two different free variables suffice together to expose the view already in the open context by confluence and [BohmView.twoAxes](../formal/FrontierResearch/BohmView.lean). Specialize to u = w = Ω. Changing one J Ω back to S₀ and applying (1) now gives v at H(Fⁿ(J Ω)).

To transfer time, use a free variable for the parameter in H(Fⁿ(J x)). The last observation at Ω lifts to an open observation. Given an actual computation in p rounds at X, project it to the open term as in [A106 §5](visible-recursion.md#5-recovering-exact-times-at-a-finite-depth). The projected term may hide part of a view behind an x-headed application. Since that same view occurs eventually with x free, a hidden position can only request a hole. Thus the open term has the view within p rounds. Substitution of Y preserves the computation within that budget. See [Cone.exactTime and allTimes](../formal/FrontierResearch/UniformViews/Cone.lean). This applies to the displayed syntax. A separate β-conversion of H, F or J can change the time.

## 4. Counting arguments

Write K⁰[z] = z and Kᵏ⁺¹[z] = λw.Kᵏ[z] for w fresh. Say a term shows a binder if it can reduce to an abstraction. The two tests at k are

    G(Kᵏ[Ω]) does not show a binder,       G(Kᵏ⁺¹[Ω]) shows a binder.          (2)

For any open expression with one parameter, if one closed filling shows a binder and another does not, deterministic weak-head evaluation reaches the parameter with a definite number k of arguments. To see this, follow a successful weak-head path. Until the parameter is reached, its contractions are available in the open term. A binder in the open term would persist for the unsuccessful filling. Thus the expression reduces to x A₁ … Aₖ with the Aᵢ possibly containing x. For a filling Kʲ[Ω], exposing a binder is equivalent to j > k. This proves (2), uniqueness and G(Kᵏ[z]) = z. See [Spine](../formal/FrontierResearch/UniformViews/Spine.lean), [Expose](../formal/FrontierResearch/UniformViews/Expose.lean) and [Axes.transition](../formal/FrontierResearch/UniformViews/Axes.lean).

Take P as in result 3. By the binder agreement and (1), both C(x,P) and C(P,x) from §3 pass (2). Each therefore returns z on Kᵏ[z]. Now follow weak-head evaluation of **C(x,y)** itself. It must reach either x or y, by the same argument with two variables. If x is reached, it has exactly k arguments, by the tests on C(x,P). Substitute P for x and Kᵏ[z] for y. The k arguments of P now give z by the other equation. If y is reached, exchange the roles. This is [Axes.switch](../formal/FrontierResearch/UniformViews/Axes.lean) and [Main.uniform](../formal/FrontierResearch/UniformViews/Main.lean).

For example k = 0 is impossible, since P alone cannot equal both I and Ω. If P can expose r leading binders then k ≥ r, since otherwise every result would have a binder. If P has no abstraction reduct no number of arguments suffices. The same proof on the open head of C gives argument expressions depending on z by substitution. The Lean statement only needs existence of the k arguments for each z.

### Application to ordinary representatives

For any external operation G on closed β-classes, even without computability, the following is equivalent to realization by one closed term. There are closed A,B with B t = G(A t) for every closed t, such that one A-value reaches a binder and another cannot. Necessity uses A = I. For sufficiency apply the single-parameter argument to A. Then z ↦ B(Kᵏ[z]) works everywhere. It already suffices for A to hit Ω and I. One can recover k by weak-head evaluation under the premise. This is an ordinary application of the single-parameter lemma.

In particular every closed parametrization lying in the graph of an unrepresentable settled return of [A122](ordinary-limits.md) has first coordinates all showing binders or all failing to do so. Even finitely many such parametrizations cannot cover all first coordinates. By finite avoidance, finitely many proper c.e. β-invariant ranges cannot cover all closed terms. Agreeing with G on a finite sample imposes no condition at the other inputs and so does not provide such a parametrization.

## 5. The tree calculation

This section is an ordinary proof of result 1. Work up to bound renaming, or use indices. The root of the tree of an open term is determined by weak-head evaluation.

* A binder has one child, the tree of its body.
* A variable with a list of arguments has its exact binding and list length at the root. The children are the argument trees.
* If neither appears, the tree is bottom.

These rules give exactly the finite views. Indeed a displayed non-hole view has one of the two head constructors. By [weak-head factorization](../research/claims/C019.md) the deterministic head path can be taken first to that constructor, followed by reductions in the body or arguments. Recurse on the requested subviews. Conversely such finite head computations are reductions. The constructor and its arity persist under further reductions. Two compatible trees agree in every position at which both specify a constructor. Their common part keeps those positions and uses bottom wherever either stops.

### Following a request

For a finite view in a context with marked inputs, one can query the trees of those inputs whenever head evaluation needs them. Record the input number, the address inside its tree and the answer. A successful evaluation uses finitely many queries. Replacing the inputs by any others giving the recorded answers preserves success.

Here is the detailed simulation. Keep each marked input initially as its root with an empty substitution. A suspended subtree under binders carries a substitution for its outer variables. Ordinary context contractions copy, erase and substitute in these suspensions, including in their environments. On reaching such a subtree on the head spine, query its open root, before applying its environment.

* A binder with a pending argument consumes it and enters the child with the extended environment. With no pending argument it displays the binder. To look inside it, keep the new variable fresh.
* A variable supplies its binding from the environment, or the fresh variable retained for a displayed binder. Put the children with the current environment in front of any remaining arguments. On a free head the length and binding must agree with the view. Visit the requested children in a fixed order.
* Bottom cannot be reached in a successful request for a constructor. At a hole no query is needed.

To justify the simulation one may keep the actual open subterm at each address. Its deterministic head contractions up to the reported root commute with substitution and with putting arguments on the right. The calculation cannot use an environment entry before exposing its variable. An infinite such head path would remain infinite after substitution. A finite path leaves exactly the children and substitutions just described. For finiteness, expand the current environments on paper. Steps consuming a binder are actual head contractions. Between contractions, lookups with no contraction just traverse the finite expansion of the current spine, including any chains of substituted variables. The environments can be kept by ordinary finite substitution, with no cyclic pointer. Entering the body of a displayed binder or requesting an argument descends to a smaller view. Thus the finite head computations in the first paragraph give a finite query calculation. The same reasoning interprets a successful query calculation as reductions. Internal head computations in the new inputs may take different times.

In particular T(U) ≤ T(V) implies the same inclusion in any closed context, since every successful request on U still works on V. This also explains why the common tree of fixed classes can be used in (1).

### Using the two equations

Assume T(Y) is compatible with T(S). Take any successful view in H(Fⁿ Y). By (1) and the common fixed tree, the calculations in H M(Y,S) and H M(S,Y) both succeed. Start them on the same unfilled context. Until a query differs, the next request, including its address and input number, is the same. When a constructor is requested, both answers are defined by success, and compatibility makes them identical. Thus the entire finite record agrees. Every answer lies in the common part of T(Y) and T(S).

Replay the record on H M(Z,S) when T(Z) contains that common part. The view is therefore present at H(Fⁿ Z). In particular Z = S is allowed. For Y extending S the reverse inclusion follows from monotonicity. This proves result 1. The common part itself need not be represented by a closed term.

## 6. Consequences and limits

* **One power on the upper cone.** If the tree of Fᵈ Ω already equals that of S at any d, then for every X the tree of Fᵈ X extends that of S by monotonicity. Thus Fᵈ⁺ᵇ maps every X to the same tree. Conversely taking X = Ω is necessary.
* If T(S) has only finitely many non-bottom nodes, one such d exists by [A106](visible-recursion.md#1-two-tests-for-infinity) applied to the whole finite view. The reverse inclusion at Fᵈ Ω uses Ω ≤ S in tree order and Fᵈ S = S. The same conclusion follows if S has the tree of some Fᵈ Ω without finiteness of that tree.
* If F has finitely many fixed classes and even one periodic point has a finite tree, then **every sufficiently high power** gives exactly that tree on every closed input. Take S a fixed point and use agreement at periodic points. Bottom positions still allow arbitrary hidden β-classes. For example Ω and Ω Ω are β-inequivalent but have the same tree.
* The two tests in (2) do not require a normal form at either input. For a simple violation take F x = λa.a x, and H applying n copies of I. Then G(x) = H(Fⁿ x) = x for J = I. The tests at k = 0 succeed at every n. A fixed point exists by the fixed point theorem, and result 3 of §1 would require that point to give every value with zero arguments. This recovers the known infinity test in [C012](../research/claims/C012.md).
* Equality of trees cannot settle the count by itself. For F x = Ω x every output tree is bottom. This F has infinitely many fixed classes. This follows from [C017](../research/claims/C017.md) since F is a closed λI-term. The fixed classes of λx.Ω also have bottom tree and there is exactly one.

The route to the lower bound is different. A view at S missing from Fⁿ Ω is compatible with the meet calculation. Can reductions of a repeated fixed-point probe force the entire tree of S at a finite iterate on Ω? Even a positive answer would leave the β-separation problem open.
