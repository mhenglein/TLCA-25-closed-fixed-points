# Cost of reaching a specified tree

27 December 2026. Private C0, 8118172206, base 2d6fe3160a8816a06a16f183d0a870122a509a89. Pure β on finite terms, including under binders. Endpoints in this note are **literal** up to renaming.

## 1. Statement

Let B=λz.U be closed normal, P=B B and U[B/z]=H P literally, with H having no abstraction reduct. This includes the actual marker of heights §2. Use the same price as 8118032358. A redex L N is chargeable when one substitution of closed terms for all exterior names (surrounding binders included) makes both halves β-equal to B. A parallel step costs one if some selected redex is chargeable in the source, otherwise zero. All bounds below concern total price, allowing arbitrary amounts of free work. Normality makes B rigid, and P is a zero since the only first contraction yields H P.

For an application t put w(t)=1 if some common closing substitution makes t β-equal to P, and w(t)=0 otherwise. This only tests the whole term up to β. Different positions are tested independently. Define

    c(x)=0,    c(λx.a)=c(a),    c(a b)=w(a b)+max(c(a),c(b)).

For **every** reduction m →* t there is a reduction to exactly t at price at most c(t). There is no condition on m, termination, the original path length or normality of t. The maximum number of application nodes on a branch of t is a computable upper bound. In particular spellings that reduce to B or P cannot have unbounded minimum charge to that literal target. This does not bound d(m,P) for arbitrary m =β P. The delayed stream examples have an arbitrary *join* with P and do not have reductions to that literal endpoint once their price exceeds c(P).

A sharper statement fixes one occurrence of u in t and replaces it by a fresh free variable, writing t=W[u] with W a single-hole template. For a closed u (or using the obvious lifted variables at the hole), define

    r = c(u) + sum of w along the strict application ancestors of the hole.

There is a path from m at price ≤r to a term V[u] with one displayed u and V[z] →* W[z] openly. Thus the remaining work has a presentation independent of the chosen filling, even after replacing u by another closed term. The remaining work need not be free.

## 2. A prefix ending at a whole contraction

Follow deterministic weak head steps, that is, root contraction or descent through operators, with no descent under a lambda. A clip is a nonempty finite such path whose **last** step fires at the whole term. At its start and at every nonterminal stop, the term is an application whose operator has an abstraction reduct. This is immediate backwards from the last step. A charged head redex with further arguments cannot occur in a clip. To lose its first argument the redex would have to reach an abstraction, impossible after the joint substitution to P.

**Fusing lemma.** Any clip can be replayed as free steps followed by one ordinary parallel step, with exactly the original endpoint.

Induct on clip length, including terms in larger variable sets. A single whole step suffices. If the first step is free, prepend it to the result for the shorter clip. It remains to treat

    (λz.A) V → A[V/z] →* t,

where the displayed step is chargeable and the suffix a nonempty clip. Choose its witness σ, so Vσ =β B and (λz.A)σ =β B. Here z is fresh for σ and V. We claim the **entire suffix**, preserving its length and its final whole contraction, can be performed in A with z open.

Try lifting the head contractions one at a time. A substitution can first prevent a head step from lifting only upon reaching a term headed by a variable. An ordinary exterior variable still blocks the computation. If the variable is z, write w for this reduct of A. Then wσ reduces to U with z open by rigidity of B and confluence. It cannot be the single z since plugging B in U gives the application H P. Write w=m n with m headed by z. In reaching U from wσ no reduction crosses the application boundary. Thus U=u₁ u₂ and mσ →* u₁. After plugging V and closing by σ, the operator m[V/z] is β-equal to u₁[B/z]=H. It cannot have an abstraction reduct, whereas every nonterminal stop in a clip requires one. This contradiction proves the lifting claim. It applies also to the last step, since a whole contraction lifts to a whole contraction before the variable is reached.

Now replay the lifted clip in A by induction. Do its free prefix under the binder while the argument remains unsupplied. Its last parallel step A′ ⇒ A″ can be combined with the original supply as one parallel contraction

    (λz.A′) V ⇒ A″[V/z] = t.

This is why counting weak head contractions, even just the chargeable ones, can overstate the actual cost by arbitrarily much.

If t cannot specialize to P the clip can instead be replayed for free. Each chargeable whole step would provide a specialization to P, preserved up to β to the end of the clip. This reasoning also applies when the end is further reduced to a target that cannot specialize to P.

## 3. Exact target and one chosen occurrence

Use the exact weak head factorization of a reduction into a head path and internal reductions at the final shape (WeakHead.factor). At an application target a b, stop the head part just after its last whole step, or at the source if none exists. The remaining head part acts in the operator. Hence at cost ≤w(a b) we can reach m₁ m₂ with m₁ →* a and m₂ →* b. Replay the two subpaths recursively. To attain the maximum rather than the sum, pair the first paid rounds after independent free prefixes, then the second, and so on, padding either path by idling.

At a lambda target all head steps are free by the impossibility of exposing a binder at P. Continue in the body. At a bare variable x, the weak head path terminates at x. Any paid step with pending arguments would have to reach a lambda. A chargeable whole application L N reducing openly to x would give σ(x)=βP. Fix the witness on all other names, leaving x free. The genericity lemma for a zero supplied to a normalizing context (8117194641) now lifts both normal forms B back to the open L and N after that partial filling. This contradicts the open result x. This includes arbitrary additional free names and proves the recursion for c.

For the focused assertion follow the same proof until the selected subtree, each time leaving the other operand wholly untouched in the replay. At the subtree itself use the full cost bound. Mark the result of that replay, and the untouched sides can finish their separate reductions with this occurrence replaced by z. This gives a **single** exposed occurrence by construction, with arbitrary work beneath intervening binders permitted. No uniformity of substitutions for prices at different ancestors was used.

There is no uniform constant in place of branch depth. Starting from P, the literal endpoint Hⁿ P costs exactly n, with nested applications and no work in H. Every reduct is a chain of reducts of H ending in P. Only opening that P can extend the chain. A parallel step can do this at most once and no free step can do it. Chain length is unique since the left operator of P is a lambda. The targets here have application depth n plus a fixed additive constant.

## 4. A bound for the old field independent of all list depths

Take the actual five/three construction of heights §§2–6, with its normal generators and open field C[z] any reduct of F_K(z)=Ω K V(K,z) P. Assume the old occurrence and finished-tree facts there. Write A(h) for h such fields ending in literal P. If m can reach any A(h), then there is a reduction of price at most

    3h + c(P)                                                           (1)

to a term V₀[P] with one distinguished P and

    V₀[z] →* C₁[C₂[ ... Cₕ[z] ... ]]                                   (2)

openly for some h such fields. Conversely such a term gives an A(h) reading by plugging P. Thus (1) is an equivalent test with unrestricted *open* work at the end. At h=0 use the literal theorem.

To see this, finish each of the h exterior histories separately **while open**, then fill them. Completion is available by the cofinal finished-tree argument in heights §6. At every old node take one more full front and at every terminal take one full back, also developing old payloads. Normal generators and the untouched old occurrence ensure this extends one full parallel development. Iterating and using the parallel triangle gives a common continuation of the given exterior and a finished tree of such blocks. Equivalently first let a cofinal sequence of these completed expansions dominate the finite given path. In doing so the bottom P of the reading need never be touched. Work on keys and on nonselected sides need not be bounded.

In a finished tree every surviving ancestor of the old token in the list body is one of the following.

* A stage f f g t d z with five supplies. It repeats a whole contraction every five weak head steps after any substitution for the exterior names. It is root-active.
* A strict pending prefix of that full stage ending at the token argument. It has a lambda reduct after any such substitution.
* A child applied to the remaining tail. The child is root-active, so the complete application has exactly one permanent argument after the root-active part. This includes each tail suffix along the path through the ordered children.

Indeed a finished stage has its current token and a chain of full children applied to successive tails ending in a back generator. The historic wrapper is at the current token or in one of these children. It cannot be in an index or back generator. Partial applications that contain the current token but not the final tail are just the second case. These facts also apply to any interior element of the completed tree. The bound variables of surrounding lists never control the stage head.

None of these terms can specialize to P. The latter is β-equal to Ω K V(K,P) P with exactly **three** permanent arguments. Such arity is preserved by conversion, by successive application splitting at zeros and the persistence of root activity. Similarly the operator Ω K′ V′ outside the list has only two permanent arguments, where the primes denote actual reducts. Lambda nodes are free. The only possible contributions in one field are therefore the whole field, the neutral token v [K′,y], and h′ K′ y inside the pair binder on h′. Each costs at most one. Following the old input of all h completed fields and using the focus assertion gives (1) and (2). The bound is independent of the number of printed packets, or how far an old token has moved.

This is not a bound for reaching a finished tree including every side. A large cost can be hidden on a sibling. Nor does free substitution in (2) make its reductions price zero. It gives a uniform presentation of the work that avoids the **displayed** copy of P, including in the case of subsequent duplication or erasure in related problems. A direct criterion forbidding all future readings would still need control of arbitrary reductions in the sides and a finite means of admitting the needed off-key solutions.

## 5. Checks and limits

Cut.lean, Lean 4.33.1 by stdin and warnings as errors, includes the earlier substitution and price library. PaidMarker.Last.forbid and finish establish the lift obstruction and fusing lemma, replay and computed give the literal theorem and computable bound, and focus and stored give the open continuation for a route specified inductively. The stored conclusion is existential and gives an open reduction, without a separate occurrence count in the statement. Single occurrence follows from the construction with a fresh variable at the chosen site. Clock.rate supplies the sharp growth control. The formal hypotheses Clock and normal are precisely normality/rigidity of the half, its literal opening and the zero head. No implementation of the arithmetic programs, completed list shape, or the three-per-field count is part of that formal conclusion. These last steps are ordinary. The relevant axiom reports contain only propext, Classical.choice and Quot.sound.

Direct deterministic Python 3.12.5 de Bruijn controls use finite stand-ins for the key and numeric programs. Define B₀=B and Bⱼ₊₁=λz.I Bⱼ z. Each Bⱼ is β-equal to B, which is an abstraction. The head path from Bₙ B down to literal P has n chargeable whole steps separated by n identity supplies. For n=1 through 32 the control checks both this endpoint and the endpoint obtained by exposing all the identity supplies first under the binders and fusing the remaining steps. The first implementation miscounted a nested address, which was corrected by explicit descent through the pending operator. The second control checks the actual marked path and number of head supplies at 63 completed five/three trees with depths 0 through 6, one to three extra front steps and zero to two back steps per level. These finite controls prove no universal statement.

Question left by this test. Can the old-site cut be used with a policy admitting all solutions at the tester's off-key values, without charging for arbitrarily deep work in unrelated raw or terminal branches? A rule on just one proposed route does not yet exclude a different route through an activated packet.
