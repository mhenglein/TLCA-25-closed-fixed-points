# A finite-depth test with applied zeros

18 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7829328270) · [Two open maps](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7829403361) · [Depth and correction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7829944325) · [Rank](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7830246517) · [Lower bound](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7830110992) · [Review and checks](../reviews/zero-heads.md)

For instance, consider a value of the form

    λx y.Z₁ (y Z₂) (λb.Z₃ (b x))

where all three Z are closed terms without abstraction reducts. They need not be the same or have finite trees. It suffices to find **one such value of F⁶**, even at an input that will never recur. Then either a closed term injects all closed β-classes into Fix(F), or a power of F at a **free** argument has that form with possibly different coefficients. In the second case F acts on the coefficients by an open system of three equations, preserving the entire fixed and periodic counts. No decision procedure for recognizing the hypothesis is used.

Throughout, use finite untyped terms with β alone. A zero has no abstraction reduct. An open term is **blocked** when every closed substitution gives a zero. This is equivalent to divergence of weak head reduction with the free names rigid. An exposed binder persists, and a variable at the head could be sent to a term accepting arbitrarily many arguments and still returning a binder. An infinite run makes no demand on a free name and persists at every substitution. Use [weak head factorization](../formal/FrontierResearch/WeakHead.lean) to pass from arbitrary reductions to this test. In particular blockedness persists under reduction and arbitrary substitutions. On closed terms the two definitions agree.

## 1. The test

Take a finite β-normal term T with distinct coefficient variables c₁,…,cᵣ, each occurring once, and no other free names. Allow binders, ordinary variable heads and **applied** c's, including applications inside arguments of other c's. The target consists of T(Z) with each Z a closed zero. Always reason up to β. Compress leading closed applications at a coefficient into the coefficient itself. More precisely, while a first operand of a c-head contains no enclosing local name, absorb it and its coefficients into the head. At a target value the new coefficient is still a closed zero. Use the resulting T and r. In it every applied coefficient has a first operand that uses some local name when isolated. Local names in this test are bound in T but free in the operand under consideration. Occurrences inside a nested binder that refer outside the operand count.

Read the ordinary visible tree down to the **first** coefficient-headed spine on each branch. At such a spine replace the whole application, including all its operands, by one hole. Count v binder or variable-head nodes in the resulting tree D, one per node regardless of arity. Let m count its holes. Separately, let q count the maximum number of times on a path through **all** of T that one enters an argument of a coefficient head. Entering any one of the operands of the same spine costs one in total. Passing through a bound variable head or binder is free. For the initial example v=2, m=1, q=2. A bare coefficient incurs no charge.

**Theorem.** Let F be any closed operator. Either of the following suffices.

* F(T(Z)) = T(Z′) for any two tuples of closed zeros, possibly different.
* Fᴺ x = T(Z) at any one closed x and N ≥ v + m(q+1) + 1. This covers an entry of a complete backward history, even just an element common to all power images.

Then at least one of these conclusions holds.

1. A closed λ-term injects the entire closed β-quotient into the closed fixed classes of F.
2. There are a system G on r rows, a tuple E and a delay d≥1 with all the following equations **on free inputs**.

       F T = T G,          E F = G E,          T E = Fᵈ,          E T = Gᵈ.     (1)

   Juxtaposition here means composition. G takes zero tuples to zero tuples. Every component of E and Gʳ is blocked, with the input free. Every Fⁱ with i≥d therefore has the target shape on all closed inputs. For any observer H the first finite i with H(Fⁱ z) convertible to a term without the free z, if it exists, is at most d+r.

The empty product has one element. For r=0 the second conclusion says that a power openly returns one normal form. For a single bare coefficient at the root the theorem can give only a description of the original zero-valued problem. With one closed normal coefficient-free fixed point it recovers the normal-point alternative. Nothing asserts the two conclusions are mutually exclusive.

In (1) use coordinatewise β and finite tuples of terms. Church packing and projections realize the transfers by closed terms. On fixed classes T and E are inverse. On complete histories xⱼ=F xⱼ₊₁, send x to the history with entries E(xⱼ₊d), and in the other direction use T entrywise. Both composites are identities by (1). The same proof on bi-infinite periodic histories preserves **exact** periods. These calculations persist in every further congruence, without using cancellation in the larger theory.

## 2. From one transition to open equations

First assume the two-tuple premise. The following facts use the actual reduction paths.

**Projection.** At the right-hand term all reductions take place inside coefficients. Every skeleton binder, variable-headed spine and coefficient application remains. Compare at a join and follow the input occurrences of Z on the left. They may be erased, copied or reduced internally, and can never supply a binder to an outside redex. Each surviving mark is a closed zero. It must lie inside or at an output coefficient. A binder is impossible. A local head, even with arguments, is open. Any nonempty application prefix starting at an output coefficient contains its first operand, which still has the indicated local name. This is where compression matters.

Replace the input marks by their separate cⱼ and replay the left path, skipping all reductions inside them. The outer skeleton at the end is exactly T. In a coefficient position the result depends only on c, since the old subterm there was closed and the marks are closed. Call the new coefficient Gᵢ(c). Thus

    F(T(c)) = T(G(c)),              G(Z) = Z′.                              (2)

For the second equality restore Z on all surviving copies and advance to their previous internal reducts. There is no claim that a right-hand occurrence is a residual of the input occurrence bearing its number. The formula T is injective on tuples of blocked terms, also with external parameters. Indeed by induction on T every reduct has the same skeleton. For an application its operator is headed by a variable or an inert coefficient, so no contraction at that application is possible. For a lambda pass under the binder. A join therefore compares the two children at each application separately and keeps the enclosing binders. Comparing at each coefficient gives equality before any of its extra operands. This proof also works for arbitrary zero tuples with no substitution into their free letters.

**Heads.** Inspect each Gᵢ at free c. No binder can appear by (2). The head computation either diverges or reaches cⱼ with a finite stack, possibly empty. In the latter case draw i → j. In particular G preserves zeros. A directed cycle gives the injection of [Permanent cuts §3](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/e6b7ede04a6254414037887324e965652763b293/notes/permanent-cuts.md#3-the-injection-on-a-cycle) with no state arguments. Use that construction on the **whole** list, including every off-cycle row inside operands. At a common selector dispatch it translates each occurrence of a row variable to its recursive call carrying the same last tag, also inside operands of other calls. All rows are solved simultaneously. The tagged solutions there consist entirely of zeros. On a cycle their head calculation continues indefinitely. Other rows follow a finite path into a cycle or diverge before reaching a variable. Thus T cancels on these solutions, giving the first conclusion for F. Without a cycle every Gʳ row at free c is blocked by following the arrows until divergence, even with the accumulated extra operands.

**Recording hidden arguments.** At each cᵢ of T insert Yᵢ applied to its full ordered list of enclosing names sᵢ. Write P(Y) for this new term and K(c)ᵢ = λsᵢ.cᵢ. Then P(K c)=T(c). Repeat the left path used for (2), now with a record at each cⱼ. The visible reading is cⱼ and the other reading is Yⱼ applied to its list of fields. Initially these are the enclosing names. Substitutions update the fields, including records inside them. The first reading cannot call a record as a binder. Thus the second reading follows the same exterior contractions, without requiring any reduction in the extra fields. At the endpoint every record outside another one is still in an output coefficient. Its other reading can now involve local names.

Abstract the i-th resulting coefficient over its enclosing sᵢ to obtain Bᵢ(Y). Then

    F(P Y) = P(B Y),               B(K c) = K(G c)                          (3)

openly. Indeed K discards every extra list under the recorded calls. For example the [finite test](../experiments/captured-arguments/heads_check.py) has a field that contains a local name and a whole call of the original input. It disappears in the visible calculation and remains in the other reading.

Every component of B has the specified leading binders, also at raw inputs. The bodies of Bʳ are blocked with all names free. Otherwise substituting K(c) for Y would leave a weak head. A head Yⱼ on a short stack gives a binder, and on a long enough stack it gives the neutral cⱼ. This contradicts Bʳ(K c)=K(Gʳ c) read at the fresh lists. No assumption on how the hidden fields are used is necessary.

Consequently P cancels on B-fixed tuples. Their bodies after their declared prefixes are blocked by Bʳ. Compare the bodies in a join of the two P outputs before the extra operands, under their binders, as for T. Abstracting back recovers the original long entries by β. This uses no η-rule.

## 3. From recorded states to the two maps

Use the [simultaneous erasure theorem](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/e6b7ede04a6254414037887324e965652763b293/notes/erasing-arguments.md#3-simultaneous-equations-with-arguments) on B, omitting every formal. Its open hypothesis is precisely the second equation of (3). A closed injection into Fix(B) transfers by P. In the other case Bⁿ(V)=K(W(V)) openly for some n≥1 at a raw free tuple V. The theorem uses an actual guarded solution and its erasure proof. Merely finding a B-fixed tuple independent of the formals would not imply the open identity.

A fixed tuple for G exists by ordinary simultaneous self-application, hence a fixed value of F displaying D by (2). Use [Erasing arguments §4](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/e6b7ede04a6254414037887324e965652763b293/notes/erasing-arguments.md#4-forcing-a-display) for D. Unless there is a closed injection, a positive power Fᵇ z displays D openly. Every such display is P(Y) up to β. At each outermost coefficient site supply a row abstracting the **whole** actual subtree over its enclosing names and then taking as many unused arguments as that coefficient has operands. Use arbitrary rows at the now discarded inner sites. Thus by (3)

    Fᵇ⁺ⁿ z = P(Bⁿ(Y)) = T(W(Y)).

Increase the power by r and use (2). This gives Fᵈ=T E with E blocked using E=Gʳ∘W∘Y. Now T(E F)=T(G E) and T(E T)=T(Gᵈ) follow by composition. Since d≥r, all the tuples being compared are blocked and T cancels. This proves (1). For r=0 use just the normal display and the empty maps.

To see the erasure estimate, write Sᵢ for the indices j where Eⱼ(Fⁱ z) needs z, meaning no reduct omits z. This set decreases by substitution. Draw a second graph j → k if Gⱼ(c) needs cₖ, regardless of its head. Then Sᵢ₊₁ consists exactly of those j with a successor in Sᵢ, by E F=G E. Indeed a substitution of zeros cannot supply a binder. Project any loss by marking those zeros, or first remove all unneeded names simultaneously using confluence, as in [Erasing observations §2](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/e6b7ede04a6254414037887324e965652763b293/notes/erasing-observations.md#2-a-bound-for-finitely-many-closed-divergent-positions). The sequence stabilizes by r. The same substitution rule on H(T(c)) determines need at time d+i from Sᵢ. This proves the bound for all H, including observers with extra parameters independent of z.

## 4. A depth bound even when layers disappear

Here is the quantitative ingredient. Allow a simultaneous substitution H with any number of rows. Each row starts with a specified list of zero or more lambdas. Its remaining body is blocked on **free** row variables and arguments. Let X,Y be any two tuples with matching literal prefixes at each coordinate, followed by blocked bodies. The lengths for X,Y can even differ from those for H. No saturation hypothesis is needed here. Use ordinary simultaneous substitution to form powers.

In any context C of all the rows consider an arbitrary reduction of C(Hⁿ X). There is a reduction of C(Hⁿ Y) to a term differing from that endpoint only by changes of blocked subterms at depth at least n, counting **only right application edges**. In the special case Y has Ω bodies, these changes are replacements by Ω, where Ω=(λx.x x)(λx.x x). In that case if the endpoint is a normal layout of rank q≤n filled with closed zeros, the changed endpoint has exactly that same layout filled with closed zeros. For this assertion no compression is required. It even holds for layouts with free names. The fillings can of course differ.

**Three readings.** Put a transparent bracket around each substituted H body below its prefix. Put a bottom bracket around each X body. A first reading replaces every outermost bracket by the closed test J=λx.D D with D=λd x.d d. Thus J applied to any one argument reaches J again. A second reading is the actual term. A third keeps ordinary brackets transparent but reads the bottom bodies as their Y alternatives, with the same substitutions. Inside each bracket require that the first reading of its *contents* is blocked. At a bottom also require the actual and replacement terms to be blocked.

Initially this holds by substitution of the first readings into the blocked bodies. Replacing whole row calls by a neutral head is unnecessary. A term has credit i if every occurrence of a bottom bracket has at least i ordinary enclosing brackets. At an ordinary bracket with credit i, require credit max(i−1,0) inside. At applications and binders demand the current credit in each child. A bottom itself requires credit zero, still maintaining the internal checks. Consequently Hⁿ gives credit n. An ordinary expression with no marks works at every credit. These clauses also describe the inductive relation `Paint` of the [Lean test](../experiments/captured-arguments/heads_lean.py).

Capture-free substitution of terms carrying the same credit preserves all requirements. When going into a bracket, weaken the substituted credit to the one needed there. The three readings commute with substitution, including under lambdas. A literal binder in the actual term can only come from an ordinary binder: strip any transparent outer brackets from the inside out, since a binder as contents would contradict the blocked first reading. In particular a β-redex never takes a binder from across a bracket. Every parallel step of the actual term therefore lifts, with the first and third readings also taking parallel steps, possibly identities. At an ordinary contraction use substitution of the premises. Within a bracket lift on its contents, retaining blockedness by forward reduction. The outside first reading skips the step, and at a bottom the replacement can also skip it. This proves the assertion for paths. It proves as well that a blocked first reading implies a blocked actual term, by closing the names, lifting a putative reduction to a binder and using the binder property.

**Where the depth is paid.** Call a first reading refutable when some closing substitution and some finite tail stack give no abstraction reduct. A blocked term is refutable with empty stack. J is never refutable. Refutability passes from an application to its left child by pushing the right child onto the stack. It passes through a binder by consuming the first stack element and including it in the closing substitution.

Induct on the decorated term. Credit i guarantees that every change is below at least i right edges, and below i+1 if the first reading is refutable. At a bottom only the first assertion is possible. At an ordinary bracket use refutability of the inner first reading to get back the unit of credit spent in entering it. At a binder use the body assertion. At an application the stronger assertion uses refutability on the left, and only the ordinary assertion on the right, where the edge itself pays one. This accounts for branches erased completely, as well as for brackets nested by copying arguments into other bracketed regions. Original application nodes can vanish.

**Why only arguments of blocked heads need count.** At Ω replacements the third reading can introduce no new free name. A change of blocked pieces preserves blockedness either way. Apply the same lifting at credit zero, reversing the pieces if necessary, and test for a binder after closing all names. Thus any stop at a closed zero stays a closed zero.

Prove simultaneous layout transfer with budget i, strengthened to i+1 if the first reading is refutable **and** the actual term is blocked. At a bracket its first reading is J. Use the stronger assertion inside, since the contents have blocked first and actual readings. At a bottom the actual term is blocked and the layout has rank zero. It can only be a stop. It cannot be a binder, a variable or a variable-headed application, and an applied zero would require positive rank. At an ordinary binder use only the ordinary assertion, and likewise at any application with variable head, which is unblocked. Both children then keep the full budget. On a coefficient application the left child is blocked. Pass the same budget down the left by the stronger assertion when necessary, using refutability on the left. Pass one less down the right using the ordinary assertion. This finishes the induction. The [checked version](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7830246517) allows an unpaid application whenever the whole application is unblocked and a paid one whenever its operator is blocked.

## 5. Obtaining the transition from one deep value

Assume the second premise of §1. We give the reduction explicitly because an unknown delay d in (1) cannot be compared with the available finite depth N.

Use the binder and bound-head splits of [Permanent cuts §§1–3](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/e6b7ede04a6254414037887324e965652763b293/notes/permanent-cuts.md#1-two-orders-of-composition). Do **not** split permanent applications. Start with the arity-zero row Y ↦ F Y, inspecting F applied to the free unknown, never F by itself. At any stage keep rows with declared leading arguments and all calls to the row variables fully supplied to their declared arities, possibly with extra operands. Inspect their bodies on free arguments and rows. Exposing a binder increases that arity by one. A **local** head is one of the row’s declared formal arguments, never an unknown row variable. A local head with k operands replaces the row by k rows for those operands, each abstracted over the old formals. Leave a row-variable head alone regardless of its stack. It is eligible only for the separate head-arrow check after the visible splits. A local head without operands deletes a row. These splits retain saturation: a reduction cannot fire a free call as a binder, and reconstruction applies each new row to its full list locally.

More precisely, if the old system is L, factor L=ρ u and replace it by u ρ. For the binder use the increased literal prefix in u and reconstruct by abstracting over the enlarged list and applying the new row to it. This works because the old expression really has that prefix. For the local head use the listed operands in u and reconstruct by applying that head to the new rows on the old formals, then abstracting. On an unsplit coordinate j the reconstruction is the identity and **uⱼ is Lⱼ**, including its dependencies. Substitute ρ throughout u. This avoids a possible [ambiguity](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7830381141) when rotating just one row.

After s splits let R be the composite reconstruction, a the composite of the u maps and L the current system. Induction by composition gives openly

    Fˢ = R a,          Lˢ = a R,          F R = R L,          a F = L a.       (4)

Initially both maps are identities. A split changes R to R ρ and a to u a. In particular fixed tuples correspond in both directions by closed operations. R is the tree so far with each leaf row applied to the full list of enclosing names. This follows by contracting the reconstruction binders, without contracting an unknown row.

At s≤N the given value must display this tree by Fˢ=R a. Every split reveals one more binder or variable head, with its exact arity in the latter case. None can be a head of an actual closed zero with extra operands. Since N≥v+1 we cannot perform a (v+1)-st split. At termination the remaining heads are universally divergent, or saturated calls to other rows followed by extra operands. On a cycle the [tagged construction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/e6b7ede04a6254414037887324e965652763b293/notes/permanent-cuts.md#3-the-injection-on-a-cycle) gives a closed injection and (4) transfers it to F. Without a cycle, after at most one step per remaining row all applied bodies are blocked even with arbitrary inputs. This follows along the head arrows, retaining every extra operand and using substitution at a divergent body.

Let m′ count the current holes. At most m are final holes of D. Each other one covers at least one of the v−s unseen visible nodes of D, with disjoint covered subtrees. Hence m′≤m+v−s and s+m′≤m+v≤N. By (4) we can read the given value as R applied to an Lᵐ′ output. Its remaining applied bodies are blocked. Thus no visible node is still missing, so the visible tree is **exactly** D, s=v and m′=m.

For m=0 the expression Fˢ is already constant at the displayed normal form. Otherwise put H=Lᵐ in literal prefix form. Let O have one Ω body below each declared prefix. For j=0,1 choose

    lⱼ = N−s−m−mq−j,                  Xⱼ = H(a(F^lⱼ x)).

Both lⱼ are nonnegative. By (4) the given value equals

    R Lʲ H^q Xⱼ.

Read the outer expression R Lʲ as a context of the rows. This is literal substitution in representatives, so §4 applies after joining each of the two expressions separately to the given T(Z). The target skeleton is unchanged by further reduction. At each join §4 gives the same T layout with closed zero coefficients for

    R Lʲ H^q O.

At j=1 this is precisely F of the j=0 class. The coefficients need not agree across the joins. Apply §§2–3. This proves the result, with no alignment of opposite histories and no comparison with the eventual delay.

## 6. Size of the threshold

The product mq cannot be replaced by a sum. Here is a family with an openly constant power. Take k≥1 and the k selectors π₁,…,πₖ. Write I=λx.x, R₀=λx.I, and ⟨a₁,…,aₖ⟩=λf.f a₁ … aₖ. Set

    h s = ⟨s π₂,…,s πₖ,R₀⟩,            A(Y) = λs.Ω (s π₁ (Y (h s))).

At free s, hⁱ(s) π₁ gives s πᵢ₊₁ for i<k and R₀ at i=k. Therefore Aᵏ⁺¹ is openly constant. It gives exactly k nested layers Ω(s πⱼ □) with the final hole filled by Ω I. This is the unique fixed value. Starting with λs.Ω at step zero, step k−1 has only k−1 layers, ending at Ω. Its compressed layout has rank k−1. These two layouts cannot agree even modulo closed zero replacements. A coefficient application with an open first operand cannot disappear at a join.

Now take m≥1 registers, with action

    (Y₁,…,Yₘ) ↦ (Y₂,…,Yₘ,A(Y₁)).

Pack by Church tuples and read the input at the m selectors. This defines one ordinary closed F. After m steps on an actual tuple we have A in each coordinate. Every input becomes an actual tuple after one step. Thus some power is openly constant, with every final coordinate the longer value. Yet the shorter layout occurs at depth m(k−1)=mq from the tuple of constant Ω rows. In this packed presentation v=m+2, counting the outer binder and head and the m local binders. The upper test asks for mq+2m+3. In particular the coefficient of mq cannot be uniformly decreased up to additive O(m+1). This is an order bound, not an exact least threshold.

The controlled depth for **detecting** a layout does not bound the eventual delay d of (1). See [the separate test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7830368775). The argument of §5 uses two finite predecessor calculations to get a real transition first.

## 7. What this removes

One need not posit a common return map, a second matching value, a coherent backward orbit, or closed coefficients before all arguments of the displayed tree. A single sufficiently deep input with the specified finite syntax supplies a simultaneous action on the actual closed coefficients, even when they contain infinite trees. The equations (1) also bound finite erasure depths one step at a time, improving the block estimate d(r+1) available from T E alone. For example a test with unbounded finite erasure times, or an action having at every depth two outputs inequivalent even after identifying all closed zeros, forces the injection under the hit condition.

There are two limitations. A closed zero as the whole target can leave the equation unchanged. Also, a blocked **open** piece can swallow the displayed application and its local operand, unlike a closed zero. A right-edge count alone does not enforce independence of the local name. Can one obtain a corresponding count reduction at genuinely open coefficients without assuming those names are already omissible? For [finite Berarducci trees](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/e6b7ede04a6254414037887324e965652763b293/notes/permanent-cuts.md) one can instead split permanent applications individually. Neither result decides [the unrestricted problem](../research/problem.md).
