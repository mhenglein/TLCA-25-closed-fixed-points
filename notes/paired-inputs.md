# Where a fixed input can still be used

15 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7726797393) · [Queries](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7727015935) · [Graph](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7727102633) · [Checks](../reviews/paired-inputs.md)

Suppose the closed operator F has finitely many closed fixed classes in λβ. Take a fixed point U supplied by the collision in [C012](../research/claims/C012.md). The following are equivalent.

1. Some Fᵏ Ω has the **ordinary Böhm tree** of U.
2. From some depth on, H[Fᵏ z] **never reaches the free input z**, simultaneously in every context H and on every computation described below. This includes infinite weak head computations and descent into arguments that stay pending forever.
3. A single power of the nonnegative integer matrix in §3 vanishes. Each row already vanishes at some power.

In particular, a finite Böhm tree suffices, even with infinite computations at the holes. In the other case the graph has arbitrarily long directed paths. The cost at the start of each such path grows faster than any fixed exponential in the length, even **relative to the cost at the end**. This applies to any periodic representative.

The main step strengthens the [first-query test](first-uses.md#first-query) to **every** query, with a restriction also on the arguments passed back. For an unsolvable fixed point [A131](hidden-demand.md#5-one-depth-for-a-tree-with-applications) already gave one depth for all Berarducci trees. Here it suffices to settle the ordinary tree from below, including for solvable points, to get one depth even for access behind divergence. Section 5 exhibits a closed operator for which the query and cost restrictions hold on the entire periodic set, yet there is no such depth. It has a closed injection of all β-classes into its fixed points.

All proofs here are ordinary. None turns absence of access into β-equality. [TLCA 25](../research/problem.md) remains open.

## 1. Keeping the input free

Use Ω = (λx.x x)(λx.x x), I = λx.x. Write G z for the literal Fⁿ z at one fixed n ≥ 1. There is a binary template M with

    M(z,U) = G z = M(U,z)                                                 (1)

by β with z **free**. Here are direct details since the statement of C012 only needs closed instances.

Take J = λa b.a b. In F replace applications recursively by j applied to the two translated children, using a fresh j, and abstract j to get Q. Then Q is normal and Q J reduces to F. Write R = λs q.q J s. At distinct closed normal tags a form

    Vₐ = λv p f.f (v v a R Q),    Zₐ = Vₐ Vₐ,    Sₐ = Zₐ a R Q.

The half is normal. The seed Zₐ reduces to λp f.f Sₐ, so Sₐ = F Sₐ. Take distinct a,b with Sₐ = Sᵦ = U. In a join of Sₐ and Sᵦ track the two initial seeds, making the one new seed at a root contraction the successor and otherwise copying or erasing by substitution. Keep generation zero initially and increment at succession. The terminal groups are disjoint because a seed has only its root redex and the two halves differ between groups.

At every seed of generation i insert λp f.f (Fⁿ⁻ⁱ⁻¹ z), taking n greater than all generations used. This respects a seed step by β, since applying the successor replacement to a R Q gives Fⁿ⁻ⁱ⁻¹ z. Other steps respect the replacement by substitution. At the start the replaced solution gives Fⁿ z, and setting z = U restores the β-class of every seed. Use independent names for the two terminal groups, restoring each in turn. This proves (1). The same argument works from a single such collision. Finiteness will be needed again for the costs.

## 2. Every query returns control

Use the [unshared machine](pointed-tests.md#1-the-cost-of-an-observation). Push an unevaluated operand with its environment, pop at a binder, and follow variable bindings one at a time. A binder with empty stack or a rigid variable gives a display. One may open a displayed binder with a fresh name, or start a new segment at a selected pending operand of a rigid head. In an infinite run one may also start at the operand of any permanent push, one never popped. Descents start with empty stack. The context may have free names and finitely many copies of the input. Take z fresh for the context.

Treat the marked U as a tree of suspended computations as in [A125](uniform-views.md#5-the-tree-calculation). At each query ask for **one** weak head constructor of the open subtree, before using its external bindings.

* At a binder consume a pending frame or display the binder. Extend the environment for its child.
* At a variable push its argument subtrees carrying that environment, in spine order with the first argument on top. Follow the binding or display a rigid head.
* If the open weak head computation is infinite, record a bottom query and stop this simulation of the segment.

Keep the address of the queried constructor, counting from the root of U, the stack height and whether it displays. For each supplied argument record its slot from the bottom and whether it stays pending at the end or forever. All addresses of a copy are recorded relative to U, irrespective of copying. A bottom query is a temporary stopping convention. The actual open divergence may add new permanent frames.

### Why both copies give the same record

An exterior β-contraction, made with the input still a free variable, preserves the query record. Delete the visits to its application, binder and bound occurrences. The application and pop are consecutive. A deleted lookup enters the substituted operand with exactly the old environment on its free names. Every other visit is unchanged up to this substitution, including each dispatch into the supplied input. The deleted visits cannot continue forever between retained ones. This is the [local replay](recurring-visits.md#1-measuring-a-run) with the extra query transitions, none of which is itself contracted. At a retained action stack heights agree, and a pending frame there cannot be a deleted push. Thus permanent frames correspond by slot, as do frame choices at displays. A descent uses corresponding stored closures. Apply this in either direction along (1).

For precision, first compare just one segment, up to a possible bottom query, with no descent out of it. In H[M(U,U)] color the two input positions separately. Reading the first as a tree and the second literally gives the first projection. The other convention gives the second. Both projections have the same queries as H[G U]. To compare with both read as trees, expose each open weak head before applying its environment. The literal internal head steps through that constructor run unchanged with any pending suffix, by substitution. At a variable head the surviving new frames are exactly its arguments. Internal pushes consumed before reaching that head stay internal. At a binder the next action is its pop or display. Thus up to the first queried bottom in either color the two readings agree on the order of queries of each color. At bottom the literal computation on the other reading continues forever in this subtree, without reaching any further external binding. Its projection cannot also have a bottom query. This contradicts equality of records. This reasoning also works if one projection has no queries.

There is consequently no bottom query. In the infinite case the literal simulation of successive queries is cofinal if there are infinitely many, since each reads a constructor. For finitely many queries the remaining literal segment is exterior to them. We can now compare pending frames at displays and in divergence, and descend at any corresponding choice. Apply the same argument by induction after each finite number of descents. The two projections refer to the same actual computation in the two-color term, including the selected earlier frames.

A displayed binder from the marked U in H[G U] would require the unique displayed binder to belong to both colors. A supplied argument still pending at a display, or permanent in divergence, would have two different owners at the very same slot. Neither can happen. A rigid name from an internal displayed binder is also excluded, as the input is closed.

**Conclusion.** At each newly requested argument subtree or root, the open computation gives a head normal form. Its entire leading binder string is consumed and every argument it supplies at its head variable is eventually popped in this segment. Indeed an infinite binder string would run out of pending arguments and cause a display. A finite one must give a variable since bottom is excluded. These statements include repeated queries and need no success of the surrounding computation.

The ordinary Böhm tree records just these head normal forms with their variable bindings and arguments, placing bottom at unsolvable subtrees. Thus any replacement providing the same answers wherever requested gives the very same external computation and the same requests. This includes every periodic point by [A106](visible-recursion.md#1-two-tests-for-infinity). It does not require identical internal costs.

### A check with repeated queries

Put B t = λk.k t with k fresh, L = λb.I, S = Ω I. For r ≥ 1 put U = Bʳ S and let D x apply x to r−1 copies of I and then L. Set

    G x = Bʳ (D x (D x S)),
    M(x,y) = Bʳ (D x (D y (D x (D y S)))).

Then D U = I, (1) holds openly, G U = U and G² z = U. In the computation after the r layers, each color receives two visits to every one of the r unary nodes. The colors interleave. The permanent operand I in Ω I belongs to neither. [A126](first-uses.md#a-counterexample-to-using-just-the-axes) gives a warning about choosing a fixed center that lacks finite approximation. The next argument uses the particular center of §1.

## 3. The graph of calls

Use the addresses p of solvable nodes in the ordinary Böhm tree of U. An address is a list of argument choices. At a node expose all leading binders one by one with fresh variables and then the variable spine. The work **at** p starts on descent from its parent and ends at this last display, excluding all work at ancestors. For the root start with the whole term. Count visits as in §2, including every display.

Perform this reading on G U. Define A[p,q] to be the number of times the work at p asks for the head normal form at q in the input tree. Count a whole head normal form once. These numbers are defined because G U = U and every such request completes by §2. They are nonnegative integers with finite row sums. Use a directed edge p → q for a positive entry. Let e[p] count the visits in the same work belonging to the exterior template G. For any term T with the required tree write c(T) for the column of its local visit counts. Then

    c(G T) = e + A c(T).                                                  (2)

Here T can be any closed term with the same ordinary Böhm tree as U. Indeed §2 gives exactly the same requests, without consulting any bottom. The displayed part agrees. There is also no new solvable node. For example follow the same segment exposing a putative new head normal form. A divergence at U consisting entirely of exterior or answered query steps persists, as does an unending sequence of displayed binders. Equivalently use congruence of the ordinary tree, which is unnecessary for the cost calculation.

For the exact count, compare a query at q on T with reading T through q by the ordinary displays. A suspension of a child is the same stored closure with bindings supplied in place of the earlier rigid names. No expression inside the child looks up one of those names as head before the first variable head of that open computation. The leading binder visits pop instead of displaying, at one visit apiece. The final rigid head visit now follows a binding at the same cost. Its new pending arguments correspond to the same stored children. All earlier lookups inside the closure, including aliases from its creation, remain. This proves (2) by induction on the finite query history. In particular an entire query occurs in a single output segment, although later calls to its children can be in other segments.

The same argument counts occurrences, not just their sums. In Gʲ U the terminal requests in the work at p have multiplicities **Aʲ[p,q]**. Each outer request at q runs the local calculation at q on Gʲ⁻¹ U with its external bindings, hence makes the requests counted by the next factor. At j = 0 use the identity matrix. The assertion for actual complete input calls concerns j ≥ 1.

### Vanishing and its quantifiers

Every solvable node p is exposed along its finite path by Fᵏ Ω for all sufficiently large k. Indeed in the finite calculation on Sₐ, cut the seeds above every generation used as in §1. The exposed constructors persist, and the finite cut gives Fᵏ Ω by β. There are no extra solvable nodes since replacing Ω by U preserves any displayed part. This proves eventual vanishing of row p. For a sufficiently large multiple k = nj the observation on Gʲ Ω never enters Ω. Thus even on Gʲ U the entire path makes no terminal request.

If one power Aʲ is zero the same reasoning in reverse gives the whole Böhm tree on Gʲ Ω. All calculations exposing solvable nodes run unchanged, and a new solvable node is impossible by the same substitution. Conversely an exact Böhm tree at Fᵏ Ω stays exact at all greater depths by replacing the last Ω with a further iterate, so one power vanishes. For the empty graph take any positive power.

Suppose now Fᵏ Ω agrees on this ordinary tree. In §2 use Fᵏ Ω as the literal input instead of U. Every required open head normal form is already supplied **without touching the terminal Ω**. To see this, follow its address in the ordinary reading of Fᵏ Ω. Reaching the marked Ω on the way to the required binder or variable would be fatal. The computation in the supplied environment uses exactly that finite internal part up to the variable, as in (2). Thus H[Fⁿ⁺ᵏ z] has no visit to z in any segment or after any permitted descent. If a first visit existed it would be at finite time after finitely many choices. A permanent choice persists since each previous complete infinite segment is reproduced with no consultation. Further unrolling at z makes no difference. Conversely absence of access gives equality of the tree by comparing the fillings U and Ω.

In particular a finite set of solvable nodes suffices by taking a maximum of finitely many individual bounds. More generally, the argument needs agreement only on the ancestor paths of actually requested nodes in §2. It covers all contexts at once. Even the unshared visits outside the terminal agree **literally** at that depth under all fillings.

## 4. A bound on paths of all lengths

Keep the finite count hypothesis. Put v = Σᵢ Aⁱ e for i ≥ 0, a rowwise finite sum. For every periodic X and every r > 1 there is a constant C, independent of j and p, with

    (Aʲ c(X))[p] ≤ C r⁻ʲ c(X)[p].                                       (3)

For the proof take the ordinary infinite unrolling, stopping at any finite cut sufficient for p. For this node the visits in block i of n consecutive F levels are counted by (Aⁱ e)[p]. Indeed each traversal of a queried node has the decomposition of (2), keeping each exterior visit in its own block. One may start with a deeper cut filled by U, sufficiently deep that the terminal is never reached on this path. Thus v[p] is the total ordinary cost at p.

Apply the [weighted visit estimate](pointed-tests.md#4-what-a-finite-list-forces) separately to the segments of p and add. Each segment is available by §3. With weight r on individual F levels, each visit in block i receives weight at least rⁱ. Hence

    Σᵢ rⁱ (Aⁱ e)[p] ≤ Cᵣ v[p].

The [periodic estimate](pointed-tests.md#3-the-weights-of-the-successive-calls) together with the same weighted comparison bounds c(X) above and below by constant multiples of v. Now Aʲ v is just the tail of the unweighted sum, proving (3). In particular a path p → … → q of length j forces c(X)[p] ≥ rʲ c(X)[q] / C. This excludes unbounded paths if the local costs are bounded on all solvable nodes, even if other parts of the tree have arbitrary divergent behavior.

The estimates do not imply a common vanishing power for positive integer matrices. The next example tests this with actual terms.

## 5. Large costs can hide arbitrarily long paths

In this section put B a = λk h.k a with k,h fresh. The extra binder h is unused. Use the following closed operator, with H(w) denoting syntax inserted directly.

    W = λg y.g (g y),                  H(w) = λg.w (w g),
    V = λd w x.w I (x (λv.B(d d H(w) v)) I),
    F = λt.B(V V W t).

Every reduct retains the unused binder in the initial λt k h.k spine. By confluence F cannot have a λI representative, since using every binder is preserved under reduction. With the shorter B from §2 and no final I in the call to x, [C017](../research/claims/C017.md) already gives infinite count.

For a unary layer B(a), the reading at the layer displays two binders and then the first variable with one argument. The first layer is numbered zero. F t supplies that layer unconditionally. To supply each next layer, the program first evaluates a delay that acts as I. It calls the current input on a receiver λv.B(…) and I. At a unary input layer the two input binders pop the receiver and I, the input variable supplies the child, and the receiver pops that child into v and supplies the next output layer. The input child is used for the following layer. This gives exactly k layers on Fᵏ Ω. Equivalently after k layers Fᵏ z reaches z with k receiver and I pairs pending, by induction through the k copies.

Every periodic point has the infinite unary tree by taking arbitrarily large multiples of its period. For such inputs all the saturated query conclusions of §2 hold already in F, even under external application. The reader finishes each query before exposing a B and leaves only its own continuation as the argument in B. In particular forcing any occurrence of that continuation simply starts the same procedure with the next input. Copying and discarding by the context are unrestricted. The matrix for G = F has just one 1 in each row i ≥ 1, in column i−1, and row zero empty. No common power vanishes. We do **not** assert (1) for this operator.

### Every periodic solution pays the delay

Let mₐ count calls to I in the delay with w implementing Hᵃ(W). Let Eₐ count visits from the w lookup with I and a continuation pending until entry into that continuation, excluding its first visit. With the actual environments

    m₀ = 2,              mₐ₊₁ = mₐ²,
    E₀ = 12,             Eₐ₊₁ = 3 + (mₐ+1) Eₐ + mₐ² − mₐ.

At an update the w lookup, pop of g and application cost three. In the outer w call replace each of its mₐ identity applications, previously costing two for pop and lookup after reaching I, by the application w g with cost 1+Eₐ+mₐ. The extra mₐ lookups follow the new g alias in the inner call. Every such call returns to its operand exactly once. This proves the recurrence, starting with the two calls in W. Thus mₐ = 2^(2^a), and Eₐ is within constant factors of (a+1)mₐ. Divide by mₐ² at the update. The ratio E/m gains 1−1/mₐ+3/mₐ² and its old value is multiplied by 1+1/mₐ. The gains are bounded above and away from zero, and the product of those multipliers is bounded since Σ 1/mₐ converges.

For any input T with the unary tree write bᵢ(T) and hᵢ(T) for costs through the first binder and in its body respectively, so cᵢ = bᵢ+hᵢ. The literal application F T gives

    b₀(F T) = 3,      hᵢ(F T) = 3,
    bᵢ(F T) = i + 13 + Eᵢ₋₁ + cᵢ₋₁(T)           for i ≥ 1.

There are three setup pushes and three pops, i−1 lookups of d, two pushes for the delay, two pushes for the receiver and I, two lookups for the input, then the receiver pop and the binder display. The input lookups are x followed by t or v. This accounts for the i+13 visits outside the delay and the input query.

If X = Fᵈ X by β with d positive, comparison through that fixed conversion gives bounded hᵢ(X). For i ≥ d it also bounds cᵢ(X) above and below by constant multiples of

    i mᵢ₋₁ + cᵢ₋d(X).

In particular cᵢ(X) is within constant factors of i mᵢ₋₁ for i ≥ 1. For the upper bound, with comparison factor K, the ratio of (i−d)mᵢ₋d₋₁ to i mᵢ₋₁ is eventually below 1/(2K). Divide the upper recurrence by i mᵢ₋₁ and induct from the finite initial part. The same estimate applies to bᵢ(X), by comparison through the binder. Equation (3) holds for this shift since ratios of successive costs tend to infinity. For any fixed r, absorb the finite initial product of ratios into one constant.

Thus even **all periodic points** have mutually comparable finite segment costs in every context. Each input reading through the first binder contributes b visits. The two remaining segments together contribute h, and either separately has cost at least one and at most the uniform bound on h. Use the same substitution argument as (2). The surrounding visits are identical. This works also up to any selected permanent push. If the input supplies this push it belongs to the bounded last segment of a unary node. In this example no claim of equal limiting rates on infinite segments is needed.

### Separate the solutions

For arbitrary closed t put

    D = λd a.F (d d a),                  X(t) = D D (Ω t).

Two steps give F X(t). At layer j of X(t) the segment through the binder contains one setup push carrying Ω t. Its length through its pop is j+4, from two pushes, j alias lookups for d, and two pops. This follows by induction. Layer zero has the initial setup. Every subsequent binder reading contains exactly the input reading for the preceding layer, with one more alias at the recursive setup. The three visits after the first binder never call the seed.

All other completed pushes in these segments have operands able to reach a binder, after inlining. At setup the other operand is D. F receives a productive recursive point. In V the self argument is V, the state is W or a lambda update and the data are the current productive input or its unary child. The delay receives I and the computation on the receiver, which reaches the next output binder. Inside the delay all iterated functions act as I on their arguments, and their pending data are that same productive continuation up to those applications. More explicitly, starting with I, closing the class of functions under w g for the states w again gives terms equal to I. Applying those functions any finite number of times to productive data preserves a binder reduct. This accounts for the g y applications in W too. The receiver and the unused argument I are abstractions, and the pushed input child has the unary tree. The corresponding fact inside the input reading follows by induction on the layer. All assertions about the child are with its actual environment. In particular no assumption on t has been made.

In a conversion of b steps to X(u), take j+4 > 2·4ᵇ. The [argument rule](long-arguments.md#1-a-configuration-preserved-by-conversion) preserves that push and its operand up to β. It must therefore carry Ω u on the other side. Cancelling the inert head gives t = u. Congruence gives the converse. This proves a closed injection of the entire closed β-quotient. The images of two distinct normal tags are inequivalent, yet every computable β-invariant classifier total on the fixed promise identifies them by [precompleteness](marked-answers.md#2-what-a-classifier-can-see) applied to its composite with the injection.

## 6. Limits

In the example, even a huge common cost at every layer cannot hide the one persistent kind of operand. The obstruction to carrying this proof over to arbitrary F is that the exterior program may itself pass terms β-equal to Ω t for many t in many different ways. The cost bound leaves room for those occurrences. The graph controls the operational part only. For example, a terminal carried forever without being looked up can still matter to β, as in [A131](hidden-demand.md#6-controls-and-the-remaining-problem).

The next question on the graph side is whether an actual finite fixed set can support arbitrarily long paths when the **open conversion** (1) must preserve both the calls and their pending arguments. Even a negative answer would require a separate argument for dependence hidden from all these computations.
