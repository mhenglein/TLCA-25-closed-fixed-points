# Reading the supply paths to a captured argument

17 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7814486848) · [Comparison](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7814813023) · [Path test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7814900649) · [Checks](../reviews/critical-supplies.md)

Two infinite runs in §6 have exactly the same stack heights, push durations and **inlined operands at every push**. Ranks at corresponding pops differ by at most one. Yet there is a slot whose allocations can send an argument to the next round in only one run. No operator with finitely many closed fixed classes can keep both terms periodic.

For any such operator this note gives two general restrictions.

1. A deep periodic cut preserves the **exact** supply rank at each exterior pop, leaving a fixed number of levels between the cut and the pop. It preserves all the longest incoming paths, including their actual sources. The same works within any fixed distance of the maximum, with a larger margin. No bound on the segment lengths or the ranks is required.
2. Prescribe any finite sequence of slots and kinds of supply. Look for an occurrence at arbitrarily high rank with bounded excess rank gain, ending in a given class of operands. Even a test on **uniformly short pushes** is possible. We prove that all periodic points agree on these tests under the saturation condition on operands in §4. No restriction is needed to test the paths alone.

These are ordinary proofs for finite terms modulo β. They strengthen the [slot theorem](slot-arguments.md) and use the [rank estimate](captured-arguments.md#8-a-different-cost-for-genuine-returns). They do not infer alignment of suppliers from that of a recipient. [TLCA 25](../research/problem.md) is open.

## 1. Objects and estimates

Use the unshared call-by-name machine of [Captured arguments §§1–2](captured-arguments.md#1-statement-in-the-undecorated-calculation). Fix a closed F of finite fixed count. Run the ordinary infinite unrolling T in any finite context, counting each application of F and the syntax of F at its own level 0,1,… . The context is at −1. For X of period d > 0, meaning Fᵈ X =β X, take T_N(X) with X in place of the remaining call from N on. Use multiples N of d. An exterior visit for N is a visit below level N. A terminal visit is one in the inserted X, including when made via a saved closure. Positions are dynamic. Two visits to the same piece of syntax need not be the same event.

At a pop, the next pending frame, if eventually consumed, gives a result edge to its pop. At each lookup of this pop's binding, the frame on top then, if eventually consumed, gives an insertion edge to its pop. We may remember which lookup gave the edge. Rank R(B) is the maximum number of edges on any path ending at B. The path of length zero is allowed. The first vertex has no restriction. Paths are ordered by actual execution. They may cross segments when we descend at a display or into a permanently saved argument in a divergent segment. A slot is the height just before the push, numbered from zero at the bottom. The height at the pop is one greater.

We recall the ingredients, distinguishing two kinds of comparison.

* In one contraction of the initial syntax delete the adjacent push and pop of the contracted redex whenever visited, and all lookups of that particular binding. Every retained pop keeps all its outgoing edges, by the actual pending frames, paired pushes and ordered uses. A direct recipient of even a **deleted** supplier survives. The supply occurred strictly inside its interval, which could not then be an adjacent pair. Thus at most one vertex of **one path** can disappear, its first. This says nothing about the total number of deleted visits. In the reverse direction the entire given path persists. Ranks at matched pops differ by at most one. The same holds for doing a given single step in disjoint terminal copies at once.
* Between T and T_N the [exterior lists](slot-arguments.md#the-entire-exterior-list) agree for N ≥ c₀. For any fixed finite address and finite relevant prefixes we can first use T_n(X) for a much larger multiple n. There the computation on those prefixes agrees literally with T, with untouched tails. From n down to N use only the fixed conversions inside the successively changing terminal regions. In either direction each exterior allocation has its own corresponding uses, paired push and outgoing edges through these *finite* comparisons. Reading an operand in two different periodic fillings uses a common finite expression in the filling, up to β, at a corresponding exterior push. Choose n separately for the finite histories, including the saved environments used en route. No single finite n is required for all addresses.

For a given B, the relevant prefixes can cover **all** its ancestors at once. In its segment go through B. On a preceding segment, go through the display or the push giving the chosen permanent descent. A later visit than that push cannot contribute a binding to its saved operand. Hence every possible prefix supplying B is finite, even if there were infinite surrounding segments. The permanence assertions at all sufficiently large n are from the exterior-list argument. Take n large enough for all these ordinary prefixes. Choose n strictly above the maximum **syntax level dispatched anywhere in these prefixes**, by at least one more period. Induction on dispatches reproduces the literal prefixes with their selected descent frames. At no point in those prefixes does T_n dispatch its own terminal. Nor can it use a supplier outside them. Within a segment every supplier acts before its recipient, and the environment stored at a descent push contains only bindings already allocated. The graph at B in this T_n is therefore exactly the ordinary one. This assertion uses **B in T first**. A pop reached only through X at each finite cut need not have any such ordinary prefix.

Two level bounds will be used. There is one g ≥ 1 such that

* a path from level l only reaches levels ≤ l+g, regardless of its length,
* any push paired to a pop at l is at most at l+g.

Use the [forward propagation proof](captured-arguments.md#2-projection-and-an-independent-reconstruction-of-the-return-argument) and [pending-frame bound](slot-arguments.md#low-endpoints-and-pending-arguments). In particular if a path starts below N−g, **all** of its vertices are exterior for N. With 2g in place of g their paired pushes are exterior too.

### Extra rank from a visit under a pending frame

Take B below p, a path from D to B of length t, and any ordinary visit of level l ≥ p while D's frame is pending, allowing D's own pop. For each integer r ≥ 1 there is a Cᵣ uniform in these data such that

    R(B) + Cᵣ ≥ t + r(l−p).                                      (1)

Apply the [tall gate](slot-arguments.md#height-and-a-prescribed-slot) at this visit, cut at p. At the protected lookup the additional frame has the whole old stack below it. Its ordinary image has a peak at least r(l−p) minus a constant above the original height. The pop of the image of D's frame is ordinary, by the pending-frame rule. Follow its matched outgoing path of t edges. It ends at B itself since B is exterior. Every frame present at the peak down to that image of D must be consumed. The successive consumptions give consecutive result edges. Concatenating with the t edges yields (1). For small l−p increase Cᵣ and use the original path. This extends [the estimate at D itself](captured-arguments.md#8-a-different-cost-for-genuine-returns). It does **not** assert that the extra chain reaches the original D.

## 2. Paths which start in a terminal

Fix a ≥ 1 bounding the number of single β steps in a chosen conversion between X and Fᵈ X. Include steps in both directions in this budget. Let N ≥ max(p,c₀) be divisible by d and take B of level below p. Write R for its rank in T. For every integer r ≥ a there is a Cᵣ as in (1) such that a path of length L to B **starting in the N-terminal of T_N(X)** satisfies

    R + Cᵣ + a ≥ L + r(N−p).                                    (2)

R on the left is the **ordinary** rank. We have not assumed the two ranks agree.

Use the T_n prefixes in §1 and compare upward from N to n in blocks of d. B persists. At each step transport the path still present. If its first vertex disappears, delete just that vertex. If nothing disappears, the original start still belongs to the region beginning at N. All operations were inside it. The transported path ends at the prescribed B, whose identity in T_n is fixed by the exterior order. Hence its start belongs to one of the reproduced prefixes of §1. In particular it cannot have followed X into the n-terminal. In those prefixes every dispatch in the N-region has an ordinary level at least N. Use (1) at that start with t=L.

Otherwise consider the **last step that deletes a vertex** of this path. Say it belongs to the block from K to K+d, with K=N+i d and i ≥ 0. Let D be the vertex immediately after the deleted vertex on the path and t the remaining length from D to B. D may be B itself. At most a(i+1) vertices in all have disappeared, so

    L ≤ t + a(i+1).                                             (3)

A dynamic redex may have been copied unboundedly many times. The reason for (3) is the one-path statement of §1 at each step. Every vertex from D on now survives through the rest of the comparison.

The deleted supplier delivered to D either at its pop or at a lookup. In both cases the delivery was in the changing K-region, strictly between D's push and D's pop. For a lookup, the occurrence bound by a deleted binder belongs to that region too, even if the binding was saved on another segment. This is where the fact that the terminal conversions act on entire closed subterms matters. The next retained visit after the erased group is still in that region. It enters the body or operand of a contracted redex, possibly after the deleted lookup. D's frame is still pending there, allowing this very visit to be D.

Here is the syntax argument for the region assertion. Colour all syntax in the closed K-tail, including any saved copy, and no outside syntax. A selected contraction is wholly inside the colour. An erased adjacent pair is followed by entry to its body. An erased lookup is followed by entry to the operand saved by that very pair. Both roots have the colour. For the possible pair followed by such a lookup use the latter rule. This concerns the first retained dispatch, before any further jump to an exterior closure. Saving a closure and later descending into it keeps its syntax colour. Other bindings in its environment need not have the colour. The same argument applies when a block changes syntax wholly within a smaller tail, leaving the split at K untouched.

At every subsequent step keep this visit if retained. If it disappears, use the next retained one as above. It is still in the K-region since all further conversions act inside it. It cannot go beyond D, whose pop survives. In reverse use the retained preimage. Thus in T_n there is a visit in that region with D's frame pending. D lies in the finite history of B there. The visit is in D's own segment no later than D, hence in the same finite history. It is outside the n-terminal by our choice of n. The K-colour there consists exactly of levels K through n−1. Thus this is an ordinary visit at some l ≥ K. It need not itself be a pop. This proves the assertion about the frame without identifying a new supplier of D. Applying (1) to the preserved suffix gives

    R+Cᵣ ≥ t+r(K−p) ≥ L−a(i+1)+r(N−p)+rid.

Since rd ≥ a, this proves (2). We used only the loss in the direction N to n. The converse does not need a bound on the location of the first deletion in the opposite direction.

## 3. What becomes exact

Take any δ ≥ 0. For B below p choose N with

    Cᵣ + a + δ < r(N−p),             r ≥ a.                      (4)

Then the ranks in T and T_N(X) agree exactly. The paths with length at least R−δ coincide in the following sense. They correspond one for one, with ordering, slots, edge kinds, ordered supplying lookups and sharing. With g more levels of margin all their vertices are exterior for N.

Indeed any ordinary path of that length has its first vertex below N by (1) at the vertex itself. An exterior start persists in the comparison from n down to N, and then so does the whole path by forward transport. Thus the new rank is at least R. Conversely, every path in T_N of length at least R−δ starts outside the terminal by (2). It therefore persists up to n, so its length is ≤ R. For both directions, the common exterior start and the ordered outgoing incidences give inverse maps. In particular a retained path cannot have two different continuations with the same specified lookup choices that both purport to be its image. This comparison need not align arbitrary other suppliers.

More precisely put

    b = floor((Cᵣ+a+δ)/r).

The ordinary start is at most at level p+b, by (1) or by being below p already. All its forward paths, including other continuations, stay at levels ≤ p+b+g. For N > p+b+2g all the paired pushes are exterior as well. For components on those paths we can therefore read common expressions as in §1 on any finite list of periodic points, choosing a common multiple for N beyond their respective margins. One can impose exactness of ranks at **every** vertex in these paths by also applying (4) with δ=0 and p replaced by p+b+g+1. All these constants are uniform in B and the path. They are not bounds on the ranks themselves.

The use of δ matters for the actual input X. Comparing X with the N-level expression costs at most aN steps. Each direction can lose at most that many initial vertices of a path. For example, at a pop in the surrounding context, all remaining vertices on a path with original length at most δ short of the maximum give a path at most δ+2aN short of the new maximum. This error growing with N does not invalidate (4). Choose r > 2a first and then N sufficiently large. Thus near-longest paths to a specified context pop match on two actual periodic inputs up to loss of a bounded **initial** portion. The bound is uniform in the context. The exact equalities concern the cut, before the last fixed conversions.

## 4. A test without specifying an exterior pop

Use ∼ on closed terms as in [the slot theorem](slot-arguments.md#1-two-tests). It is the congruence generated by β and all pairs of positive-period points at each operator with finite fixed count. Fix any union A of its classes. For a path with first pop U, last pop V and length m define its defect to be

    R(V) − R(U) − m.

It is nonnegative and is the sum of the excesses R(next)−R(current)−1 on its edges. Each subpath has at most the defect of the whole path.

Prescribe a finite nonempty word of slots and the edge kind between each two consecutive slots. Result edges have to go down one slot. Insertion edges may use any slots. Work in one specified segment, including a segment which never ends. Other earlier segments can supply it. When inspecting operands after a descent use fixed common closed fillings of the opened names, without changing the computation. The test asks the following.

> Is there a sequence of paths with these slots and edges, with final operand in A, starting ranks tending to infinity, and defects bounded by one constant?

One may also require that every vertex's own interval from push through pop have length at most one constant. The constants are existential for each test, not prescribed in advance. No operand condition is imposed if A is the entire quotient. With just one slot this tests individual high ranks, possibly at pushes of bounded length.

**Path theorem.** The answers are invariant under ∼ at corresponding finite addresses. This includes either duration convention. The assertion is about finite words of any chosen length. It gives no uniform defect constant for all words.

### Projection at a fixed cost

Through q elementary steps every such path with starting rank ≥ q survives entire. Before each deletion step its starting rank is positive, so that vertex has a supplier and cannot disappear. Follow only outgoing edges after it. Every vertex rank changes by at most q, so defect changes by at most 2q. All the slots and edge kinds persist exactly. The paired pushes and all their operands persist, with the latter β-equal. Duration increases by at most a factor 4ᵠ by the [interval comparison](slot-arguments.md#long-pushes-through-a-fixed-conversion). These observations already prove the result for β. This is why a bounded starting rank alone would not be a useful test.

### A bounded set of levels at the lowest heights

For one generating replacement use T in the given context. Suppose the levels visited at heights ≤ k in the chosen segment are bounded, where k is the **least** slot occurring in the word. Choose p large enough to include all ordinary pushes at k and their paired pops. This uses the pairing bound of §1. By the [minimum argument](slot-arguments.md#4-proof-of-the-slot-theorem), every such push and pop in either sufficiently deep cut is an ordinary one in this range, with no additional pushes at k.

Take a common a for the two periodic points X,Y. Suppose the test succeeds at X with defect bound δ. For fixed N divisible by both periods, pass sufficiently late paths to T_N(X) by the fixed comparison. Their starting ranks are unbounded still, and the defect bound is now Δ = δ+2aN. Take D on the path at slot k. Extend the prefix ending at D backwards by a longest path to its first vertex. The resulting path to D is at most Δ short of the maximum at D. This also works if D is the first vertex.

Choose r > 2a and then N sufficiently large for §3 at D with defect Δ for both points. In detail take the larger Cᵣ of the required constants, and b as there with Δ replacing δ. The expression N−p−b tends to infinity. Thus N > p+b+2g and the extra exact-rank margin with p+b+g+1 and zero defect are available together. We conclude that the extended prefix corresponds to an ordinary path, with its first level at most p+b. Its original continuation from D through the rest of the specified word corresponds too, by the outgoing rule. All the vertices reached from its start are below p+b+g+1. Therefore their ranks are exact in **both** cuts. The paired pushes are exterior. For each of these intervals lengths in the two cuts are within a fixed factor by the [terminal-work estimate](slot-arguments.md#cost-of-terminal-work-between-exterior-endpoints), enlarging N so that the margin above p+b+2g suffices. For each final operand the two readings come from a common expression on X and Y up to β. Hence membership in A transfers.

The paths thus occur in T_N(Y) at unbounded starting rank and bounded defect. Return to Y by one fixed conversion, using the projection paragraph again. The same argument works in reverse.

## 5. Forcing a whole word at a high visit

It remains to treat unbounded levels at heights ≤ k. Some height s ≤ k has visits at arbitrarily high levels. If A is empty the answer is negative. Otherwise fix P in A. We force the prescribed path at those visits, including the optional bounded durations.

Split the word into runs of result edges, with one insertion between successive runs. A run i starts at slot bᵢ and ends at slot aᵢ, with bᵢ ≥ aᵢ ≥ s. Number the runs 0 through u. The following defines finite syntax, not an extra evaluation system. Use separate fresh names for every row.

* A binder Cᵢ abstracts xᵢ,ᵦᵢ through xᵢ,ₛ in **descending** order, one variable for every slot from bᵢ down to s.
* Its argument list Lᵢ, in that same order, has I at every position except aᵢ. There put Cᵢ₊₁ for i < u and P at i=u.
* The body of Cᵢ for i < u is the variable at aᵢ applied to the list Lᵢ₊₁. The body of Cᵤ is the term M to be continued.
* With K = λq v.v, the whole gate is G(M) = h t (λv.v L₀) C₀, with fresh v, label t and h valued at K. Here v L₀ means v applied to the list L₀.

Every definition on the right uses higher row indices only, except the final continuation M. There is a single occurrence of each row and of M. With h set to K the gate reaches M without touching the old s frames or examining P. It also works over any other stack, with the same relative offsets. The pops from bᵢ to aᵢ follow successive result edges. After the unused lower slots of that row have been cleared, the variable at aᵢ is looked up under the next argument list. It supplies the pop at bᵢ₊₁ by insertion. Thus in the gate all selected vertices have exactly the requested slots at base height s.

For example at s=0 a single insertion from slot one to slot two can use

    C₀ = λx₁ x₀.x₁ P I I,      C₁ = λy₂ y₁ y₀.M,
    G(M) = h t (λv.v C₁ I) C₀.

The pop at x₁ supplies y₂, although it is x₀ that pops in between. The pop at y₂ captures P.

Decorate each syntax node of F as in [the earlier construction](captured-arguments.md#3-delaying-every-node-with-a-captured-argument), using this gate in place of the original one. Use

    Dₜ = λd h.G([F] (d d h)),            Sₜ = Dₜ Dₜ K.

One setup and removal of the inserted gates gives F Sₜ by reduction, with the new call left intact. In the halves all applications introduced in the rows have variable heads. Only P and the labels can contain internal redexes in the half. Distinct normal labels give inequivalent halves, by the rigid second bound head h with first argument t. Avoid the at most one tag for which Dₜ =β P. Choose a pair of distinct remaining tags with convertible solutions by finite count. Fix a positive bound c on the single steps from each to a common reduct.

### Why the rows have ordinary partners

For each ordinary visit at level j in this decorated tail there is one actual line of setups d₀,…,dⱼ. To see this annotate a closure on entering a half with its new pair of dynamic bindings d,h and their parent line. A call through the original Dₜ Dₜ K starts a line. The recursive call in that half is d d h in the environment of **that** entry. Dispatch of this expression creates a new setup, with the previous line as parent. It increments the ordinary level by one. All children of [F] and their row continuations keep their creator's line. P and the labels are never entered. Saving an argument preserves the annotation with its environment. Looking up a variable resumes the annotation of the stored closure, even if that line is different from the current one. The same rule applies when descending to a saved argument. Opening a displayed binder only adds a fresh rigid name. A completed gate returns to M with exactly the old stack and the original environment up to unused fresh bindings, so deleting the gate's work recovers the old continuation. These cases give induction on every finite history. Two copies may start different new lines with the same parent. Unused copies require no visit. In particular a visit with large syntax level comes from a line of that length, regardless of the order in which other copies were dispatched.

At relative level j in the source, dⱼ has rank j via the d alias chain. The setup hⱼ has rank j+1. For the first equality, the only deliveries to the d pop are the lookups through earlier d bindings, with no deliveries at level zero. At the h frame only d supplies by result. The operand at dⱼ is the half. For j ≥ c this pop survives, as does its own half up to reductions in P and the labels. Use the protected-syntax argument of [Captured arguments §3](captured-arguments.md#surviving-setup-means-surviving-syntax).

It must match an **ordinary** pop on the other side.

* Compare the **functions at the pops** after closing earlier bindings, independently of their operands. The opposite half has the wrong tag. The h setup has one leading binder and head its bound variable. The two functions at K are λq v.v and λv.v, respectively. The first has no argument on its head under the two binders, while the protected half has three. The second and the launch function λv.v L₀ have just one leading binder with a variable head. These differences persist under reduction. The argument of the first K pop is the label, which we do not use for this exclusion.
* At an artificial row binder with supplied I or P, compare operands. Neither can equal the half. A binder supplied with the next row is exactly the selected x at a nonlast run's end. After inlining earlier parameters its body after all remaining binders is headed by the **first** of these remaining variables. The half has two leading binders and head the second. Thus the row binder cannot have that class, whatever the other entries do.

For an opposite ordinary high binder, apply the same generation induction on the opposite side. Its own setup d at level ≥ c survives. In one initial contraction the closed half entered at that setup can be moved or copied, or changed within P or its labels. Contracting its application would erase the setup. There is no other redex inside the half, including inside [F], since the operators introduced there have variable heads. Induction through the comparison therefore keeps intact the ordinary syntax lexically inside that entry, even if entered later from a saved environment. This is a claim about initial syntax before inlining dynamic bindings. An ordinary high binder has a gate application right under its first lambda, whereas d has a lambda there. Hence d matches only within one bounded ordinary band. It cannot match an exterior visit, which aligns with itself.

Here is the full chain. Use distinct names in K = λq u.u and the launch λv.v L₀.

| From | Supply | Pop receiving it | Argument at that pop |
| --- | --- | --- | --- |
| dⱼ | result | hⱼ | K through aliases |
| hⱼ | insertion at its gate lookup | q | t |
| q | result | u | λv.v L₀ |
| u | insertion at its lookup | v | C₀ |
| v | insertion at its lookup | first row binder | first member of L₀ |

At an ordinary partner all pending frames are ordinary. A partner of an ordinary binding's lookup in this argument is determined by the ordered uses of that particular binding. Each corresponding lookup on the ordinary side has only ordinary frames pending. Thus starting at d's ordinary partner and following the table gives ordinary partners all the way to row zero. Following the prescribed results and insertions proves that every selected vertex and its paired push have ordinary partners. This uses forward transmission of an **ordered lookup belonging to its dynamic allocation**. It is valid also for an insertion from a binding saved under other binders.

In the source the first selected pop has rank j+5. The tag receives hⱼ and possibly older h aliases, followed by the second K binder, v and the first row. Each selected result raises rank by one. Each selected insertion is the only supply to that first frame of the next row, so it also raises rank by one. Thus the last source rank is j+5+m for m prescribed edges. On the other side the rank of the last pop is at most j+5+m+c, even before deleting the extra gate work. For the lower bound, d_c through dⱼ are retained, match ordinary vertices, and give an ordinary path through the first selected pop. All these edges persist on removal of the administrative work, which never uses an original frame or binding. Thus the ordinary starting rank is at least j−c and the ordinary defect is bounded. All the selected vertices have bounded level by the forward level bound from the partner of d_c at cut zero. Their durations are bounded as well, since the gate before M has fixed length apart from the h lookup chain **before the rows**.

The extra v is essential to that last assertion. With the shorter gate h t C₀ L₀ the initial arguments of row zero would be pushed **before** the j+1 lookups through h, making the first durations unbounded. The given v delays those pushes until after the entire h chain. All selected source intervals therefore have a fixed bound. Projection can enlarge this by at most 4ᶜ, and discarding administrative work in the opposite source can only shorten them.

The final operand on the ordinary partner's side has the reading B(S) =β P with S the tagged solution on that side, by [erasing the gates in stored values](slot-arguments.md#which-operand-is-stored). Here h inlines to K, each complete row gate reduces to its continuation, and the stored recursive call becomes S. Reading commutes with extension by a saved operand and with subsequent lookup. At a descent retain the same saved closure or open the same fresh name, then use the prescribed common closed fillings.

Choose one cut N divisible by both periods with the margins of §3 above the fixed bounded band. This N works for every selected path. For **each** finite history choose an auxiliary larger multiple n above that whole history. Use B at depth n, since Fⁿ S =β S and Fⁿ X =β X for the chosen periodic X. By §3 the selected vertices have exactly the ordinary ranks in T_N(X) and the other cut, and durations remain bounded by §4. The final operand in T_N(X) has class B(X) by exterior projection from n. It still belongs to A since S and X are related. The final fixed conversion to that periodic input preserves the claim by unbounded starting rank. Both inputs therefore answer yes in this case, even under the optional bound. This proves the path theorem on generators and hence on finite chains.

## 6. Identical operands at every push

Write (x₀,x₁,x₂) = (a,b,c). Let f interchange 0 and 2 and fix 1. For any one closed N set

    Dᵢ = λa b c z.x_{f(i)} a b c z,
    Vᵢ = Dᵢ D₀ D₁ D₂ N.

These are literal finite terms. The choice of N does not affect any of the following path calculations.

The run of Vᵢ advances to V_{f(i)} in four head steps. Every round pushes z, c, b, a in that order (the initial round uses their actual values). Then it looks up one of a,b,c along earlier aliases. At round j, numbered from zero, there are j such lookups, each of the very same letter. Then it consumes the four frames in reverse order. Nothing else happens. In particular the runs of V₀ and V₁ have

* identical sequences of visit kinds, pushes, paired pops, heights and durations,
* identical inlined operands at **all** pushes, namely N, D₂, D₁, D₀ by slot,
* no display or permanent push, with maximum height four.

The lookup identities and the operators need not agree. A lookup under the new a frame comes from the chosen letter of an earlier round. Let rⱼ be the rank of the a pop. The remaining ranks in order are rⱼ+1, rⱼ+2, rⱼ+3 by result. With iⱼ the active half at this round,

    r₀ = 0,                     rⱼ₊₁ = rⱼ + f(iⱼ) + 1.

Indeed all lookups en route to that next half supply the next a frame. Their highest rank comes from the most recent allocation of the letter. Thus rⱼ = 2j+(j mod 2) in V₀, and 2j in V₁.

Use one insertion edge, from slot two to slot three, with no operand filter and no duration bound. In V₁ the previous b pop supplies the next a pop at every round, with defect zero. In V₀ no b is looked up, ever. Hence

    V₀ ≁ V₁.

This rules out even a finite chain of the indicated replacements, and in particular common periodicity at any finite-count F. Equality of all the operand records, including their precise times, does not decide this test. We do not claim all tests using **operators** would agree.

### Arbitrarily many choices

In fact use q ≥ 2 letters, slots q through 1 in descending order in the binder, and the same additional slot zero for z. Take any map f of the indices 0 through q−1 to themselves. Use Dᵢ with head x_{f(i)} applied to all the arguments, and Vᵢ with the common list D₀,…,D_{q−1},N. Then

    Vᵢ ∼ Vⱼ    iff    Vᵢ =β Vⱼ    iff    i and j eventually reach the same cycle of f.

On the same cycle the head steps give β-equality after possibly different numbers of rounds. For different cycles take a letter on the first cycle but not the second. At each sufficiently late transition to that letter, its latest allocation supplies the next first frame with defect zero, and ranks grow by at least one per round. In the second run there are only finitely many such transitions. The path test separates the two. This gives as many different ∼-classes as desired with the same complete operand sequence.

### Persistent data

The example can be put beyond simple generation and recurrence tests. Let U = W W be the [C007 generator](../research/claims/C007.md) and take N = Ω U. In any Vᵢ with a fresh variable n in place of N, no reduct loses n. Indeed a sufficiently long slot-zero push survives the finite reduction and has operand β n. In a term without n that is impossible by substitution and confluence. With N filled in, no reduct of N supplies a binder, so reductions lift to the open term with all remaining n's replaced independently by reducts of N. At least one such copy remains. The same reasoning works after advancing all surviving copies internally, keeping marks.

Every representative of Vᵢ therefore generates every closed term. Join to the literal representative and use the surviving generator. No representative is recurrent. At the common reduct first grow every surviving U copy so that all of its later reducts exceed the size of the proposed recurrent representative, using C007. No subsequent reduction can lose all these large marks. Thus the two simple tests on the original terms do not explain the separation. The additional factor Ω J(x) from [the hidden field example](slot-arguments.md#6-two-hidden-fields-with-all-rates) may be supplied as another ignored argument of Ω U if independent closed fillings of a needed variable are wanted.

## 7. A failed cut, and the remaining gap

Consider the calculation

    (λe.(λk.k) ((λp.end) e)) I

at a fresh rigid end. When control enters the closed identity λk.k its only access to e is through the pending argument. That frame is consumed and its value entered by lookup. Only then is the p argument saved. Opening k in **that later saved value** does not erase access to e. Even opening e and k together yields the name of e, not that of k. Thus a proposed argument cutting every earlier dependence by opening the consumers of the stack at entry fails. A direct demand of a saved closure can have already transferred control into the old environment. A surviving lookup history, or an argument excluding all such intervening uses, is necessary.

The path test reads some of that history. At a shallow recipient the exact comparison controls whole almost longest paths, not low-rank suppliers with unbounded defect. At a deeply revisited height all finite slot words can instead be forced, even at bounded durations. The open problem includes the case when every difference is in the data carried through identical histories. These tests do not make such data into new fixed points or prove β-equality of terms with identical answers.
