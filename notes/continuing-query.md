# No long jumps in a recursive computation

17 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7804301458) · [Comparison](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7804584027) · [Review](../reviews/continuing-query.md) · [Checks](../experiments/continuing-query/trace.py)

Use pure λβ. Suppose the closed operator F has finitely many closed fixed classes. Run the unrolling F(F(…)) in **any** context. Give the successive copies of F levels 0,1,… and the context level −1. Consider one segment of ordinary call-by-name evaluation, up to a weak head display or continuing forever.

**There is a single bound c depending only on F.**

* The level changes by at most c between consecutive syntax visits. The same holds between consecutive β-contractions even with all intermediate lookups and stack pushes omitted. The first and, in a nonempty finite list, last levels in either list are less than c.
* An argument pushed at one level and popped at another has level difference at most c, however much work intervenes. A permanent push is below level c.
* Start at any contraction at level l. Follow any chain of [supplies](open-acceleration.md#1-which-events-must-keep-supplying-other-events) to later binders. Every level reached is at most l+c, independent of the length of the chain. This last bound is one-sided.

The stronger result in §2 puts prescribed ordinary calls on **both sides** of every high visit, including in a divergent segment. It covers every range of levels below that visit. Failure gives a closed injection from all closed β-classes into the actual fixed classes of F. Nonnormal terms are allowed throughout.

These are ordinary proofs. A control in §6 has unbounded queries with bounded level changes even on successful runs. [TLCA 25](../research/problem.md) stays open.

## 1. What is being compared?

At each hole use a new copy of F applied to the next unrolling. A level consists of the application node and all syntax of that F. It does not include a variable standing for the next unrolling. Allocate the next template on demand. Every finite prefix uses only finitely many levels.

Use the [closure machine](pointed-tests.md#1-the-cost-of-an-observation). A visit dispatches one application, abstraction or variable. At an application push the argument closure and enter the operator. An abstraction pops an available argument and extends the environment. This is a contraction, counted at the level of the abstraction. A lookup visits the bound occurrence and jumps to the stored closure. A bare abstraction or rigid head variable displays. Height is the number of pending arguments **before** a visit. Each segment starts with an empty stack, initially or following descent under a displayed binder with a fresh name, or into any argument of a displayed rigid variable. We also allow descent into the saved argument of a [permanent push](divergent-cost.md#1-the-machine-and-its-observations), a push never popped during an infinite segment.

The question arose from [the stack comparison](query-schedules.md#3-comparing-the-whole-stack). Several readings of the same computation must reach programs with equivalent arguments in succession. That alone does not give a loop. For example take F = λx.I with I the identity. Each of the programs Xₐ of that comparison reduces to I. With W consisting of N nested applications of X_b to I, the state Xₐ W reaches X_b with the shorter argument of length N−1, then eventually I. Yet this later state is also obtained from X_b W by reducing just the innermost X_b I in its argument, at a cost independent of N. This is a test of the loop inference only. This F has no deep queries.

The new comparison uses one fixed reduction on the initial program and tracks **where** its effects can occur, on both sides of a visit.

## 2. The two lists of calls

Fix any tuple B₁,…,Bₘ of closed terms, possibly empty. Use

    K = λa b₁ … bₘ t.t,         r = m+2.

Here is the result under finite count. Use a c ≥ 1 that may depend on F and this tuple. Cut at level p ≥ 0. Visits below p, including in the context, are **exterior**. Work between successive exterior visits of a segment, allowing either or both boundaries to be segment ends. The last interval can be infinite.

There are two strictly increasing maps from the visits of level ≥ p+c in this interval to ordinary contractions in the same interval, one sending each visit strictly earlier, the other strictly later. Both images have levels in [p,p+c). At an image of a visit of height h we have

* height h+r,
* binder β-equal to K,
* arguments 2 through m+1 β-equal to B₁,…,Bₘ,
* argument r β-equal to the term about to be evaluated at the original visit, and the remaining h arguments componentwise β-equal to its pending stack.

For these comparisons of terms use a **single closed fixed point S** specified in §3 to finish the unrolling inside closures. Inline environments, retaining any opened names. For example a visit to a lookup uses the term supplied there, and a visit to the first application of a level can use S. In a closure at a finite level j read the next unrolling as S. Equivalently take any sufficiently long finite unrolling followed by S. All these readings are β-equal since F S =β S. The origin and height tests make no reference to S.

In particular, there are ordinary pops on both sides of each high visit within the same interior interval. This immediately bounds the first and last levels and jumps between consecutive visits. It also bounds the first and last pops and jumps between consecutive pops. For a jump with lower level l take p = l+1. A level ≥ p+c at the other endpoint would require another pop between these endpoints. For an end use p = 0.

The condition on the origin of the images matters. A computation can make a large number of prescribed calls before its first deep query by [putting trials in one initial layer](query-schedules.md#5-a-control-with-unbounded-first-queries). Here we require fresh work in each preceding range of c levels in that **same** segment, on both sides of the visit. If the conditions on the two maps, levels, heights, K and the B tuple fail for every c at one fixed tuple, §3 gives the injection. Likewise if there is no uniform bound as stated at the start of this note, use the empty tuple.

## 3. Marking all the visits

With a possibly divergent closed label a, put a gate G(M) = g a B₁ … Bₘ M at each syntax node. Use fresh names and the following finite terms.

    [x] = G(x),     [λx.M] = G(λx.[M]),     [M N] = G([M] [N]),
    Dₐ = λd g.G([F] (d d g)),               Xₐ = Dₐ Dₐ K.

Xₐ reduces to F Xₐ. Take the two setup steps, then contract the gates at g := K, leaving the new whole Xₐ untouched. This works for every closed a. Suppose Xₐ =β X_b for inequivalent closed a,b and choose reductions to a common term. Take c positive and at least the number of single steps on each arm. Such a pair exists under finite count, since there are infinitely many distinct closed normal labels. Conversely if no such pair exists, λa.Xₐ is the promised closed injection. Let S = Xₐ.

On both sides unroll the first p layers literally and fill the remaining hole with Xₐ or X_b. Do this in each occurrence if necessary. Run these **two source computations** before any comparison steps. In each we see just the ordinary visits of §1 with some extra work.

1. Entering a new interior copy performs the two setup pops, supplying d and g. A lookup of d or g takes its stored binding, possibly through aliases.
2. Every interior visit has its own gate with r pops, starting with K, at the current height plus r. It simply returns the node with its original stack. The visit then does its ordinary work, including a lookup if this was a variable. There is no additional gate between a variable and the visit beginning the next level. No label or B argument is ever inspected.

This follows directly by following the machine, with the actual environments at visited nodes, or by inlining the supplied bindings for each head contraction. The setup supplies one new closed call in operand position. Every finite prefix on either side has this description, since the added work at one visit is finite. All extra pushes are consumed. The two sources have the same trace positions, heights, and push and pop pairings. This includes previous descents on the path. Erasing gates by β-conversion and reading a suspended recursive call as S gives exactly the readings of §2 up to β, also on record components of ordinary steps. In particular one can read on either source a closure pending at the other source's corresponding visit. Inlining a closure with free variables substituted by the current environment commutes with this erasure.

## 4. What survives

Project both traces through the chosen reductions at the cut, so they now describe one common trace. For several holes take the corresponding step simultaneously in all disjoint initial copies. This keeps the same rank budget. We recall the needed tracking properties to specify the correspondence.

* In the [machine projection](pointed-tests.md#1-the-cost-of-an-observation) for a single reduction, delete visits to its application and abstraction and lookups of its bound variable. The push and pop are adjacent. The operand following a deleted lookup carries its old environment in the source, and any additional bindings in the target are immaterial by freshness. All other visits match in order with the same heights. A displayed variable is rigid, so it is never a deleted lookup. No infinite tail can disappear. The deleted visits lead into retained ones, with at most three consecutive deletions for one contraction. Surviving push and pop pairings and all permanent pushes agree, and stored closures at descents still correspond. See also the [divergent case](divergent-cost.md#1-the-machine-and-its-observations).
* On pops this is [head projection](open-speed.md#2-transporting-a-supply-of-an-argument) through the residuals of that same contraction. After inlining, each head step is either the selected step and skipped, or kept with its binder and all operands reduced separately. This follows by substitution at a matched step, since the pending reductions in its argument are copied at the inserted positions. Pending reductions in the body use the corresponding substituted argument on the other side. Before a stored argument is popped, the comparison on that argument just compares the two saved closures. It therefore applies also on descent to a permanent argument. The two descriptions use exactly the same deleted contractions.
* Measure rank at a pop by the rank on its binder. Start with zero everywhere. On the result and each insertion root take maximum with one plus the binder rank, retaining old ranks including those on application and replaced variable roots respectively. All compared component reductions use only binders of inherited rank below c. Indeed each initial comparison contracts at rank below c, and its residuals through a kept head step retain their binder ranks. At matched steps the labelling commutes with simultaneous substitution by the maximum rule. Thus all events of rank ≥ c survive. These statements compose over the finite paths.

All exterior visits coincide at their **same positions** in the common trace in both readings. Mark the entire literal exterior syntax. The machine projection preserves these visits in order, including their multiplicities. At the common initial term the exterior marks are identical, so following the common machine gives the same exterior list. The comparison consequently respects the intervals in §2.

Consider a visit at level p+j with j ≥ c. Its first gate pop survives. Indeed in the setup at this level both half roots have rank at least j by induction. The d pop inserts the two next halves, raising their roots by at least one. It also puts at least j+1 on the g binder, whose pop puts at least j+2 on all the inserted K roots. Supply of already guarded material in an environment cannot lower those ranks. For a high ordinary binder at such a level its body begins with an intact gate. That gate cannot be eliminated on its comparison path, since it must first take a step with this high K. Work in labels, tuple or operand cannot uncover the body behind it.

Where does this first gate pop appear in the **other** reading? Its common binder is literally K. The possibilities are very limited.

* No exterior pop can match, by exterior alignment.
* Neither setup pop has binder convertible to K. Under the binders the head g has r arguments. No proper suffix of a gate has enough binders to be K. A first gate on the other side has the wrong first argument, even with nonnormal labels.
* An ordinary pop at a level ≥ p+c cannot match. Its body's first gate is still present at comparison. In particular the body is an application, whereas the body of K is an abstraction.

So the match must be an ordinary pop at a level in [p,p+c). By height preservation and the component comparison, it has exactly the required record. In checking argument r, the node supplied to the gate is the ungated root with guarded children, or a binding supplied at a variable. Section 3 gives the indicated β-class in either case.

Identify the two source orders. Match each surviving pop from the first source to the preimage on the second at its common position. This is a strictly increasing partial bijection. Its inverse and itself are defined on the first gate of **every** high visit. Neither fixes that gate. Their values lie on opposite sides of the gate by order. The pointwise minimum and maximum are each strictly increasing on these gates. They give the asserted maps, since the gate is immediately before its visit up to its own remaining administrative work. Neither matched pop can be that ordinary visit itself, by level. The two image sets need not be disjoint. This proves §2.

## 5. Alignment through a chain

Say a visit is aligned if it survives on both sides at the same common position. No ordinary visit of level ≥ p+c can be aligned. Indeed its first gate pops on the two sides project to different positions. Between the earlier gate image and the aligned visit there is room only for the remaining administrative work of that gate in the earlier reading. None of it can match the other first gate. In particular no permanent push can be that high, since the two ordered lists of permanent pushes agree position by position. If either endpoint of a push and pop pair is aligned, so is the other by machine projection. Use p = 0 for permanence and p = 1 plus the lower level for a completed pair.

For supplies, give one pop a token on every insertion root and the result root. Carry the token by union on surviving roots, including on replacing a variable or contracting an application. Do not copy the token off a consumed binder. A recipient is a later pop whose binder carries the token. This defines direct supply. Use the inlined terms, retaining marks at descents. For the unrolling one may allocate as many fresh levels as needed for a finite prefix, preserving marks on the roots of any expanded terminal occurrences.

**Every recipient of a surviving pop survives.** In one projection, after a kept pop place the token on both sides as indicated. No redex left for the comparison has the token on its binder. Indeed a residual redex carried inside a substitution can receive the new token only on the whole redex or within its parts, never on its exact binder root. Putting a newly marked abstraction in operator position at a variable makes a new redex, outside that comparison. The same fact persists at the following steps. At a skipped step old tokens can travel with a copied operand, retaining the restriction on pending redexes. At a kept step the same substitution calculation as in §4, using union, preserves the tokens on matched roots. In particular a skipped contraction cannot consume a token-bearing binder. Thus the complete ordered list of recipients is preserved, with no new ones. Iterate over the finite comparison.

In the two source traces these recipient lists agree for corresponding pops, since the only changes are in unused labels. Therefore all recipients of an aligned pop align. Match by index in each segment, including for infinite lists. This proves the same statement along a chain of any finite length.

Finally ordinary supplies are still present between their ordinary events on adding the gates. The two setup contractions keep a mark on the whole recursive call at its root and pass it to the root of the resulting guarded application. Through a gate the mark on the whole application passes to the result at the final identity contraction. A mark from a replaced variable is retained on the inserted operand inside its gate, then on the operand's root on removing the gate. Gate removal does not remove marks inside the operand. These checks give the assertion by induction through the ordinary steps, keeping token marks of ordinary events only. To check a chain from level l, cut at l+1, so its first event is exterior and therefore aligned. Every reached ordinary pop aligns, excluding levels ≥ l+1+c. This proves the announced bound.

## 6. Small jumps with unbounded successful queries

Take I = λv.v and use this operator, with the displayed identities in place.

    F = λx c.c (I (x (λu.c (I u)))).

Write Uⱼ for the unrolling starting at j and Iⱼ for a literal I at level j. Start with any exterior consumer c₀ and set cⱼ₊₁ = λu.cⱼ (Iⱼ u), with this lambda at level j. On an arbitrary exterior stack,

    Uⱼ cⱼ →* cⱼ (Iⱼ (Uⱼ₊₁ cⱼ₊₁))
           →* c₀ (I₀ (I₁ (… (Iⱼ (Uⱼ₊₁ cⱼ₊₁)) …))).

Take c₀ fresh. Descending into the one displayed operand activates the identities at levels 0 through j in order. It enters the next unrolling and returns to c₀. This gives arbitrarily deep successful segments. Cutting Uₙ to a free z instead gives a first query z cₙ. In the successful computation every visit has height at most two. But the pop consuming x at a deep level already has height two. Even the empty tuple in §2 would require a pop of height four. Thus the injection applies.

In fact level jumps of visits and of pops are at most one **in arbitrary contexts** here. The consumer can discard or store its argument, but receives it only as the whole operand in the last line. Entering any copy of that operand executes the indicated sequence of identity pops. Between them each saved u simply leads from one level to the next. The application of Uⱼ₊₁ to cⱼ₊₁ starts at level j, the two setup pops are at j+1, and the successive consumer pops go from j down to zero. Each lookup of c goes to the preceding consumer. No exterior frame is consumed during that passage. Only the outer U₀ can be entered directly, and there the consumer may also come from opening a displayed binder. Consequently the exterior computation, allowing also the delivered operands at their level-zero roots, only exchanges control with such passages at level zero. This accounts for repeated entries, earlier descents and arbitrary pending stacks. Small jumps alone therefore cannot prove a uniform depth bound.

**Next question.** Can an ordinary program place the two ordered lists of §2 in every required interval with compatible argument origins, while the entire forward supply relation from each exterior contraction stays below the specified level? The condition applies even to segments with no answer. A bound on query depth alone would still leave the β-count problem for solutions agreeing in all finite observations.
