# Comparing work and stack space inside divergent computations

15 December 2026 · [Question and plan](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7724603153) · [Two estimates](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7724642429) · [Review](../reviews/recurring-visits.md)

**Theorem.** Suppose closed F has finitely many closed fixed classes modulo β. Take any two closed periodic points X,Y of F, with arbitrary positive periods. On every corresponding divergent computation in every context, one can mark increasing times

    0 = x₀ < x₁ < … → ∞,            0 = y₀ < y₁ < … → ∞

so that on **every** pair of intervals [xᵢ,xⱼ), [yᵢ,yⱼ) with i < j,

* durations are within constant factors,
* maximum stack heights differ by at most a constant,
* total time weighted by any positive function of stack height with adjacent ratios between 1/A and A is within constant factors, for any fixed A ≥ 1.

All constants are independent of context, position in the computation and i,j. The last constants may depend on A but not on the function. Use one marking for all three. The marks can be fractional. There is no bound here on the lengths of the gaps. In particular these estimates apply to arbitrarily late prefixes, even with **no displays or permanent arguments**. For finite segments the same bounds hold on the whole segment.

The examples in §5 have every limiting excursion rate in common and no visible difference in any context. Yet the growth of the maximum stack height with time excludes even two of them as periodic points at any operator with finite fixed count. These are ordinary arguments. [TLCA 25](../research/problem.md) is open.

## 1. Measuring a run

Use the [unshared machine](pointed-tests.md#1-the-cost-of-an-observation). Each syntax visit occupies one time unit at the stack height **before** its action. Count applications pushing arguments, binders popping them, bound variables jumping to closures, and displays. At a display one can begin a new segment on the body with a fresh name or on a chosen operand of a rigid head. In a divergent segment one can begin a new segment on an operand of a permanent push, one never popped. Each descent takes an empty stack. Compare segments after any common finite sequence of these choices. The [tree theorem](divergent-cost.md#5-consequences-of-finite-count) guarantees the choices agree. The context can have free variables and any finite number of disjoint input holes filled without capture.

Use ordinary integrals of piecewise constant weights. At a cut through a visit count the occupied fraction. A maximum on a nonempty interval uses all visits occupying positive time in it. For a single β-step, group each retained visit in the longer trace with the deleted visits immediately preceding it. By [local replay](pointed-tests.md#1-the-cost-of-an-observation), groups have size 1 to 4. The only deletions are adjacent push and pop pairs and lookups of the contracted variable. In a group the heights differ from the retained height by at most one. The same calculation applies through descents by [the interval proof](divergent-cost.md#completed-intervals). Rescale each group linearly to the unit interval of its retained visit. The resulting increasing correspondence

* changes time differences by factors at most 4 in either direction and heights by at most 1,
* maps each visit exterior to the changed region exactly onto its counterpart, with both endpoints preserved in the correspondence.

Indeed deleted visits are followed within the region by a retained visit. The binder leads into its body, and a deleted lookup leads to the operand root. This never groups a deleted visit with an exterior visit. This argument also works on simultaneous disjoint copies of the same step. For b steps in either direction compose. Weighted integrals on matched intervals compare by factors at most (4A)ᵇ and maxima differ by at most b. No charge for rebuilding a closure after each descent is needed.

## 2. Where to mark

Use the ordinary unrolling in the [gate construction](divergent-cost.md#2-adding-known-excursions-to-the-recursion). Each hole supplies F applied to another copy, and so on. The application node and F have generation zero, then one, etc. Count visits with multiplicity, allowing jumps back to earlier generations. Every finite visit prefix is reproduced by a sufficiently deep finite unrolling with arbitrary terminal, with stored closures taken up to terminal substitution. This alone does not certify permanence at that terminal.

Recall the closed fixed solutions S_T. For an application tree T on m ≥ 2 copies of u let r be the largest number of left edges on a path to a leaf. Decorate every node N of F y by applying u to the node with its children decorated, including variables. Use

    D = λd u.[F y][y := d d T(u)],               S_T = D D I.

The tree evaluates to I at I, hence S_T unfolds to F S_T modulo β. The added work is balanced. Each ordinary visit of generation j is preceded by a gate of height 1+rj above its starting stack, with time within constant factors of mʲ. For all intervals at pushes in such gates, log(length) differs from height times log(m)/r by a bounded amount. See [the calculation](divergent-cost.md#2-adding-known-excursions-to-the-recursion).

**Uniform recurrence.** There is N₀ depending on F such that in every infinite ordinary segment infinitely many visits are in the context or at generations < N₀. Use two trees with different rates log(m)/r but equivalent S terms. Finiteness gives these, for instance from right-associated trees of increasing sizes. The proof of [transfer between gates](divergent-cost.md#3-what-a-single-collision-forces-in-an-infinite-segment) gives a uniform bound. Here are the details needed for the quantifiers.

Fix b steps between the solutions. A gate of sufficiently high generation transfers to a completed interval of height within b and length within factors 4ᵇ. It cannot be a push in a gate of the other program, since the rates differ and the errors in log(length) are uniformly bounded. Nor can it be a setup push of height at most two. Its ordinary push belongs to the context or to a bounded generation. Indeed for an ordinary push in the unrolling its operator has a gate of that generation **inside** the interval. Were that gate too tall, it would transfer back inside the initial gate, impossible by the same rate comparison. Thus the bounds in both directions depend only on the two trees and b. Choose N₀ above all thresholds. Even infinitely many visits in a bounded range above N₀ would give infinitely many distinct low ordinary pushes in the other simulation, with the same underlying ordinary segment.

Take N ≥ N₀ a common multiple of the two periods. Mark time zero and the end of each ordinary visit exterior to generation N, meaning in the context or at generation < N. At X and Y first use the corresponding visits in H[Fᴺ X] and H[Fᴺ Y]. Here H denotes the context. For a finite segment use just its two ends.

**Why the same marks exist.** For any finite prefix under consideration take a deeper multiple n sufficient to reproduce that history, including the finite prefixes to previous selected descents. The [transfer argument](divergent-cost.md#4-passing-to-an-arbitrary-periodic-solution) guarantees permanence at periodic fillings when needed. Increase n if necessary. Between H[Fⁿ X] and H[Fᴺ X] conversions confined to depth N preserve the entire ordered list of exterior visits, including across earlier descents, by §1. Thus the exterior visits of each finite prefix up to a marked exterior visit occur in exactly the stated order with no extra exterior visits in between. The infinite list is cofinal since visits cost one. The same reasoning works for Y and for any terminal fixed solution in place of X. For finite segments transfer the entire segment with both endpoints instead. This uses no single finite unrolling deep enough to reproduce all earlier choices literally.

It remains to compare the intervals at the cut N. After that, carry the marks to H[X] and H[Y] by §1 along fixed conversions of Fᴺ X to X and Fᴺ Y to Y. Their costs are independent of H and the segment.

## 3. Weighted time

Fix one interval between the marks at cut N. Keep the first N generations as part of the context. Renumber the remaining generations from zero. For a positive weight w on stack heights as in the theorem, sum w(h) over ordinary visits with height h in the interval. Write c for the contribution from the exterior, nⱼ for the contribution at renumbered generation j and

    W(t) = c + Σⱼ nⱼ tʲ,                      t > 0.

These are finite sums. For a periodic terminal X with period d and b steps from Fᵈ X to X put K = (4A)ᵇ. The integral J(X) in the interval at H[Fᴺ X] satisfies

    K⁻¹ W(1/K) ≤ J(X) ≤ K W(K).                                           (1)

Indeed start deep enough that the terminal is unvisited through the interval. Shorten in blocks of d. By §1 the integral inside a shortened region changes by factors at most K and all exterior visits keep exactly their heights and contributions. The endpoints remain matched by §2. Thus each nⱼ has factors at most K raised to 1+⌊j/d⌋ in either direction. This is the [sequential comparison](pointed-tests.md#3-the-weights-of-the-successive-calls) with height weights. No estimate on the cost of an earlier part of the computation is required.

Now put a tree solution at the terminal at depth N. The simulation in §2 gives

    C⁻¹ W(m/Aʳ) ≤ J(S_T) ≤ C W(m Aʳ),                                      (2)

where C depends only on T and A. Each gate runs from base height h with all visits between h and h+1+rj. Thus each of its order mʲ visits has weight between A raised to ±(1+rj) times w(h). Charge the setup to the root visit reached, including the gate on the preceding recursive variable if present. That gate is at the preceding generation with the same base height. The setup itself has height at most two and at most linear cost in j, including the aliases of d. These charges are internal to the interval. The boundaries are exterior or ends of a segment, and neither a gate nor a setup supplies a display or permanent argument. Upon descent a selected body or operand within the template carries its own decoration. Exterior visits have unchanged heights and costs.

Use **right-associated** trees, so r = 1. For arbitrarily large m choose l > A² m with S_l =β S_m. This follows by taking an infinite class of sizes. The fixed conversion in the terminals at depth N compares the two integrals. Hence, uniformly for these weights and intervals,

    W(l/A) ≤ C′ W(m A).

All W(t) for fixed positive t ≤ l/A are comparable. Indeed for t < m A choose θ in (0,1) with m A = t^θ (l/A)^(1−θ). Hölder gives W(m A) ≤ W(t)^θ W(l/A)^(1−θ). Use monotonicity for the other arguments. Choosing l/A above the two K values in (1) proves the integral comparison at X,Y. Unit weight gives duration.

## 4. Maximum height

For the same ordinary interval define P(s) to be the largest height with a bonus s j on each interior visit in generation j. Exterior heights get zero bonus. Allow any real s. This maximum of finitely many affine functions is convex and nondecreasing.

The peak at S_T is between P(r) and P(r)+2 by the exact gate heights and setup bound. Take **left-associated** trees, so r = m−1. For arbitrarily large p < q there are two such solutions with respective left depths p,q that are β-equal. Their peaks differ by a fixed amount at most. Thus P(q)−P(p) is uniformly bounded from above. For any fixed t < p, convexity gives

    P(p)−P(t) ≤ (p−t) (P(q)−P(p))/(q−p).

Consequently the differences between P at any two fixed real arguments are uniformly bounded, choosing p sufficiently large.

For the terminal X, use the same shortening by blocks as in (1). The maximum over visits in the changed region varies by at most b, with no change outside. Empty regions stay empty because the grouped visits in §1 stay on their respective sides. Taking maxima block by block bounds the peak between P(−b)−b and P(b)+b. Equivalently a visit of generation j in the long interval changes in height by at most b(1+⌊j/d⌋) until the cut N is reached, by tracing time through the successive correspondences of §1. The maps are onto and preserve positive lengths in both directions. This proves the peak comparison and finishes the theorem.

In fact, in every such ordinary interval, visits attaining P(s) at any fixed s have bounded generation. A maximizing visit of generation j would give P(s+1) ≥ P(s)+j. And if an interval of ordinary duration L contains a visit of generation j, then tʲ ≤ Cₜ L for every fixed t > 1 by §3 with unit weight. Both conclusions hold uniformly starting from **any** deeper cut, counting generations relative to that cut. In the proof at the cut the context includes its entire initial unrolling, and the constants there are independent of that context.

## 5. Every rate and different peak growth

Fix an integer m ≥ 2. Write uᵐ s for m nested applications of u to s, and put

    I = λx.x             B = λx.x I
    D = λd a b u.a u (d d (λx.a (b x)) (λx.b (x I)) (λs.uᵐ s))
    Zₘ = D D B B I.

These are examples of **points**. Identity fixes every one. For any m ≠ l, every operator admitting Zₘ and Z_l even as periodic points has infinitely many fixed classes.

Start counting stages at n = 0. After the four driver pops, the current bindings aₙ,bₙ add a string of pending identity arguments when applied to a closure. More precisely, starting at aₙ x, the machine reaches x with qₙ extra identity frames, and bₙ adds n+1 such frames, where

    q₀ = 1,         qₙ₊₁ = qₙ + n+1,             qₙ = 1 + n(n+1)/2.

Indeed the new a first calls the old a, then the old b, and the new b first calls the old b, then pushes another I. With the pending next stage below this stack, all administrative pushes in these calls pop immediately after at most a lookup. They add at most one temporary frame. Each constructor call and each use of a saved x takes bounded time, so the work before entry into uₙ is O(1+n²), including the driver with its n aliases of d.

The variable u at stage n gives a slow identity. Count from its lookup up to but excluding dispatch of its supplied argument. Its cost satisfies

    s₀ = 3,         sₙ₊₁ = 3 + m(1+sₙ).

The three visits are the lookup, the pop and the final lookup of the formal argument. Each of the m nested applications pushes once and executes the preceding identity. The stack never exceeds its entry height in this calculation. The first pop consumes the supplied frame and the m calls each temporarily restore its height. On exit the supplied I consumes the next argument, and the chain of identities dispatches the next stage. Thus every push returns. Starting at a driver, one stage costs Θ(mⁿ) and peaks at qₙ+O(1). The initial identity frame is useful. In a trial with both initial builders I the slow identity at stage one popped the continuation itself before finishing, splitting a stage at the empty stack in the trace.

Let Hₘ(t) be the greatest height before time t in this root segment. At any time in stage n ≥ 1, elapsed time is between constant multiples of mⁿ and the previous completed stage already supplies a peak of qₙ₋₁+1. Consequently

    Hₘ(t) = (log t)² / (2 (log m)²) + O(1+log t).

Even along two unbounded sequences of times within constant factors the leading coefficients must agree for bounded peak difference. Thus §1 alone proves inequivalence. The theorem excludes a common operator of finite fixed count, taking prefixes ending at the recurring times. The countable upper bound follows from finite syntax.

**Control.** In stage n consider the qₙ pending identity pushes at entry into uₙ. All except the top have duration Θ(mⁿ) uniformly, since their pops follow the slow computation. For each relative depth k from the top, 2 ≤ k ≤ qₙ, the corresponding excursion has height k+O(1), since only bounded temporary pushes intervene above the accumulating stack. For any real α > 0 take k asymptotic to n log(m)/α, and for α = 0 use k = qₙ. Thus every finite nonnegative limit of log(duration)/height is available. The [earlier rate sets](divergent-cost.md#5-consequences-of-finite-count) coincide.

There is no display and no permanent push in the root segment. In any context first entry into any Zₘ leaves the exterior pending stack untouched forever, adding no permanent push. The observations and costs to displays or selected permanent arguments therefore agree, also after descents. No normal form assumption or separation by a variable head is used.

## 6. Boundary

The proof uses finitely many collisions for each fixed weight bound and pair of points, without deciding equality of arbitrary inputs. It does not show that recurrent visits are frequent enough for estimates at **every** time. A larger cut can make more visits exterior, but transporting that cut back to the points has a conversion cost depending on the cut. Nor can agreement of the statistics by itself force equality. The unused data in [the long argument example](long-arguments.md#2-bounded-levels-and-cancellation) change the class without changing the root trace. Can one compare internal windows for which neither endpoint is exterior, or force an actual equation on the stored arguments there? [Q001](../research/questions/Q001.md) remains open.
