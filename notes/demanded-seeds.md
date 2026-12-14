# A quadratic lower bound on demanded arguments

14 December 2026 · [A128](../research/approaches/A128.md) · [Plan](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/138#issuecomment-7704544783) · [Tags](../formal/FrontierResearch/DemandedSeeds/Tags.lean) · [Count](../formal/FrontierResearch/DemandedSeeds/Growth.lean) · [Checks](../reviews/A128.md)

## 1. A test on a finite computation

Write Fⁿ z for n literal applications of a closed term F, starting at a fresh free variable z. Equalities are finite β-conversions, also in open bodies. Use deterministic weak-head evaluation. On reaching a binder one can stop or go into its body, keeping the bound variable fresh. On reaching a variable one can stop or enter one of its arguments. Choose a single path. Count head contractions, including those under the displayed binders, until z is first reached as head. The final z may have arguments. The path may be empty when n = 0.

Let X be the particular fixed point X(I,I) defined in §2. Call a contraction (λx.M) N on this path a **hit for A** if N with z replaced by X is β-equal to A. Other free variables from the path remain free. We count occurrences of contractions. We do not require N to be evaluated by the head computation.

**Theorem.** Suppose F has finitely many closed fixed classes. For every closed A there is an integer c ≥ 1 such that, for every n and every such path to z, the number h of hits for A satisfies

    m(m+1) ≤ 2 c h,                m = max(0,n−c).                        (1)

This same c works if a closed observer H is put around Fⁿ z before following the path. It is independent of H and the path, and can depend on F and A. The argument permits A without a normal form, including Ω. For any finite list of prescribed targets one c works for them all by taking the maximum. Hits for inequivalent targets are disjoint. For each A one may count just the hits whose **operator** after the substitution has a head normal form with exactly two or exactly three leading binders followed by a variable head. One of these arities suffices on a given path. The choice can depend on the path.

In particular paths of subquadratic length at unbounded n, or paths with subquadratically many hits for even one A, imply countably infinitely many closed fixed classes. No termination hypothesis on evaluation beyond the first z is necessary. If there is no path, (1) imposes no obligation at that n.

For the [question from A125](uniform-views.md#6-consequences-and-limits), if a view at H X is missing from H(Fⁿ Ω), a path to z exists. Follow a path to a missing constructor. Without using a call at depth n the exposure would still work after the cutoff by [A126 §2](first-uses.md#2-direct-tagged-unfoldings). Equivalently run the open computation and substitute at the first z. Any infinite head computation before it would persist on X. Thus a failure of a common depth from Ω under finite count requires (1) at arbitrarily large n. A lower bound on the number of head contractions does not bound the number of parallel rounds in [A106](visible-recursion.md). Disjoint or nested work may be done in advance.

## 2. Two unused arguments

Choose closed A,B with A ≠ B modulo β. This is possible for every A by taking one of I and Ω. For arbitrary closed a,b put

    V(a,b) = λu p q f.f (u u a b f)
    X(a,b) = V(a,b) V(a,b) a b F.

The four head contractions, in order, apply the half to itself, discard a, discard b and supply F. They give F X(a,b). Designate these as the four **special** steps of a call. Only the displayed recursive occurrence is designated in the result, including any copies made later. Other head contractions are **ordinary**. Before a special step starts the whole call is present. Once started, the block completes without inspecting either tag. It makes sense to use this convention even when F itself contains syntactically identical terms.

Finiteness implies

    X(a,b) = X(u,v)                         for all closed a,b,u,v.         (2)

With one tag fixed the expression is the result of applying a closed term to the other tag. The preimages of a finite covering list of β-classes are enumerable and β-saturated. At least one covers every closed argument by finite avoidance. Vary the two coordinates in turn. [Tags.fixed](../formal/FrontierResearch/DemandedSeeds/Tags.lean) and [Collision.any](../formal/FrontierResearch/DemandedSeeds/Collision.lean) check this argument in Lean, including the finite avoidance step through [ZeroReturn.Search](../formal/FrontierResearch/ZeroReturn/Search.lean).

Run H X(A,B) and H X(B,A) on the same path. One may also omit H. The histories run in step outside the tags. Ordinary redexes correspond, and their abstraction and argument separately are β-equal between the histories by (2). Indeed all designated calls inside either part at an ordinary step are complete. They are closed, so replacing one by the other is valid under binders. All four special operators have **different** head shapes in order, with exactly 4, 3, 2 and 1 initial binders followed by a variable head. These shapes are stable under β. The second argument is A on the first history and B on the second. The third is B on the first and A on the second. Here positions refer to the four contracted redexes in a block.

The initial call has generation zero. The call produced by its four contractions has generation one, and so forth. Copying preserves generation. Before the first call of generation n, the computation has completed at least one block from each generation 0 through n−1 in that order.

## 3. Projecting a prefix of a head path

Here we give the ordinary reduction argument. Use the [labelling rules of A126](first-uses.md#3-reading-the-names-of-required-contractions) from [Lévy, §§2–3](https://pauillac.inria.fr/~levy/pubs/12bohm90.pdf#page=3). A date is the nesting height of a label. An event is one head contraction on the chosen path. Its date is that of its function abstraction just before contraction. Start with separate letters of date zero on all syntax nodes.

Suppose P reduces by a specified finite path to R. Give R independent new letters too, for measuring its own events. Let c bound both the dates of the contractions on the specified path and the dates of all final node labels of R inherited from P. The following holds for **every finite prefix** of the deterministic computation from P.

* Delete some events, keeping the rest in order, to get exactly a prefix of the same deterministic computation from R. Every deleted date is at most c.
* If an event of date d is kept and its corresponding date from R is e, then e ≤ d ≤ e+c.
* At a kept event the abstraction and argument in the source each reduce to their counterparts. The same holds position by position for the remaining arguments on the active spine. Corresponding events are at the same stage of the path through displayed constructors.

Here is a proof. Maintain a labelled path from the present source to the present target, initially the given reduction. Its steps all have names from the original path. When a constructor is displayed at the source, it persists at the target. Choose the same child and restrict the path to that child. Binder variables are identified by the same fresh name on both sides.

When the source takes a head step, follow that redex along the maintained path. Until it is contracted it stays at the head. Every other step is internal to its abstraction or argument, or in an argument farther along the spine. If it survives, take that head step on the target too. Otherwise omit the source event, since a step of the maintained path already contracted it.

In either case commute the source step past the intervening steps. This is the single-redex case of [parallel moves and preservation of residual names](https://pauillac.inria.fr/~levy/pubs/12bohm90.pdf#page=4). To check the labels, a step farther along the spine simply commutes. An internal step in the body undergoes the outer substitution, which preserves the root label of its abstraction. An internal step in the argument is copied at the remaining uses of the bound variable or erased. Its abstraction name is unchanged even for a redex at the argument root, because insertion appends to the application label. Contracting those copies gives the same labelled substitutions as reducing the argument first. For a body step at the result root, appending the outer result label commutes with transferring the old application label to the inner result. These are the labelled substitution rules of §2 of the cited paper. At a coincidence remove the common step and retain the remaining path. This gives the next finite path, with only old names even when its length has increased.

The head name does not change along its residuals. A deleted event therefore has the name of some original path step. For a kept one the name is exactly the name computed from R with its **inherited** labels. Changing from independent letters to inherited labels is a word substitution of height at most c. It preserves every existing bracket and increases height by at most c, by [Labels.lower and upper](../formal/FrontierResearch/FirstUses/Labels.lean). This proves the date inequalities. The construction proceeds by induction on the finite source prefix. It never needs a bound on lengths of residual paths or a terminating continuation.

Apply this comparison to reductions from X(A,B) and X(B,A) to one common R by (2) and confluence. Use the larger c, raised to at least one. Wrapping both reductions in H only adds fresh letters, so the bound is uniform in H. The two **source** date lists are identical, since neither deterministic history enters a tag. At a generation j call the first date is at least j. Each successor half was inserted with the preceding name bracketed. The second and third dates are at least j+1 and j+2 by the updates at the roots of the new abstractions. The unreduced syntax inside a tag cannot change these dates.

## 4. Counting by cancellation

Take corresponding source prefixes, ending just after the third special step of the first call at generation n. Their projections are two prefixes of a single deterministic computation from H R. Call the history giving the shorter projection the first, choosing either in a tie.

Select the predicate on head events

    argument = A, and function with exactly k leading binders
    followed by a variable head.

Choose k = 3 if the first history uses X(A,B), and k = 2 if it uses X(B,A). The predicate is invariant under conversion of both parts. In the first history one step of each block qualifies, including the block at generation n. Call these events marks. No special step qualifies in the other history. Ordinary qualifying events have exactly the same positions and dates on both histories by (2). Write O for their set of indices and M for the marks. In particular the test does not require an algorithm recognizing β-classes or the marked status of an arbitrary redex.

Assign each event of the common trace its date if it qualifies and zero otherwise. By §3 a selected event in the first history contributes at least (d−c)₊ to the sum on the shorter projection, including the case of a deletion. Here r₊ = max(0,r). That sum is bounded by the corresponding sum on the longer projection, which is at most the sum of dates at O. Hence

    Σ over M of (d−c)₊ + Σ over O of (d−c)₊  ≤  Σ over O of d
    Σ over M of (d−c)₊  ≤  c |O|.                                         (2a)

This is [Balance.bound](../formal/FrontierResearch/DemandedSeeds/Balance.lean). The use of the **shorter** projection matters. There is no need to locate a match for every event of an infinite trace.

Even without counting the last block, the marks include dates at least 1,…,n in order. Thus the left side is at least 1+⋯+m for m = (n−c)₊. [Growth.quadratic](../formal/FrontierResearch/DemandedSeeds/Growth.lean) proves the resulting bound for event lists. Additional occurrences only help. When a whole requested path succeeds, the comparison can also be made on the complete traces in either direction, since both projections finish at the same displayed constructor.

### Returning to the open computation

Erase all special blocks before the first generation n call and drop its partial block. This leaves exactly the head steps of H(Fⁿ z) up to the first z. To see the correspondence, replace every pending call of generation j ≤ n by Fⁿ⁻ʲ z. The four special steps of a block before the cutoff are then accounted for by the literal leading F in that expression. Ordinary steps commute with this replacement, including copying, erasure and descent through a displayed constructor. In the reverse direction, when the open calculation first needs a designated occurrence of a leading F, execute the corresponding block to supply it. The new call at j+1 represents the rest. This simulation also applies if F itself has pending head work. No call at generation n is opened before the first demand for z.

For each remaining step, substituting X for z gives operator and argument individually β-equal to the two parts on either ordinary history, since Fᵏ X = X = X(a,b) for all k,a,b. This proves (1) for the specified X. It does not assert that replacing z by every solution has the same effect.

## 5. A constraint at the actual place of use

The cancellation can be applied to a **smaller** selection. Keep just the chosen marked event of the final call and its full active spine as reference. In addition to the test in §4, require the following.

1. The event is in the same weak-head computation, after the same path of displayed constructors as the reference.
2. The function and the whole list of arguments, including arguments still pending after this redex, agree component by component modulo β with the reference.

The predicate can include other marks with the same properties. The single reference suffices. At matched events these requirements are invariant by §3. Ordinary events still agree on the two histories. A mark still cannot qualify on the other side. Use the **same** orientation of the two prefixes as before, since it was chosen by their lengths and does not depend on the predicate. The reference contributes at least (n+1−c)₊. This forces at least

    ⌈(n+1−c)₊ / c⌉

ordinary occurrences of that entire spine **before the final call**, in the very segment that reaches z. For clarity, write Zₐᵦ = V(a,b) V(a,b) a b. If the open path ends with z D₁ … Dᵣ, put Eⱼ = Dⱼ[X/z]. The two possible reference spines are

    (λp q f.f (Z_AB f)) A B F E₁ … Eᵣ,
    (λq f.f (Z_BA f))   A   F E₁ … Eᵣ.

The letters in the subscripts denote the actual ordered pair of tags. Correspondence in §4 gives these spines on the ordinary steps of the open path after substituting X, up to separate conversions. The raw head computation with z free still uses the original syntactic steps. In particular these occurrences have more structure than the mere generation of A somewhere in a reduct.

The same proof permits restricting the **whole** quadratic count to ordinary steps matching some selected mark in their own segment, keeping the ordered stack of each such mark. Use the union of the predicates for that finite set of marks in the first history. The test for the chosen arity and argument still prevents special matches in the second history. This avoids charging a single ordinary event multiple times.

### Where the earlier events must occur

Keep the same orientation and the same selection of events. Count a selected common event with weight one if its date is at least r, and zero otherwise, for r ≥ 1. Every selected first event with date at least r+c survives and contributes one. An event contributing one on the other side comes from a selected event of date at least r. Cancelling the common high ordinary events gives

    number of ordinary hits of dates in [r,r+c)
        ≥ number of marks of dates at least r+c.                           (3)

In particular the last reference spine has an ordinary match in its own segment in **every** such window for 1 ≤ r ≤ n+1−c. On the unrestricted selection, at least n+1−c ordinary hits have dates between 1 and c when n ≥ c. Here dates refer to the tagged computation, before omitting the special blocks.

In (3) one may give all the observer letters, including the application to the probe, a common arbitrarily large initial date on both sources and the common term. Take the same c. No initial path step acts on those letters. In comparing a source event to a common event, the replacements for those letters keep their assigned date. The other replacements have ordinary height bounded by c. Evaluating concatenation by maximum and brackets by increment thus gives exactly the same two inequalities. Special dates are unchanged since insertion at a whole call only changes its root label, outside the seed and the two tag applications. Choosing the observer date above a window excludes every occurrence of an observer letter from the abstraction names of its required hits. This does not exclude observer data in their bodies or arguments. These refinements are ordinary proofs.

## 6. Controls and boundary

* **No return from the head computation.** Take F = λx.x D for any closed D. For n ≥ 1 the path from Fⁿ z to z applied to n copies of D uses n contractions. The two-tag recursive programs always unfold again and never reach a binder. The finite prefixes alone contradict (1) for large n. In fact for distinct normal a,b, the programs X(a,a) and X(b,b) cannot coincide. Use their two traces directly with k = 3 and select the second step's argument of the shorter side. On the other side no special step qualifies. There are no qualifying ordinary events on either side because the only ordinary operator is F with one leading binder. Equation (2a) fails at a sufficiently deep mark. This gives an explicit infinite family of distinct bottom-tree solutions. D may even be the [C007 generator](../research/claims/C007.md). The example verifies the application to divergence without needing a claim that this count was unknown.
* **No query.** If F = λx.W for closed W, a positive power of F in a closed context cannot reach z by this procedure. Its first encountered application erases the argument and arbitrary reductions inside it are not part of the head trace. This is consistent with the unique class of W.
* **Why literal recurrence does not follow.** Reaching the same spine up to componentwise β is weaker than repeating the same term. For instance I (I I) first has function I and argument I I, and after one step has function I and argument I. These two spines agree componentwise. The next result is I. This example checks the general inference, without purporting to have either of the special operators of §5.
* One observer can include arbitrary extra computation. A lower bound must hold on **every** path in the theorem. Adding gratuitous work to a test cannot establish finiteness. The threshold depends on a finite conversion, and no uniform bound over all closed A is obtained.

## 7. What remains

The two tagged equations, the collision under finite count and the arithmetic on projected lists are kernel checked. The residual argument and its application to actual head traces, the refinements in §5 and the examples are ordinary mathematics. A failure of (1) gives infinity using the at-most-countable bound of [C001](../research/claims/C001.md). Passing it is only a necessary condition.

Can the repeats in §5 occur for every tag along paths that reach z at unbounded n? A proof excluding that would eliminate dependence on z in the entire visible tree after some fixed depth. Even such a proof would leave equality of hidden terms under β to be settled. [TLCA 25](../research/problem.md) remains open.
