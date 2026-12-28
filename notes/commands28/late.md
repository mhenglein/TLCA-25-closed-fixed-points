# One compulsory open redex and arbitrarily sparse hard endpoints

28 December 2026 · [Question](late-plan.md) · [Lean](TraceTags.md) · [Review](../../reviews/commands28/late.md) · [Replay](late-replay.md)

For either of the two operators in [the single-tag theorem](absence.md), if a finite list of spellings serves every tag, **one spelling serves every tag**. Every fixedness proof for that spelling has on its left an individual selected redex which can serve every tag. That step is necessarily open.

This situation occurs even at total fixed count one. Choose either head form and **any infinite computable set of positive integers**. One can give closed data for which the indicated set is exactly the set of levels serving a tag, simultaneously for every closed tag. Every positive left endpoint is fixed. The right endpoints and level zero are never fixed. There is no upper bound on the waiting time independent of the data, even after an arbitrary finite pattern of hits and misses.

The second result uses an ordinary computability argument in §5. Lean checks the installation assuming the specified table and numerical worker. The universal step and prefix results require neither assumption. No conclusion that the set of hits has to be infinite is drawn. [TLCA 25](../../research/problem.md) stays open.

## 1. The test on an individual proof

Take the literal [C021](../../research/claims/C021.md) classifier C with four arbitrary closed data c = (E,S,d,b), or take λx.Ω (C x). Write F for the choice. Use the actual raw endpoints E bᵢ and E (d bᵢ) where b₀=b and bᵢ₊₁=S bᵢ. Use the half W(F,t) and fixed solution X(F,t) = W(F,t) W(F,t) of [§1](absence.md#1-planting-a-closed-tag). No normalization is required. All tags and spelling variables range over closed finite terms. All equalities between classes are β only.

For a selected redex (λv.M) N, the test at t is the existence of **one** substitution σ closing its free names with both σ(λv.M) and σN β-equivalent to W(F,t). Call the redex universal if it passes at every t. The substitution may depend on t. A closed redex cannot be universal because W reflects β-equality of tags. A redex under binders need not be closed.

A comparison for y is y →* Z ←* F y. Only selected redexes on its left count. Say that y is easy at t if some comparison has no selected redex passing the test at t. Say that y **serves** t if y =β X(F,t) and y is not easy at t. A bare equality of classes is insufficient. We use both ordinary steps and parallel β rounds. A single ordinary step is a parallel step with only one selection. Conversely, for a free round reduce each selected child first, then contract a selected parent. If the reduced children pass the test for σ, so did the originals, by congruence under that same σ. Thus the absence of a passing redex is preserved here, including when the forbidden property is universality. This says nothing about the exact count or timing of successful tests after serialization.

Call a diagram thin if it has no universal selection on its left. In Lean Sparse is one such round, Chain is their closure, and Thin asserts existence of such a comparison. The supplementary Trace and Itinerary record all selected sites as an explicit list. Theorem everySchedule proves that for **any such list** on a comparison for a spelling with ¬Thin, some member is universal. This avoids identifying two choices of redexes merely because they have the same endpoints.

## 2. Passing from individual tests to the full finite list

The set of t passing the test for one particular open redex is saturated under β and searchable. Enumerate simultaneous substitutions of closed terms for the finite context and two conversion proofs. For the Lean search, Envs constructs a single tree code for a tuple by adding one coordinate at each binder. Each component covers all closed terms up to β. The code of a term under substitution is computed by structural recursion, lifting the substitution when passing a binder. Both verification calls in servesSearch use the **same** tuple. Existence of separate closing substitutions would weaken the test.

For any proper searchable saturated predicate P, the test on g that some P(g x) holds is searchable. A constant function at a missed tag avoids it on its entire β-class. The [finite avoidance argument](../../formal/FrontierResearch/ZeroReturn/Search.lean) avoids finitely many such tests at once by a single closed zero g, meaning it has no abstraction reduct. A useful feature is closure under weakening. The original property one wants to avoid need not itself be searchable.

In a thin diagram every selected test is proper. Therefore some such g makes the diagram free at every g x. Conversely, any diagram free at a single tag is thin. This proves

    Thin(F,y)  iff  ∃ t, easy(F,t,y).

If a spelling y fails to serve some tag, either contact X(F,t) =β y already fails for some tag or y has a thin comparison. In the first case avoid the proper searchable contact test. In the second avoid the finite collection of tests from that one comparison. For a finite list of such y use the finite union once more. One g makes every spelling on the list fail to serve **every** g x. The map x ↦ g x reflects β-equality by cancellation at a zero head. We have made no effective choice of the witnesses to failure.

Consequently, a finite cover by service has a single member serving all tags. Such a spelling is in the common class of all the X(F,t) and admits no thin comparison. Each comparison therefore has a universal step. The redex need not be shared between comparisons.

If F has finite total, [the first result](absence.md) supplies a serving raw endpoint at every tag. Taking all levels below k as the finite list yields the following alternative for **each** k, including k=0.

* A single spelling at some level below k serves every tag.
* A single zero g forces a serving raw endpoint at some level ≥k for every tag g x.

This is Call.eitherLate. The second case gives infinitely many distinct tags. Neither their fixed classes nor the required levels need differ. The disjunction is inclusive. The g can depend on k.

## 3. Force an open redex on a real spelling

Use two terms

    H = λa b.a b                   H′ = λa b.(λv.a v) b.

The unique redex in H′ is universal. To pass the test at t send both a and b to W(F,t). The abstraction λv.W(F,t) v reduces to W(F,t) under its binder because W is itself an abstraction. This calculation uses no η rule. In a free comparison H′ cannot move at all. A term with a weak-head path to H cannot reduce to H′. Factor such a reduction into a weak-head prefix and inner work. To reach the first λ the prefix must complete the deterministic head computation of H, and H has no redexes.

Suppose that the first left raw term is β-equivalent to H. Suppose further that **each** raw term is either fixed or has a weak-head path to H. We will realize these hypotheses in §4. No fixed term of F converts to H′. For C, an output is convertible to an abstraction whose body is a stage. No stage can reach a lambda, whereas H has a second binder. For the other head every reduct after exposing Ω (C x) is an application with operator Ω.

Use the actual [stage syntax](../../formal/FrontierResearch/Stages.lean) with fresh outer variable a and the one-step [advance](../../formal/FrontierResearch/Links.lean). Write P₀ = E b₀. Supplying x to C and advancing the outer stage gives

    λa.stage(c,0,P₀, item(c,1,x) (gAt(c,0))).

Replace **that P₀ only** by H′. Call this term leaf(x). Write paint(x) for leaf(x) in the plain case and Ω (leaf(x)) in the other case. Thus F x =β paint(x). A fixed x remains in the same fixed class after painting.

Here is the key claim on spellings. If y is fixed and **y →* paint(x)** for any x, then y is hard at every tag. For a contradiction, take a free comparison y →* Z ←* F y at t. Advance its left side to paint(x) by the cost-preserving rectangle of [the earlier proof](absence.md). This gives a new free comparison against the same F y. For the coated head remove the unavoidable matching Ω on each side. The abstraction on the left forces exposure of C y on the right. Follow H′ as the old payload in the first stage on the left. The previous projection starts at an arbitrary stage and allows any tail when the payload itself is selected. It gives

    H′ →* U ←* z,   with the left path free and z either y or a literal raw term.

This includes a stage paused underneath the next binder. In Lean the call is MeterProject.descend with the left disjunct M = H′, in Mark.read. The identity of the two literal heads is needed here. Since H′ cannot move, z reduces to H′. This contradicts either fixedness or the weak-head path to H. In particular we proved the claim for actual **ancestors** of a painted term. We did not transport hardness across an arbitrary β equality.

## 4. Install the markers

Use π = λu v.u, box(p) = λa b.p, un(p) = p π π and the syntax printer from [Price §3](price.md#3-generating-actual-syntax). Write sc(i) for the Scott numeral, tr for the boxed translation, incr for its one-step increment program and job(J) for λu.tr(J) box(u) box(ar) box(br). Both ar and br are the constructors in that decoder. All newly introduced binder names are fresh. Put

    tick(x) = λm v.un(v) x
    b₀      = π
    S       = λu.tick(u tr(sc(0)) box(incr))
    d       = λu.π
    E       = λu.u H box(job(J)).

Thus E b₀ and **every** E (d bᵢ) reach H by weak-head reduction. At each positive level bᵢ₊₁ reaches tick(tr(sc(i))). At the first step π selects the initial number. At later steps tick projects incr and applies it to the old number. Every needed operand starts with two lambdas when supplied. This can require completing a child before its parent. At the positive left row, E selects job(J) and applies it to the translated numeral. Consequently

    J sc(i) →* encode(y)   implies   E bᵢ₊₁ →* y freely for every tag.

See Mark.direct, side, countIndex, deliver and Call.turns. The delivery restores literal syntax. The test only needs one schedule. The [small independent check](../../experiments/commands28/addressed.py) records three schedules that instead passed straight through an intended application to its contractum.

For a fixed choice of head take the ordinary diagonal p(F) = Δ Δ where Δ = λx.F (x x). This is easy at every tag. If Δ were β-equivalent to W(F,t), apply them both to the sixfold constant with value H. The half produces H while Δ produces an instance of F, ruled out in §3. Hence the root of Δ Δ can be fired for free, reaching F (Δ Δ). This fact needs neither coverage nor a worker.

## 5. Build the closed worker without presupposing a solution

Let A be any infinite decidable subset of the natural numbers starting at zero. The requested levels will be i+1 for i in A. Fix the bit r choosing C or its coat. The following two constructions discharge the specifications Table and Worker of Mark.prescribe in ordinary mathematics.

**Table.** At i in A let j be the number of smaller members of A. Decode j as a possible y and two finite β reductions from y and F y to the same term. Reject malformed or open syntax. Check the annotated redex positions, capture-avoiding contractions and literal endpoints. Output y exactly on success and p(F) on failure. Use p(F) at unselected addresses too. This total algorithm works on any supplied closed syntax F. Every fixed spelling occurs, since Church–Rosser supplies finite reductions, the coding can include their exact starting text, and the ranks on A attain every natural number. Neither the fixed count nor an equality oracle is used.

**Worker.** Fix an effective coding of closed texts by natural numbers, for instance tagged pairs of constructor names and recursively coded subtrees, with de Bruijn indices at variables. Use a fixed closed default at invalid codes. On Scott inputs n and i, form the following text by finite tree operations. For the decoded x build Jₓ = x sc(n), the four data of §4 with J = Jₓ, and Fₓ chosen with r from those data. At i in A produce the text of paint(select(Fₓ,i)) using **those same data**. At the remaining indices produce p(Fₓ). None of the represented calculations is run except for checking the finite proof supplied as data.

For precision about the compilation, a machine with finitely many natural registers can implement this algorithm using increment, decrement with zero test and finitely many instruction labels. Decode and encode the trees by bounded pair manipulations and use a stack of pending subtrees. The decision program for A is fixed in the finite program. Represent each label by the selector of its instruction in a finite tuple, each register by a Scott numeral. A recursive dispatcher passes the new label and registers to itself. For the decrement instruction apply the current numeral to the zero branch and to a lambda taking its predecessor for the nonzero branch. For the increment instruction construct λz s.s n. A self-application fixed point unfolds the dispatcher one instruction at a time. By induction on a terminating machine computation there is a forward reduction to its finite answer. Nonselected continuations need not run. Apply the same case operations to the resulting finite tree.

To return **normal syntax code**, first introduce two new binders a,b. Under them traverse the output tree with a stack of the actual variables in scope, nearest first. A variable index picks that entry by repeated predecessor and stack elimination. For an application of M to N produce a Q(M) Q(N). For an abstraction produce b (λz.Q(body)), pushing z on the stack only in this subtree. Old stack entries and a,b are weakened under z by ordinary capture avoidance. With an initially empty stack the closed, well-scoped tree can never read a missing entry. Structural induction gives a forward reduction to λa b.Q(v), the literal encode(v). Its constructor heads are bound variables. In particular a redex of the represented v never has to fire. This gives a single closed worker K at the chosen A,r. The branch and stack operations can use fresh names throughout and are independent of the text supplied for x.

Finally take n = code(K) and J = K sc(code(K)). The specification for **arbitrary** input x now gives the actual row syntax relative to the data containing J itself. K's source was never needed in its own construction. Mark.install verifies this specialization.

## 6. Count all solutions and all serving positions

Every selected left row reduces to paint(x) for a certified fixed x, hence is fixed. Every unselected positive left row reduces freely to p(F), hence is fixed and easy at every tag. This proves the premise on raw terms in §3. The displayed markers at zero and on the right are outside the fixed set.

For **any** fixed spelling x, a selected row y reduces to paint(x), so y =β x. By realization of its listed pair and reduction on the right,

    x =β F x =β F y =β F (E (d bᵢ₊₁)) =β F H.

For the coated head use congruence under Ω after C021. There is at least one fixed point by self-application. This proves uniqueness, including every spelling with no finite distinguishing observation. Consequently every positive left row has contact with every X(F,t). On a selected row the forward reduction to paint(x) invokes §3 at every tag. On the other rows the free delivery and the one diagonal step give a free comparison. This proves the promised exact set.

In particular, one early row can serve all tags even in a genuine singleton. The same example has arbitrarily late serving rows. It does **not** refute the claim that late service is necessary. A finite A cannot be inserted into the Table specification. Every F has infinitely many fixed spellings just by nesting identity applications around a single fixed term, and Table covers spellings exactly. The question left open is whether finitely many hard rows can suffice in a different construction with a proof of total coverage.
