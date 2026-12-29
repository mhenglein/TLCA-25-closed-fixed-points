# A finite menu of labels from weak-head calculations

29 December 2026 · [Plan](display-plan.md) · [Lean fragment](Cascade7.md) · [Limits](display-limits.md) · [Replay](display-replay.md) · [Review](../../reviews/moves28/display.md)

## Result

Use the [repeated list and selector problem](twin.md). Write L(z,c,x) for the actual list with fields (I,I,λ_.z,c) and old value x. Put Ω = (λx.x x)(λx.x x) and ⟨x,y⟩ = λp.p x y. A selector h is closed with X(h X) =β h X for every closed X. For **any** closed parameter z the problem is

    W(z,y) = λa.Ω a L(z,a,y)      P(z) = λa.Ω a L(z,a,a)
    F(h,z) = λX.W(z,h X).

Let S be a finite list of closed terms. Suppose each y in S has some weak-head calculation

    y →*wh Ω a L(u,c,x)      with u,c,x in S.

There is no restriction on a. The calculation, inputs and number of steps can depend on y.

* Only **finitely many** tags s modulo β can hit any member of S by either raw program of [W35](arc.md). The bound is uniform even if the left program, its closed h and its printed parameter vary. A hit means equality modulo β with the member.
* For every z equal modulo β to any member, and every selector h, **F(h,z) has countably infinitely many closed fixed classes**. There is a closed map injecting all closed β-classes into these solutions and avoiding P(z).
* This also works for a directed self-call z →*wh Q_h,z Q_h,z ⟨Ω,s⟩ with a selector h, even when the final selector used in F is different. This case uses a possibly infinite right-hand set.

These are sufficient conditions. Independently of them, every closed y =β Ω a b has a unique literal last argument on its stabilized head calculation. The next section states the exact meaning of this assertion.

## One term at a time

A step on the weak head contracts the head redex of the operator spine. It never works inside an argument or under a lambda. Say w belongs to y if y →*wh k w for some k =β Ω c. This is `Master y w`.

**Existence.** By Church–Rosser and rigidity of Ω, y reduces to Ω a′ b′. Factor that reduction into weak-head steps and a reduction below the spine. The latter preserves the final application node. Hence it starts at k w with k reducing to Ω a′. The terms k and Ω a′ can differ literally.

**Uniqueness.** A term equal modulo β to Ω c cannot expose a lambda since the two sides would have no common reduct. Starting at k w, every further weak-head step therefore stays in k and leaves w exactly as written. Weak-head steps are deterministic, so any two finite paths from y are comparable. Their stabilized arguments coincide. See `activeEnd`, `master` and `unique`.

**Reduction.** For any y →* v b with v =β Ω a, w →* b. Follow the specified path to k w. At each step the given reduction can either follow that step or reach v b by working below the spine. In the second case the current left child reduces to v. The preceding argument then freezes the current right child for the rest of the specified path. It is literally w and reduces to b. At the final k w the same conclusion follows by factoring the remaining reduction. Thus for **any** y →* y′ the selected w reduces to the selected w′. See `projectLast`, `monotone` and `follows`.

**Early labels.** An early endpoint is k′ w′ where k′ passes the [packet test](veil.md) and ⟨Ω,s⟩ →* w′. This cannot occur from k w, because every reduct keeps a left child equal to Ω c modulo β and that fails the test. Before this point the same factorization argument charges each early endpoint to a literal last argument of some term on the finite path. This argument reduces to w′ and is therefore equal to ⟨Ω,s⟩ modulo β. Pair projection recovers at most one class of s per argument. See `menu` and `anyTall`.

## Closing the argument through the list

Let D be a set of closed terms. We require each member y to be equal modulo β to a two-argument Ω, all early labels to be charged to a single finite list of potential pairs, and for **each** reduction y →* Ω a b we require

    L(u,c,x) →* b        for some u,c,x in D.

Call these requirements `Control`. They follow for a finite display as above. More generally a source with selected last argument w suffices if L(u,c,x) →* w for three members of D. Such a source remains adequate after any reduction. A finite list of these sources can supply any number of their descendants, together with the stream sources of [W37](nest.md) whose fields stay in D. These streams add no early labels. This is `Basis`, with no finiteness assumption on D itself.

Take any common reduct r of a raw left call and y in D. The [packet dichotomy](arc.md) gives either an early endpoint, already charged, or a late endpoint with a two-argument prefix whose head reduces to Ω. Normalize just this head. The last argument is unchanged and remains a reduct of the left list. The hypothesis on D supplies the right list reducing to this very same argument. The two-list test in [W30](fresh.md) and the literal test in [W35](arc.md) give a contact of the original raw call with u, c or x at a **strictly smaller** common reduct, measured in application nodes. In the literal case the exclusion of lambdas uses the two-argument Ω condition at the appropriate right fields. Descend until reaching an early label. This proves `detect` for the union of all permitted calls, without inserting a conversion at a smaller contact.

For any one potential pair, at most one integer i admits a t with the pair equal to ⟨Ω,⟨I,⟨witness i,t⟩⟩⟩. Project the pair three times and apply separation of the library witnesses. Pick i greater than all these finitely many indices. The [W34 supplier](twin.md) applied to ⟨witness i,t⟩ is then fixed, avoids P(z), and gives equal values exactly for equal t modulo β. It is a closed map for each fixed h,z,i. The cutoff is an existence result. No decision procedure for β is assumed. The count is exact by countability of finite syntax. See `uniformMaps`, `offers` and `obstruction`.

## Directed self-call

Let b = Q_h,z Q_h,z ⟨Ω,s⟩. The two head steps of the job and three steps of first projection really give b →*wh Ω p L(z,p,b) with p = h(W(z,b)). If z →*wh b as well, take z and b as the two sources. Add all n[W(z,b)] where n passes the two probes of [W37](nest.md). This set contains p and is closed under the stream test since the next list also prints z and retains b. Thus the same finite menu works. See `dispatch`, `direct` and `directMany`.

For an instance set J = λl.Q_h,(l l) Q_h,(l l) ⟨Ω,s⟩, using capture-avoiding substitution for the printed parameter. Then J J takes exactly one head step to its required self-call. The theorem `realized` gives both fixedness under the [W38 test](pinch.md) and infinitude for every final selector. This example is not claimed to be outside all earlier families.
