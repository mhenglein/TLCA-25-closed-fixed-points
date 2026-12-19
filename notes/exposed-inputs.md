# How many places can carry the input in one application?

19 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7867009506) · [Price test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7867237009) · [Delay repair](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7867372847) · [Checks and Lean replay](../reviews/exposed-inputs.md)

Work in pure finite λβ, including reduction under binders. Equality means β-conversion unless termed literal. B[z] has only z free, F = λz.B[z], and B⁰[z] = z. A zero has no abstraction reduct. Write Ω = (λx.x x)(λx.x x) and I = λx.x. All fixed classes counted are closed.

1. For a passive single input and a cancellation condition at z, **finite count forces arbitrarily many disjoint positions already in one application**. The same fixed class V works throughout. At any one of these positions, changing only V to a fresh x reads B[x] openly. Previously obtained positions can all be retained. This strengthens the [test with groups in late powers](spare-argument.md#6-what-the-original-open-iterates-must-contain) under these hypotheses. It applies in particular to every such passive B injective on closed classes.
2. There is a family of open fixed points charging exactly rn+1 parallel rounds to compare the nth iterate back to the point, for any chosen positive r and n, under the hypotheses of §3. These include single passive inputs with distinct powers and some cases with unbounded copying over the powers. A cheaper closed comparison must lose a specific matching of calls.
3. A closed operator with distinct powers can have bounded reverse costs on **every** periodic point and infinitely many fixed classes. Thus even the open price conclusion needs restrictions.

The slot and price results are ordinary proofs. The [replay](../reviews/exposed-inputs.md) checks the delay comparison in §1 and the branching counterexample in §5. The [full spectrum](../research/problem.md) remains **open**.

## 1. Augmenting a finite collection

Assume throughout this section

* each reduct of B[z] has exactly one z, never the immediate operator of an application,
* B[z] ≠ z,
* for every H[z] with at most z free, B[H[z]] = B[z] implies H[z] = z.

Call the first condition **passive** here. The last condition follows already from the singleton closed fibre of B[Ω] at Ω. Indeed H[Ω] = Ω then. Every reduct of H[z] must retain z, since B[z] cannot be equal to a closed term. By confluence H[Ω] reduces to literal Ω. Mark the supplied occurrences of Ω. These zeros take only self-steps, so the path lifts to H[z] by ignoring steps inside the marks. At least one mark survives, and no proper subterm of Ω is Ω. Hence H[z] reduces to z. Closed injection suffices. If B[z] = z then every class is fixed.

A **slot at V** in a closed U is a position holding a closed A = V, where replacing that occurrence by fresh z gives a literal reduct of B[z]. Here V is fixed, so U = V. Several slots are tested individually, leaving the other contents in place.

**Theorem.** If the count is finite then some fixed V has the following property. Given any nonempty finite set of disjoint slots at V in U, there is a reduct of U retaining those slots and containing another slot at V disjoint from them all.

In particular start with B[V] and its supplied V. For every m ≥ 1 one obtains an m-ary M with

    M(V,…,V,x,V,…,V) = B[x] openly at every one of the m positions.       (1)

There is a single presentation in which each reading is even a reduct of B[x], using a common reduct of V as the other arguments. M is passive in each variable in all reducts. Indeed fill the other variables by the actual slot contents to project any open reduction. They cannot contribute the fresh variable being tested. To synchronize the contents take a common reduct at all slots independently. The theorem also applies after any preliminary open reductions of B[z] and filling z by V.

### Tracking a slot

In every reduction of U a slot has a unique descendant. Steps split into interior steps and steps of the open expression with the slot replaced by z. No redex can cross the boundary, since the slot is never applied. Substitution at an exterior redex retains the slot exactly once by passivity. For a parallel β round the same argument gives at most one round on the content. One can perform the chosen contractions inside out, following the single copy through the exterior substitutions. Disjoint slots remain disjoint, since they are closed. In particular none can acquire another slot by substitution into its body. These assertions concern marked positions, even when there are accidental identical copies elsewhere.

A weak-head step of the whole U never takes an interior step. To reach the slot on the head spine would require either its use as operator or a whole open reduct z. Both are excluded. Here weak-head reduction stops at the first abstraction and never reduces arguments.

### A delayed fixed point

Use [Directed.Delay](../formal/FrontierResearch/Directed/Delay.lean#L42). Write v Iʰ for h successive applications to I. Take the normal code Q and the fixed closed normal decoding operands J,S,K,I with Q J S K I →* F. Use fresh unused u's and put

    Hₕ = λv q.q J S K I (v Iʰ v q),      Nₕ = λu₁…uₕ.Hₕ,
    pre(j,h) = (λu₁…uⱼ.Hₕ) Iʲ Nₕ Q,
    Tₕ = pre(h,h) →ʰ pre(0,h) →* F Tₕ → B[Tₕ].

Each Tₕ is fixed. It has no normal form. Otherwise a normal form L is reached also from B[Tₕ]. The old slot must then contain a proper normal reduct of Tₕ, necessarily L itself by confluence, an impossibility. Each pre(j,h) is an application, all of its abstraction subterms are normal and no proper closed subterm is a zero. Indeed its proper nonnormal prefixes can reach binders and its closed normal subterms are abstractions. While j > 0 the only nonidle parallel round decrements j by one.

Under finite count choose V = Tₕ for unbounded h. In fact we only need these repetitions for the theorem.

### Paying only for the left arm

Write d(L,A) for the least number of parallel rounds from L to a common reduct with A, infinity if there is none. The arm from A is free. Allow idle rounds. We use two projection facts.

* Given p rounds and an arbitrary reduction from the same source, the latter endpoint can take p rounds to a reduct of the former endpoint, by [parallel rectangles](../formal/FrontierResearch/Directed/Budget.lean).
* Given weak-head steps and an arbitrary reduction from the same source, the latter endpoint can take weak-head steps to a reduct of the former endpoint. For one head step against one parallel round, follow the operator spine. At the redex the round either contracted it already or leaves one weak-head contraction. Substitution gives a parallel round from the first head result. Iterate over the head path and then the other reduction. See `passHead` through `passRed` in the replay.

First advance the old contents Aᵢ independently. If V has an abstraction reduct, give all Aᵢ literal binders by confluence. Otherwise advance them to reducts of B[V], retaining a proper closed zero by slot tracking. In the former case they stay nonnormal abstractions. In the latter they keep a proper closed zero in every subsequent reduct. Thus **no pre(j,h) can equal or contain a reduct of any Aᵢ**. Reuse U,Aᵢ for the advanced terms.

Take b bounding all d(Aᵢ,U), finite since all represent V. Choose h > b with Tₕ = V. Put X = B[Tₕ]. Minimize l in the comparison

    X ⇒ˡ M →wh* N ←* Aᵢ

over all i, where ⇒ counts parallel rounds. A comparison exists by confluence. Project the b rounds of a comparison from Aᵢ to U across Aᵢ →* N. This gives

    X ⇒ˡ M →wh* N ⇒ᵇ R ←* U.                                            (2)

The supplied Tₕ in X reaches a slot P in R by at most l+b internal rounds, since the intervening weak-head steps cannot enter it. All old slots of U also reach R with contents Aⱼ′.

Suppose P and some Aⱼ′ overlap, including coincidence. Replace the inner position by z inside the outer, giving H[z]. This has no other free name since both contents are closed. Reading R at the inner and outer slots gives B[H[z]] = B[z] openly. Hence H[z] = z. By weak-head factorization of a reduction to z the outer reaches the **literal inner content** by weak-head steps alone. Substitute the inner content in that head path and stop. Consequently

    Tₕ ⇒ˡ⁺ᵇ P →wh* P′ ←* Aⱼ,             P ≠ pre(j,h) for every j.         (3)

If P is inside Aⱼ′, use P′ = P and continue the right arm. If P contains Aⱼ′, use P′ = Aⱼ′. The exclusion in (3) follows in the first case because P is itself a reduct of Aⱼ and in the second because it contains one.

Strip the compulsory h rounds from (3), padding by idles if necessary. Project the remainder from pre(0,h) across its opening to X. We obtain X ⇒ˡ⁺ᵇ⁻ʰ W ←* P. Project P →wh* P′ over P →* W by the second fact. This contradicts minimality of l, since b < h. Thus P is disjoint from every old slot, proving the theorem.

The formal `Exposed.escape` gives (2) with (3) impossible for any listed Aⱼ. The inference from overlaps to (3), including slot tracking, is the ordinary part. Using the normal delayed driver avoids the [early unguarded delay estimate](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7867321076), where work inside the halves could overlap the delay.

## 2. Two controls for the conclusion

Take the literal B[z] = J[K[z]] of [Closed replacements](closed-replacements.md#2-literal-lists) or [Forward certificates](forward-certificates.md#2-a-terminal-with-compulsory-children). Both give closed injections, with a fixed V represented by every inner front and back print. The literal B has a leading binder. The old z in a wrapper a z stays passive even in unfinished reductions. Here is the [head factorization test](feedback-levels.md#3-following-a-single-input-through-arbitrary-earlier-work) for these instances. At an initial stage with at least two arguments left in a front block, the wrapper and tail are the last two arguments. With only the tail left to consume, the wrapper has moved into a new first child in the pending body. After the block it is still there. In that child the same analysis applies, and none of the terminal generators has the old wrapper. Tail applications split because a full stage has no binder reduct. Descend into the smaller body or argument at each actual head stop, using exact weak-head factorization. The wrapper head a itself stays bound by the field binder. Apply first to the outer field and then to its retained inner field.

For any m use an inner root with m−1 immediate children and no grandchildren. To leave the old slot at the root take m−1 backs. For the ith child, numbered from 1, take i fronts at the root and then m−1−i backs. The first front moves the old payload into the first child and each later front shifts it one place. This gives identical shapes after index normalization, including the same terminal parameters when the backs use their prescribed blocks. All unselected payloads equal V, so reduce them to a common reduct of V across the finite list of readings. Leave J outside unchanged. This realizes the simultaneous readings in (1). In the forward certificate example the Tₕ of the literal B all belong to V by the cost-zero one-state submission Tₕ →* B[Tₕ].

Both examples have [infinitely](closed-replacements.md#6-the-other-fixed-classes) [many](forward-certificates.md#5-escaping-at-a-prescribed-rate) fixed classes, including an exceptional X ≠ V which cannot be separated from V by the naive closed replacement test of those notes. Large collections at V alone do not give an upper bound.

In fact **exactly V and X** admit two disjoint slots in either example. Here is the additional check.

* At X = J[I] choose m different outer levels requesting the initial K field with its sole wrapper marked. These occur arbitrarily late. Take successive fronts along the first-child chain through the last chosen level, always leaving I in the moving wrapper. At the selected levels decode the print to K[X], or K[X₁] in [the forward example](forward-certificates.md#3-installation). In the latter case keep the outer parameter at R₀, so the supplied terminal is literally T₀ and the new X uses R₄. To read any selected slot start at J[K[z]], follow the same chain until its level, there use a **back** on the empty tail instead of a front, and continue on the child with I. The old K[z] stays at the selected level. The other payloads can be made identical, and X₁ = X. This gives arbitrarily many slots.
* If a fixed Y differs from both, take a slot reading and finish the J field and the retained K field by waves, still tracking any other slot. In the finished J field the old K payload must be the unique payload U with J[U] ≠ X. Indeed it represents K[Y], and all outer prints give X under J. In that same K field the old Y must be the unique payload different from V. These statements apply to **each** reading of the same endpoint. The [finished reading](closed-replacements.md#2-literal-lists) and its [terminal variant](forward-certificates.md#arbitrary-reductions) follow the selected old wrapper even through partial blocks. Factor with z free, using the same spine lengths, tail splits and variable-headed wrappers, and restore its final content. The finished shape outside the selected payload is unaffected. Thus the two positions would coincide.

At either V or X, unbounded collections imply augmentation in these examples. Join the given k slots to a term with k+1, first advancing all contents to abstractions. The strict nesting test of §1 would require a weak-head step from an abstraction. Thus at least one new slot is disjoint. In particular requiring **two different** classes with the augmentation property still passes these controls.

## 3. The exact cost with a free label

Here B is any unary template as in the introduction. Keep its literal spelling for costs. An occurrence of an input is persistent if giving just that site its own fresh name leaves no reduction erasing that name. Width is the supremum of the number of individually persistent sites over reducts. We use the [width rules](linear-images.md#2-recovering-multiplicities-and-the-open-equation) below.

Take r ≥ 1. Write O[u] = Ω u. In this section use the following new local letters. Choose normal Q with Q I →* F, for example by guarding every application in F with a fresh variable bound outside. Put

    J = λl q s.q I,                P = λp a.(p J Q)(p p (Oʳ[a])),
    D = λb u.Ω (b b u),           K(t) = (λu.Ω (D D u)) t,
    R₀(t) = D D t,                Rᵢ(t) = Oⁱ[R₀(t)],
    Wᵢ(t) = P P Rᵢ(t),            W(t) = W₀(t).

Here P J Q reduces to (J J Q)(J J (Oʳ[Q])) and then to Q I. Also R₀(t) → K(t) → O[R₀(t)]. Consequently

    Wᵢ(t) →* B[Wᵢ₊ᵣ(t)],           Wᵢ(t) = W(t) = B[W(t)].                 (4)

These hold with t free or replaced by any closed term. For **free** t and n ≥ 1,

    d(Bⁿ[W(t)], W(t)) = rn + 1                                          (5)

under either of the following hypotheses.

* For arbitrarily large M there is an observation H[z] such that H[Bᴹ[z]] has width one in z and H[Bʲ[z]] are pairwise different openly for all sufficiently large j. H and the threshold may depend on M.
* B[z] is a zero with finite width w > 1.

In particular take H[z] = z if the powers have width one and are distinct. This covers passive B as in §1 injective on closed classes. Indeed a repetition would cancel on closed inputs to give Bᵏ[Ω] = Ω for k > 0. But every reduct on the left retains a proper Ω, whereas the right can only stay Ω. The second hypothesis allows width growing as wⁿ.

### The paid arm

For the upper bound take n openings (4) on the free arm. On the paid arm advance the timer in W(t) to Rᵣₙ(t) in rn+1 rounds. The first round gives K(t). Each intermediate round contracts its root while firing D D under the binder, giving O[K(t)] in place of K(t). The last contracts only the root of the remaining K(t). The upper bound also works at arbitrary closed t.

Suppose the paid arm takes h rounds to a reduct of W(t). Continue that endpoint by choosing h waves on the paid source. In a wave take a [full development](../formal/FrontierResearch/FastestPoint/Development.lean) followed by specified reductions. Any such choice is possible. The parallel triangle projects the first round to full development and the rectangle projects the remaining rounds across this continuation. Iterate, carrying the free arm along.

Specifically, start with exterior Bⁿ[z] and W(t) at all z sites. Develop the exterior and every supplied call once. No redex of the source crosses a call boundary, since its root is an application. Complete each developed call by consuming the waiting binder, decoding the coefficient and installing B with the next call. This gives a reduct of the full development even when the exterior copied or discarded calls. In the timer use just the full development, **leaving K pending**. Thus at the endpoint we have

    E[z] a reduct of Bⁿ⁺ʰ[z], with every z filled by
      P P (Oᴸ[K(t)]),     L = rh + h − 1,     when h > 0,                (6)
      P P R₀(t)                              when h = 0.

One wave fires D D on the initial timer, and every subsequent wave adds one O by the simultaneous contraction in K. Each call opening adds r more. The occurrences of Ω in P,D only stutter.

### The free arm

In any finite reduction of W(t) track disjoint outstanding calls. Initially there is one of generation zero. A release

    P P A →² (P J Q)(P P (Oʳ[A]))

places a new outstanding call in the argument with generation increased by one. Exterior steps may copy or erase calls, and may do arbitrary work on a released coefficient. An outstanding call remains an application until the second contraction of the release. Its environment cannot use a binder from it before release.

Here are details for unfinished reductions. While the call is waiting its operator is either P P or an abstraction reached from P P. In the latter case record the path under that binder from

    (P J Q)(P P (Oʳ[a]))

to its current body with a free. Until the binder consumes the argument A this work leaves the actual timer intact, apart from separate steps inside A. Exterior copies inherit the record. When the binder is consumed, use the displayed release first, then replay the recorded body path with the current timer substituted for a. This gives the literal endpoint and records any new calls inside it. Substitution preserves every specified contraction even when a is copied or erased.

Process a finite path in order, recursively interpreting a recorded path when a release completes. Each such invocation starts with the new operator P P. It can invoke another replay only on a strictly shorter path, since producing the next waiting binder already required the P P contraction. Exterior copies repeat work only finitely often in each path. The calls have no free names subject to substitution by their environment, since the distinguished free t is never bound.

Every occurrence of the free t remains in the timer of exactly one outstanding call. Each timer has, from the inside out,

* the label t as the last operand of D D or of a binder reached from D D,
* zero or more successive O frames,
* immediately outside these, the application of the outstanding operator to this timer.

After D D fires its binder body begins with O and contains its argument once, in the same timer pattern. Work under this binder preserves that property by induction. Consuming it adds at least one frame and never removes any old one. In particular a generation g timer has at least rg frames. The operator immediately outside the frames cannot be Ω, being P P or a binder.

At the common endpoint (6), the t positions thus identify the same whole calls in both readings. Start at t, take its immediate parent, follow the maximal chain of O frames, and take the next application. Every left call is read this way once and every surviving right call is read. Hence every surviving generation g satisfies

    rg ≤ rh+h−1 if h > 0,             g = 0 if h = 0.                      (7)

### Reading all depths at once

Choose q larger than every generation in the finite reconstruction, **including erased calls**. At generation g read each outstanding call as B^(q−g)[z], independently of its argument or waiting state. This is a β-equation throughout the reconstruction. A release preserves the reading because P J Q implements F. Steps in a still pending operator or timer have no effect, and exterior steps replay by substitution. At a consumed binder the finite replay just described justifies the reading after release. Thus, splitting all z sites of E into separate inputs, with gᵢ the matched generations,

    B^q[z] = E( B^(q−gᵢ)[z] )ᵢ.                                        (8)

We claim some gᵢ ≥ n+h.

In the observation case choose M ≥ n+h as in the hypothesis and apply H[B^(M−n−h)[−]] to (8). With all sites on the right replaced by a single fresh name before filling, this exterior equals H[Bᴹ[z]]. Exactly one site among the original split sites is persistent. Indeed separately named dispensable sites can be erased simultaneously by confluence, and a reduction after naming projects both ways under identification of free variables. Width one excludes two persistent sites, and erasing all sites would give width zero. Hence all fills except the surviving one can be changed freely. Giving every site that fill gives

    H[B^(q+M−n−h)[z]] = H[B^(q+M−gᵢ)[z]].

Choose q sufficiently large also for the threshold of H. This forces gᵢ = n+h.

In the zero case write Lᵢ for the width of the ith variable of split E. Then

    ∑ Lᵢ = w^(n+h),             w^q = ∑ Lᵢ w^(q−gᵢ).

For the first identity, all finite width maxima can be attained simultaneously. A persistent site has a persistent descendant in every reduct, since otherwise one could erase all its descendants by confluence. Distinct sites retain disjoint descendants. Take common reducts attaining the separate maxima and then identify the names. For the second identity, the fills are zeros, so all reductions project to the exterior and to the individual copies of the fills. A site in a copy is persistent exactly when its exterior occurrence and its interior site are both persistent. Either erasure can be replayed, and freshening the interior site cannot turn the zero into a term with a binder reduct. Thus widths multiply for a single uniform fill, giving wʲ for power j, and add with the displayed weights for separate fills. This applies at the spelling in (8) by β-invariance of width. If every gᵢ < n+h the second sum exceeds w^q.

In both cases (7) excludes h = 0 and gives rn ≤ h−1. This proves (5).

## 4. What a closed shortcut would have to do

Take a rigid closed label t = Ω L₀ with L₀ a closed normal abstraction larger than P,D and Ω. No occurrence of t in (6) lies inside a displayed call except the one in its timer. The only redexes of t are stutters. A copy of t cannot straddle a displayed call boundary, since that would put the nonnormal call properly inside t. Track the **supplied** labels on the free arm. They still have the timer reading of §3. Literal equal terms created separately need no marks.

Under either hypothesis of (5), a comparison costing h < rn+1 must, after the paid waves, have a displayed call with no tracked label or a tracked label outside the displayed calls. Otherwise the same positions match the same calls, and the cut (8) still uses fresh z, giving the same contradiction. In particular an empty set of right survivors cannot help, since it would make B^q[z] equal to a closed term.

Suppose B is passive with distinct open powers. There is only one displayed call, so at least one tracked right label lies **outside** it. In fact the exterior after h waves consists of n copies of ΔʰB followed inward by Δʰ⁻¹B,…,ΔB,B, omitting the last list when h = 0. Here Δ is full development on the open expression. No redex straddles a substitution between these layers by passivity. Thus the label must occur in some ΔʲB itself, 0 ≤ j ≤ h. It cannot contain the still supplied call, even across multiple boundaries.

With Q obtained by replacing each application M N in F recursively by i M′ N′ and abstracting i, there is **exactly one** outstanding call at each stage on the right. Indeed (P J Q) z is passive. Until the last argument is consumed it stays a single operand. Every abstraction reduct of P J Q comes from Q I by [weak-head factorization](../research/claims/C019.md), since the head calculation goes through Q I before reaching a binder. Once I has been supplied, project remaining administrative I M′ pairs to M′. Contracting these identities leaves the projection unchanged. Other steps give ordinary steps of the projected expression, since any abstraction already applied away from the guards remains applied after the projection. This operation commutes with substitution, counts z exactly and preserves any application with operator z. The projection after the final argument is supplied is a reduct of B[z]. Thus passivity holds at all stages. Composition preserves it, and the same argument works in each replay of §3. Hence a shortcut with this Q loses the match on both sides. For the stronger uniqueness assertion a general normal decoder is insufficient. With B[z] = λu.u z, the normal Q = λi z.i (λa.B[z]) z allows a temporary second copy of the input.

For a finite fixed set, choose a representative Y of every class and an integer C bounding all d(B[Y],Y). By rectangles d obeys the directed triangle inequality, and applying B does not increase d by simultaneous substitution. Hence for each fixed Z = Y,

    d(Bⁿ[Z],Z) ≤ d(Z,Y) + nC + d(Y,Z).

So for every r > C, **each** such closed t forces the mismatch at all sufficiently large n, with a threshold allowed to depend on t and r. The free t lower bound cannot by itself contradict this. The operator can compute new copies of closed syntax and the bound here gives no uniform control on the threshold.

## 5. A branching counterexample

For comparison use fresh local notation and the literal closed generator

    D = λd u v.d d (d d u u) (d d (d d v v) (d d v v)),
    E(u,v) = D D u v,      A(x) = E(x,x),       F = λx.A(x).

Then E(u,v) →³ E(A(u),A²(v)). The operator F is λI, so [C017](../research/claims/C017.md) gives infinitely many closed fixed classes. Its powers at I are all distinct. Yet for **every** y, even open, and all p > 0, if d(Aᵖ(y),y) ≤ c then

    d(A^(kp)(y),y) ≤ 2c             for every k ≥ 1.                       (9)

To see distinctness, give the finished trees on I,E the integer score s(I)=0, s(E(u,v))=2s(u)−s(v)+1. The score of A(u) is s(u)+1. The head block preserves the score. Completing the block at every old node inside out extends full development, giving cofinal finished trees of the original score. In a reduction between finished trees use [exact weak-head factorization](../research/claims/C019.md). A node head has successive spine lengths 3,2,1,3, always with an abstraction head. The stop before restricted reductions must have the final spine length. Hence between nodes one takes whole blocks and then reduces the two children separately. A leaf stays a leaf. Induct on the target tree, then finish a join from one side to prove β-invariance on these trees. In particular s(Aⁱ(I)) = i. The same block on an input variable doubles or quadruples the occurrences in the two branches, and all persist because all binders are used. The open width of A is infinite.

For (9) first show for all q ≥ 0 and n ≥ 1

    d(A^(qp+n)(y),Aⁿ(y)) ≤ c.

Use lexicographic induction on (q,n). At q = 0 use equality. At n ≥ 2 lift the preceding comparison through A in parallel. At n = 1 and q = 1 lift the hypothesis. At n = 1 and q ≥ 2 take p head blocks on the free side from A(y), giving E(Aᵖ(y),A^(2p)(y)). The two children A^(qp)(y) on the paid side compare with these by (q−1,p) and (q−2,2p). Take their rounds simultaneously. Now choose q = k−1 and n = p and use the directed triangle with the hypothesis. In particular even the free label construction can have bounded costs for a fixed r as n grows.

**Next question.** Under the passive hypotheses of §1 with distinct powers, can the mismatch of §4 for all sufficiently large n be made to force a closed fixed class admitting only one slot? The two controls have such classes despite unbounded collections at V and X. A bounded reverse cost alone cannot serve as a finiteness test by §5.
