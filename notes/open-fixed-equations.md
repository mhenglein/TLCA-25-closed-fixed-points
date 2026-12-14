# Equations at a free fixed point and two tests for a return

14 December 2026 · [A140](../research/approaches/A140.md) · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/138#issuecomment-7710135051) · [Test plan](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/138#issuecomment-7710347883) · [Strengthening](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/138#issuecomment-7710566754) · [Checks](../reviews/A140.md)

## 1. A family of fixed points

Use β-conversion throughout, without η or the ω-rule. Inputs and operators may diverge. A free variable in an equation really is free. The original problem counts **closed** points.

There is a single closed term Y with the following properties. Write S(z) = Y F z for a closed F.

* F S(z) = S(z). An equation between contexts holds at S(z), for fresh z, exactly when it holds on **every open or closed solution** of F. Extra free parameters are allowed.
* Y F = Y G exactly when F = G or some powers of F and G send a free variable to a common closed value. The exponents may differ.
* For the auxiliary map g(H) = λz.H(S(z)), one test always passes. The tests at Ω and K(K Ω), where K a = λw.a, together imply a retraction onto the entire image of g. This entails one or infinitely many closed fixed classes for F.
* In every [A118 run](finite-interpolation.md#1-result) at an exact classifier with n+1 anchors, eventually the whole family of **closed** tags reaches exactly one anchor while the stage operator fixes all of them. At n > 0 even the two auxiliary tests fail. At every other anchor, evaluating g(H) as H applied to that anchor is well defined but already impossible for a closed term on two specified values.

The image tested by A118 itself is the range of classified pairs, with no known transfer to g. [Q001](../research/questions/Q001.md) remains open.

## 2. One free tag for several operators

A key p = (A,B) consists of two closed terms. Write p x for A x B and x[p] for x A B. A key implements F if p x = F x with x free. The definitions in [Engine](../formal/FrontierResearch/OpenFixedEquations/Engine.lean) allow different keys p and q in one packet.

    box(x)     = λy.y x
    V(p,z)     = λv r y.y ((v v z)[p])
    M(p,q,z)   = V(p,z) V(q,z) z
    S_p(z)     = M(p,p,z)[p]

M(p,q,z) contracts to box(M(q,q,z)[p]), which equals box(p S_q(z)) by unfolding M(q,q,z) once. Thus S_p(z) = p S_p(z). For the direct key (λx f.f x,F), abstract F and z in S to obtain Y. A second key uses the decoder and a normal program for F, giving literally the [A137 call](finite-sections.md). [Uniform](../formal/FrontierResearch/OpenFixedEquations/Uniform.lean) supplies both fields by application, without quoting the input.

**Reading an equation.** Fix one variable z. For each key p choose a solution X_p of p X_p = X_p. Choices agree up to β on componentwise β-equal keys. Mark every whole M(p,q,z), and give it the reading box(p X_q). Read a discarded occurrence (λr.b) z, r absent from b, as the reading of b. Use congruence on variables other than z, applications and abstractions, passing under binders without capture. There is no rule for z alone.

The syntax admits at most one reading for fixed choices. A packet ends in a naked z with an application on its left. A discard ends in a naked z with an abstraction on its left. Neither admits ordinary application congruence there. The closed fields are read off the two halves in the packet. Substitutions of readable terms for the other variables respect these rules, including substitution under binders.

In a parallel β-step the two halves of a packet may change their fields **independently**. Their variable-headed bodies leave no other place to contract. The changed fields retain their classes. A root contraction on the two halves leaves one discarded argument z. Removing it gives box(M(q′,q′,z)[p′]) for changed keys. Its reading equals box(p X_q) by the fixed equation for X_q and agreement on equivalent keys. A discard may itself contract. Ordinary application steps use substitution, since a readable abstraction comes from the abstraction rule. Therefore a common reduct gives the same reading up to β on both sides. See [Choices](../formal/FrontierResearch/OpenFixedEquations/Choices.lean), [Parse](../formal/FrontierResearch/OpenFixedEquations/Parse.lean) and [Replay](../formal/FrontierResearch/OpenFixedEquations/Replay.lean).

Under this reading S_p(z) has value X_p. To test one key p, choose an arbitrary X on its class and the usual self-application fixed point of λx.q x elsewhere. This case split is mathematical and needs no λ-term deciding β. [Generic.universal](../formal/FrontierResearch/OpenFixedEquations/Generic.lean) proves the first assertion in §1, including arbitrary substitutions of the extra parameters. The converse instantiates the universal assertion at S_p(z).

[Generic.simultaneous](../formal/FrontierResearch/OpenFixedEquations/Generic.lean) allows all the S_p(z) in the same equation. The checked assignments are one-variable expressions evaluated at one common term, satisfying both choice laws there. In ordinary syntax any prescribed finite list of open choices with the required agreements can be given this way. Use a Church tuple of the choices and take a fixed projection for each specified key class. Use the canonical closed fixed point on the rest. The empty case needs no projection.

## 3. When the images meet

Let p implement F and q implement G, with **different** keys modulo componentwise β. Take arbitrary one-variable terms c,d without z. Then

    c(S_p(z)) = d(S_q(z))
       iff
    c(Fⁿ x) = W = d(Gᵐ y)   for some n,m ≥ 0 and some closed W,

with x and y free. For the reverse implication substitute the fixed solutions. For the forward direction read the left solution as any solution of F, leaving a canonical closed solution of G on the right. In particular use the A137 call at a fresh variable on the left. By [Tag.needs](../formal/FrontierResearch/FiniteSections/Tag.lean), an observation varying through all depths cannot have closed value at this call. Hence c(Fⁿ x) has closed value for some n. It equals the chosen right value by substitution of a fixed point. Repeat in the other direction. The two closed values agree by the original equation. This is [Kernel.crossing](../formal/FrontierResearch/OpenFixedEquations/Kernel.lean).

Thus the two images of H ↦ λz.H(S_p(z)) intersect exactly in the constant functions K W. Indeed, apply equal abstractions to a variable and use the criterion. Conversely each K W is in both images. Taking c and d to be the identity gives [Kernel.equal and classify](../formal/FrontierResearch/OpenFixedEquations/Kernel.lean), using congruence at equal keys. In particular the fixed point families Y F and Y G distinguish inequivalent operators whenever either has two distinct fixed points. A power constant on a variable would identify those two points.

**An injection agreeing on every closed input.** For each t take p_t = (λx b.F x,t). If F has two distinct fixed classes, t ↦ λz.S_{p_t}(z) is a closed injection on β-classes by the criterion, with the stated pairwise intersection property. If the fixed count of F is finite too, all S_{p_t}(u) for all closed t,u give just one value. Apply [finite range](../formal/FrontierResearch/Flexible.lean) to the single function of the Church pair of t,u. This is an ordinary corollary. Neither agreement on closed arguments nor agreement of the actions of two keys suffices for equality of the abstractions.

## 4. Evaluation on two values

Fix p. Write S = S_p, g(H) = λz.H(S(z)) and Ω = (λv.v v)(λv.v v). For a closed solution X the operation g(H) ↦ H X is well defined on β-classes by §2. On codes in the image one may even search for H and a conversion, then return H X. Can one closed D do this by application?

[Evaluate](../formal/FrontierResearch/OpenFixedEquations/Evaluate.lean) proves the equivalence of the following three assertions.

1. Some closed D gives D(g(H)) = H X for all closed H.
2. Some closed D does so for H = Ω and H = K(K Ω).
3. S(t) = X for some closed t.

The only difficult implication is 2 ⇒ 3. The required values are Ω X and K Ω. The second shows an abstraction and the first never does. By [head exposure](../formal/FrontierResearch/UniformViews/Expose.lean), D u with u free reduces to u applied to k arguments. At K(K Ω), fixed by g, k must be less than two. At g(Ω), itself an abstraction, k cannot be zero. Thus D u reduces to u a(u) and

    Ω X = D(g(Ω)) = Ω (S(a(g(Ω)))).

Cancel the rigid head Ω to obtain 3. Conversely take D = λu.u t. Each single test always has a constant answer. If p implements F with finite fixed count, all closed S(t) agree by [Compact.same](../formal/FrontierResearch/OpenFixedEquations/Compact.lean). Exactly one fixed class therefore admits the two tests.

## 5. Two tests for a retraction

Test a closed R at the raw input H by requiring

    R H belongs to the image of g,        R(g(H)) = g(H).

One test always passes, by K(g(H)). The following are equivalent.

1. Every finite list of tests passes with a single R for the list.
2. One R passes at Ω and K(K Ω).
3. There is a closed k with S(k X) = X for every open or closed solution X of p.
4. A retraction onto the image of g exists.

For 3 ⇒ 4 use R h = λz.h(k(S(z))). This lies in the image and fixes g(H) by 3 at S(z). The implications 4 ⇒ 1 ⇒ 2 are immediate. The resulting retraction need not be the R of 2.

**Extracting k.** By [Image.force](../formal/FrontierResearch/OpenFixedEquations/Image.lean), R u z reduces with u,z free to u a(u,z). Indeed set z = Ω, and try u = K(K Ω) and u = g(Ω). The first shows an abstraction, the second never does. Head exposure excludes z since Ω has no abstraction reduct with any arguments. The two tests on u again force exactly one argument. The range test at Ω now gives, with z free,

    Ω a(Ω,z) = H(S(z))                                          (1)

for some H. Put V = g(Ω). Fixation of V applied to z gives

    S(a(V,z)) = S(z)                                             (2)

by cancellation of Ω. The missing step is to read the left of (2) as a context of the generic solution rather than a context of the bare variable z.

Take a common reduct in (1). The Ω head is unchanged and the argument on its right inherits a reading from H(S(z)). The argument reduction lifts to one of a(u,z) with u free. Inserting Ω cannot introduce a contracting operator across a boundary, and its internal steps do nothing. Replace the residual marked occurrences by V. [Recover](../formal/FrontierResearch/OpenFixedEquations/Recover.lean) shows that a(V,z) is then convertible to a term b with a reading. Here are the points needed for this assertion.

* If a mark covers an ordinary application, its replacement is closed and readable. Otherwise follow the subterms. At a discarded tag one can contract the discard in the lifted reduction.
* Ω cannot cover the packet, its initial application, an entire half, or the variable-headed part under the binders of a half. Marks there can only be inside closed fields. Replacing marked occurrences of Ω by V in a closed field leaves it closed. The two changed halves may have different fields. This is why the reading in §2 handles mixed packets.

Use the reading assigning X to the class of p and canonical closed choices elsewhere. At a single variable in place of X the reading of b is one term c. Abstract that variable to get k. The term is chosen once, independently of X. Now read S(b) by ordinary substitution into the S context, and S(z) by the packet rule. Equation (2) yields S(k X) = X for every solution X. See [Section.forceInner](../formal/FrontierResearch/OpenFixedEquations/Section.lean) and [Compact](../formal/FrontierResearch/OpenFixedEquations/Compact.lean).

If p implements F, condition 3 makes S surjective onto the closed fixed classes of F. The range theorem gives one class or infinitely many. Thus a finite count above one forces a specific failed pair for **every** implementing key. This last statement is a necessary condition on a potential finite example.

## 6. What happens during finite interpolation

Use [A118](finite-interpolation.md) with an exact C016 classifier C at n. Its data have n+1 pairwise inequivalent reversal-fixed classes, the anchors Aᵢ. Write F_Q x = L(Q x). The required run property for Qⱼ is that for each closed t, eventually Qⱼ passes at x = t Qⱼ and fixes L(Qⱼ x). Here passing means that Qⱼ x is data and Qⱼ fixes P x. The tagged family used first is the direct one Y F_Q.

[Runs.uniform](../formal/FrontierResearch/OpenFixedEquations/Runs.lean) gives a single closed w, chosen before the family h. For each closed h, at every sufficiently late stage Q, if h Q w is fixed by F_Q, exactly one anchor occurs among **all** h Q u for closed u. Indeed [Menu.wait](../formal/FrontierResearch/FiniteSections/Menu.lean) gives w such that if h Q w and h Q u are both anchors, they agree. Apply the run property to λQ.h Q w. If x = h Q w is fixed, then x = L(Q x), Q fixes x, and so x is data fixed by L. Exactness puts x at an anchor. The waiting argument now applies without any further test, even for u chosen after Q.

At each anchor choose a raw name. The finitely many constant tests at these names ensure that F_Q eventually fixes every anchor. Take h Q = Y F_Q. Its fixed equation always holds. Thus [Runs.isolates](../formal/FrontierResearch/OpenFixedEquations/Runs.lean) gives exactly one anchor in its range at each sufficiently late stage. The index may depend on the stage. There could be other fixed points and even other values in this range. At n > 0 every missed anchor defeats the two evaluation probes of §4. A single miss also defeats the two tests of §5. With finite coverage one can retain any prescribed finite list of original tests as well, by taking the cutoff for that list. No stabilization or finite bound on the stage counts is needed.

An **ordinary corollary** uses h Q on a Church pair of t,u to return S_{p_t}(u) for the keys of §3 with F = F_Q. One anchor is the only one attained anywhere in this whole family at a late stage. Hence one common missed anchor defeats every one of these keys when n > 0. This does not guarantee that each key attains the unique anchor reached by the family, or identify it with the answer for the direct family.

**Only n+2 extra positions for a family always giving fixed points.** This is an ordinary application of the [A118 request argument](finite-interpolation.md#2-asking-about-the-map-itself). Keep any prescribed list. Spend one position requiring a pass at x = h Q w and one requiring fixation of the reversed answer, by searching for a raw name of L(Q x). The search succeeds after the first test. Since x is fixed by F_Q, those two requests already fix the attained anchor under Q. Find its index by searching conversions to the n+1 anchors. Then request fixation of each of the other n anchors, one raw name at a time. Each search needs to succeed only on earlier successes. Thus at n = 1 **three** positions beyond the given list suffice. This improves on reserving all n+1 raw tests in advance. The count applies to one chosen family and assumes a fixed point at w for every Q. The earlier conditional implication for arbitrary h did not require this.

For an actual closed representative F in the sense of [Main.Represents](../formal/FrontierResearch/FiniteInterpolation/Main.lean), the fixed classes are precisely the anchors by recovery. [Runs.represented](../formal/FrontierResearch/OpenFixedEquations/Runs.lean) gives exactly one anchor for **each** implementing key. Now all its closed tags are fixed classes of F. This uses the representative's own action, without substituting F into a statement true only at late stages.

## 7. Controls and remaining question

A constant F with value W passes both tests in §5. Its S is openly W and all solutions equal W. The identity fails the tests since its direct S(t) has an infinite head computation for every t. It unfolds through the fixed equation back to itself without touching t. In particular it never gives the identity as a closed value.

**One closed class need not suffice.** This is an ordinary control. Take the [one-block classifier J](finite-sections.md#5-ten-positions-and-arbitrary-closed-fillings). Every closed J(x) has one common value. That value is fixed and every closed fixed point equals it. Use the literal template J(x) with the protected payload already inserted, and put

    D = λd t.J(d d t),       B(z) = D D z.

Then J(B(z)) = B(z) openly. Every reduct of B(z) has exactly one free z. In detail the [original payload](axes.md#3-payload-slots-at-an-arbitrary-classifier-reduct) of the literal template with a fresh hole stays once below a variable head in every reduct. No redex can cross that hole. So a reduct of D has the same two binders and a reduct of the template with d d t in the hole. Starting at B(z) one has two such copies applied to z, then a pending binder applied to z with a protected copy of the same computation at its bound variable, then the protected computation at z. This grammar, closed under reductions inside the template and under the pending binder, preserves exactly one occurrence, also when inner copies unfold first.

Suppose S_p(k B(z)) = B(z) for an implementing key of J. Then k B(z) cannot have a reduct without z, by confluence. In every reduct of S_p(k B(z)) one can mark the substituted terms as reducts of k B(z) inside a reduct of S_p(v) for a fresh v. Indeed the grammar of §2 puts every v in argument position, so no contraction uses a marked term as operator across its boundary. Omitting internal steps gives the required reduction, allowing duplication and erasure of entire marks. At least one whole packet must remain. Otherwise all remaining marks are in discarded arguments and can be erased, giving a closed reduct. Each packet has three disjoint marks containing z. This precludes a common reduct with B(z), proving failure of §5 even with a single closed fixed class.

The same argument gives a stronger ordinary restriction. Let B₀ = B(z) now be **any** solution, and H any closed observer for which H B₀ cannot convert to a term without z. Under §5 condition 3 put Bᵣ₊₁ = S_p(k Bᵣ), so each Bᵣ equals B₀. Each k Bᵣ also needs z, since losing it would erase z in Bᵣ₊₁. In every reduct of k Bᵣ₊₁ at least one packet carrying three disjoint reducts of k Bᵣ remains, by the same lifting argument in the closed context k. Induction gives at least 3ʳ occurrences of z in every reduct of k Bᵣ. Applying the packet argument at the outer step with H instead of k gives the same bound for H Bᵣ. By confluence H B₀ must therefore have reducts past which **every** further reduct has as many free occurrences as desired. Even a cofinal family of reducts with a common finite bound contradicts condition 3.

Finally a direct attempt to transfer the probes from C016 slots fails. K(K Ω) is rigid and contains no W W of the [slot construction](one-context.md#1-a-local-test-equivalent-to-both-laws). If a closed context returns K(K Ω) on one slot term, confluence and [Retention.changeInput](../formal/FrontierResearch/OpenLabels/Retention.lean) force it on every slot term. The other probe g(Ω) is different, as application to Ω shows. The two tests cannot be obtained simply by mapping two data to these values. Even a decoder distinguishing slots by the presence of an abstraction reduct would fail. Indeed matches between slots persist under reduction by the argument of [Retention](../formal/FrontierResearch/OpenLabels/Retention.lean). A matching term for an abstraction either is an abstraction or is a marked slot reduct, which can reach an abstraction. This also excludes decoding the two evaluation outputs Ω X and K Ω.

Can one instead use a return on the original data to realize evaluation at a missed anchor **inside a further injective context**? The context must allow recovery of an actual closed tag, while retaining enough of the slot structure to avoid the preceding obstruction. Neither such an implication nor a construction of an ordinary representative is known here. The conditional simultaneous equations of [A099](../research/approaches/A099.md) and the collapse in [A103](../research/approaches/A103.md) are unchanged.
