# When a family must have another infinite row

15 December 2026 · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7722156873) · [Closed inputs](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7722243152) · [Count](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7722276903) · [Review](../reviews/exceptional-feedback.md)

The [exceptional parameter construction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/146#issuecomment-7716547310) asks for a family F with a searchable cover of the solutions of F c away from a key K. At K it must cover just one of at least two fixed classes. Can the [classifier absorbing all binary spellings](binary-spellings.md) be the action at K? It already makes all ordinary fixed-point choices agree.

**No.** For this action even a cover containing finitely many classes at K is impossible. Infinitely many other parameters each have infinitely many solutions, including a pair that no computable invariant total on the fixed inputs of that row separates. We use only agreement on **closed** arguments at K. The other rows may depend arbitrarily on the parameter. The result applies to a wider class of list programs described below. It is an ordinary proof in pure λβ. The [unrestricted count](../research/problem.md) remains open.

## 1. Hypotheses and result

Use the literal [C021](../research/claims/C021.md) program on arbitrary closed data. With a fresh observation variable a write

    L(x) = λa.J(a x),      H(p) = λa.J(p a),      C = λx.L(x).

Here J inserts its argument into the initial stage under a. Write W for a literal list end E tᵢ or E (d tᵢ). Assume there is a finite b ≥ 0 such that each **fixed** end starts an infinite path of [first-abstraction comparisons](inner-delay.md#1-the-test) of total price at most nb on every nonempty prefix of length n. A step X ↝ⱼ Y means the first weak head abstraction of X compares at cost j to L(Y). Cost counts parallel β-rounds from the left to a common reduct, with the other path unrestricted.

No common bound on the individual steps is needed. The condition holds for both versions in [Binary spellings §§3–6](binary-spellings.md#3-one-list-for-every-short-return). All ends there are fixed, hence miss every zero, a closed term without an abstraction reduct. The ordinary paths have a common upper bound on their prefix averages. For the extra branch its first abstraction V is fixed and independent of the index. Take a finite cost from V to L(V), step to V and repeat there. Enlarge b once.

Let Z be a zero. Suppose a closed family f satisfies

    f Z x =β L(x)                     for every closed x.                  (1)

Then there is a **closed** S with the following properties.

* f z (S z t) =β S z t for every closed z,t.
* S Z t =β S Z u if and only if t =β u.
* For every computable sequence of pairwise inequivalent labels and every proper computably enumerable (c.e.) β-saturated set of parameters, there is a zero z outside that set at which all those labels still give different solutions.

All variables in the three conclusions range over closed finite terms, including nonnormal terms. In particular choose f z x = F (e z) x if e Z =β K for any nonconstant closed e. Avoid the proper set e z =β K. Such an e exists for the key of [A150](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/146#issuecomment-7716547310), by testing equality to Ω. A solution at c is a closed X with F c X =β X.

## 2. Two facts about marks

**Avoidance.** Finitely many proper c.e. β-saturated tests on one closed argument miss a common zero, by [A083 §2](zero-return.md#2-all-zero-arguments). In brief, a self-referential search returns a chosen counterexample to the first test accepting its own term, also returning Ω if it sees an abstraction reduct. Either success contradicts its evidence. Thus a finite disjunction covering all zeros has a universal disjunct. An equality with a free variable held fixed in the syntax is also such a test on a closed argument.

**Positions.** We need a position version of [the stage comparison](inner-delay.md#2-the-open-argument). In any reduction of L(u) the designated payload a u survives once, with u possibly reduced. In another reduction of the same syntax of stages, the position of that survivor must be a payload position too if the endpoints agree **up to disjoint replacements of closed zeros**. The right payload is either its original one or a W, in each case possibly reduced. The changed zones are allowed inside the argument of a. A zone cannot cover the whole selected payload since a is free after opening the outer abstraction. This assertion concerns positions. It claims no equality between fillings across an edit.

Here are details to justify using this comparison.

* In the left reduction replace the entire payload by a fresh name ξ and replay exterior steps. Its head a cannot supply a binder. The [single survivor proof](join-cost.md#8-what-the-average-test-changes) for the marked syntax shows that at **every** stop exactly one ξ remains. The same argument works for an arbitrary filling open in a with no abstraction reduct. In particular one may track a prefix on ξ, then insert such a filling at its single occurrence. When comparing across edits we use only selected applications with the surviving free head a. Any subsequent parallel path of i rounds induces at most i rounds on the filling that reaches the selected endpoint. In a single round substitutions outside the filling can copy it, but a surviving copy has undergone only the one internal parallel step. Its free names are fresh for the intervening binders.
* Use the marked calculation itself for weak head factorization, so the selected occurrence at the endpoint is the tracked one. Recall the [stage and tail induction](inner-delay.md#2-the-open-argument). Write Fᵢ,Gᵢ for the programs at level i. A stage Fᵢ p R travels to Fᵢ (a (E tᵢ)) ((Fᵢ₊₁ p Gᵢ₊₁) R). The only pending stop after taking p is an operator binding the last argument in this formula. If the mark is in the last argument, descend there. Otherwise a visible operator is an application with the payload as its last child. A pending operator is a binder. Open matching pending bodies with the same fresh variable and descend into the smaller stage. At each test the constructor on the selected path is unchanged by edits since the subtree contains the free observation a in the filled term.
* In a selected tail, look at the first item applied to the rest. The item cannot reach a binder by the repeated stage calculation. A right variable cannot match the application. An unexpanded Gᵢ stop has an operator that **can** reach a binder, so it cannot match either. This last test may be off the selected path. It is invariant under disjoint changes of closed zeros, since a reduction to a binder replays outside such zones in both directions. Expand Gᵢ when required, exposing the companion payload a (E (d tᵢ)) in a new item. Descend into the appropriate child of the two applications. Each descent is strict in endpoint size on the selected side. These are all the cases, including pending bodies and arbitrary reductions in the list code.

With no edits the position gives an actual common reduct of the two payloads. If the right filling is also tracked by a free name, carry out the right factorization on the marked syntax too. The selected position there then comes either from that name or from a literal end. For the budget statement above one only factors the exterior marked reduction, retaining the actual internal path. No bound on the number of exterior steps in the prefix is needed.

## 3. Exposing one occurrence from pointwise agreement

We claim there is a finite template T with just z,p,u free, satisfying

    T(z,λa.a x,x) =β f z x                       openly in z,x,
    T(Z,p,y)      =β H(p)                         openly in p for each closed y.    (2)

For this section alone assume some class lies outside the ends. Under the hypothesis of §1 this follows from §5 applied directly to the literal terms, independently of (1) and (2). Choose a zero U outside the ends by avoidance. Take a join of f Z U and L(U). On the first path mark the supplied Z and U separately. Their reducts have no abstraction reduct, so steps outside the marks replay with z and u free. Thus f z u reduces to a template R(z,u), and the join is an instance with independent reducts of Z and U at the marks.

On the second path follow a U to the unique a U′ in §2, where U →* U′. No closed mark can cover this application after opening a. Thus R has the corresponding subterm a d(z,u). Here d has no other free names since U′ is closed and the marks have closed fillings. In particular d(Z,U) reduces to U′.

For **any zero y**, R(Z,y) agrees with L(y) by (1). Take a join, tracking the entire selected a d(Z,y) on the left. Outside the marks the path replays on the earlier instance of R in the first join. Indeed all pieces being replaced in either direction are zeros. Internal steps disappear and all surviving marks give disjoint zero changes at the new endpoint. The old selected position still has one descendant. The replay cannot create or lose descendants by firing an application of a mark, and a d(Z,y) is inert at its head. The two replays therefore track the same position. The position comparison of §2 applied from L(U) and L(y) now shows

    d(Z,y) =β y       or       d(Z,y) =β W for some literal end W.

Here the left filling is read in the **actual** join with L(y). Its argument has a common reduct with the right argument after stripping the free a. The second disjunct misses U. Both are c.e. β-saturated tests of y, so the first holds for all closed y.

This particular identity lifts to free variables. Set Ω = (λv.v v)(λv.v v). In a reduction d(Z,Ω) →* Ω, mark Z and Ω separately. A proper subterm of Ω is normal, so the surviving marks can only be the entire result. If it is unmarked, replay gives a constant Ω. If the result is marked from Z, keeping Z fixed again gives a constant. Both contradict d(Z,I) =β I for I = λx.x. Hence the result is a mark from Ω and d(z,u) →* u openly.

Replace just the selected a d(z,u) in R by p a to obtain T. This proves the first identity in (2). For a zero y outside the ends, repeat the actual comparison above. The selected payload must meet the **original** right payload, since d(Z,y) =β y. Replace those two tracked payloads by p a throughout both reductions, skipping internal steps. They still meet since each has exactly one survivor and the positions coincide. This gives the second equality in (2) for every such y. That equality with p free is itself a c.e. saturated test on closed y. Its disjunction with membership among the ends covers all zeros, so avoidance gives the result for every closed y. We did not infer open equality in y from pointwise agreement.

## 4. Closing the other occurrences

Choose h a natural number with h+1 > b. Use Iʰ to mean h successive arguments I. For now hold z and u fixed, and write

    G(z,u) = λr x v.v (T(z,r Iʰ r x,u))
    N(z,u) = G(z,u) under h unused binders
    P(z,u,t) = N(z,u) Iʰ N(z,u) t.

Using any closed fixed-point combinator Θ define

    S = λz t.Θ (λu.T(z,P(z,u,t),u)).

For closed z,t write u = S z t. By unfolding once, u =β T(z,P(z,u,t),u). Direct head steps give P(z,u,t) =β λv.v u. Thus u =β f z u by (2), even in rows about which we know nothing.

At z = Z, the actual u is closed. The equality with p free in (2) works under r,x,v, so that G(Z,u) converts to the literal

    G = λr x v.v (H(r Iʰ r x)).

Consequently S Z t =β X(t) with

    N = G under h unused binders,       P(t) = N Iʰ N t,       X(t) = H(P(t)).

This order matters. Asking for (2) openly in u before solving the outer equation would require another argument. The literal P(t) a reaches a X(t) by head steps, giving X(t) →* L(X(t)). None of the auxiliary occurrences of u needs to be discarded by the other rows.

## 5. Separation with nonnormal recursive programs

Here H and the two copies of G may have done arbitrary internal work. In particular we cannot just subtract a delay and restore the starting term. Allow these left variants throughout a comparison.

* Reduce λa.J(ξ) with a fresh name ξ. In its one surviving position put q a, with a bound by the original outer lambda. Call the result H₀(q), allowing any such reduction. Each Gᵢ below is λr x v.v (Hᵢ(r Iʰ r x)) with an independently chosen such reduct Hᵢ. This accounts for **all** reductions of G, since r Iʰ r x a has variable head, is normal and has no redex with its surroundings.
* Use Nᵢ for Gᵢ under h unused binders. Allow as left sources

      H₀(P₁₂(t)),                 P₁₂(t) = N₁ Iʰ N₂ t

  with arbitrary closed t. The filling P₁₂(t) a has no abstraction reduct, since it reaches a term headed by the free a. Every left source is convertible to X(t) since the changes to H replay at the prescribed fillings.

Write i for the remaining left comparison budget. When comparing with L(Y), §2 gives a comparison of P₁₂(t) a to a M within i rounds, with M either Y or an end. The path from H₀ was already past its initial uncharged reductions, so only the internal rounds after that point are counted.

The left term must spend at least h+1 rounds on its spine to meet a M. The first h steps discard unused binders, then the r binder takes the second half. Each step exposes the next redex only after that round. Until then all other work is in the two halves and t. Immediately after that charge, for some new allowed halves and t →* t′, the term has shape

    (λx v.v (H₃(N₄ Iʰ N₄ x))) t′ a.

In particular both N₄ copies are the same at this instant. Advance this left source to a (H₃(P₄₄(t′))) for free by the [parallel diamond rule](join-cost.md#1-what-changes-when-we-apply-f). Strip a on both sides. This gives a new left source comparing to M at cost at most i−(h+1). No change in a tag or a half has been reversed.

**No end.** If any left source compares with an end, minimize its cost over all variants, labels and ends. This end is fixed by conversion. Follow its path from §1. At each step of price j move the right term to its first abstraction at no extra charge by exact weak head factorization, since the common endpoint is an abstraction. Chain the comparison to L(Y) at extra cost j and apply the preceding calculation. After n steps the cost is at most the initial minimum minus n(h+1−b). A hit on an end contradicts minimality, and continuing forever gives a negative bound. Thus no comparison with an end exists.

**Distinct labels.** Compare a left source with literal X(u) for t ≠β u. The position test gives a comparison of P₁₂(t) a to P(u) a or to a W. The latter would give an end by the same charge. In the former case the left must again spend h+1. Until then its operator before the final a is an application ending in a reduct of t. On the right before consuming the label it ends in a reduct of u. After consuming the label the operator is a binder or the free a. These alternatives follow by exact weak head factorization and remain valid after its restricted suffix. None can match the early left stop.

After paying the charge advance the left freely to variable head as above. The right reduction must now go through a X(u) by exact weak head factorization. Strip a and repeat with the same literal right source, a left label still inequivalent to u and strictly smaller budget. This is impossible. The forward direction for equal labels is congruence.

**A weaker sufficient test.** Keep the literal syntax in §4 for any h ≥ 0. Even without a price bound, if just one X(t) is outside the ends, it differs from X(u) for every u ≠β t. In the last paragraph every left variant represents X(t), including after changing the label by reduction. Thus every end alternative is still impossible. Sections 2–4 still apply since X(t) supplies the missing class. Take the test S z t =β S z u for one such pair. It misses Z. At a zero avoiding this test together with e z =β K we therefore get a nonconstant closed family of fixed points. Its range is infinite, since a finite range would cover all labels by finitely many proper equality tests. This proves the obstruction to finite rows and to the cover below under the single missing X(t) assumption. It even gives a computable list of labels with pairwise inequivalent images at Z. Start with t. At each stage test the new image for equality to the first, and for equality to any added later. Self-reference on syntax returns u on the first success, t on the second. Either success contradicts its test by congruence. This is the [effective separation argument](fixed-traces.md#8-disjoint-orbits-with-the-same-program) with equality as the relation. Thus one can avoid all collisions on this list in another row by the next paragraph. We make no claim of injectivity on every label under the weaker test.

## 6. What actual finite exhaustion would imply

For any computable list of pairwise inequivalent labels, collision of any two distinct indices under S z is a c.e. β-saturated test on z. It misses Z by §5. Avoiding this test and any given proper test proves the last assertion of §1. In fact the [single sequence of zeros](zero-return.md#3-one-sequence-chosen-before-the-maps) eventually avoids both. The threshold may depend on the list. We do not assert an effective list of these zeros or that any one of the new rows is injective on *all* labels.

For the key and e of §1 use, for example, the Church numerals as labels. In the resulting other row, any partial computable invariant total on the fixed terms composes with S z to give a total invariant on closed labels. This must be constant by [precompleteness](marked-answers.md#2-what-a-classifier-can-see). The same holds at K. Infinitely many distinct parameter classes e z work, since at each choice we may also avoid the finitely many proper tests e z =β e zᵢ for prior choices zᵢ. This assertion is about parameter classes, with no requirement that their actions differ. If a c.e. saturated D covers all the other rows, fix any closed t and consider

    e z =β K        or        D(e z,S z t).

This covers all closed z. Since the first disjunct is proper, the second is universal by §2. In particular D(K,−) contains the entire image of S Z. Under the weaker test this image is still infinite by nonconstancy. This also rules out such a cover with any finite number of answers at the key.

A hypothetical finite fixed set by itself gives a computable invariant on its promised inputs by searching for equality to a member of the finite list. The proof above uses additional structure to contradict such exhaustion. It needs a position surviving in the exceptional action, an omitted class for the closed-input argument, and either control on prices at the ends or an unlisted solution of the indicated form for separation. A general pair of fixed classes supplies none of these here. Can an action with no such control isolate a second class while all other rows have a unique solution?
