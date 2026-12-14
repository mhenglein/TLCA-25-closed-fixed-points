# Two divergent tests for a fixed-point choice

14 December 2026 · [Issue 138](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/138#issuecomment-7695598789) · [Lean theorem](../formal/FrontierResearch/ClosedChoices/Main.lean) · [Checks](../reviews/A108.md)

## 1. Which programs agree?

Work in pure λβ. Write Θ for Turing's fixed point combinator, I for the identity, Ω for (λx.x x)(λx.x x), and fⁿ x for n applications of f, including f⁰ x = x. Put

    U = Ω,       V = Ω Ω.

Test a closed program Y by asking for **some positive** d,e with

    Uᵈ(Y U) = Y U,        Vᵉ(Y V) = Y V.                         (1)

No equation at any other input is required. There is a closed C such that

* every Y passing (1) gives Y C = Θ C, hence a fixed point of C,
* infinitely many different C-fixed classes are outside even the orbit components of **all productive specializations**.

Here an open p(f), with no other free variable, is productive if it can expose n nested unary heads f for every finite n. Its specialization is p(C). Two terms are in the same component if forward iterates meet, possibly after different numbers of steps. In particular, for the exceptional fixed points xᵢ, no Cⁿ(p(C)) equals xᵢ. The same C works for both conclusions.

A **zero** means a term with no abstraction reduct. It cancels its argument by confluence. Both U and V are zeros, so even an eventual repetition gives (1) by cancelling any initial delay. This includes every program giving an eventually repeating orbit at every closed input and in particular every pointwise fixed-point choice. [C022](../research/claims/C022.md) used the fixed-point law at a free variable, and [A029](../research/approaches/A029.md) allowed open periods. Section 4 separates these hypotheses. [A060](../research/approaches/A060.md) already used productive specializations in a different exclusion proof.

## 2. Why the tests can be repeated

Apply (1) to p(f) in place of Y f. We claim a weak head path

    p(f) →* f q(f)

with q passing the same two tests. The argument needs no normalization of p.

Confluence at U gives a reduct Ω R of p(Ω), since Ω has only itself as a reduct. Lift that very reduction to p(f) by [inert substitution](../formal/FrontierResearch/Probes.lean#L79). A copy of Ω cannot create a root redex across the substitution boundary and its internal reductions can be ignored.

The lifted endpoint is an application. A bare f would give Ω, which differs syntactically from Ω R. The operator of the application becomes Ω. It is either f or a literal Ω, since both immediate subterms of Ω are normal and cannot contain the substituted Ω. In the latter case the same open reduction at V gives Ω S. But p(V) is also equal to V T for some T by its positive period. Cancelling the application structure at two zeros would give Ω = Ω Ω, impossible by rigidity. This is the only use of the difference between the two tests in the head argument.

[Exact factorization](../research/claims/C019.md) of the open reduction now gives the asserted weak head prefix with one argument. At either input c, substitute into p = f q and use the period d of p(c). Then c(cᵈ q(c)) = c(q(c)). Cancellation gives cᵈ q(c) = q(c). Iterate. This proves productivity as well. See [Peel](../formal/FrontierResearch/ClosedChoices/Peel.lean) and [Escape.stream](../formal/FrontierResearch/ClosedChoices/Escape.lean).

One test cannot force this head lemma. The constant template Θ T passes at T for any chosen T and cannot expose a free f. With either U or V alone even final agreement fails. Each has infinitely many fixed classes by [Address.zeroFunction](../formal/FrontierResearch/Address.lean#L321), available as constant templates.

## 3. Agreement and the missed components

Take W(x) = λz.z x and a literal [C021](../research/claims/C021.md) classifier J. Use C x = W(J x) as in C022. The list links every passing specialization Y C to a single reference entry. For the actual program, [List](../formal/FrontierResearch/ClosedChoices/List.lean) first applies the [A105 menu](../formal/FrontierResearch/JointImages/Block.lean) to the conjunction of the two repetition searches. Entries Yᵢ cover all passing terms up to β. The partners pass too and equal entry zero up to β. Invalid certificates use Θ.

Then use [Canonical.tie](../formal/FrontierResearch/Canonical.lean#L134) to run the original enumerator and apply its result to C. A weak head prefix at each address gives the literal application Yᵢ C. The self-reference reinstates exactly the same C. Index advance, partner address and starting term are unchanged. Thus J(Y C) has a common value for every passing Y.

This first gives equality of **C(Y C)** for all passing Y. Apply §2 to p(f) = Y f. The program λf.q(f) passes, so

    Y C = C(q(C)) = C(Θ C) = Θ C.

The proof has established fixedness at C without using it as a test.

For the other points use the literal classifier output J(x) after its first contraction, the normal tags tᵢ of [C001](../research/claims/C001.md), and

    D = λd r.J(W(d d r)),      sᵢ = D D tᵢ,      xᵢ = W(sᵢ).

Then sᵢ reduces to J(xᵢ), so C xᵢ = xᵢ. Minimize the size in syntax nodes of a common reduct of xᵢ with a competitor. Competitors are xⱼ for j ≠ i and any term with a weak head path to a productive specialization. Both list ends have the latter property.

Two competing tags force both s terms past their pending applications, which still have their distinct final tags. A productive specialization exposes C(q(C)) and then the wrapper W(J(q(C))) with q productive. At the abstraction endpoint the exact path factors through this wrapper. Inside it a pending sᵢ cannot meet the literal abstraction J(q(C)). Removing W therefore gives a smaller common reduct of J(xᵢ) and J(z) for a competitor z.

The inputs xᵢ and z are syntactically different. The former is a literal wrapper, the other either has a different tag or still has a weak head path to an application of C. The [C021 path](../formal/FrontierResearch/Links.lean#L188) can leave xᵢ only through a strictly smaller join. A raw list link has applications at both ends. The opposite endpoint of that join is either z or a literal list end, hence a competitor. This contradicts minimality. Finally prepending n unary f heads preserves productivity. This excludes any meeting with the fixed xᵢ, even at unrelated times. See [Escape](../formal/FrontierResearch/ClosedChoices/Escape.lean) and [Main.missed](../formal/FrontierResearch/ClosedChoices/Main.lean).

## 4. Exact control on zeros

A stronger control than a single counterexample is possible. Given a computably enumerable β-closed predicate P, one closed program Y with productive Y f satisfies, for every closed zero c,

    P(c)  ⇔  c(Y c) = Y c  ⇔  the orbit of Y c under c repeats.           (2)

On every closed input P(c) still implies fixedness. At a constant operator a productive choice always gives a fixed point, so a completely arbitrary P cannot satisfy the converse there.

### Carrying an argument around the recursion

Use the terms

    D = λu t.f(u u (g t)),        R(t) = D D t.

Then R(t) →* f(R(g t)). For any zero f, including a fresh variable, [Orbit.merge](../formal/FrontierResearch/ClosedChoices/Orbit.lean) gives

    R(x) = R(y)  ⇔  ∃ n ≥ 0, gⁿ x = gⁿ y.                              (3)

The same n is essential. For g = Ω, x = I and y = Ω I, the orbits meet after one and zero steps but no same-time equality is possible by cancellation.

To prove necessity take a common reduct. Factor each side up to the first two head contractions. At either pending stop the last argument remains a reduct of the original tag and its operator has an abstraction reduct. This latter property survives reduction by confluence. After both steps the operator is a reduct of f, hence a zero, and the last argument is a reduct of R(g t). A mixed comparison is impossible. Two pending stops equate the tags. Two exposed stops supply a strictly smaller common reduct for the advanced tags. Sufficiency follows by n unfoldings.

For k ≥ 0 unfold k times on one side, cancel fᵏ and use (3). Thus

    fᵏ R(x) = R(x)  ⇔  ∃ n ≥ 0, gⁿ x = gⁿ⁺ᵏ x.                           (4)

In particular R(x) is fixed just when some forward iterate of x is fixed by g.

### Marking a predicate

Write P(c) as a single equation a c = b c by [A105 §2](joint-images.md#2-one-exceptional-equivalence-class), including the empty predicate. In R use

    g = Ω (a f),       x = Θ (Ω (b f)),       Y = λf.R(x).

This open expression exposes as many unary f heads as requested. Equality of the two payloads makes g x = x, sufficient for fixedness even when f is an abstraction. If f is a zero, any positive period in (4) gives x = gᵏ x by cancelling gⁿ. The two outer operators of x and gᵏ x are Ω (b f) and Ω (a f). Equality forces a f = b f, proving (2). [Mark.realizes](../formal/FrontierResearch/ClosedChoices/Mark.lean) uses the internal predicate format [Histories.Search](../formal/FrontierResearch/Histories.lean#L63). The passage from ordinary enumerable syntax tests uses the ordinary version of A105 §2.

For P the union of the classes of U and V, the choice passes both tests at period one but has **no positive period** at Ω I. It therefore misses a closed instance of the law.

For a different separation take a classifier J listing all closed terms in a single block and use a f = J f and b f = J I. Every closed input now gives a fixed point. At free f, J f is not convertible to any closed term. Hence Y f has **no positive open period**. Both examples are checked in [Strict](../formal/FrontierResearch/ClosedChoices/Strict.lean).

Here is the open separation argument. A common reduct with a closed term after the outer contraction of J f would be closed. Call it V. Substitution would make this same V a reduct of every literal J(X). Set i equal to the size of V. [Saturation.front](../formal/FrontierResearch/FixedDescent/Saturation.lean#L100) supplies a closed X retaining the ith seed of the earlier C022 construction in every reduct. [Saturation.retain](../formal/FrontierResearch/FixedDescent/Saturation.lean#L70) applies to the first stage in **any** classifier with this payload, including J. Thus V contains the seed. This contradicts [smallLacks](../formal/FrontierResearch/Recurrence.lean#L365) at size i. This argument imports an earlier theorem about the original C022 construction and does not require the new collapse.

## 5. The feedback question

For the family T c x = c x, all selectors s with T c (s c) = s c for every closed c agree at the parameter C, yet T C has infinitely many other solutions. This answers the selector question with a freely chosen parameter. In [A105 §6](joint-images.md#6-changing-the-first-component), the parameter is prescribed by a particular acceptance classifier and belongs to the second equation. The proof here supplies no identification of that label with C. It also supplies no bound on fixed points whose second coordinate differs from the label.

Can a construction exclude **all** the missed solutions at a coupled parameter while retaining two different accepted solutions? [TLCA 25](../research/problem.md) remains open.
