# A key can make a protected left comparison impossible

27 December 2026. Private S26-2040/C0. Scope 8116283189, base 2d6fe3160a8816a06a16f183d0a870122a509a89. Pure beta on finite terms, including reductions under binders. Exact hypotheses matter. This is a result on a **restriction** of approvals in the ordinary installation.

## 1. Statement

Use the terms and numerically implemented five/three list of heights §§2–4 including the T T application rule in its review. Keep the actual normal B=λr.r M r D I (r r), terminal P=B B, key K, and operation F_d(x)=Ω d List([d,x]) P, with [d,x]=λh.h d x and Ω=(λx.x x)(λx.x x). The fixed row is the closed combinator obtained by abstracting the old x. All approved trials have an actual beta join for xᵢ and F_{cᵢ}(xᵢ). At level i either print I on both sides or print the actual packets

    [cᵢ,F_{cᵢ}^(Nᵢ+1)(xᵢ)]       and        [cᵢ,b(cᵢ)],

where b(d)=R_d R_d and R_d=λz.F_d(z z). Nᵢ can be any nonnegative integer. The approval policy may be more restrictive than the original. The marker B is the one in that very installation. No modified wrapper or extra rule is used. As in heights, the syntax producer and total admission algorithm, where needed, refer to one another by the fixed program indices. The following semantic hypothesis need not itself be decidable.

The price of a path is the number of its parallel rounds which select at least one redex L N such that a **single** substitution for the exterior names makes L and N both beta-equal to B. Include surrounding binder names among the exterior names, with arbitrary closed values. Test the source occurrence of the round. Other rounds are protected. Let d(X,Y) be the minimum price on X's arm of a join with Y, with infinite price when no join exists. This is directed, not a metric.

Take any term Γ(r) normal with at most r free, and a closed p satisfying

    λr.p Γ(r) =β B.                                                 (1)

Here p Γ(r) is application to the result of literal insertion. Put c=Γ(B), by literal substitution, with no normalization. Assume only at this key class that

    for every approval with cᵢ =β c,   d(xᵢ,F_{cᵢ}(xᵢ)) = 0.         (2)

The zero-price proof need not be the proof submitted. No restriction is imposed at different key classes.

**Conclusion.** The row at c has countably infinitely many closed fixed classes. One closed map Z carries the entire closed beta quotient injectively into solutions, avoiding every approved input at an equivalent key and its printed ends, and avoiding b(d) at every d =β c. For every closed y =β Z(t) and n≥0,

    d(y,F_c^n(y)) ≥ n,                d(Z(t),F_c^n(Z(t))) = n.       (3)

Here the iterates use the literal template. In particular no equivalent spelling of these solutions admits a protected comparison to its one-step image.

Examples of (1) are Γ(r)=r with p=B, Γ(r)=[r,T] with p=λq.B(q π₁) for any closed normal T, and Γ(r)=r M r D I (r r) with p=I. Here π₁=λs t.s. The third c is beta-equal to P. The pairs [B,T] over distinct normal T give infinitely many distinct key classes by projection. All but at most one differ from K. Thus applying (2) to all approvals would rule out the required off-key uniqueness in infinitely many rows. On the other hand, this argument does **not** show (1) at K, nor that the original unrestricted schedule satisfies (2).

## 2. A closed term issuing a single compulsory supply

Write E_d(w)=Ω d (λv.Stage_v[w]) P, where w replaces the **whole** initial old argument and v is bound there. Thus F_d(x)=E_d(v [d,x]). In all other insertions binders are fresh. More explicitly, at initial index t₀ with normal numerical successor S and raw channels U,W, take

    f = λr s t y z.r r s t (v U(t)) ((r r s S(t) y (s r s S(t))) z)
    g = λr s t.(r r s S(t) (v W(t)) (s r s S(t))) (s r s t)
    Stage_v[w] = f f g t₀ w (g f g t₀).

Use A=λi s d t u.I with all five names unused. B A reduces to A M A D I (A A), then to I. The first step has operand A and all other selected operators have at least two lambdas. These are protected, including the last one because I has a binder.

For a fresh r compile a term by keeping variables and lambdas and translating each application l u to (r A) l' u' recursively. This gives a normal template. When r=B it restores the literal original by protected work. Restore the children first, then B A and the supply I l'. Stop before contracting any restored application. This works beneath binders. Any inserted closed terms at original variables are left untouched.

With k,t free, put C(r,k,t) equal to that translation of **the entire term** E_c(k k t v B). In particular the v inside this E is bound there. The written c and B inside the compiled source are finite literal syntax. Define

    L = λk t v r.v [Γ(r),C(r,k,t)]
    W(t,v) = L L t v B
    Z(t) = E_c(W(t,v)).

No recursion in these definitions is implicit. The k slots of C are variables. L is normal, including its body, because Γ is normal and every application of the translated source is guarded. For a closed tag t, three supplies give W(t,v) =β (λr.v [Γ(r),C(r,L,t)]) B. Fire the last supply and restore C. This gives the actual reduction

    W(t,v) →* v [c,Z(t)],              Z(t) →* F_c(Z(t)).

The first three supplies are protected by binder count. The last supply is charged. Close v by λq.p (q π₁). The operator then reduces up to beta to λr.p Γ(r), independently of the payload, and the operand already is B. This is exactly (1), with the *same* B on both sides. Abstraction over t defines the one closed map. Every tag here and below may diverge.

## 3. Exact price at the pending application

Here are details needed because an outer call can be reduced after work beneath unsupplied binders.

* Every reduct of L L t v which has an outer lambda has body reachable from v [Γ(r),C(r,L,t)]. Use exact weak-head factorization at the first exposed lambda. By normality of L, Γ, and the guards at free r, all remaining work in that body can only reduce the single tag t. This includes the body premise in a parallel step contracting the last B. The last B is normal. Once consumed, the result is v Y with a protected path from Y to [c,Z(t')] for some reduct t' of t. The tag is a single guarded occurrence. In particular any earlier reduction of the operator still admits the closing test above at the time of consumption.
* If the last B remains, the term is an application with operator a reduct of L L t v. That operator cannot equal v because it has an abstraction reduct. A meeting of two such operators forces equality of tags modulo beta. Indeed also join their exposed lambdas. Each reduct of the normal surrounding template changes only the tag. Hence the respective tags have a common reduct.
* Contracting a protected redex preserves protection of every residual of a protected step. In fact projecting a protected round over **arbitrary** work preserves protection. A witness for a residual composes with the intervening substitutions and both inner reductions can be replayed after closing. The parallel substitution proof handles copying and erasure. Therefore d obeys the directed triangle inequality, a forward advance on the left cannot increase the price, and a protected advance on the right cannot increase it either.

Consequently any comparison W(t,v) against v y at a finite price i gives a comparison of [c,Z(t')] against y at price at most i−1. Use the first bullet in the actual consuming round, then the suffix at the permanent v head, then advance on the left. For two W terms an endpoint either still has B on both sides and identifies the tags, or both sides have consumed it. In the latter case use both restorations, obtaining a comparison of [c,Z(t')] and [c,Z(u')] at price at most i−1. A mixed case is impossible by the second bullet. Pairs split at the neutral head with the same bound on each component. Opening and closing fresh unused variables cannot increase the price. This proof does not assume the three initial supplies were taken before any work inside their bodies.

## 4. The list observation at this price

A comparison of E_c(w) with E_d(y) at price i gives a comparison of w with y or with v Raw at price at most i. Here Raw denotes an actual front or back expression at an iterated unreduced index. Only the left price is bounded. The old arguments w,y can be arbitrary terms with the list name free. This is the one-sided observation of Inner delay §2 with the two supplied programs. The important points are the price on exact endpoints and the five/three transition.

Split the Ω applications using that Ω only reduces to itself. Enter the list binder. For any path of price i, factor to its exact endpoint into weak-head steps and inner rounds of total price at most i. The weak-head steps are unpriced in this factorization. For a protected parallel step use the usual development index, requiring the root protection test in the root case. Renaming and substitution preserve it. Performing an already selected head contraction first reduces the index by one. To postpone an internal protected step past a later head contraction, that head contraction was already available, since its operator was already an abstraction. Take it first, project the protected work by substitution and factor this protected residual. Iteration gives the assertion. Internal paths split at application arguments and under lambdas without increasing the charge. The same proof works with only ordinary rounds on the opposite side.

In the resulting comparison track the marked left argument by simultaneous induction on proper subterms of the stage or tail endpoint. After five head supplies the current item is changed to the front raw packet under v, and the incoming item moves unmodified into the next first child of the tail. A three-supply back adds a child with the back raw packet. A level advances by the literal S, with no reduction demanded in its index. Before a complete front the current payload either occurs as the last operand of the operator of the stage, or has been supplied into a lambda waiting for the tail. In the former case the operator is an application and the right side must be in the same visible case if comparing those payloads. In the latter both operators are abstractions. Open them with the same fresh tail name. The selected payload is now in the first item of the new tail. Pass to the smaller body. If the mark has already moved into a tail, pass to the smaller last argument. A nonempty tail has a full child as operator, which reaches no lambda by the repeating five supplies. This holds whatever the payload. On the right a bare tail variable cannot match the application, and an unopened back must expand since its earlier operators can reach a lambda. Split the two child applications, keeping whichever side contains the marked payload. This includes the T T application of the corrected exterior argument. These cases are the inner-delay induction, with head computations independent of the marked term. In particular no variable head in W is presumed before its last supply.

For a Raw on the right take its own literal delivery path to the specified closed word. The two-binder and identity tests in heights §3 suffice for B, and apply to the actual translations and numerical iterates. These are protected steps. Thus advancing the right side here does not increase the left price. The filler I cannot equal a pair by the neutral spine under the binder. From a packet comparison [c,Z(t')] against [d,y], obtain d =β c and a comparison against y at the same or smaller price.

## 5. All tags, all approvals, all spellings

Let the stock consist of all b(d) at d =β c, and xᵢ and F_{cᵢ}^l(xᵢ) for 1 ≤ l ≤ Nᵢ+1 at the approved indices of this key class. Every stock member x has a zero-price comparison to some F_d(y) with y again in stock. For xᵢ use (2), for a positive iterate use identity and for a default use the literal unfolding. Its operator λz.F_d(z z) cannot be B since its body has Ω head. This argument includes all approved spellings at equivalent keys. No uniform bounds on the lengths of those comparisons are required.

If any Z(t) equals a stock member in beta, minimize d(Z(t),x) over all such tags and members. Take the stock step by the triangle rule. The list observation gives W(t,v) against a right wrapper, old or raw. Section 3 and the protected delivery in §4 give a comparison of some Z(t') to a stock member at strictly smaller price. Contradiction. Thus no such meeting occurs. The same argument excludes any meeting of W with a raw wrapper on the right.

If unequal tags yield equal outputs, minimize the price among such pairs. The list observation gives a raw hit, already impossible, or two W terms. Section 3 gives equality of the tags or a strictly cheaper pair with unequal tags. Both are impossible. Hence Z reflects beta equality. Preservation follows by congruence, and fixedness was proved in §2. Closed lambda terms form a countable set, containing infinitely many pairwise distinct normal forms. This proves the claimed total cardinality, without any requirement that finite observations separate the solutions.

To see (3), iterate the reading against F_c^n(y). No raw can intervene. Each field decreases the left price by at least one, producing Z(t') against the remaining fields, with t' =β t. For y =β Z(t) minimize d(Z(t'),y) over all t' =β t. Add a comparison of y with F_c^n(y) at price i. The n readings return a comparison to y with at most the initial minimum plus i−n. Minimality gives i≥n. The opening in §2 and its repetitions inside the old position give the matching upper bound at Z(t), including n=0.

## 6. Evidence and limits

Locks.lean proves the simultaneous payment for the waiting operator, the pending comparison rules, pair cancellation, price descent, avoidance, reflection, infinitude and both bounds from explicit interfaces. Gate.issue includes exact recovery after arbitrary earlier work. Row.read is the one-sided old-stage observation. Row.delivers is the protected raw path. The row data also prescribe the key, gate output, actual operator and application to its old packet. Rules.push is the stock assertion, Rules.openZ and Rules.lift are literal opening and context closure. The proofs of the concrete instantiations and of closed-map representability above are ordinary. Factor.lean separately checks exact-endpoint price factorization and extraction at binder and application, using the development index from the named source tree. No formal check of the numerical installer is asserted. Both files passed by stdin in Lean 4.33.1 with warnings as errors, using only propext and Quot.sound or no axioms at the reported endpoints.

The direct Python control uses de Bruijn syntax with a finite replacement for the print programs and a small normal K. It checks all pending states for each of three Γ choices and two normal tags, as well as a reducible tag before and after the last binder becomes available. It verifies the whole recovered payload for the normal tags and reduces the specialized waiting operator literally to B. During development the application-node spelling was corrected, then a weak-head-only check was replaced by normal order because copies of the key projection survived inside other arguments. No bounded experiment substitutes for the proofs.

This prevents imposing the easy one-way height condition globally. It does not show that a given tester range has keys of the specified form. Next question. Can one protect every approval by restricting the tested keys to ones that cannot supply the projection in (1), without losing the coverage needed on this smaller range?
