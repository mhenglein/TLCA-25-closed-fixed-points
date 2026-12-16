# Protecting one class against late identifications

16 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7762450085) · [First test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7762620548) · [The literal classifier](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7762702882) · [Finite lists](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7762788317) · [Escaping the list](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7763005870) · [Checks](../reviews/protected-class.md)

Can a fixedness certificate tell us which named solution an arbitrary closed term reaches? [A011](../research/approaches/A011.md) gives an abstract late collision. [Certificate priorities](partial-columns.md#8-force-the-upper-bound-by-a-rule-on-certificates) can enforce an upper bound if we allow identifications among the names. Here is a late collision mechanism for **actual closed λ-terms** with one classifier, including a fixedness proof uniform in an arbitrary term. No normality hypothesis is made on a solution or a parameter. All equalities on terms are pure β.

**Result.** For each n ≥ 1 we can implement n defining links for fixed points of an operator F, using the [C021 term](../research/claims/C021.md), so that the n fixed points lie in the image of **one closed term** X with

    X t = F(X t)       with t free.

The defining links use forward reducts of the named solutions. We can add arbitrary c.e. requests after these n levels, even depending on the syntax of the resulting operator. Two surviving named classes then force infinitely many closed fixed classes. No partial computable numerical classifier total and β-invariant on the promised fixed inputs can distinguish those two, even given fixedness proofs. A rule guaranteeing a finite upper bound forces **all** these anchors to merge.

Without extra requests, distinct anchors are possible and X embeds the whole β quotient on a specified set of tags. With requests sending extra inputs to a default, recognition of **one** surviving nondefault anchor on fixed terms can still be as hard as halting. These claims are about the given implementation. They leave [Q001](../research/questions/Q001.md) open.

## 1. A common reduct for n different orders of computation

Use the actual stage expressions of [C021](../formal/FrontierResearch/Stages.lean#L153) and the notation of [A054](../research/approaches/A054.md#1-precise-objects). Write J for the closed classifier, J(w) for its output abstraction with w already supplied, and jₖ for an item in the open body with a single fresh variable a. The endpoint program E and its addresses give Pₖ = E tₖ, Qₖ = E (d tₖ). Writing f,g for the two open stage auxiliaries at a, we have Hₖ(w,r) = f tₖ (a w) r and gₖ = g tₖ. In particular

    J(w) = λa.j₀(w),       jₖ(w) = Hₖ(w,gₖ)
    Hₖ(w,r) →* Hₖ(Pₖ, jₖ₊₁(w) r)
    gₖ       →* jₖ₊₁(Qₖ) gₖ.                                                 (1)

Take n distinct normal tags Aᵢ, i < n, and a disjoint injection B(x) on arbitrary terms. For instance Aᵢ = λl r.l ī and B(x) = λl r.r x with a normal numeral ī. Use **inlined** tags. Ask that Pᵢ →* Aᵢ for i < n. For any payload w define

    Tₙ(w) = jₙ(w)
    Tₖ(w) = Hₖ(Aₖ, Tₖ₊₁(w) gₖ)         (k < n)
    Z(w)  = λa.T₀(w).

Two reductions will be important.

    J(w)  →* Z(w)
    J(Aᵢ) →* Z(w)       whenever i < n and Qᵢ →* w.                          (2)

For the first take n head blocks in (1), continuing each time in the new child after reducing its parent's P to the chosen tag. For the second take i such blocks. At i the current term is jᵢ(Aᵢ). Unfold its **tail** once, reduce Qᵢ to w and take head blocks in the new child through level n−1. This really reaches the same expression, with the same g's. This includes both i = 0 and i = n−1. The forward direction means that a common reduct of Z terms gives the [smaller path](../formal/FrontierResearch/Links.lean#L188) for the two original payloads without extending the common reduct first.

## 2. One ordinary open fixedness proof

At level i < n choose a closed parameter cᵢ. Use

    D = λb t.B(Z(b b t)),      U(t) = D D t,      X_t = Z(U(t)).
    Pᵢ →* Aᵢ,                  Qᵢ →* U(cᵢ) →* B(X_{cᵢ}).
    aᵢ = J(Aᵢ),                F = λx.J(B(x)).

The displayed program is finite. In the template for Z use a temporary v v for E, and write Dᵥ for D in that template. Set E = V V where V = λv z.(dispatch(v,z)) z. Dispatch returns a branch λu.Aᵢ or λu.Dᵥ Dᵥ cᵢ on the designated addresses, ignoring u. After consuming the last address operand we obtain the indicated expression literally. In particular the copies of v v in Dᵥ now contain exactly V V. In the definition of D the new parameter b is used in just the indicated payload. We do not inspect a λ-argument to obtain its code.

We have U(t) →* B(X_t) and

    X_t  ←* J(U(t)) →* J(B(X_t)) = F(X_t),       aᵢ →* X_{cᵢ}.               (3)

Here t can stay free in the first equality. The closed program X = λt.X_t therefore works on every closed t by substitution. All aᵢ are fixed. The requested right ends have values B(aᵢ), and expose the literal B of a **forward reduct** of aᵢ. This last distinction matters if one requires an exact spelling after dispatch.

For extra requests, use distinct numerical addresses and Scott or Church arithmetic. An address can specify a witness to enumeration and a side of the pair, with a repeated A₀ pair on failure. The dispatch takes consumed branches at a fresh last operand, as in the [literal program construction](partial-columns.md#literal-addresses-and-the-weak-head-check). For syntax dependence one may give the template an extra code parameter and apply it to its own code before the two copies of V are used. More explicitly, form V = W ⌜W⌝, where W takes the syntax numeral and then v,z as above. It can calculate the text of V and of V V, and from that the text of every closed construction above, using fixed syntax templates. The designated branches keep v v for E, so all reductions in (2) and (3) still use the actual finite expressions. Additional decoded links have no effect on these reductions.

## 3. When can a classifier give two answers?

Allow all the extra links of §2. Suppose some computation on syntax of promised fixed inputs halts with a number depending only on the β-class. It may even take a proof of fixedness and have no requirement on invalid proofs. On an arbitrary closed t supply X_t with the proof obtained by substituting into (3). This gives a total computable function on closed syntax invariant under β.

Such a function is constant. In fact if it gives different answers on u and v, form a waiting term testing the function on its own syntax and returning v on the answer for u and u otherwise. This uses the usual [precompleteness and recursion on codes](../research/approaches/A006.md#what-is-known), or the finite syntax construction in §2 followed by interpretation of the selected closed term. The test must halt. Either return contradicts invariance. Consequently no such procedure distinguishes aᵢ and aⱼ.

If even the range of X on closed inputs were finite, choose distinct representatives and search in parallel for conversions of X_t to them. This gives exactly such a total invariant function of t. Thus if two named solutions are distinct, for **any finite list of closed terms**, some X_t is outside the list up to conversion. This does not compute which t succeeds. In particular an implementation adding a link B(Y) to some Aᵢ on every certified fixed Y would have just one fixed class. Indeed F Y = aᵢ by that link, hence all fixed classes are among the anchors. This works with arbitrary priority and arbitrary further links. If coverage places the fixed classes in a different finite list, only the merger of the named anchors follows.

## 4. Checking distinctness

For the base construction include no other pairs except A₀ repeats on the unused levels. Take states in the set

    t = λx.x r,       r arbitrary closed,

including cᵢ of this form with distinct normal r. Then

    X_t = X_u    iff    t = u.                                                  (4)

The direction from right to left holds for all implementations. For the other direction here are precise printing and comparison details.

Choose the number m = 2n+1. Give the first 2n addresses distinct normal forms eⱼ = λx₀ … x_{m−1}.xⱼ, j = 0,…,2n−1. Start at e₀, with s and d advancing by two and one respectively, saturating at e_{2n}. That is, the step by h takes z to z applied to e_{min(j+h,2n)} for j = 0,…,2n in order. Each actual address therefore reduces to its indicated projection. The selector dispatch passes the 2n+1 branches to z. One may share Dᵥ by passing it next and then z as final operand, selecting a branch λl u.Aᵢ or λl u.l l cᵢ, with the last filler returning A₀. The control reaches its branch without looking inside the arguments. This follows directly for the projections and by induction for the given steps.

Every reduct of a literal program E z at these addresses has either a pending last operand reducing from z or is a reduct of its printed Aᵢ or U(cᵢ). Indeed use [weak head factorization](../formal/FrontierResearch/WeakHead.lean#L284). Until the address binder is consumed the address is last. That substitution reinstates the address at the end, and the branch consuming it exposes the printed term. A pending operand at the saturated address may be shared between several programs, all with the same filler. Likewise every reduct of U(t) either has a pending last operand reducing from t or is a reduct of B(X_t). There are just two head steps, with the first retaining t. In particular a pending state cannot meet a pending address. The latter argument has a normal form with at least three binders, whereas any reduct of the former has a variable head with one argument after its first binder.

Take a smallest join violating (4), by node count of the common reduct, varying both states. By (2), [C021](../research/claims/C021.md) supplies a finite path between U(t) and U(u) with literal endpoint programs as internal vertices and each join edge using strictly fewer nodes. Give U(t), U(u) the colors [t],[u]. Give both programs of link i the color [cᵢ], and give repeats of A₀ color [c₀].

The two ends of each link have the same color. For a join edge two pending addresses force agreement by the dispatch. Two pending states force equality of the tags. A pending application cannot meet an exposed A or B abstraction. Those abstractions cancel down to equality of the A index or a smaller join of X terms inside two B tags. Minimality handles the latter. The description of a vertex causes no ambiguity, since endpoint programs have address operands, raw U's have state operands and literal addresses shared by several levels select the same output. All edges preserve color, proving (4). The argument does not require a normal form of r.

In particular F for this list is injective on **all** closed classes. In the exact kernel, the only links up to β are Aᵢ to B(aᵢ), with all Aᵢ and all B(aᵢ) respectively distinct. A path between B(x) and B(y) thus entails x = y. The open family connects distinct fixed points even for such an injection.

## 5. Protecting one anchor

Assume n ≥ 2. Allow additional links **only** between B(s) and A₀, with any c.e. set of s, and repeated A₀ fillers. These extra entries can use syntax feedback. On the first n levels keep the literal dispatch of §2. Use distinct addresses, for example Church numerals for 2i,2i+1 without saturation, and test the branch before consuming the final address. A selector on these numerals followed by the still pending address suffices. The ability to keep the last operand follows by testing a finite numerical predicate at fresh branch variables. A computation returning one variable up to β reaches that variable by the deterministic head prefix, as in [A048](../research/approaches/A048.md#2-arrange-the-list-after-running-the-procedure). Apply this to selecting the designated branches, the extra requests or filler. The positions of the designated branches are fixed before that test. The state tags from §4 cannot equal Church numerals.

Write s ∈ S for membership among the extra B arguments up to conversion. On the state tags of §4 we have

    X_t = X_u    iff    t = u   or   (X_t ∈ S and X_u ∈ S).                      (5)

Indeed X_t ∈ S implies X_t = a₀ by (3) and the extra link. To prove necessity minimize a join of different tags with the **same value outside S**. As in §4 the entire path from U(t) has that value after J, by realization and β. Give all extra endpoints the color [c₀]. All extra links preserve color. An original program with a B value cannot meet an extra endpoint. A hit on an extra B would put its argument in S, and the argument is the common value of the path by (3). A hit on an extra A₀ is excluded by disjointness. The same reasoning works for U(t) and U(u). An original A program meeting an extra endpoint must have index zero, so the colors agree. For joins between original programs or U terms apply §4, with the same smaller comparison since both X values are still outside S. This proves (5). The test concerns the **actual list**. An extra pair with β-equal endpoints of unrelated form could spoil this argument.

In particular X_t = a₀ iff t = c₀ or X_t ∈ S. For i > 0 with aᵢ distinct from a₀, X_t = aᵢ iff t = cᵢ.

Take cᵢ = λx.x I for one protected index i. Given an arbitrary program e use t = λx.x Wₑ, with Wₑ returning I on halting and otherwise having infinite deterministic head reduction. Such terms are obtained, for instance, by the [waiting machine](proof-bounds.md#2-a-machine-that-keeps-the-invariant). Then

    e halts    iff    X_t = aᵢ.

Indeed t = cᵢ iff Wₑ = I, by cancelling the rigid head. In the divergent case confluence and weak head factorization forbid that equality. This gives a many-one reduction to the protected class **on terms supplied with proofs of fixedness**. Membership is itself c.e. on this family. No total computable function of the supplied certificate bounds the size of a shortest conversion to the protected anchor on all positive instances, with proof size measured in any finite encoding including the endpoints. Otherwise one could perform the bounded test on every certificate in the reduction. This is different from waiting for release *before* a fixedness proof can be given in the [previous control](proof-bounds.md#1-reading-the-wait-directly-from-a-proof). It does not conflict with the deadline in [partial columns](partial-columns.md#8-force-the-upper-bound-by-a-rule-on-certificates), where the proof of termination assumes a genuine finite exhaustion.

## 6. An injection outside arbitrary extra entries

Return to arbitrary extra pairs. Use the state tags and distinct normal cᵢ of §4. Write L for the β-saturated set of **all extra endpoints**. If even one state tag t has B(X_t) outside L, then there is a closed injection of all closed β-classes into fixed classes outside the anchors, with B values missing the **entire** endpoint list.

First, if t differs from every cᵢ and B(X_t) is outside L, equality X_t = X_u with another state tag implies t = u. Otherwise choose a smallest counterexample. Follow the path from U(t) as far as its first different vertex. It cannot start with a list link, since U(t) is no literal endpoint. For the original programs this follows from their last operand, and for the extra ones from exclusion from L. Its first smaller join cannot be with any extra endpoint even if it is an arbitrary spelling. The original programs or the other U give a comparison with an address, A tag or U(v), for v among the cᵢ or u. The first two are excluded as in §4. At U(v) the pending states force t = v or we have a strictly smaller comparison of X_t with X_v. This contradicts minimality since the left state is unchanged. In particular X_t cannot equal any aᵢ.

Write τ(r) = λx.x r and consider the positive test on r

    B(X_{τ(r)}) ∈ L.

Let r₀ be one miss. Construct a closed W which searches for a closed y such that W y passes this test. On a first success let W return K r₀, where K = λx y.x. Use a waiting program with infinite deterministic head computation in the absence of success, and syntax self-reference as in §3. The search tests the actual text W y by dovetailing enumeration over y and witnesses. Any success contradicts the miss at r₀. Thus W has no abstraction reduct, every W y misses, and W y = W z implies y = z by the permanent final argument. No W y has a normal form. Therefore τ(W y) is different from each normal cᵢ. The claimed injection is

    y ↦ X_{τ(W y)}.

The construction uses a miss as input. For an existence argument one may also use any sufficiently late [A083 zero](zero-return.md#3-one-sequence-chosen-before-the-maps) for W, since the existential test on W is positive and fails at K r₀. This reasoning does not select a suitable index from a promise alone.

In §5 every surviving nondefault anchor supplies a miss. More generally, even if all named fixed points agree, a finite count requires that **every** tagged B(X_t) be covered by extra endpoints in this implementation. This requirement on the full list is independent of whether those endpoints implement priorities.

## 7. Scope

The construction supplies a single explicit obstruction to priority coverage, for any finite number of named targets. It also shows why merely requiring that a printed input be a **reduct** of the protected term does not solve the late-comparison problem. We arranged the recursive applications inside those reducts. A printer that has already been fixed cannot in general be modified while keeping the same operator. In particular the argument does not cover the stronger requirement that the first exposed B operand be the original unexpanded abstraction J(Aᵢ).

**Next question.** Does a literal printer constrained to expose that exact abstraction still admit a family through two distinct protected fixed classes, or can one separate them on all fixedness proofs in that case? This is a separate obstacle even for this strategy. The general problem also requires reaching operators without such a printer.
