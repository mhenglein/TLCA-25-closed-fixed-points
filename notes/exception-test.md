# Can a fixedness proof single out Curry’s answer?

15 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7748755329) · [First test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7748883840) · [Correction and open test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7748947088) · [Checks](../reviews/exception-test.md)

Use finite λ-terms, with equality by β alone. Let C be the literal [C021](../research/claims/C021.md) list classifier with arbitrary closed parameters. Write J(u) for its output abstraction with u inserted. A **listed** class contains a literal list end, including the ends of trivial pairs. Put

    A = λa.J(a a)                   R = A A.

Thus R → J(R). Suppose R is unlisted.

* **Open equation.** If T(z) = C(T(z)) with z free and T(s) = R at even one closed s, then T(z) = R openly. In fact finitely many open layers suffice, with an explicit bound from any join at s.
* **Closed inputs.** C has a closed injection of all closed β-classes into its **unlisted fixed classes**. With one listed value satisfying §2, there is a single closed family fixed at every closed input which contains R and such an injection. Every partial computable β-invariant classifier total on the fixed inputs gives the whole family the label of R. Even testing equality to R from a proof of fixedness is then c.e.-complete.
* **Same operator.** A list with just one repeated value gives both results. Its kernel on closed inputs is β itself.

The second result about unlisted fixed classes works with any unlisted answer of a pointwise fixed point combinator. It strengthens the infinitude obstruction of [A139](fixed-traces.md#1-the-result). The question here is whether the omitted class itself can be distinguished from all the others. The example separates proof at a free variable from truth at every closed argument, even for that same omitted class. It rules out a proposed way to print the complement. [Q001](../research/questions/Q001.md) remains open. All results below are ordinary arguments.

## 1. What four more layers force

**A bound.** Take a join

    T(s) →* V ←* R.

A reduct of R consists of h ≥ 0 successive J layers, in their reduced forms, with a pending application A₁ A₂ at the bottom. Both Aᵢ are reducts of A. Count the layers along the occurrences described below, using the given R path. If T(z) = C^(h+4) U(z) for any open U, then T(z) = R openly. In particular apply an open fixedness proof h+4 times. We take z to be the only parameter. A tuple of fresh parameters and simultaneous closed substitutions works as well.

**Where the layers are.** Each J(w) begins with a binder b and stores w in a wrapper b w. In the body with b opened, this wrapper is inert as an operator. The [single survivor argument](join-cost.md#8-what-the-average-test-changes) shows that in *every* reduct there is one surviving occurrence from this wrapper and its filling reduces from w. In particular all exterior steps work also with the whole wrapper replaced by a new name. Conversely interior steps can be performed independently. This holds with extra parameters free. The step under a pending binder follows the moved item under that binder, just as in the [ordered certificate](../research/approaches/A027.md#2-a-record-of-the-positions).

Thus the stated form of V follows by following the first contraction of each pending application. Within a reduct of A the wrapper b(a a) is unchanged, with the two displayed a's the only uses of that binder. Firing A₁ A₂ delivers the layer of the first half and installs A₂ A₂ in its wrapper. The new halves may reduce independently. This reasoning needs no bound on reductions elsewhere in the list.

In a common reduct of J(R) and J(w), the two original wrappers must occupy the **same position**. Indeed the positions in A027 give either a direct common descendant at corresponding marks or a join of the first input with an end. The second case would list R. At a pending operator the comparison uses the last item before the fresh tail name. This gives the actual position also in that case. Factor the paths with each tracked wrapper first replaced by a fresh variable. The unique survivor locates it on the given path, then restore the wrapper for comparison. Factoring an unmarked path alone need not preserve our choice of occurrence. The same argument applies to reduced layers, keeping the marked occurrences. A position from an input convertible to R can never match a list end. Iterating, the same positions must agree through d levels in a common reduct of R and J iterated d times, since a pending pair of halves cannot agree with an abstraction. The bottom filler may be arbitrary.

**Restoring the variable.** From the T(s) path obtain a reduct P of T(z) agreeing with V outside disjoint cuts. Each cut on the P side has head z with zero or more arguments, and the cuts contain all occurrences of z. Substituting s there gives a term convertible to the corresponding part of V, in the local binder context. Start by cutting the supplied s. Replay ordinary exterior steps on both sides. Copy or discard cuts with their containing subterms. A step inside a cut does not affect the agreement outside. When a cut on the filled side supplies the binder contracted at an application, absorb the entire application into the cut. On the free side the application still has head z. This proves the description by induction, including when a stored argument contains other cuts.

Join P to J iterated h+4 times on U(z), writing P′ for the common reduct. Replay the path from P on V. No application using a cut as its operator can fire on the free side. Internal cut steps may be ignored on the V side, and if substitution nests cuts retain just the outer ones. Local convertibility after putting s for z is preserved by substitution. At the end, inside each remaining cut, join the two corresponding terms at s by confluence. We obtain a further reduct V′ of V which is also a reduct of P′[s/z], by changes inside those cuts only. In particular it is a genuine reduct of the h+4 layers on U(s). There is no assumption that an arbitrary replacement under a binder is closed.

Every free z of P′ is inside the last distinguished wrapper, in its argument. Every surviving cut is wholly inside that argument. Indeed a cut reaches its z by left children only, whereas entry to a wrapper argument uses a right child. Therefore adjusting the insides of cuts in the last join cannot affect any of the h+4 wrapper positions. In V′ these positions agree with the successive wrappers from R by the preceding alignment.

**Cleaning the pending halves.** Consider the cuts in P relative to V.

1. No cut can cover a distinguished wrapper of the first h layers, even by covering an enclosing control or tail. The wrapper survives every exterior reduction. If covered, its survivor would still be covered, contrary to alignment. Cuts in the controls of those layers disappear outside the pending expression. Steps there are independent of the wrapper and its filling.
2. The pending application must fire to expose the next binder. Its operator and operand must both be available, the operand because it supplies the next operator. A cut covering the application or either half would prevent one of these two steps in the exterior replay. A step performed only inside a final cut cannot supply either of the required wrappers.
3. In the first half the wrapper has body b(a a). The b and its application cannot be covered by a cut, by survival and alignment. The application a a must itself fire after substitution, to supply the second new layer. Its first copy must act as operator there, and its second copy must act as operator at the third. In the second half used at that second layer, the same tests require the third and fourth layers. Thus neither half has a cut on any part of its wrapper, including either a. This explains the four layers.
4. In each half separately, follow it up to and through its first use as operator. All its control cuts outside the wrapper disappear by the end of that layer's exterior reductions, since at P′ all remaining cuts are below four new layers. These control reductions can be performed on the original open half **under the formal binder a**. Up to use as operator, keep the reductions on the chosen copy. After use, omit reductions in the rigid wrapper and in cuts. In the actual half the only occurrences of a outside cuts are inside the wrapper. A use of a newly supplied argument in a control would therefore have to be inside a neutral cut, which cannot cause an exterior contraction. The retained contractions consequently replay with a still free in the body. They remove all control cuts in that half. For the second half we need this for just its first operator copy, after any reductions it received as operand. We are free to clean it before it is duplicated.

To see the independence in steps 1 and 4 directly, replace the protected wrapper by a fresh variable during the exterior path. No redex uses that variable as a binder. Outside it, replacing cut contents by neutral placeholders cannot invalidate a retained contraction. Substitutions either move such a placeholder with its arguments or remove it. An unremoved control placeholder cannot enter the filling of the protected wrapper, which starts free of the local control variables. The wrapper is never opened during a control reduction. This also shows that a cut in a control cannot reappear solely in a later layer.

Clean the old controls and the two halves without contracting the pending pair. This gives a z-free reduct of P, hence of T(z). Substituting s identifies it with R. This proves the bound.

**Sharpness.** Let I = λa.a, B(z) = λa.J(a (z a)) and T(z) = A B(z). At s = I reduce I a under the binder to get V = R with h = 0. But with z free, abbreviating B(z) to B,

    A B → J(B B) → J²(B (z B)) → J³((z B) (z (z B))).

The final head z cannot disappear, and every J layer retains it. This is a three-layer counterexample. Prefixing by h literal J layers gives sharpness at every h, by unfolding R h times on the other side.

## 2. A family through an unlisted answer

Write “needs a” if no reduct omits the free name a. This is invariant under β by confluence. A term convertible to no closed term needs at least one of its finitely many free names, since individual omissions can be combined by confluence.

Take a closed pointwise fixed point combinator Y, so Y G = G(Y G) for **all closed** G, and suppose X = Y C is unlisted. We allow any such answer in this section. In particular use Y f = (λa.f(a a))(λa.f(a a)) for X = R.

**Condition on one end.** Suppose there is a literal end M and a closed Z such that

1. Z u = M for every closed u.
2. If u needs a, then Z u needs a and Z u = Z v implies u = v, with open arguments allowed.

Section 3 dispenses with this condition for the unlisted injection alone. M need not be fixed. Let S be any computably enumerable (c.e.) set of closed β-classes missing X. Add every listed class to S. The claim is that a **single closed family** fixed by C at every closed input misses S, takes the value X, and contains an injective parametrization by *all* closed β-classes, disjoint from X.

### The two positions and a waiting program

Use the expansion at M in [A139 §2](fixed-traces.md#2-two-positions-inside-one-output), writing K(u,v) for the output with original argument u and the extra position v. Thus J(u) →* K(u,M) openly. When comparing two K outputs at a common reduct, each selected position on the first side has a smaller join with one of the two opposing inputs or a literal end. This holds also at open arguments. Use the position induction there with **both** sides carrying two positions. All other positions still have literal ends as sources. One can also compare to an ordinary J output with one position. We need the actual strict bound on the selected join.

Use the following finite terms with the indicated templates inlined.

    Dₜ = λx.K(x,Z(W(t x)))               G(t) = Y Dₜ.

Choose the closed W on its own syntax. It waits for either of the following events and acts on the first success in a fixed dovetailing.

* Some closed t has G(t) in S. Return λw.I.
* W has an abstraction reduct. Return Ω, where Ω = (λa.a a)(λa.a a).

This is the ordinary [waiting construction](equivariant-numberings.md#1-setting) on codes. In the first search use the code of W in the syntax of D and enumerate closed terms and finite certificates. This does not require quotation by a λ-term. On the first outcome, even openly in x we have Z(W(t x)) = Z I = M. Hence every Dₜ equals C and every G(t) equals X, contradicting the witness. The second outcome contradicts confluence since Ω has no abstraction reduct. Thus neither event occurs. W cannot supply a binder, and all the proposed answers miss S. For arbitrary open p,q, equality W p = W q implies p = q, by splitting the application in a common reduct. It also preserves need of each variable of p.

At every closed x and t we have Dₜ x = C x. So every G(t) is fixed by C. At t₀ = λx.I the equality Dₜ₀ = C holds under the binder since W I is closed. Thus G(t₀) = X.

### Separating the labels

Use the ordinary pair ⟨p,q⟩ = λk.k p q. At t_q = λx.⟨x,q⟩ we can use the literal operator

    V_q = λx.K(x,Z(W ⟨x,q⟩)).

Here and below q is closed. It is important to retain x as a component. The application x q alone could erase a variable needed by x after substitution.

Suppose Y V_q and Y V_r agree for q ≠ r, or Y V_q agrees with Y C. Call the common unlisted fixed class B. For any of the installed operators, the only closed preimage of B is B. Indeed C B = B, so a comparison J(B) = J(y) forces B = y by the position test. Each operator agrees with C on closed arguments.

Consider a common reduct of two literal output bodies, one K with main argument u and the other a K with main argument v or J(v). Assume u,v have closing substitutions giving B, which can differ. Selecting u gives a smaller join with v. It cannot meet an end, nor an extra position since that position always closes to M. To exclude the latter, use the closing substitution for u and extend to any missing names. The analogous exclusion holds for an extra field against the opposite main argument by closing the latter.

If u needs a name, v needs the same name. The extra position Z(W ⟨u,q⟩) needs that name too. It cannot meet an end, so on the J side there is no possibility. On a K side the extras must match. By condition 2, cancellation at W and the variable head of the pair, this implies q = r. Therefore in a proposed counterexample u and v both convert to closed terms, and these equal B by the closing substitutions. In particular both already have binder reducts before closing. The smaller join just obtained is retained, with no use of confluence to change its size.

For completeness here is how this local comparison applies to a general Y. Use the [record and synchronization argument of A139 §§4–5](fixed-traces.md#4-retaining-a-comparison-through-substitution). Its role is to locate actual literal output joins when a computation of Y can also stop **before** reaching the first call.

* Y f at a fresh name is productive, meaning it can expose arbitrarily many unary f heads. This is the [two-test lemma](closed-choices.md#2-why-the-tests-can-be-repeated) at Ω and Ω Ω. Keep f free in the raw program. Install V_q on one side and V_r or C on the other.
* Allow extra free parameters at a restart. On each side the raw term must have some substitution for them, still with f free, making it productive with installed value B. Its installed version must already have a binder reduct before that substitution. These conditions hold initially. They force a raw head path to a unary f even before substitution, since demanding a parameter as head would prevent the binder after installation. The next raw argument has the first condition by the preimage property.
* At a common reduct of the installed terms the cited argument records their reductions on the raw programs and synchronizes their head paths. It gives a join of literal output bodies no larger than this reduct. The call arguments may be **instances** of the arguments at the stored join. Compose the substitutions to give the first condition at the stored arguments, leaving the join unchanged. This use requires only literal installed abstractions with abstraction bodies, which all three operators have.
* The local comparison above now gives the second condition for the two stored arguments and a strictly smaller common reduct of them. Restart there. This is impossible by descent on the number of nodes.

This proves that q ↦ G(t_q) is a closed injection disjoint from X. The extra comparison with Y C is necessary for disjointness. No decision on membership in the list has been used.

### What can be decided on the promise

Apply any partial computable β-invariant classifier total on all fixed inputs to G(t). This gives a total invariant on *all* closed terms t, hence a constant by [precompleteness](marked-answers.md#2-what-a-classifier-can-see). The same conclusion holds even on the smaller promise of unlisted fixed inputs outside S. The [Lean stdin probe](../reviews/exception-test.md) checks the two-operator descent assuming its local split. In particular X and every injected value agree under every such classifier. Even if a fixedness proof is required as input, one can compute one by search. Invariance here includes independence of the proof.

Equality to X on that promise is c.e.-complete. Given a program e, take a closed Hₑ returning λw.I if it halts and having no abstraction reduct otherwise. For example run its successive bounded tests at the head, with a true branch λw.I and a false branch continuing by self-application. On nontermination there is no weak head normal form. Use

    t = λx.Hₑ ⟨x,I⟩.

On halting this gives G(t) = X. Otherwise compare to Y C as above. At a needed variable the extra field still needs it by cancellation through Hₑ and W, which suffices for the contradiction. Thus G(t) ≠ X. This refutes any computable upper bound from the supplied proof on the total length of a shortest join to X when it exists. A finite search up to that bound would decide the test.

## 3. Obtaining an injection in all cases

Take a separate literal list L with all closed inputs in one block as in [A137 §5](finite-sections.md#5-ten-positions-and-arbitrary-closed-fillings). Its output L(v) is constant on closed v. It retains every needed name, and L(v) = L(w) implies v = w when v needs a name, by the position test with closed ends.

For the original C put

    D = λd w.J(d d w)             N(w) = D D w.

Then N(w) →² J(N(w)) even openly. If w needs a name, so does N(w). In a smallest reduct losing that name the final operand before the second contraction still reduces from w, and after it the wrapper contains a smaller reduct of N(w). Also

    N(w) = N(v)   implies   w = v

whenever w needs a name or N(w) is closed and unlisted. In a smallest join, two pending applications force agreement of final operands. A pending application cannot meet a binder. After both calls the wrapper test gives a smaller join of N(w),N(v), since N(w) cannot meet a closed end in either case.

For each closed i try

    Zᵢ(v) = N(⟨i,L(v)⟩).

All closed v give one value for that i and open need gives condition 2 of §2. If **any** such value is listed, apply §2 using that end and Zᵢ. Otherwise i ↦ Zᵢ(I) already injects all closed β-classes into unlisted fixed classes. Thus an unlisted X as in §2 always suffices for a closed injection, even without first assuming any finite range or a classifier. Only in the first case have we here guaranteed the common classifier label of X and avoidance of an additional S.

## 4. Both conclusions in one example

With the same independent L, set Z(v) = Ω (L(v)). Use the literal classifier C with only the repeated value M = Z(I), for instance E = λn.M and all remaining parameters I. Both conditions in §2 hold by the variable test for L and cancellation at Ω. The ends cannot reduce to abstractions, whereas all fixed classes have abstraction reducts. Thus all are unlisted. The list contains only trivial pairs, giving injectivity on closed classes by C021. In this single example:

* every open solution with any specialization R is R openly, by §1,
* one family fixed at every closed input specializes to R and contains an injection disjoint from R, by §2.

There cannot even be a finite chain of open fixed families from R to one of those other answers, with consecutive families sharing a value. The first family must be constant, and the same holds successively. The obstruction concerns only open proofs of fixedness.

There is also no algorithm deciding the open equation at a family known to give **just R at every closed input**. Use the W-free template

    Tₑ(z) = K(R, Z(Hₑ z)).

Every closed filling gives J(R) = R, by the property of Z. On halting the same proof is open. On nonhalting the extra position needs z and cannot meet any position of J(R) in a join. Thus Tₑ(z) differs openly from R and cannot be fixed openly by §1. This gives c.e.-completeness on the constant-range promise.

## 5. The remaining case

A positive construction cannot simply keep the Curry answer off the list and print all other certified answers into one class. Even omitting one pointwise choice forces a whole injection outside the list. With a listed value as in §2 there is not even a computable test isolating that choice among the unlisted solutions. The proof needs unlistedness to prevent a smaller join from going to a literal end. It gives no reason that a classifier cannot work when **every** relevant answer is listed. Can a family be forced through one of two such answers, with a second value provably different despite the available printed links?
