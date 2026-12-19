# An extra argument and the fixed points it admits

19 December 2026 · [Question](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7865793852) · [Calls](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7865859037) · [Equations](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7865899514) · [Periods](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7865978921) · [Multiplicity](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7866047342) · [Checks](../reviews/spare-argument.md)

Can one preserve the fixed set by making the first argument of every β-redex an ignored argument? The proposed encoding is faithful on terms. It has the following exact effect on operators.

* The fixed points **among encoded terms** are precisely the encodings of the original closed fixed points.
* On **all** closed terms, the new operator has a single fixed class if a power of the old operator forgets a free input. Otherwise one closed program injects all closed β-classes into **additional** fixed classes.
* The least periods of the new operator on closed terms are exactly those of the old operator on **open** terms. Each proper period present occurs on disjoint cycles outside all encoded terms, again with a closed injection of labels.

The additional points allow independent assignments of fixed points when testing equations. A proposed inverse on the whole space already fails on two probes. For the **original** operator, §6 gives a necessary condition at finite count. At any one sufficiently large depth, open iterates must retain arbitrarily many disjoint groups of whole closed calls that can be changed to recover every fixed answer. We cannot yet exclude those groups.

Use finite untyped λ-terms modulo β alone, including divergent terms. Variables under a binder are always chosen to avoid capture. The arguments are ordinary proofs, with the separate [Lean checks](../reviews/spare-argument.md) covering the base translation, the fixed equation and failure of the inverse. [Intrigila's question](../research/problem.md) remains open.

## 1. The encoding

Use I = λx.x and juxtaposition for ordinary application. Put

    D(x) = x,      D(λx.M) = λu x.D(M),      D(M N) = D(M) I D(N),
    H_F = D(F) I.

The binder u has no occurrences. D commutes with substitution up to renaming. Every β-step is simulated by two, first consuming the I. Also

    D(M) = D(N)    iff    M = N.                                        (1)

Indeed all reducts have this grammar, with the readings on the right.

    x                       x
    λu x.P                  λx.read(P)              (u absent)
    P I Q                   read(P) read(Q)
    (λx.P) Q                (λx.read(P)) read(Q)

The last two forms differ in the immediate operator, an application or an abstraction. The reading is unique and commutes with substitution of terms of the grammar. In the third line the I cannot change. When the operator P starts with a binder, contracting P I gives the fourth line with the same reading. A root contraction there gives the corresponding β-step. This proves stability and the implication from left to right by reading a common reduct. Free variables are preserved exactly in the reading.

In particular H_F D(X) = D(F X) even at a free input. Equation (1) proves the first assertion, including the upper bound on the image. Throughout the rest F is closed.

## 2. Independent constants

Make a formal language by adding closed constants c(F,t), one for each pair of an open action F z on a fresh z and a closed label t, both indexed up to β. Impose just β and

    c(F,t) = F c(F,t).                                                   (2)

Use finite equational proofs with the usual congruence and binding rules. When interpreting a proof, choose any private free variables fresh for the whole finite proof and rename intermediate binders to avoid capture. There is no identification of two constants just because the right sides involve the same operator.

Extend D to this language. At a constant insert the following **literal** term, using the original pure D for F.

    G(z) = D(F) I z
    A = λi x.G(x i x)                  U(F,t) = A t A
    D(c(F,t)) = U(F,t).

These are ordinary terms. A single λ-program on D(F) and t produces U(F,t). The two contractions give

    A t A → (λx.G(x t x)) A → G(A t A).

Equal open actions give equal G(z) by (1) and hence equal A by substitution and abstraction. The interpretation respects the indices and the equations.

**Claim.** Equality after this extension of D holds exactly for equations provable using (2) and β. In particular every derivation can be interpreted by assigning arbitrary actual solutions independently to the constants. To disprove an equation one may use open solutions, keeping their extra names fresh.

If F z reduces to a term W without z, its constants already equal W by (2). Their interpretations equal D(W) by the two contractions and substitution into G. Replace any such constants in the expressions being compared by W. This is a mathematical case split on finitely many symbols. For all other symbols every reduct of G(z) contains z by §1.

### How to read every reduct

Enlarge the grammar of §1 by two more forms. Each is read as c(F,t).

    A′ s A″                                                              (3)
    (λx.B[x sⱼ x / z]) A″                                                (4)

Here A′ and A″ are arbitrary reducts of A, s and the sⱼ are arbitrary reducts of t, B is a reduct of G(z), and (4) allows a separate sⱼ at each occurrence. A reduct of A is always

    λi x.B′[x i x / z]                                                   (5)

for a reduct B′ of G(z). This follows by projecting back to G(z) since the inserted variable head cannot supply a binder. Both initial binders of (5) are used. The inner redexes in (4) similarly reduce either in B or in an individual label. Labels are closed. In particular a substitution under an inner binder cannot introduce a free occurrence of the displayed x into a label.

There is only one reading.

* The last operand (5) cannot be an ordinary operand of the grammar. It is an abstraction using its first binder, whereas the only abstractions of the grammar start with an unused binder. Both new forms are applications. Their immediate operators distinguish (3) from (4).
* In (5) recover B′ by replacing all indicated groups x i x by z. Every occurrence of the displayed i is the middle argument of exactly one such group. Choose the names fresh under inner binders. The reading of B′ determines F z up to β. Thus the last operand alone determines the action index.
* In (3) the label is immediate. In (4) the occurrences bound by x occur only in the indicated groups x sⱼ x. There is at least one group. An occurrence of x as the immediate operator in x sⱼ recovers a label, and all such labels give the same β-class. No inspection inside that label is needed.

The enlarged grammar is stable. Both new forms are closed, so ordinary substitution still respects the reading. The internal steps just discussed preserve their forms. Contracting A′ s in (3) gives (4). Firing (4) leaves B with terms A″ sⱼ A″ inserted for z. These are of form (3), so the resulting reading is provably F c(F,t). This is the one place using (2).

Now join two equal interpreted expressions. Reading this common reduct proves the claim. This argument permits arbitrary β-reduction under the pending binders and in all copies of a label. It never assumes a canonical choice of reduct for the label.

A finite system of mutually recursive closed constants cᵢ = Mᵢ(c₁,…,cₘ) with pure right sides in the displayed slots can be treated as one constant. Use Church tuples with projections πᵢ, and put

    B v = ⟨Mᵢ(π₁ v,…,πₘ v)⟩ᵢ,             c = B c.

The substitutions cᵢ ↦ πᵢ c and c ↦ ⟨cᵢ⟩ᵢ are inverse in the two theories. In the reverse composite use c = B c and the equations for all its projections, so no tuple η-law is needed. This handles a whole system before applying the claim. It says nothing about how many solutions the system has in the original closed terms.

## 3. Open solutions as a test

For clarity there is an exact converse to testing provable equations on open solutions. For each of the finitely many different constants being used, assign a **different fresh variable** a and replace the constant by

    L a L,             L = λi x.F(x i x).                                (6)

This time F appears unchanged. The result is an open solution. Two expressions after these replacements agree precisely if their equality follows from (2) and β. Compare [the open equation test](open-fixed-equations.md#2-one-free-tag-for-several-operators).

As before remove the actions erasing z in F z. Follow the calls (3),(4) in the version (6), with B now a reduct of F z and the associated free name a for every sⱼ. Allow arbitrary ordinary syntax outside the calls, with the fresh names occurring only inside them. Every step is read as before. The issue is uniqueness, since the last operand no longer suffices.

In (3) an occurrence of a has a literal abstraction as the operator immediately applied to it. The resulting application is itself applied to the right copy. In (4) the operator immediately applied to a is the variable x. Go to its binder and the application supplying the right copy. This recovers the precise call containing that a, even when several occurrences give the same call. There is always an occurrence, and none belongs to two calls because their other parts contain no designated fresh names. A common reduct therefore has one reading. Its proof back in (2) uses no assumption about interpreting the constants in a particular model.

We will also use the following finite cut. If no power Fⁿ z loses z, every reduct of (6) still has a free a. Track the initial call at generation 0, copying or erasing whole calls at exterior contractions. Raise the generation by one at the firing of (4), on all its resulting calls (3). For any N above the generations used, read each call of generation j as F^(N−j) z. This respects every step up to β because B = F z at the firing. If a reduct had no a it would have no call, giving Fᴺ z equal to a term without z, impossible by confluence.

In particular two different fresh names in (6) give different open answers in this case. An answer also differs from any given pure term omitting its fresh name.

## 4. Counting the new solutions

If some positive power Fⁿ z loses z, then H_Fⁿ z = D(Fⁿ z) does too. Every closed fixed point of H_F equals that one value. It is attained by encoding any closed fixed point of F. Otherwise §3 separates any two symbols c(F,t) with different label classes, as well as each from every pure term. By §2,

    t ↦ U(F,t)

is a closed injection on all closed β-classes into the fixed classes outside the image of D. This proves the count for **all** inputs. For example the [injective lift of a constant](../research/claims/C010.md) has one fixed class, but no power can forget its input. Its translation has infinitely many more solutions. This also shows why failure of the power test alone cannot settle the original question.

### Periods

For p ≥ 1 put B = λx.Fᵖ x and use the constant c = c(B,t). Consider the finite tests

    Fʲ c = c                 (1 ≤ j ≤ p).                               (7)

The last one is provable. Let r be the first provable index. Then r divides p, and r is simultaneously

* the least period of the open term (6) for B under F, by §3,
* the least period of U(B,t) under H_F, by §2.

To see that these are the largest periods in the divisibility order on the respective p-returning points, interpret the proof of (7) at j = r. On the source side assign c **any** open solution of Fᵖ X = X. On the other side interpret the entire proof by D but assign c **any** closed solution of H_Fᵖ Y = Y. This works since D(B) I Y = H_Fᵖ Y on arbitrary arguments. All other constants, if used by the proof, may take the standard solutions in that interpretation. Hence both kinds of points return at r. In either case their least periods divide r by ordinary division with remainder.

In particular p occurs as a least period on either side exactly when r = p. The common set of least periods is closed under taking least common multiples, by taking p to be the least common multiple of two realized periods. Absence of a specified proper least period for closed H_F, equivalently for F on open terms, is c.e. by searching for any earlier (7). This gives no test for absence on the original closed inputs alone. Equality of the indices of constants used in proofs only asks for positive β-equalities.

For r = p > 1 the cycles of U(B,t) are pairwise disjoint on different label classes and avoid all pure encodings. Otherwise §2 would give an equation between phases of two distinct constants or between a phase and a pure term. Assign one constant two different phases of the open cycle, keeping the other side unchanged. The two results are distinct, a contradiction. Thus a **single closed program** on t gives a family of disjoint cycles at each proper period present. This proof includes periods that the original F may have only on open terms. The [amplification construction](period-amplification.md#1-the-result) has a different hypothesis and preserves the original fixed count.

## 5. The missing inverse

Write V ⋆ W = V I W on all closed β-classes. There is no map h on these classes satisfying both

    h(D(M)) = M,                 h(V ⋆ W) = h(V) h(W).

No effectiveness is required. Indeed I ⋆ W = W, so h(I) fixes I and Ω = (λx.x x)(λx.x x). The [two probes](../formal/FrontierResearch/Probes.lean#L117) imply h(I) z reduces to the bare free z. Its operator has to expose a binder in that reduction. Applying the binder to z and using confluence shows that its body is the bound variable up to β. Thus h(I) = I without η. Since D(I) = λu x.x, we have h(D(I)) = h(I). But for C = λu v.v D(Ω),

    C ⋆ I = D(Ω),                C ⋆ D(I) = I.

Their images would equate Ω and I. The [replay](../reviews/spare-argument.md) proves this on syntax, assuming only preservation of β and the two indicated laws. In fact **no nonconstant homomorphism has Ω in its image**. Both I and D(I) are left identities for ⋆. Any closed term fixing Ω and one other class equals I. To see this, lift the reduction of its application to Ω down to Ω itself, using the [inert substitution lemma](../formal/FrontierResearch/Probes.lean#L79). With a variable in place of the input, the endpoint must be that variable or the literal Ω, since Ω has no proper Ω subterm. The second case cannot fix any other class. The first gives I as above. So the images of the two left identities coincide. But for arbitrary closed P,Q and K = λx y.x, the term λu v.v (K P) Q takes them by ⋆ to P and Q respectively. Hence all images coincide. This still allows a map on fixed points alone.

## 6. What the original open iterates must contain

Return to arbitrary F with finitely many closed fixed classes. Write H for any closed observation, with no relation required to H_F. Require

    every H(Fᵐ z) needs z,                                                (8)

meaning that every reduct contains the fresh free input z. This is automatic for any H distinguishing two fixed classes. There is one positive depth n depending on F alone with the following property.

Choose any k ≥ n, H satisfying (8), and any finite list of literal calls of this form, allowing repetitions, with Q,t closed normal and Q I = F by β.

    J = λd q a r s b.q I
    P = λx.x J Q t (x x)                  U(Q,t) = P P.

Starting with **any** reduct of H(Fᵏ z) one can reach a term with the following property at **every** further reduct W.

* For each list entry there is a nonempty group of literal occurrences of that call in W. All groups are disjoint, even for repetitions.
* For each group there is a fixed centre V depending only on Q. Replace exactly that group by any closed solution X of F and set z to V. The result equals H X. This works on the same group for every X.
* With no change at that group, setting z to V gives H V. In particular if H separates two fixed classes the selected group can affect the answer.

This extends the [one-index collision argument](deed-box.md#follow-up-on-the-original-padded-sequence) in a different setting. The groups here are in **open iterates**. They need not survive arbitrary reductions after z has been set to a different fixed point. One can choose the observer, normal programs and arbitrarily large multiplicities after fixing k. In particular the multiplicities cost no further iterations of F. The sites are whole closed redexes with normal halves. A mere list of arbitrary literal subterms in some reduct need not allow the indicated replacements.

**Proof.** These [bare calls](changing-arguments.md#2-a-whole-recursive-call-with-normal-halves) have

    P P → P J Q t (P P),                    P J Q t →* Q I.

For each Q all closed tags, including nonnormal tags, thus yield fixed points. They all give the same class V by [the finite range argument](finite-index.md#3-what-a-reduction-must-avoid). At normal tags the only redex of a call is its root. Mark a whole call, taking the displayed new call as successor at a root step. As before ordinary steps can copy or erase marks.

Choose two different normal tags at this Q. Their calls have a common reduct. In the two histories replace every surviving mark of generation j at that reduct by F^(d−j) v, for d greater than all generations used. This gives Fᵈ v up to β with v free, since the coefficient P J Q t equals F. The two terminal groups are disjoint. Distinct calls cannot overlap because no proper subterm of a call is a redex. So make both changes at once with independent variables. Restoring either group to V restores the original class of each replaced site. This gives a binary term M with

    M(v,V) = Fᵈ v = M(V,v)                                               (9)

at a free variable. This is the [open two-input argument](paired-inputs.md#1-keeping-the-input-free). Only finitely many V occur as Q varies. Keep one pair M,d for each such V and take the maximum n of the chosen depths. There is at least one Q, for instance by prefixing every application in F with a fresh j and abstracting j.

For a requested Q,t take the retained M,d for its V. The Q used to obtain (9) may differ from this Q. Form a full binary tree T of height b with M at every fork and this U(Q,t) at all 2ᵇ leaves. Choose b large enough to cover the requested multiplicity. Every subtree equals V, so

    H(Fᵏ z) = H(F^(k−d)(M(T,z))).                                         (10)

This equality is open in z. Mark all 2ᵇ initial calls on the right separately. Keep both operands when writing an application of M, before any β-contraction.

At any reduct W, fix one leaf. Replace just its remaining marks of generation j by F^(l−j) y, for any l at least the maximum generation on this finite history. This is the same finite cut as above. It gives the right side of (10) with that leaf changed to Fˡ y. Set z to V. Each of the b forks on the way up the tree then adds d powers by (9), and the exterior context adds k. So the changed W equals

    H(F^(k+bd+l) y).                                                      (11)

At least one mark from this leaf remains by (8). Reading all its remaining marks as X instead is the specialization y = X of (11), since every power of F fixes X. Marks from different leaves remain disjoint along the same history. For the finitely many **different** calls, take a common reduct of all right sides and the given left reduct, using confluence. The proof from each right side continues through any further reductions. Different whole calls cannot overlap by normality of their halves.

**Consequence.** Suppose (8) holds and at arbitrarily large k every reduct of H(Fᵏ z) can be continued to one with a bounded number of occurrences of even a single prescribed P P. Then F has infinitely many fixed classes. Both P and the bound may depend on k. This covers cofinal bounds on closed redex sizes by choosing a larger normal tag. More generally one may use failure of the group replacement test at such depths for H separating fixed classes.

For example, take the translated operator H_F in place of the original operator here, with observation I. If no power of F forgets z then (8) holds by (1) and the reading, since H_Fᵏ z = D(Fᵏ z). Every reduct can be continued to a pure encoding, by confluence and by finishing every fourth-line redex of §1 inside out using closure under substitution. Every redex in a pure encoding consumes I, so none is P P. The sizes of redexes need not be bounded.

**Limit.** Even a single fixed class without a constant power can force the groups by taking H = I. Mere presence does not decide whether another answer exists. The outstanding question is whether the same open iterates can admit these changes with two genuinely different outcomes while the set of **all** closed solutions stays finite.
