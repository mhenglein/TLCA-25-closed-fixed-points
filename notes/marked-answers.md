# Two infinite computations with exactly the same test for fixed inputs

15 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7719253226) · [Test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7719454767) · [Review](../reviews/marked-answers.md)

Let Z be **any closed term with no abstraction reduct**, for example Ω. There are closed terms M,N such that for every closed G,x

    Zⁿ (M G x) = M G x    iff    G x = x    iff    Zⁿ (N G x) = N G x        (n > 0).

Use β-conversion only. Each map at G is injective, even on rejected inputs. Distinct x give disjoint Z-orbits. The two tests agree for every n but have different consequences for classification.

* **M retains the operator.** Its fixed outputs as G varies encode the full promise of a pair G,x with G x = x, up to equality of x and open equality of G u at a fresh u.
* **N forgets the operator on every success.** For any G with finitely many fixed classes, a classifier on the fixed outputs of N G can label all those classes separately. No nonconstant such labelling extends even to the fixed outputs of N as G varies. This remains true if the additional operators are limited to constants.

Even with the parameter supplied and a guarantee of exactly two fixed classes on a union of whole components, uniform separation can fail (§3). The open terms behind M and N also differ. A change of representative cannot remove the anchor condition in the open version of M, even if one first allows arbitrary uses of that very condition. These are ordinary results. [TLCA 25](../research/problem.md) stays open.

## 1. The hidden stream

Use Church pairs ⟨x,y⟩ = λk.k x y, first and second projections, and I = λu.u. Abbreviate literal terms as follows, choosing binders fresh.

    Dₓ = λd s.Z (d d ⟨x,s⟩)              Rₓ(s) = Dₓ Dₓ s
    T_G = λt w.⟨w,t t (G w)⟩            S_G(y) = T_G T_G y
    Bₓ(s) = ⟨x,s⟩
    M G x = Rₓ(S_G(x))                  N G x = Rₓ(S_I(G x))

Thus Rₓ(s) unfolds to Z (Rₓ(Bₓ(s))) and S_G(y) to ⟨y,S_G(G y)⟩. One stream starts with the iterates of x. The other repeats G x.

By [A108 §4](closed-choices.md#carrying-an-argument-around-the-recursion), for the same x, Rₓ(s) = Rₓ(t) iff some equal number of Bₓ steps makes s,t equal, hence iff s = t. Its period test gives Zⁿ Rₓ(s) = Rₓ(s) iff s = Bₓⁿ(s). This last equation forces every digit of s, read by finitely many second projections and a first, to equal x. For the two streams compare digit one and digit zero respectively, numbering from zero. Conversely G x = x makes each stream equal to its own one-place extension by x. This proves the test without any inference from pointwise equality of two infinite streams.

**Recovering x across orbits.** If Zⁱ Rₓ(s) = Zʲ Rᵧ(t), unfold both to a common depth m > max(i,j). Each application of Z cancels by confluence since its operator cannot become a binder. The remaining terms have the form Rₓ(Bₓᵐ⁻ⁱ(s)), Rᵧ(Bᵧᵐ⁻ʲ(t)). In a common reduct peel further Z layers in tandem. As in A108 the alternative to an exposed layer is a pending application whose operator still reaches a binder, and whose final argument is a reduct of the current stream. These two possibilities cannot meet. Each peeled layer descends to a strict subterm, so eventually two pending applications agree. Their last arguments already have first projections x,y. Hence x = y.

**Recovering G.** For all terms y,z, including open ones,

    S_G(y) = S_H(z)     iff     y = z and G u = H u for fresh u.             (1)

The first projections recover y,z. To see the second necessity, use induction on a common reduct. A stream reduct is either (i) two reducts of T_G applied to one another and then to a reduct of y, (ii) a pending application with binder λw.⟨w,U⟩ and a reduct of y as operand, or (iii) a pair. In (ii), U is a reduct of S_G(G w). In (iii) the second component is a reduct of S_G(G y). This follows by factoring the two head contractions, including reductions under the pending binder. The three shapes are disjoint by their roots and left children. In (i), agreement of the T terms recovers G w = H w inside the rigid application t t (G w). In (ii) compare the two smaller U terms with w fresh. In (iii) compare the smaller second components. Both uses of induction allow different arguments. The converse follows inside T. No η-rule is used.

Consequently M G x = M H y exactly for equal inputs and the open equality in (1). In fact any meeting between the M orbits recovers the same open equality. Compare the padded streams after cancelling leading Z's, apply the same-input result for R, then project past both finite prefixes and use (1). With x and the open equality known, the outputs agree, so a meeting at unequal offsets forces fixedness by injectivity of Z and the period test. On fixed outputs M G x can equal N H y only when x = y and G u = u openly, and these conditions suffice. This comparison uses β-conversion of the literal terms. Equality of all digits alone would not justify it.

## 2. What a classifier can see

A classifier is a partial computable function on syntax, integer-valued, halting and invariant under β on the indicated promise. For M a classifier on the union of its Z-fixed outputs is equivalent to one on all pairs G,x with G x = x, invariant under the two equalities in (1). In one direction apply M. In the other search for G,x with certificates of fixedness and conversion to the supplied output. The comparison in §1 makes any successful decoding valid. The correspondence does not guarantee that such a classifier distinguishes any given pair.

For N every successful output is J x = Rₓ(S_I(x)). This is a closed injection in x with all values Z-fixed. Every x occurs already with G = λw.x. Any classifier on this union gives a total computable invariant of **all** closed terms by precomposing with J, hence is constant. Indeed if two labels differ, a term waiting on its own code can compute its label and return the argument with a different label, an impossibility by [precompleteness](../research/approaches/A019.md#a-general-waiting-argument).

This obstruction still applies when the promise at each G is the **union of whole Z-components** meeting the N G image. Each output has a predecessor by unfolding R, and the same holds after any number of such backward steps. Injectivity of Z prevents branching. A rejected input gives a copy of the integer shift and an accepted one gives a singleton. There are no further fixed members in this enlarged promise. Thus at fixed G with a finite exhaustive list, dovetailing against its J images gives exact labels on the fixed part. Already two different such labels prevent extension to all Z-fixed inputs. Even a partial computable map from all Z-fixed inputs back to the original finite fixed set, invariant up to β and recovering two distinct marked answers, would contradict this by composition.

If a classifier must halt on the **entire components**, including nonfixed inputs, already at one G it is constant on their union, for either M or N. At any given integer offset the value is a closed function of x. Negative offsets use the indicated stream extensions. The labels at that offset are constant by precompleteness, and all offsets agree at any fixed point of G.

## 3. Uniform failure even with a parameter and count two guaranteed

[Stronger test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7719545980). For **any** c.e. β-saturated predicate P(t,x) choose a closed tester c and value K with

    c t x = K      iff    P(t,x).

On failures c retains both arguments. In [A105 §2](joint-images.md#2-one-exceptional-equivalence-class) use the one-block classifier on ⟨e₁,⟨t,x⟩⟩ with K its value on a dummy ⟨e₀,I⟩. The block contains the dummy and accepts the first input exactly on P. Off the block the classifier is injective. No negative test is used.

    u(x) = ⟨x,K⟩         v(t,x) = ⟨x,c t x⟩
    L t x = R_{u(x)}(S_I(v(t,x)))          J′ x = R_{u(x)}(S_I(u(x))).

Let Cₜ be the union of the whole Z-components meeting the image of L t. This is a c.e. β-saturated set uniformly in t, by searching for two nonnegative powers meeting. Section 1 gives the exact classification.

* At P(t,x) the component is the singleton J′ x. Otherwise it is an integer shift. The backward steps insert more u(x) digits before the repeated v(t,x), so there is a predecessor at every depth.
* An orbit meeting recovers u(x), hence x. Comparing after sufficiently many steps and projecting past both finite prefixes recovers v(t,x) too. This excludes a meeting across distinct parameters whenever either input is rejected. Thus for t ≠ s the intersection Cₜ ∩ Cₛ consists exactly of the J′ x accepted by both.
* In particular the choice P(t,x) given by t x = x realizes every operator's actual fixed classes bijectively on the fixed part of Cₜ. For any fixed t the inverse there is computable on syntax by positive search. A strict restriction of the promise can therefore retain an entire original count.

Fix A = I and B = Ω, distinct by confluence. Use instead

    P(t,x)    iff    x = A or x = t or (t = A and x = B).

Every Cₜ has **exactly two** Z-fixed classes. No single partial computable classifier can separate the two for every t, even given the syntax of t and required to halt only at the fixed inputs in Cₜ. At the same t ask about J′ A and J′ t. Both always qualify. The labels agree iff t = A, deciding a nontrivial β-class. This contradiction needs invariance only in the output being classified, separately at each parameter. It also rules out computing two inequivalent exhaustive representatives uniformly, since conversion to such a list would supply the labels.

For each **individual** t there is an exhaustive pair and its classifier. The missing uniformity is independent of how easily one can check the equation Z X = X. The chosen Z has infinitely many other fixed classes for each t. A reduction to an unrestricted count would have to exclude all of them while retaining the chosen two.

## 4. Can an infinite open computation forget the answer condition?

Make Z = G = f a rigid variable and x = b another. Write ≈ₖ for conversion also allowing fᵏ b = b in both directions. Keep f,b free. Put p = M f b, q = N f b with this open choice of Z. Both obey f p ≈₁ p and f q ≈₁ q. Both expose arbitrarily many f heads by β alone. The term q is ≈₁-equivalent to R_b(S_I(b)), which obeys the fixed equation by β with b completely free.

**Obstruction.** For every r ≈₁ p and every k ≥ 2, all fⁱ r for i ≥ 0 are pairwise inequivalent under ≈ₖ. This strengthens the [A119 §4](symmetric-proofs.md#4-an-infinite-case-missed-by-every-directed-proof-on-the-three-variables) directed obstruction.

In ≈ₖ two terms have β-reducts aligned except for maximal terminal blocks fʲ b, whose lengths agree modulo k. Indeed aligned terms replay each other's β-steps. A block cannot supply a binder and any new f's immediately above a block extend both lengths equally. For transitivity join the two reducts of the middle term and replay on both sides, as in [A119 §2](symmetric-proofs.md#2-the-two-paths-and-the-last-block). Alignment implies ≈ₖ directly.

Align r and p for k = 1. Advance p's reduct further to

    fᵐ (D_b D_b L),

where L is a finite list of digits fʲ b ending with a literal S_f(fⁱ b). For clarity, an R_b reduct after its exposed f's has either the displayed D_b D_b form or a pending (λs.f U) L, with U a reduct of R_b(⟨b,s⟩). These alternatives follow by the two head steps and are closed under reduction by substitution. In the pending case traverse the proper subterm U first and then consume the binder. This leaves only finitely many inserted digits. In the stream the analogous three shapes in (1) let us traverse the second component or the pending body first and then consume each pending binder. The starting digits and the f applied to the bound w are normal. Thus the indicated continuation exists even after reductions under binders.

Replay it on r's side. The two D copies can now use different digits and every finite list digit may change. Neither T_f contains b. The final stream is still S_f(fᶜ b) for some c. Unfold one more outer layer to make both D copies identical, since only the second is duplicated. Hence

    r =β fᵃ (D_v D_v Y),       v = fᵉ b,

where the digits of Y eventually run through consecutive powers of f on b.

If two different iterates were ≈ₖ-equivalent, align their reducts. The exposed depths agree, since a pending tail or a D application is never a terminal block. After peeling those heads, compare the last arguments as in §1. This gives B_vⁿ(Y) ≈ₖ B_vⁿ⁺ᵈ(Y), with d the positive difference between the iterates. Apply n second projections. The resulting Y ≈ₖ B_vᵈ(Y) would make every digit congruent to v. Normal digits agree exactly modulo k by alignment. Consecutive exponents cannot all agree modulo k ≥ 2.

## 5. Limit of the test

A symmetric certificate for an open t(f,a,b) using f a = a and f b = b gives a true fixed point after substituting any two fixed inputs. By alignment, peeling exposed f's either reaches fⁿ a or fⁿ b by β or continues indefinitely. Indeed if t does not reduce to a whole block, the aligned paths give t →* f u with u equivalent to t in the symmetric theory. Repeat with u, which again satisfies the certificate.

Suppose a promised classifier separates two fixed inputs. If every infinite case gave the same label after exchanging those two inputs, comparison before and after exchange would decide termination on these certificates. In a terminating case the labels differ and a search recovers the terminal letter. Section 4 rules out proving the required invariance simply by freeing the marked answer in an equivalent representative. Section 2 rules out transferring an arbitrary classifier from an exhausted family to the whole ambient fixed set. Neither settles whether an infinite case can give different labels **at an operator whose entire fixed set is finite**. Can this happen already for p of §4 when f itself has finite fixed count?
