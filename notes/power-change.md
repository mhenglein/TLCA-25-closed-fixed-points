# When changing the power forces infinitely many fixed classes

16 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7769302230) · [Test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7769655232) · [Checks](../reviews/power-change.md)

**Ordinary result.** Suppose the effect of F at a fresh variable c uses its closed input X through X c alone. If some open power protects c as defined below, the count is one or countably infinite. There is an exact test for the singleton case. In the infinite case one closed program injects the entire closed β quotient into the fixed classes.

This obstructs a proposed way to [pay for more levels](gate-intervals.md) by changing a parameter. It requires neither a distinguished solution nor any hypotheses of the coupled candidate. The [original question](../research/problem.md) remains open.

## 1. Test on an open power

All equations are pure β, including inside abstractions. No normalization assumption is made. Let F be closed and M have free variables among c,y. Assume

    F X c = M(c, X c)                                  (1)

for every **closed** X with c **free**. We do not assume F X has an abstraction reduct. Write M⁰(c,y) = y and iterate in the second slot by ordinary capture-avoiding substitution.

Call a term protected at c if every free c is either the operator of an application or a direct argument in a spine headed by free c. Thus c c is allowed, as are λd.c (d (c d)) and a term without c. Neither λd.d c nor c (λd.d c) qualifies. Protection persists by reduction. The application out of a free c cannot fire, and neither can any application in its spine. Substitution at other variables by protected expressions also preserves protection.

**Theorem.** Suppose some Mᵏ(c,y), k ≥ 1, is convertible to a protected term. Use a representative with no other free variables, for instance a common reduct. Then

* If some positive Mⁿ(c,y) has a reduct omitting y, F has just one periodic class, which is fixed.
* Otherwise the stated injection exists. In particular F has countably infinitely many fixed classes, allowing divergent inputs throughout.

Both open tests are positive proof searches. No decision procedure for their failure is claimed.

For the first case, (1) gives the same Fⁿ X c for all closed X. There are at most two classes of Fⁿ X. Those reaching an abstraction are equal by stripping the fresh argument at an exposed binder. Those never reaching an abstraction are equal since every reduct of their application to c is still the application of a reduct to c. Compare any two by confluence. These two arguments alone would allow an η pair. But the [finite range argument](demanded-seeds.md#2-two-unused-arguments) applied to X ↦ Fⁿ X makes the whole image a singleton. Every periodic point is in that image and a fixed point exists by self-application. This direction did not use protection.

## 2. Carrying the parameter through the recursion

Assume now no power loses y. For any closed t put

    Tₜ(c) = c (λd.d c t)
    D     = λr c w.M(c, r r c w)
    Xₜ    = λc.D D c Tₜ(c).

Here D is a literal closed half with the second slot filled directly. Xₜ c = M(c,Xₜ c) by three steps after opening Xₜ. Thus F Xₜ c = Xₜ c. We still have to justify removing the final c and distinguishing the resulting solutions.

**Cofinal reading.** Start from D D c a, with a a variable fresh for c or a tag Tₜ(c). After any finite reduction we can continue to

    R[ U U c a′ / y ],                                 (2)

where U is a closed reduct of D, a′ is a reduct of a and R is a protected reduct of Mᴺ(c,y) for some positive multiple N of k. In particular R contains y. We can also take the reading before protection at every sufficiently large N.

Here are details of the [completed rounds argument](guarded-arguments.md#2-a-general-erasure-lemma) for this open call. Begin with R = y, U = D, a′ = a. In one round do a full parallel development of the entire expression, contracting the redexes present at the start with their residuals. At each surviving marked call U U c a′ this fires the self-application. Finish the two newly exposed applications to c and to the developed argument. Do no further work that round.

To verify this instruction, a reduct of D retains all three binders. In its body the designated r r c w is normal with variable head. Until r is supplied, steps in the body can copy or erase the block but cannot cross its boundary. Replacing these tracked blocks by y gives a reduct of M. In the full development the two copies of U have identical developments U′. The result at the mark before finishing is still an application. The surrounding full development treats the mark as an atom, as the mark started with application root and cannot supply a redex of that development. After the two finishing steps the opened body is read as a reduct of M, with new marks U′ U′ c a″, where a″ is the full development of a′. This holds also under other binders by freshness. Hence the new reading is a reduct of the old reading with M substituted at y, so by induction a reduct of the next power. Accidental syntactic copies of the same expression outside the marks have no role.

These rounds pass any prescribed endpoint reached in b parallel steps after at most b rounds. Indeed the first prescribed step reaches the first full development in at most one parallel step by the triangle property. Push the remaining b−1 steps past this completion and the extra finishing steps by parallel diamond. From the completed round at most b−1 prescribed steps now remain to a reduct of the endpoint. Iterate and continue to a positive multiple N of k. By composition Mᴺ has a protected presentation. Join the current reading to it, performing the reading's steps on the actual term by substitution without further reductions inside the marks. This proves (2).

**Survival.** Every reduct of D D c Tₜ(c) contains a literal Tₜ′(c) for some reduct t′ of t, even before the protected reading. In fact any reduction projects to one with a fresh variable for the whole tag. The tag's free variable head is inert, so interior reductions just change t and exterior steps transport copies or discard them. If every copy vanished the projected endpoint would lack that fresh variable. This contradicts (2) for the variable, which must occur there since R contains y. This reasoning distinguishes original tags from counterfeits.

**Removing the final c.** If F Xₜ never reached an abstraction, compare (F Xₜ) c with D D c Tₜ(c) and continue their common reduct to (2). It would still be Z c with Z closed. In R a free c in this final argument position would require a free c head in Z. A substituted mark ends in the tag, and no mark is a bare c. Thus (2) cannot have that shape. So F Xₜ reaches an abstraction, and the equality at fresh c yields F Xₜ = Xₜ by β at that binder.

**Injection.** If Xₜ = Xᵤ, open both at c, take a common reduct of the bodies and continue on the u side to (2). On the t side a tag still survives. Its naked c has immediate parent d c for a locally bound variable d. Such an occurrence cannot come from R, which is protected. Within a mark the halves are closed and the state c in U U c has an application as its immediate operator. The only possibility is the naked c in the u tag, since the supplied label is closed. Its parent and next application identify the two reduced labels literally, up to bound renaming. Thus t = u. Conversely conversion of labels suffices by congruence. Abstracting t gives the promised closed program. Distinct closed normal forms and countability of finite syntax give the count.

## 3. Reindexing the parameter

Write Ω = (λv.v v)(λv.v v). Let h be closed with h c convertible to a protected term. Put H = λx c.x (h c). Given (1), it suffices to have

    H (F X) = Fᵏ (H X)      at X = λu.Ω alone,         (3)

with k ≥ 1. Apply the equality at c. By (1), substitution in the open equation and iteration we obtain

    M(h c, Ω) = Mᵏ(c, Ω).

The left has a protected presentation. Take a common reduct with that presentation. On the right track the inserted copies of Ω. They stay Ω until erased and cannot supply a binder. Replace the surviving copies by y, replaying the same exterior reductions. This gives a protected reduct of Mᵏ(c,y), since no free c was inside the copies and no protecting c spine could have been supplied by Ω. Thus §1 applies. Neither equality on all inputs nor injectivity of H is needed.

For a concrete example choose k ≥ 2. With b,z fresh let

    A(c,b,z) = b (c b z),        h c = λb z.c b (Aᵏ⁻¹(c,b,z)),

where the power iterates in z. Then b (h c b z) = Aᵏ(c,b,z). Let B(c) be any term with just c possibly free satisfying B(h c) = B(c) openly. Put

    F = λx c.B(c) (c B(c) (x c)).

Now H(F x) = Fᵏ(H x) even at free x. Indeed after opening the two abstraction bodies both give Aᵏ(c,B(c),x (h c)). The parameter in h c is protected, so the classification follows. Here the test for one class reduces to whether B(c) v can lose the fresh v. If it can, M loses y immediately. Otherwise, at each step treat c B(c) Y as a single marked operand supplied to B(c). Its head c is inert, so a surviving copy is compulsory by projecting to v. Its second operand is a reduct of Y. Induction with Y the preceding iterate gives survival in every power.

There are invariant environments with literal copies of the guard. For k = 2 choose T by self-application so

    T(b,c) →* b (c b (T(b,h c))).
    Z(b,c) = c b (T(b,c)),       E(c) = λd.Z(d d,c),       B(c) = E(c) E(c).

For example use T(b,c) = V V b c with V = λr b c.b (c b (r r b (h c))). Then Z(b,h c) = Z(b,c) by the defining step of T. This gives the required invariance of E and B. Yet B(c) reduces to c B(c) (T(B(c),c)), and B(c) v retains v at the end of this spine. Counting all outermost guards as external would fail here. The protected tag theorem handles this example.

## 4. Boundaries and resumption

Even a spurious **whole tag** in a one-step body does not refute the power test. Put I = λx.x and L = λz.I. Take M(c,y) = λu w.y L (u Tᵢ(c)), with label I. Its square reduces to λu w.y L I. This is protected and every positive power still needs y, though the first power has a literal counterfeit. In contrast M(c,y) = λu.u (y L) needs y but its square can lose y. Testing a single step for erasure would give the wrong answer.

The parameter hypothesis is important. Using (1) with a closed argument in place of fresh c does not justify the open calculation. Even the passage from X c to X would be invalid for arbitrary X, as Ω and λc.Ω c illustrate. And lifting an arbitrary G to F = λx c.G (x c) does not transfer this infinite count back to G. The new fixed solutions carry an open parameter. Closed specialization may identify them.

For the proposed speed change this excludes an entire family for every price, even when there is no known exceptional class. The [earlier contact test in §72](https://github.com/mhenglein/TLCA-25-closed-fixed-points/blob/17d16f1/notes/overnight-coupled-r2.md) concerns maps hitting P for a particular candidate family. The present argument makes no such hit assumption. It does **not** provide a pointwise presentation of that candidate or reduce the price of an arbitrary comparison from §50.

The next question is whether the law H(F x) = Fᵏ(H x) at a **free** x can replace (1) when F can call x at changed arguments. With F x = λc.G(c,x), it gives G(h c,x) = Gₖ(c,λd.x (h d)), writing Gₖ for the body of Fᵏ x. A surviving occurrence of c on the right may be protected only by the substitution inside a call. The proof above needs a protected reading that can keep a single variable through the recursion. In particular an arbitrary change of argument can consume the tag. Neither the implication nor the unrestricted count follows from these tests.
