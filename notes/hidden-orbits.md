# A finite set that no operator can select as its fixed points

16 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7758284245) · [First test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7758314699) · [Count](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7758346558) · [Recovery](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7758400752) · [Normal form](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7758500513) · [Stream](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7758547834) · [Example](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7758610229) · [Checks](../reviews/hidden-orbits.md)

Use finite untyped λ-terms, with β alone. All inputs and operators may diverge. Write S(F) for all closed fixed classes of F. A zero has no abstraction reduct. Set I = λx.x, K = λx y.x, C = λa b e.e and Ω = (λx.x x)(λx.x x). Use literal Church pairs ⟨a,b⟩ = λs.s a b with s fresh, and the two usual projections.

**For every k ≥ 2** there is a closed G x = x U with k specified distinct fixed classes having the following properties.

* Their syntax agrees after pruning unvisited positions in **every** common observer, including visits on all the [tree paths](diagonal-ranges.md#2-what-can-be-changed-without-being-visited) through divergent terms. There is no requirement on observers.
* If the range of a closed H contains even one of these classes and H (Ω K) is periodic for G, then H is constant even at a free input.
* Every closed operator keeping **even one** of them periodic is constant at that point or acts by appending a fixed number of copies of U, possibly zero, on the entire domain. The latter fixes every G-fixed class. Hence no finite set of size above one containing a selected point can be the full fixed set of any operator.
* The k classes form a decidable part of the periodic points in one specified pruning class. We have no decision procedure on the full periodic promise. G itself has countably infinitely many fixed classes.

The proof first counts **all** periodic points in that pruning class. A variation places the periodic actions of all closed terms inside a single operator and transfers the [A112 range test](diagonal-ranges.md#1-what-an-effective-choice-of-a-range-would-give) both ways. The example illustrates why isolation under that test alone does not realize a finite fixed set. The [original problem](../research/problem.md) is open. The arguments are ordinary proofs, with one normal construction checked separately on Lean stdin.

## 1. An exact calculation under a head computation

For now fix any closed U and put G = λx.x U. Write [u] for one appended argument, so w[u]ⁿ = Gⁿ w when u = U. For terms A,B with free names among d,t let

    E       = λd t.d d A(d,t) B(d,t)
    L_E(v)  = E E v
    p(v)    = A(E,v)             q(v) = B(E,v).

Here A(d,t) denotes the actual body with its free variables, with simultaneous substitution when other terms are supplied. All forms allow β-redexes inside A,B. Equal halves E have equal open bodies A,B by confluence, since the binders and the spine headed by d persist.

Each L_E(v) runs forever just at the head. It emits one permanent operand in two steps

    L_E(v) →² L_E(p(v)) q(v).

Use the **first pruning** of [the comparison lemma](diagonal-ranges.md#2-what-can-be-changed-without-being-visited), with no descents. It keeps all positions visited by the unshared weak head run. Terms agree when some reducts have identical prunings. Let ℭ be the class agreeing with D D I for

    D = λd t.d d t I,             N(v) = D D v.

Every L_E(v) is in ℭ. Both halves are used. The t binder is popped but its argument is never looked up. Neither A nor B is visited. The operator and operand uses of d are both visited, the second at the next transit. N is an injection. To see this, compare N(v) and N(w) by the next calculation with p the identity.

**Comparison of calls.** Put vⱼ = pʲ(v). To compare L_E(v) with L_{E′}(w), use primes for the other update and output. The two calls agree modulo β exactly if their halves agree modulo β and, for some j ≥ 0,

    vⱼ = wⱼ,           q(vᵢ) = q′(wᵢ) for 0 ≤ i < j.                   (1)

For sufficiency unfold both j times. For necessity consider the following cofinal sequence of literal reducts from the first call. Take one full development of all redexes present, then contract the newly exposed state binder. Repeat. Each stage has literal form

    Eⱼ Eⱼ rⱼ b_{j−1} … b₀,

where Eⱼ is a reduct of E, rⱼ = vⱼ and bᵢ = q(vᵢ) modulo β. The pair of halves is recreated by duplicating the developed second half. Older operands are developed too. By the [parallel triangle](guarded-arguments.md#2-a-general-erasure-lemma) any reduct after j parallel rounds reduces further to this stage. Indeed one full development absorbs one arbitrary parallel step. A further contraction at each stage still gives cofinality, by the rectangle for parallel reduction.

Advance any common reduct to such a stage. Compare the path there from the other call by [exact weak head factorization](../formal/FrontierResearch/WeakHead.lean#L284). At either pending stop before the state is consumed, the immediate operator of the call admits a binder reduct. This survives any internal reductions. After exposure the new operator is a zero and no contraction can cross the permanent operand. Thus one can read the exact number j of exposures by stripping trailing applications with zero operators. Continue inside their left children. At the final pending stop the literal operator Eⱼ Eⱼ is an application, so the second path cannot have contracted the final two halves, which would leave an abstraction. They reduced separately, giving equality of halves. The remaining arguments give (1). The argument applies to arbitrary states, including open ones.

**All entries into ℭ.** Every term in ℭ reduces to an L_E(v) with a finite list of trailing operands. Indeed take the comparison with D D I and advance the latter to a cofinal stage. Match its steps on the other side by pruning. Two halves of the displayed shape are visible, though their unseen bodies may be different. Activate the pair once. The second half is duplicated and one extra operand is appended. Conversely such an expression is in ℭ, as D D I can expose the same number of permanent operands. This argument also works with an extra free parameter z when the open head computation never reaches it.

**Periodic points.** For n > 0 the classes of ℭ fixed by Gⁿ are in bijection with the pairs of β-classes E,v satisfying

    pⁿ(v) = v,                 q(pʲ(v)) = U      (0 ≤ j < n).          (2)

The point is L_E(v), with G acting by the **inverse** cyclic shift of the state.

Indeed if a zero W b with W zero is n-periodic, cancellation at the outer application gives b = U and W = Gⁿ⁻¹(W b). Hence W is also n-periodic. Strip all the trailing arguments of a presentation in ℭ. At the remaining call apply the same argument at each emission. This gives q(vⱼ) = U at every j and L_E(vⱼ₊₁) = Gⁿ⁻¹(L_E(vⱼ)). After n such shifts the call agrees with the initial one. By (1) some vⱼ already satisfies vⱼ = vⱼ₊ₙ. Advance further around that cycle to recover the original point, including the effect of any stripped operands. This gives (2). Conversely (2) gives periodicity by unfolding, with the inverse shift as asserted. Two such presentations for the same point have equal halves and eventually agree at equal times by (1). Taking a common multiple of the periods beyond that time identifies the original states. This proves uniqueness and preserves least periods. Search on syntax for a presentation (2) and a conversion. This terminates on the stated promise and recovers both classes.

In particular G always has infinitely many fixed classes, taking A(d,t) = t and B(d,t) = U, then varying the state. Countability supplies the upper bound.

## 2. Forcing a particular half

Let M be a closed observer and E₀ a particular half with

    M U = E₀,             M B₀(d,t) = d               (d,t free).       (3)

In the periodic part of ℭ, membership in the set with half E₀ is decidable. Take any witness (2). Compute the open head of M B(d,t). It terminates since at E,v it has an abstraction reduct, by (2) and (3). If it reaches bare d then E = E₀ by this same substitution. Conversely if E = E₀ it reaches bare d by the open test in (3). Any other head, including d with arguments, gives a negative answer. This explains why the promise on the whole pruning class suffices.

**Ranges.** Call Z a probe if it is a closed zero with no equality Z = Z w₁ … wⱼ for any j > 0 and closed arguments. Ω and Ω K qualify. Suppose H a is a periodic point with half E₀ and H Z is periodic for G. Then **every periodic hit** H b has half E₀, including H Z itself. There are also closed terms giving the corresponding states at any finite list of these hits by ordinary application.

The open head of H z cannot display a binder by the hit at a. Nor can it reach z. If it did, periodicity at Z would identify a spine headed by Z with the same spine with further arguments. Repeated cancellation at zeros would violate the probe condition. Thus H z runs forever and does not enter z. Its first pruning equals that at a. Match the finite reductions as in §1 to obtain openly

    H z →* E_z E_z r_z b₁(z) … bₗ(z).

At each periodic hit the corresponding half is E_z specialized there, by uniqueness in (2). Write B_z(d,t) for its second body. The head of M B_z(d,t) gives bare d after setting z = a, with d,t still free. Setting z = Z and then supplying E_Z and its periodic state instead gives E₀ by (2), which can display a binder. The open head must therefore be bare d. The first test allows only this or z with some arguments. The second excludes that z since Z is a zero. This proves the open equation, and (2) at **each** periodic hit gives E_b = E₀. For the state at b take p₀ᵐ(r_b) with m beyond stabilization and m+ℓ divisible by the period. Use one such m for any prescribed finite list. Thus a single closed map t ↦ p₀ᵐ(r_t) recovers the states there, even if the list contains different periods.

### Exact transfer of the range test

For any closed F take E₀ with A₀(d,t) = F t and B₀(d,t) = d. Set U = E₀ and M = I. Write L = L_{E₀}. All periodic states of F occur, and exactly those, by (2). For arbitrary F-fixed X,Y the following are equivalent.

* For every closed Z some closed H takes Z to an F-fixed point and has both X and Y in its range.
* For every closed Z some closed H takes Z to a G-fixed point and has both L(X) and L(Y) in its range.

Postcompose with L for the forward direction. Use the state recovery on the three hits for the converse at probes. To extend from probes to every closed input w, let Z wait on its own spelling for either a witness for the first statement at Z or a violation of the probe conditions. Both searches are c.e. On the first discovery return w. On the second return Ω. The latter is impossible and endless waiting would make Z a probe, forcing a witness. So the witness obtained works at w. This uses [ordinary totalization](../research/approaches/A019.md#a-general-waiting-argument). The same argument works for any finite list of specified hits and positive periods. Periodic outputs outside the specified list must also have half E₀ in the probe argument.

The choice of B₀ matters. With B₀ a constant U, variations of the update can instead connect the permutation examples in [the preceding note](diagonal-ranges.md#3-a-single-operator-even-with-identical-traces). For those examples write F x = x V and fix r. Put

    W_z = λd a₁ … aᵣ.z a₁ … aᵣ (d d a₁ … aᵣ) V
    K_z = W_z W_z I … I,             P_z = λx.z I … I x V.

This gives K_z = P_z K_z openly. For a permutation z acting by nested applications on its final argument these are precisely the chosen point and F, respectively. Thus use A_z(d,t) = P_z t in a half with second body U, and take its call at K_z. This is one closed family of G-fixed points containing all the corresponding images. Their separation on the original row was proved using just the probe Ω. So the reverse transfer really can fail without (3).

### A single operator covering all rows

One G can include such a part for **each** F, and extra parts for arbitrary c.e. predicates. Here is a simultaneous construction. Use two computable sequences of closed terms Fᵢ and Rᵢ, the latter unary, and a common value c. We want the part at i to use update Fᵢ and test Rᵢ(t) = c. Uniform term enumerators on numerals are available by the [interpreter construction](joint-images.md#2-one-exceptional-equivalence-class).

Let S(i) be the stream starting at i. For a proposed S write Tᵢ(d) for the stream rebuilt from the first i entries of S(0), followed by d and then S(i+1). Use zero-based indexing. Define

    S(i) = ⟨Eᵢ,S(i+1)⟩,
    Eᵢ = λd t.d d (Fᵢ t) ⟨Tᵢ(d),Rᵢ(t)⟩.

These equations are realized by a single ordinary fixed point on the function S. The finite prefix is built by numeral recursion, using projections from the proposed S. Each finite projection gives the specified entry by the stream equation, and Tᵢ(Eᵢ) = S(0) by i+1 unfoldings.

Set U = ⟨S(0),c⟩. Use Mᵢ taking the first projection and then entry i. This gives (3). The halves are distinct, since applying the jth test to the open second field at i ≠ j gives the closed Eⱼ in place of bare d. Each part is decidable individually on the periodic promise in ℭ. Condition (2) now says exactly that a state is periodic for Fᵢ and that the test holds on its entire orbit.

For example enumerate all closed terms as the even rows with Rᵢ constant at c. On odd rows put Fᵢ = I. Use any uniformly c.e. predicates on closed β-classes there. Take c = J Ω with [one-block J](joint-images.md#2-one-exceptional-equivalence-class) identifying Ω and all ⟨ī,t⟩ satisfying the indicated predicate. Set Rᵢ(t) = J ⟨ī,t⟩ for the odd rows. This realizes the prescribed sets exactly inside those parts, irrespective of whether they can themselves be full fixed sets.

One c.e. invariant set disjoint from **all** G-periodic points meets every range containing periodic points in two different parts. Take the orbit saturation of H Ω for all such H, as in [the range equivalence](diagonal-ranges.md#1-what-an-effective-choice-of-a-range-would-give). The qualifications are c.e. by (2). Each H Ω is a zero since H has a zero in its range. Indeed H z cannot display a binder and Ω cannot supply one. If H Ω were eventually periodic then it would be periodic by cancellation of the added operands at zero operators. The range result at Ω rules that out.

## 3. One hit that determines the form of an operator

The half in the first transfer can be made **normal even for arbitrary F**. Take the [normal code](../formal/FrontierResearch/Directed/Delay.lean#L46) Q with Q J S K I →* F, using J,S,K,I of [the decoder](../formal/FrontierResearch/Generator.lean#L70) in this paragraph. Put

    A₀(d,t) = d C t I I Q J S K I t,                 B₀(d,t) = d.

Indeed E₀ C t →* C since C C selects the second operand. Also C I I Q →* Q, hence A₀(E₀,t) →* F t. The same count and transfer apply. Write E = E₀, L(v) = E E v and U = E. The [stdin test](../reviews/hidden-orbits.md) checks normality and the forward reduction L(v) →* L(F v) E.

Suppose a closed operator P takes **any zero** Z to L(v). There are two possibilities.

1. P z = z[E]ᵐ openly for some m ≥ 0 and Z = L(Fᵐ v).
2. P z = L(V z)[E]ᵐ openly for a closed V and some m ≥ 0.

Join P Z with L(v), then advance to a cofinal stage from §1. This gives a literal reduct E E r followed by j copies of E, with r = Fʲ v. Mark the input Z in the reduction from P Z. Since it cannot supply a binder, ignoring reductions inside its copies replays the path at free z. No surviving copy lies in a normal E, and none can cover E E since that has an abstraction reduct. If one covers E E r with some trailing operands, the open expression ends at z followed by the remaining m copies of E. Restoring Z gives case 1, using L(F x) E = L(x) repeatedly. Otherwise all surviving marks are in r, giving case 2 with m = j.

This applies also when just one L(v) is periodic for P. A binder at P z is impossible then. Either other open head behavior preserves zeros, so a predecessor on the cycle is a zero. In case 2 let W(t) = L(t)[E]ᵐ. Then P = W ∘ V as actions. Its full periodic count at every power is exactly that of V ∘ W by rotation. For example V maps the fixed points to fixed points with inverse W. At period dividing n the inverse is Pⁿ⁻¹ ∘ W. This assertion concerns **all** periodic points, with no promise of membership in ℭ on the new operator.

## 4. Exactly k points in one part, with no way to keep just those points

Use k ≥ 2. Let πᵢ be the ith k-ary projection. Define the following syntax, inlining the indicated expressions.

    δ(t)   = λz.t z … z                (k arguments, fresh z)
    B(d,t) = ⟨d,d C t K I I D D (δ(t))⟩
    E      = λd t.d d t B(d,t)
    U      = ⟨E,N(I)⟩                 G x = x U
    Wᵢ     = E E πᵢ.

Recall D = λd t.d d t I and N(v) = D D v. Both E and D are normal. Now E C t reduces to B(C,t), so E C t K →* C. Thus

    B(E,t) →* ⟨E,N(δ(t))⟩.

Use the first projection M in (3). At this E the update is the identity. Hence all the periodic answers in this part are fixed and satisfy δ(t) = I by injectivity of N. They are **exactly** the Wᵢ, pairwise inequivalent by (1). Indeed [the projection argument](boolean-extensions.md#2-selectors-and-products) shows that the only closed t with δ(t) = I are the πᵢ. In brief, lift the reduction to the final z with distinct fresh names for the supplied arguments. Identifying these names cannot create a redex. The result is one of the names. Weak head factorization forces all k binders, since reaching any of the fresh names earlier would leave pending arguments. Open these binders to recover the indicated projection. There is no normalization assumption on t.

**Strong pruning.** For the displayed Wᵢ the input πᵢ is never visited even allowing the stronger descents of §2 of [the pruning note](diagonal-ranges.md#2-what-can-be-changed-without-being-visited). In the two-step main run it is only passed on. A permanent operand leads to B(E,t). In the first field we reach a closed E, with fresh formal arguments when we descend into it. In the second field E C t K computes C without looking up the state. The next calls give D D with a pending state δ(t). The state of D D is itself never visited. Its permanent arguments are all I. This proves the assertion at every finite address by tracking the closures, including the aliases in their environments. In a common observer the computations agree until entering such a copy. Entry cannot consume any previous stack. Descents into external arguments resume the same comparison, with their stored environments. Hence every observer gives identical stronger prunings for the displayed spellings.

**A restriction on literal subterms.** Every reduct of Wᵢ contains E E. At a call, contracting the pair leaves another literal pair under the state binder. Contractions of that binder preserve the pair in the operator position of the body. More explicitly the protected occurrence is on the chain to the left, passing under any pending state binders. At the contracting position the pair is replaced by a binder with body E E t B(E,t). External state substitutions do not touch its closed halves. No application of a completed call to a permanent operand can fire. Equivalently use the §3 [grammar of the preceding note](diagonal-ranges.md#3-a-single-operator-even-with-identical-traces) with one state, no I wrapper, v a variable or πᵢ and **arbitrary** trailing operands, allowing free variables under a binder.

In contrast every reduct of U has just one occurrence of E. The first field is normal and every reduct of the second still belongs to λI, the terms using each binder, since contractions there cannot discard a free occurrence. E contains the erasers C and K. The Church pair itself cannot create another E across the fields. In particular no reduct of U can contain a reduct of Wᵢ. Nor can any reduct of U contain Ω K, which has only itself as reduct. These facts also hold for a literal Wᵢ with any list of reducts of U appended as regards exclusion of Ω K. The displayed halves and projections are normal, the head pair is different from Ω and no application joining these pieces has Ω as operator.

**The probe.** Set Z = Ω K. Suppose H a = Wᵢ and H Z is periodic. By §2, H Z = Wⱼ for some j. Advance a common reduct to a cofinal stage of Wⱼ. It is a literal Wⱼ followed by reducts of B(E,πⱼ). Advance the latter to reducts of U by confluence. No Z occurs there. Replaying the input marks at free z therefore gives a closed reduct of H z, proving open constancy on all inputs.

**All operators.** Let P keep Wᵢ periodic with return time b > 0. If P z has an abstraction reduct this is impossible. If P z diverges before displaying a binder or reaching z, then so does Pᵇ z. Advance the comparison at Wᵢ to the same literal form as in the probe proof. A surviving input copy cannot be in an appended field. Inside Wᵢ it cannot be in E or πᵢ, nor cover E E, since each of those terms has a binder reduct. The only remaining possibility is an entire prefix Wᵢ with some appended fields. Replaying at free z would expose head z, impossible by divergence. So all copies disappear, making Pᵇ constant openly at Wᵢ. It follows that P Wᵢ = Wᵢ, by considering Pᵇ(P Wᵢ). Repeat the argument at b = 1 to see that P itself is constant openly at Wᵢ.

The sole remaining case is P z →* z V₁ … Vₘ. In Pᵇ z these first m arguments persist, and there are bm arguments in total. At Wᵢ compare with Wᵢ[U]ᵇᵐ and cancel the applications at zero operators. This gives Vⱼ(Wᵢ) = U for each original argument. Since no reduct of U contains a reduct of Wᵢ, the same replay gives Vⱼ(z) = U openly. Hence P z = z[U]ᵐ. In particular every P keeping even two Wᵢ periodic fixes all of S(G), which is infinite.

## 5. Why specifying the inequalities matters

Here is a [separate test](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7758465341) with E = λd t.d d t d, U = E, G x = x U and L(v) = E E v. Given any c.e. relation R consisting of true inequalities of closed β-classes, we can choose a single zero Z such that **every** operator fixing L(Z x) and L(Z y) for any R-pair acts by appending copies of E. The map x ↦ L(Z x) is a closed injection into S(G).

Make Z wait on its own syntax for an abstraction reduct of Z or an R-pair and a closed H with

    H(L(Z x)) = x,                 H(L(Z y)) = y.                          (4)

Return Ω in the first case and λr.I in the second. Neither is possible. Thus Z is a zero and (4) never holds. Injection follows from (1) and cancellation at Z.

Apply the factorization of §3 at L(Z x), now with the simpler normal half E above and identity update. In case 2 we get V(L(Z x)) = Z x and similarly for y. A single closed H as in (4) can then be extracted. If V z reaches z with at least one argument, take its final argument as the body of H, by cancellation. With no arguments both x and y must equal E by the final operand of L, impossible. An exposed binder is impossible. In the divergent case take a head stage with an outermost permanent operand. Such a stage exists already after filling with L(Z x), by factorization at the application Z x whose operator is a zero. All open head steps agree and the operand is permanent openly, since an open binder reduct of the operator would persist under filling. Use this operand as the body of H. Thus case 2 is excluded.

There is no such Z simultaneously for all unequal pairs. For any zero Z take P x = L(Z x) itself. It fixes infinitely many of its own images. For distinct normal tags t use

    R = λd t.L(Z (d d t)),                Xₜ = R R t.

The call exposes L(Z Xₜ). Compare unequal tags by a smallest common reduct. By exact weak head factorization pending calls still have their normal tags, with immediate operators admitting binders. An exposed call either still has a state with head Z up to reduction (a zero), or has at least one permanent operand and immediate operator a zero. Neither matches a pending tag. Two exposed calls must have equal numbers of emissions. Strip their common permanent operands and compare the states, still reducts of Z Xₜ and Z Xᵤ by the identity update. Cancellation gives a strictly smaller common reduct of Xₜ and Xᵤ. This proves distinctness. Yet P is not appending copies of E. It has no open head z. In fact P misses the G-fixed point L(Ω), since Z x cannot reduce to Ω. This defeats universal quantification over inequalities, leaving the finite-count requirement intact.

## 6. Boundary of the argument

The projection calculation determines a whole part of a c.e. promise. It does not turn a promised classification into a test on every solution of G. In §4 the desired finite subset cannot be promoted to the solution set of any closed operator at all. In §3 the remaining possibility for an arbitrary F is a return through a zero that preserves the state. Any operator fixing exactly L(S(F)) at finite count above one must be in case 2. Cancelling the appended E's at each such point gives L(V(L(X))) = L(X), since L(X) is fixed by G. If F is injective this gives V(L(X)) = X on S(F). Even without injectivity, (1) gives Fʲ(V(L(X))) = X with one common j by taking a maximum over the finite list. The modified decoder Fʲ ∘ V need not preserve the count after rotation. Can two different fixed classes of an arbitrary F admit a closed recovery through L while the corresponding rotated operator also has only finitely many fixed classes?
