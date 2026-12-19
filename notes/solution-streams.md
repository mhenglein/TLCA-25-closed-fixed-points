# Can one β proof supply an arbitrary stream of fixed points?

19 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7862042686) · [Diagonal](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7862174054) · [Clock](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7862225531) · [All implementations](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7862281428) · [Tail consequence](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7862382618) · [Checks](../reviews/solution-streams.md)

Every finite list of closed fixed points can begin a fixed stream. Can we get one for **each computable sequence**, possibly choosing a different implementation certified by the open equation for each sequence? That would exclude finite counts above one. We prove three restrictions.

* With an effective classification of the fixed points distinguishing just two letters, even taking **all** implementations certified by the open equation misses a computable sequence over those letters.
* A direct program printing arbitrary computable letters never gives a fixed stream for **any** implementation satisfying the equation on closed terms, provided F is nonconstant. The exclusion covers all streams with the same β-class as the printed stream. Changing the program while keeping all its letters might change that class.
* For the literal implementation and F that first calls its argument, there is a quadratic lower bound on the number of head steps to reveal an abstraction at a late letter. This applies to a finite β join in either direction.

There is also a consequence for the original operator in §4. A stream printed at a periodic point forces a uniform **exact tail** after some power, or infinitely many fixed classes. All proofs below are ordinary. We use finite untyped λ-terms with equality modulo pure β, including divergent terms. [TLCA 25](../research/problem.md) stays **open**.

## 1. Finite prefixes and an omitted sequence

Write S(F) for the closed fixed classes of a closed F. Use Church pairs ⟨a,b⟩ = λs.s a b with fresh s, K = λa b.a, K′ = λa b.b, L x = x K and T x = x K′. Powers denote iteration from exponent zero. A pair stream is a closed y with Tⁱ y = ⟨L(Tⁱ y), Tⁱ⁺¹ y⟩ at each i ≥ 0. This says nothing about equality of different presentations with the same letters. Consider a closed H with

    H x = ⟨ F(L x), H(T x) ⟩.                                            (1)

Except where specified this is required for **all closed x**. Self-application supplies an H even with x free. By [the split calculation](self-fibres.md#1-how-a-split-equation-gives-an-actual-surjection), X is H-fixed exactly when X = ⟨a,v⟩ with a in S(F) and v in S(H). Every H-fixed X is therefore a pair stream of F-fixed letters. Prepend arbitrary finitely many F-fixed letters to any H-fixed stream, working backwards from the last. This proves the finite assertion without any uniformity condition on the letters.

Suppose a partial computable procedure on closed syntax is total and β-invariant on S(F) and takes different values on two members a,b. In particular a finite exhaustive list of distinct representatives suffices, by searching for β proofs to the representatives in parallel. Enumerate all closed H,X with finite proofs of (1) **at a free x** and H X = X. This is nonempty and can be done with repetitions. More generally take any nonempty computably enumerable list of such pairs for which (1) holds on all closed inputs, even without a proof at the free variable.

Assign consecutive finite blocks of positions to the enumerated pairs, repeating each infinitely often with lengths tending to infinity. At j in a block for H,X, compute the value on L(Tʲ X). Choose b if it is the value on a and choose a otherwise. Every call terminates by the split calculation. This gives a total computable sequence which differs from every listed stream on arbitrarily long whole blocks. We can prescribe any initial word first. Taking all shifts of the listed streams and any computably listed samplings by total computable index functions works too, by applying the same construction to that enlarged enumeration. The list of open proofs can already include every proposed implementation with that certificate, even one found using the eventual sequence. This argument does not enumerate the semantic condition on all closed x.

The classifier hypothesis matters. For F = I, the identity, no such nonconstant classifier exists by [precompleteness](marked-answers.md#2-what-a-classifier-can-see). A classifier on just [one fast subclass](open-speed.md) of S(Ω) would not suffice either. Here Ω = (λu.u u)(λu.u u). The conclusion is conditional on actual classification on the entire promise. The next exclusion uses no such assumption.

## 2. A finite observation that fixes an entire output

Use a **spine** D A₁ … Aᵣ with D a closed normal abstraction and the Aᵢ closed normal forms. The whole application can diverge. Suppose W(z) has an abstraction reduct with z free. If

    W(y) →* D A₁ … Aᵣ                                                     (2)

at a closed y, then (2) holds at every y′ agreeing with a sufficiently large finite part of the Böhm tree of y.

By [exact weak head factorization](../formal/FrontierResearch/WeakHead.lean#L284), the deterministic weak head computation at y has a stop at a binder with exactly r operands, from which the binder and each operand independently reduce to the indicated normal forms. For r positive this stop is before contracting the displayed redex. Since W(z) reaches an abstraction without asking for z as a head, the computation as far as its first abstraction with **empty** stack, including that stop, is a substitution instance of the open one. Thus only finitely many normalizations of open components at y are needed. [Finite Böhm queries](hidden-changes.md#1-what-a-normal-target-can-inspect) give the conclusion. In particular we can display these finitely many nodes at y, abstract unexamined children over their local names and put a free parameter at the holes. The same calculations still work with the parameter free.

For a stream y it suffices to keep a sufficiently long **pair prefix** with the original letters up to β. Indeed in a finite Böhm query no address can enter a sufficiently distant tail. There is also a proof directly by parallel reduction. For each component fix p parallel rounds to its normal form N. Prepare k literal pairs at y by reduction. This is possible by confluence applied to its β presentation as k pairs, whose rigid fresh heads persist, allowing reductions in all fields and the last tail. Project the p rounds over the preparation by the parallel diamond. The target is still N by normality. Mark the terminal tail. On every surviving path each round can remove at most one of its k pair binders. The next pair starts the round below a rigid head bound by the present pair and cannot be consumed in that round. For k > p + |N|, where size counts syntax nodes, no mark can survive. The steps outside the terminal tail therefore replay with that tail arbitrary. This also works for the original β spellings of the letters, since any convertible term reduces to its normal form.

Here is a stronger version for later use. Given an arbitrary context C with finitely many closed inputs, if its value **reduces** to the spine, we can keep at most one input unchanged and replace all the others simultaneously by finite Böhm displays with arbitrary fresh holes, preserving reduction to that spine. No open binder hypothesis is needed in this version.

Color constructors of each substituted input by its slot, and the context separately. Carry colors by copying. Protect the origin of the abstraction at the stop in (2). If it is in the context keep no input. Run the head computation up to this stop, using the other inputs by [isolated head queries](double-trace.md#3-general-fixedness-proofs-and-normal-targets). Here is why even a stop **during** head calculation is allowed.

* An entry into a changed input, or into a retained child from an earlier query there, has a body with just the local free names bound to actual closures. Evaluate that body with the names rigid, consuming pending arguments symbolically with fresh names. Until a name dispatch, all head binders here are from the changed input, so the protected stop cannot yet occur. A dispatch must occur after finitely much work, with no display of an unapplied binder, since we do subsequently reach the protected stop. In isolation this is one finite head form with its binders, head variable and list of children. Record it. Bind the consumed arguments, push the children with the appropriate environment and follow that variable. Include the case of zero binders.
* Outside the changed inputs keep each visit, copying closures and making the same lookups. The argument above covers every intervening query. The unchanged binder and the stack at the stop now have a common description in terms of finitely many input queries. Finish their normalizations by the finite query argument, recording any additional queries. This is still a finite part of each tree. With these nodes displayed all transitions are valid up to the stop, possibly with altered internal steps in the changed inputs. The independent normalizations then give exactly the required components. No step assumes the spine as a whole has a normal form.

This argument permits open holes. In particular every other term with the same Böhm tree is a filling up to β. An arbitrary conversion **to** the spine in place of the directed reduction would spoil the stop. Every closed term is convertible to such a spine by guarding its applications.

## 3. A program for every computable word

Let B be any closed program, B* a closed normal form with B* I →* B. One may abstract a fresh i and recursively replace applications M N by i M′ N′. Write n̄ for the nth Church numeral. Expand the pair literally in

    D = λi n d.⟨ i B* i n, d i (λf x.f (n f x)) d ⟩,
    Rₙ = D I n̄ D.

D is normal. The stream R₀ has letters aₙ = B n̄. This includes any computable sequence of closed terms, by computing their syntax on a numeral and evaluating the resulting code, as in [C006](../research/claims/C006.md). For the binary case compute the bit and select between the two given terms. No normality of the letters is involved.

**Cofinal calls.** Every reduct of R₀ continues to a literal prefix of m pairs with Rₘ as terminal tail. We may require m arbitrarily large. For detail admit D I N D at n where N normalizes to n̄. The only initial work besides reducing N is to supply the binders i,n,d in order, with intervening work under waiting binders allowed. Before d is supplied the tail still has neutral head d with first argument i or I and final argument d. The middle argument after supplying N reduces to the successor numeral by confluence. The first field never uses d. Hence after the d step there is a rigid pair with one independent new pending call of the allowed kind, at n+1. Continue through all completed d steps on the finite path, finishing any partial activation, and normalize the state in the final unstarted call. This also proves the statement if a path never activated the first pair.

**Image exclusion.** If F is nonconstant on closed terms, no H satisfying (1) has H y = R₀ for even one pair stream y. In particular R₀ cannot be H-fixed.

Take a join and continue its R₀ side as above. The other side now gives Tᵐ(H y) →* Rₘ by taking the projections last. At free z the term Tᵐ(H z) has an abstraction reduct. Indeed it does at Ω by (1) and confluence. Mark each substituted Ω. Its internal steps repeat it, and it never supplies a binder, so the computation to an abstraction lifts with z free. Apply §2 at the literal spine D I m̄ D. Keep k ≥ m initial pairs of y, with k sufficiently large, and replace the rest by ⟨b,I⟩ for arbitrary closed b. This still gives the **same** Rₘ. On applying L Tᵏ⁻ᵐ, equation (1) gives F b for every b, a contradiction.

The same exclusion holds if the law is assumed just on streams **and** the open binder condition is imposed for every m. Use a genuine stream after b. Without that condition F = H = I satisfies the law on streams and fixes R₀. For the constant case F x = a, take B constant a and H constant R₀ only if R₁ = R₀. That equality does not follow just from the letters. One can instead use the repeating call D′ D′ with D′ = λd.⟨a,d d⟩ for normal a, where a constant H with that value does satisfy (1).

## 4. What a finite count forces on printed tails

Here F is the **original operator**, with finite S(F). Suppose X is periodic for F, U is a closed observation, and U X = R₀ as in §3. Then there are m ≥ 0 and k ≥ 1 with

    Tᵐ (U (Fᵏ z)) = Rₘ                  for every closed z.                 (3)

The conclusion holds for any pair stream R₀ with the cofinal property of §3 using arbitrary spines of §2 as pending tails. It fixes the entire β-class of a tail, even when the letters are all divergent.

We give an argument using only two simultaneous equations and finite observations. By [C012](../research/claims/C012.md) there are a fixed c, a d ≥ 1 and a binary context M with

    M(z,c) = Fᵈ z = M(c,z)              for all closed z.

Choose d a multiple of the period of X. By [C004](../research/claims/C004.md) and [finite depth](visible-recursion.md#1-two-tests-for-infinity), c and X agree on every finite Böhm display and every such display is shared by all Fʲ z at all sufficiently large j, uniformly in closed z. Join U(M(X,c)) and U(M(c,X)) simultaneously to R₀. Continue to an exposed prefix with terminal spine W = Rₘ. For C(v,w) = Tᵐ(U(M(v,w))) we have **directed** reductions from C(X,c) and C(c,X) to W.

Apply the last assertion of §2 on each axis. If X can be replaced by a finite display on either axis, substitute Fʲ z there for j large. This gives (3) at k = d+j. Otherwise c can be replaced on both axes. Pick a single finite display covering both sets of queries. Use P(v) for that display with holes supplied by projections from v, applied to their local names. A filling for X exists, say P(t) = X, by abstracting each residual child over its local names. Thus

    C(P(t),P(w)) = W = C(P(v),P(t))      openly at w and v respectively.

The [perpendicular lemma](../formal/FrontierResearch/Recurrence.lean#L217) gives C(P(v),P(w)) = W on all closed fillings. Briefly, project the two reductions back before substituting t. Each projection can lose information only at a spine headed by its own variable. Join the projections in the open term. No such spine could survive there, since the other projection needs a closed result and masks only spines with the other variable. Fill by Fʲ z and c, both obtainable from the display up to β, proving (3) again.

For the exact tails one can also use [C013's cutting argument](../research/claims/C013.md) directly on actual tagged collisions. Take two disjoint colliding pairs and prepare one common prefix beyond all four comparisons. The terminal spine has at most one literal redex, so at least one pair has both its distinct seeds absent. Cut those two paths there. The display proof explains why the implication also works from the **equations alone** plus the finite observation hypotheses, without any information on their derivation.

If every letter is normalizable, normalize the m exposed letters in the four comparisons and **keep the entire prefix** in the cutting argument. This whole endpoint still has at most one redex. Thus U(Fᵏ z) = U X for some k and every closed z, so U is constant on periodic points. Merely knowing (3) and the other outputs' first m projections would leave a possible dependence under the original pair binders. In general (3) excludes two outputs on periodic points differing on arbitrarily late projected tails. To see the limitation, from any G form F x = ⟨G(L x),R₁⟩. Its fixed classes are in bijection with S(G) by L. For any chosen A in S(G) take a printer with first letter A. Then R₀ itself is fixed for F and (3) already holds with U = I and m = k = 1. The first letter can still carry the full original question.

## 5. A lower bound for the literal program

Now fix literal syntax, with the same expanded pairs and projection applications as above.

    D = λd x.⟨ F(L x), d d (T x) ⟩,      H = D D,       Aₙ(x) = L(Tⁿ x).

Suppose F z at a fresh z reaches z with r ≥ 0 operands by weak head reduction. This includes F = I and F = λx.x x. Let X = H X and take any join X →* J ←* H X. Let b count the parallel rounds from H X to J. The path from X is arbitrary.

If Aₙ(X) has an abstraction reduct, necessarily b > 0. The number of deterministic weak head contractions before its first abstraction is at least

    ∑_{j=0}^n ∑_{w in W(j)} floor(w/b),
    W(j) = [ j, j+1, 3j+2, 3j+3, 3j+4 ].                                (4)

For fixed positive b the bound is 11 n²/(2b) + O_b(n+1). In particular a forward return X →* H X permits **no** letter with an abstraction reduct.

Use the [rank projection](open-speed.md#2-transporting-a-supply-of-an-argument) based on [Peng §3](https://hexagonmath.org/pdf/2612.01327v1#page=5). Start all labels at zero. For a contraction whose binder has rank u, raise the root of each substituted copy to at least u+1 and the old variable label. Raise the result root to at least u+1 and the old application label, using maxima. Count a head contraction by its binder rank. Across b parallel rounds, every head event of rank at least b survives in order with ranks computed by inheritance. All events at the endpoint lift back to the source with these inherited ranks. The endpoint labels from the b rounds are at most b. Those from the other path are nonnegative. The max and successor rules therefore bound rank loss by b on projecting through the join from the H X side and lifting to X, even if the other path is much longer. Use the same join inside the literal observation Aₙ.

At Aₙ(H X) the first n+1 levels have five driver and selector contractions each. Level j supplies the driver half, the input, the selected projection and the two pair fields. The successive half ranks start at zero and increase by at least one through the recursive d argument. The input binder consequently has rank at least j+1. The pair binder has rank at least 2 at level zero. The selector binders have ranks at least one and two above that pair rank. When selecting the tail, the second binder returns the whole recursive application with root at least three above the pair rank. This label passes to the next pair binder on consuming the next input, regardless of the ranks inside its operator. This proves the five lower bounds W(j), including the two steps of the last selector, which chooses the first field.

The resulting term is F(Aₙ(X)). After the open prefix of F it needs Aₙ(X) itself with r extra arguments. It repeats the whole old computation up to the first abstraction, with ranks at least the old ones. The extra arguments cannot be used before that point. If N(h) counts old events of rank at least h, projecting these events and the disjoint setup events through the join gives

    N(h) ≥ N(h+b) + ∑_{j=0}^n #{ w in W(j) | w ≥ h+b }.                   (5)

At b = 0 this is impossible. Otherwise sum at h = 0,b,2b,… to get (4). The same projection for X →* J_q ←* Hᵠ X with b_q parallel rounds from Hᵠ X gives N(0) ≥ q whenever b_q ≤ 3n+4. Indeed each of the q passes contains at least the last selector event of that rank, even with pending arguments. Thus a single letter reaching a binder forces b_q > 3n+4 for all q > N(0), with N for that letter. Infinitely many such letters force b_q → ∞, including for the least possible budgets.

In fact, for every q ≥ 1, (5) holds with b_q and the setup sum multiplied by q, since every pass supplies all the listed events and after the last pass the old computation still runs. Thus b_q > 0 and

    N(0) ≥ q ∑_{j=0}^n ∑_{w in W(j)} floor(w/b_q).

Take b_q minimal. The [reverse rate](closed-transport.md#2-rate-and-the-price-of-a-finite-word) is the infimum of b_q/q by subadditivity. Along any unbounded set of revealing letters, if the lower limit of N(0)/n² is a finite C, it is positive by (4) and the reverse rate is at least 11/(2C). Indeed first pass to the lower limit at fixed q, then take the infimum. A sublinear sequence of reverse budgets therefore forces superquadratic head costs along the revealing letters. A single return gives a linear upper bound on b_q by composing joins with the parallel diamond. These restrictions still permit long head computations.

## Next question

Can a certified open implementation have a fixed stream with infinitely many letters from two specified classes? For the literal program, a useful first test is whether the repeated copies of **the same letter computation** in §5 can be reconciled with the ranks of all the alternating driver and selector calls. For general F even the letter computations can be permanently divergent. A proof of universal realization must also handle these cases and distinguish the two classes by β alone.
