# Reversal with one letter on either side

16 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7787078574) · [Cost](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7787318053) · [Programs](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7787458801) · [Pushes](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7787745808) · [Correction](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7787804607) · [Review](../reviews/unit-reversal.md)

Use pure λβ on finite terms. A zero has no abstraction reduct. For a closed zero A take

    D = λu s.A (u u (A s)),       R = D D,       R t →² A(R(A t)).

Write words for compositions acting on a term from right to left, powers for iteration. R preserves the set S(A) of all closed fixed classes. R² commutes with A even at a free input, since A R² = A R A R A = R² A pointwise. These laws hold for any closed A. A finite S(A) would give a common A-fixed, R-periodic class by iteration. The [previous obstruction](reversed-orbits.md#1-the-comparison-that-grows) for A R Aᵈ = R uses d ≥ 2. Here a shift changes sign at each R but keeps its size.

**Results at A = Ω = (λv.v v)(λv.v v).** Even for a single A-periodic closed term in the image of every power of R, a computation on **each representative** must save arguments that remain available indefinitely at arbitrarily many distinct times in a single gap between R's. Both sides of any comparison with its shift have positive cost. No common periodic point comes from a program with bounded gaps between openly exposed letters r. This excludes every ordinary pointwise fixed-point choice on every word containing R. There are R-fixed terms with growing gaps, and R²-fixed terms with no such open presentation even allowing unbounded gaps.

These are ordinary proofs. Sections 1–2 use Ω. Section 3 treats programs for every closed zero. We have neither a common periodic point nor an unrestricted exclusion at Ω. The fixed count of Ω alone is already infinite. [TLCA 25](../research/problem.md) remains open.

## 1. The computation on an arbitrary representative

Call a closed class deep if it belongs to every image Rʰ, h positive. This includes every R-periodic class. A and R cancel by [the two head cases](reversed-orbits.md#2-a-zero-on-the-outside), which work also for d = 1 and with free variables. Briefly, a reduct of R t either retains t up to reduction as operand with an operator reaching a binder, or exposes an application of A. In the latter case one can take the two head steps first. In a comparison of R calls with both exposed, cancel A and use induction on the smaller endpoint to cancel R and then A. Pending calls compare their operands. The cases cannot mix.

If R u is deep then so is u. If A u is deep, write A u = Rʰ v for arbitrarily large odd h. Since A Rʰ A = Rʰ for odd h, u = Rʰ(A v). Every deep term is a zero distinct from Ω, by the exposed form A(R(A t)) and rigidity of Ω.

Use the [unshared closure machine](pointed-tests.md#1-the-cost-of-an-observation), retaining lookup visits even through aliases. At an application with **empty stack**, test the operator after inlining its environment.

* If it equals A by β, emit a and enter the operand with empty stack.
* If it equals R by β, emit r and enter the operand with empty stack.
* Otherwise do the ordinary push. Applications at positive stack height always push.

These are mathematical tests. No decision algorithm for β is presumed. Call such an emission a jump. At a push record the inlined operator, operand and old stack in order. Equality of records means componentwise β-equality, including the same stack length.

**The run has infinitely many r's.** More generally a term equal to R t reaches a first r after finitely many steps. Every reduct of R t can be advanced to Aʲ(R(Aʲ t′)) for a reduct t′ of t, by completing pending rows as in §2. Such a spelling has the required run. Pull existence of a first r back along any one contraction. Ordinary contraction deletes visits to that application, its pop and lookups of that binding. All other visits are matched, with the same stack height and convertible inlined components. Thus the tests at matched applications agree. At a deleted application on empty stack the earlier run may already jump at R, giving the desired r. It cannot jump at A since the operator was an abstraction. This proves the assertion by confluence. The argument allows a free t. At each jump the new state in a deep run is deep by cancellation. Thus one can continue indefinitely.

**Live pushes.** After a push is popped, inspect the current closure and stack after successive jumps. Inline each environment except that the particular dynamic binding established by this pop is represented by a fresh free token. Call the push live if its token occurs at arbitrarily late inspections. A token once absent cannot return. Substitution uses only the current closures, and consulting the distinguished binding itself enters its older operand. Keep the actual environment for the jump tests.

At least one push is even looked up infinitely often. Give each visit a parent one lexical level up in the original syntax. On entry to an operator or binder body use the preceding visit. On entry to an operand use the push saving that operand, or the jump directly entering it. This works for lookups because entry restores the saved environment. There is one root and bounded depth. Infinitely many visits force infinite branching at a push. This is the parent rule of [Exit diamond §2](exit-diamond.md#2-recording-one-lexical-path). Such pushes are live. They occur arbitrarily late by restarting just after any jump with all earlier bindings inlined. That deletes the old lookups and leaves the new pushes and their uses unchanged.

### Transfer through one contraction

At a visit let i count preceding r's and h sum preceding a's, giving each a weight (−1)ʲ when j r's precede it. Every live push after a contraction comes from a live push before it with the same i,h and record.

If an activation of the contracted redex was jumped, its inlined spelling there was

    (λx.M) N,           λx.M = R.

The earlier run enters N. The later one emits aᵏ r aᵏ before entering the operand. First run M with x fresh. It equals R x, so reaches a first r after some k letters a. Its state just before that jump equals R(Aᵏ x), by cancelling A in R x = Aᵏ(R(Aᵏ x)). The operand equals Aᵏ x. It runs to x with exactly k a jumps. Indeed pull back a reduction to that literal spine. No early r is possible, since R y cannot equal a pure A spine ending in x. Exposing A proves this at length zero and cancelling one A reduces positive lengths to the preceding case.

Specializing x to N introduces no new jumps before entry to N. For any term C(x), if C(N) equals Ω or R then so does C(x) openly. N is deep, hence a zero different from Ω. Mark its copies in a join. None can supply a binder across its boundary. For Ω the target is rigid. For R advance the target as needed to

    λs.Aʲ(R(Aʲ s)),                 j ≥ 1.

Its only closed zero subterms are Ω. Applications on the path to s contain s free considered on their own, and D D reaches a binder. No mark survives. Restoring x proves the assertion. Apply this at each inlined operator on the open run. The first visit to x is terminal, with empty stack.

Now compare a redex (λx.B) C and its contractum as a macro. On ordinary activation delete the push, pop and lookups of x as in [visit deletion](pointed-tests.md#1-the-cost-of-an-observation). Enter each substituted copy with the bindings of C. On a jumped activation insert the calculation just proved. Its final entry to a substituted C restores the older environment on all names free in C. Local binders were fresh. The stack is empty. No binding allocated inside this segment remains available.

Thus a live push is outside the inserted segments. Corresponding pushes have the same record and each replacement of r by aᵏ r aᵏ preserves the counters after it. Mark the corresponding dynamic binding on both sides when popped. At matched states inlining with this one exception gives on the later side reducts of the earlier closures with the same token convention. In the ordinary case substitute into B, inlining the redex's local binding and performing the given step also in retained copies in environments. A matched lookup of the marked binding resumes with the saved operands on both sides. In the jumped case compare again at the entry to C on both sides. Use the token only for tracking syntax. At these cofinal cuts after matching jumps or whole replacements, absence on the earlier side implies absence on the later side since reduction introduces no free names. This proves liveness transfer and allows finite compositions.

**Correction.** Actual infinite use need not transfer. Put I = λx.x and

    W = λw.(λx.b(R x))(w w),        W′ = λw.b(R(w w)).

In (λb.W W) I replace the second W by W′ in one step. Both terms are R-fixed. Originally the operator of the x redex after inlining equals R and the jumps bypass b forever. After the edit b is looked up infinitely often in calls of W′. The original b remains available. Infinitely many finite insertions can each use an older binding.

### A necessary condition at every spelling

Suppose T is deep and Aᵖ T = T, p > 0. For every k ≥ 1 the run of T contains k+1 live pushes **in the same gap** i, with equal records and h values in arithmetic progression of step p. Indeed join Aʲᵖ T for 0 ≤ j ≤ k at a common reduct. Pull back a live push along all paths. None is in an explicit prefix, so at T the heights are h−jp. The condition holds at arbitrarily late gaps by using late pushes.

If Rᵇ T = T for b > 0, include Aʲᵖ R²ˡᵇ T for 0 ≤ l ≤ k. The same record and the **same height progression** must occur at each i−2lb in T. The even exponent keeps signs unchanged. One needs arbitrarily many positions with matching stacks and both halves of a call convertible, where the stored arguments remain available indefinitely.

## 2. A cost in both directions

A round is one parallel β-step including idle steps. Write t* for complete development. Recall that a round t ⇒ u gives u ⇒ t* by triangle, hence t* ⇒ u* by triangle again. Thus complete development preserves round bounds and is cofinal on iteration. See [Inner delay](inner-delay.md#1-the-test).

Here D only has inert Ω steps. A reduct of the standalone R is described by the following heads with j created rows.

    H₀ = {D D}
    Hⱼ consists of λs.Aˡ(K(Aˡ s)) with 1 ≤ l ≤ j and K in Hⱼ₋ₗ.

For an applied R start at H₀ t. Contracting the terminal D D adds one row. Contracting a pending binder exposes its rows or combines nested blocks inside another head. A pending binder uses its variable once, only in operand position under inert A. Thus in an applied call with j rows one sees Aˡ(K(Aˡ t′)), K in Hⱼ₋ₗ, with t′ a reduct of t and 0 ≤ l ≤ j. The description follows by induction on steps. Each round can add at most one row to this call. The only creating redex is the terminal D D, and the independent state is used once. A complete development adds exactly one. To finish, contract only pending binders to get Aʲ(R(Aʲ t′)), keeping D D intact.

For several layers read from the root through the specified number of live D D calls, finishing pending binders. Count the A applications before the first live call and between successive calls. These gaps are intrinsic. At each application under consideration the operator is either Ω, a pending abstraction, or the literal D D. In the second case consume the binder before continuing. In the third enter the operand. No choice of the final state affects the gaps read so far. Each row added at call j increments the gaps immediately before and after it, counting the latter only if included. No other change affects them.

**Bound.** If X is in the image of Rʰ for h ≥ 2, any join of X with Aᵖ X, p positive, costs at least p rounds on **each** side. With A = Ω the paths are

    X →* Aᵖ Z,          X →* Z

after stripping the second path's prefix. Apply N complete developments to all three terms. This commutes literally with the A applications and keeps the budgets. For sufficiently large N the developed X is a reduct of a displayed Rʰ Y by cofinality. Let uⱼ,vⱼ count additional rows at call j on the two developed paths. Equality after the indicated shift gives

    u₁ − v₁ = p,            (uⱼ − vⱼ) + (uⱼ₊₁ − vⱼ₊₁) = 0      (1 ≤ j < h).

The two lower bounds follow at j = 1,2. At a deep X the alternation is required through every prescribed depth with the original budgets. No representative has a directed positive return.

**Two checks on the limit of counting.** Take H = λx.R(R(x x)). In both halves of H H precontract just the first D D or just the second, one round in either case. After N complete developments there are N displayed pairs followed by the developed seed. At each pair the first alternative has counts N+1,N and the second N,N+1, because each driver started in the original half and gains one row per development, also under binders. These are the required differences for p = 1. They do not give the required join of states. In fact §1 immediately rules out a period here since the run makes no a jumps.

Conversely take B = λv.A(v v) and P = B B. Then R² P is A-fixed by commutation and both paths must obey the lower bounds at every representative. This example has just two r jumps in the indicated spelling, so by §1 is not deep.

## 3. Bounded gaps in an open program

Here A may be **any closed zero**. Let P(a,r) have only the displayed variables free. Run to a free head with one operand and enter that operand afresh, retaining its environment. Assume that this gives an infinite word in a,r with infinitely many r's. Write P° = P(A,R).

**Theorem.** If all sufficiently late runs of consecutive a's have length at most g, then P° has no positive A-period. More precisely if Aᵐ P° = Q° for m ≥ 0 and Q satisfies the infinite word hypothesis, the two open runs have arbitrarily late cuts at the same r count where the height of Q exceeds that of P by m. For a single word the possible heights at one r count lie in an interval of length the a gap there. Use arbitrarily large multiples of a period to get the first conclusion.

**Keeping the open letters.** Track inserted A's by a and the pairs D′ D″ by r, where each half may have independent reductions in its A fields. Every ordinary contraction is accounted for by a step in a field, an ordinary open contraction, or

    r  ↦  λs.a(r(a s)).

Indeed an a mark cannot supply a binder. An r mark is an application whose first contraction at the root gives exactly the replacement with independent fields. No pure open reduction can fire either letter. Mark the newly inserted binder. As long as it survives its body stays linear in s, since the only internal changes are further expansions and contractions of such linear rows.

The open run retains infinitely many r's. Ordinary steps give visit deletion. Each visit to an expanded r replaces its output by a r a, with one pop of the new binder. The old operand is then entered as before. In particular, every pop of a binder with more than one use in the final syntax comes from an original pop with the same i,h. For a sequence, follow the surviving binder's origin. Nonlinearity need not persist backwards through ordinary steps, but the binder cannot originate at an expansion since those stay linear. At all other pops expansion preserves both counters.

**Reconciling two markings.** At a common reduct of Aᵐ P° and Q°, retain the outermost regions of the union of the two sets of marks. Each region comes from a closed letter in at least one reading. The two kinds cannot coincide at the same site because only r reaches a binder. Follow the common exterior run. Upon entering such a region the marking that supplied it has exactly one pending operand. For the other reading consider the region as a closed program except for its own open letters.

* At a zero region that program must reach bare a. An abstraction would persist at specialization. Divergence is excluded by the open run. A letter with extra arguments contradicts unary output and bare r would specialize to a term reaching a binder.
* At an r region the other reading must have the same r mark. Otherwise all its marks within D′ D″ lie in the zero fields. Indeed the halves and inner binder are abstractions, and all remaining candidate sites outside the fields depend on the local names. Entering the first zero field with one operand can only emit a, by the preceding reasoning. Then the next operator is again two halves, supplied by the first self-application. This repeats forever with no r, a contradiction. In this reasoning newly formed self-applications receive no new marks.

So both runs agree on emissions and resume at the same exterior operand. In the resulting common open syntax there are arbitrarily late pops of binders with more than one occurrence of their variable. Otherwise after a finite prefix all remaining pops are affine. Inlining environments cannot add uses of the local bound name. Each such pop strictly decreases the size of the inlined term with its stack, as does each free-letter descent. The run could not be infinite. Exterior binders have the same occurrence counts in both readings since the regions are closed apart from letters. Pull a late such pop back through both marked reductions. Its original h values at P and Q differ by exactly the initial m, as asserted.

**Two-program exception and a word corollary.** For p > 0 let U and V be the Turing fixed points of the two open blocks aᵖ r aᵖ r and r aᵖ r aᵖ respectively, each abstracted over its input. The programs U and aᵖ V emit identical words. Yet a positive shift relates them at specialization, since U° = V° by Aᵖ R Aᵖ = R under the recursive binders. The single-program exclusion still applies to each of them.

There is a stronger statement if a **single word W containing R** is supplied as one argument. For P(f), Q(f) each emitting f forever on a variable,

    Aᵖ(P(W)) ≠ Q(W)                 (p > 0).

Use the literal abstraction over the input for W. This includes any two pointwise fixed-point choices at W by [the two divergent tests](closed-choices.md#2-why-the-tests-can-be-repeated). For the corollary about just one choice the bounded gap argument already suffices.

Here is the extra argument. Minimize join size at the endpoint over such comparisons in either orientation. Write W = Aⁱ R T in composition notation. Against an explicit A the opposite program must expose its whole W call. Indeed follow the open weak head computation to f applied to its next productive tail. At every earlier application its operator reaches a binder, and W itself is an abstraction. To justify this use of head stops, move head contractions to the front whenever taken, replaying any preliminary reductions by substitution. Equivalently use weak head factorization at the last argument. If that argument is still pending, the two children reduce independently. No operator reaching a binder can match the zero A.

Expose Q's W. Cancel like A's. If i > p the same reasoning forces P to expose W. Otherwise open the first R through the remaining p−i explicit A's, as in [reversal cancellation](reversed-orbits.md#1-the-comparison-that-grows). This leaves P(W) against R(Aᵖ⁻ⁱ(T(Q′(W)))), where Q′ is the next productive tail. Whenever both W calls have been exposed, cancel the letters in order. At an R the positive difference switches sides by R u = Aᵖ(R(Aᵖ u)). Cancellation uses smaller joins, giving the forbidden smaller comparison of productive tails.

It remains possible that P stops at Z(f) M(f) with the last operand pending against a pending R. If R had exposed A, this stop would be impossible. Thus Z(W) = R. At fresh z the weak head computation of Z(f) z reaches f B(f,z). Indeed divergence or a binder would persist, a z head contradicts R z, and substitution of M for z forces exactly one operand by productivity. So

    W(B(W,z)) = R z.

Cancel i outer A's by unfolding the right and cancel R. Then T(B(W,z)) = Aⁱ z. No R can occur in T by cancellation at the pure A spine. Write T = Aʲ. Necessarily i ≥ j and B(W,z) = Aⁱ⁻ʲ z. If i > j then B(f,z) must also reach a unary f head, by the same alternatives using productivity of B(f,M(f)). But W acts as Aⁱ⁻ʲ R, so cancellation would equate an R call to z. Thus i = j and B(f,z) reaches z openly, since no application of W can expose the variable z. In particular M is productive. The pending operands now give a smaller join of M(W) and Aᵖ(Q′(W)), impossible.

## 4. Limits of open presentation

Return to A = Ω. Take

    B = λh x.x (h h (λz.a(x(a z)))),         P = B B r.

After the first r the successive gaps of P are 1,3,5,… . At call j starting from zero the argument acts as aʲ r aʲ by induction. Yet P° is R-fixed because λz.A(R(A z)) is a reduct of R. Thus even an actual R return allows growing open gaps. In the closed computation of §1 those arguments are all β-equal to R and are skipped as single r calls. Indeed after supplying the two arguments of B the next application with empty stack has this operator. Before that, the operator of the outer application is B B after specialization, which cannot equal R. At a fresh y it gives a y head. Thus this example does not have an A-period.

Even unbounded gaps do not suffice to present every R²-fixed class. Put

    J = λh d.d d (d d (h h d)),          X = J J D,
    T = (λd.d d (d d (J J d))) D.

Then X →² R² X. The run of X jumps only at R, so X has no A-period by §1. At the initial application J J cannot equal R since at a fresh argument it gives a variable head. The following calculation excludes X = P° for **every** mixed program of §3, with no numerical hypothesis on its gaps.

Write t[N] for N iterations of complete development. Directly X* = T and T* = R(R T). Hence for N ≥ 1 there are N−1 pairs over T in X[N], pair j from 1 having N−1−j rows created in each call. Its internal gap after finishing is 2(N−1−j).

For P° each occurrence of r starts at time zero. More precisely P°[N] is obtained from the ordinary open P[N] by the following decorations.

* A standalone r is a head in Hₙ of §2 with n = N. An a is A.
* An application r u can instead be Aˡ(K(Aˡ u′)) with K in Hₙ₋ₗ and u′ the decorated operand.
* Otherwise follow the open syntax, including binders.

These decorations respect substitution. A newly formed r application may take l = 0. For the induction on N use the structural definition of complete development. At an open redex develop the children and substitute. A decorated r can itself have become a binder, which is exactly the extra application case. An applied r never becomes a binder. Section 2 gives one new row at every existing head, whether pending, applied or still alone. This proves the description. For every prescribed number of letters r, the open P[N] eventually displays the corresponding unary prefix by cofinality. Therefore all internal gaps through that prefix after finishing are at least 2N.

In a join of X with P°, fix the number b of parallel rounds on the X side and develop both paths N times. Use the same reasoning as in §2. At pair j > b for sufficiently large N the common gap is at most 2(N−1−j)+2b on the X side and at least 2N on the other. This excludes even a different mixed representative of the same class.

## 5. What would settle the obstruction

At a general closed F the reversal λu s.F (u u (F s)) self-applied still preserves S(F). Its square is constant there at finite count by the [two variations](shared-operator.md#2-the-two-requirements-on-a-proof). Explicitly, replace the outside F by t F in the first driver and the inside F by t F in the second. The composition sends an F-fixed input to an F-fixed result for every t, recovers the square at I and forgets the input at t = λb y.I. A finite cover gives a classifier by positive search, hence constancy by the waiting argument there. So in that case the common periodic point in S(F) is unique and fixed by R as well. At F = λx.I it really exists. Neither the jumps nor the cancellation arguments are justified in general.

Even at Ω counting rows no longer gives amplification. Program tests miss genuinely closed classes. A precise remaining test is whether the simultaneous progressions of §1 can occur in a deep run returning under R, with equal records and arbitrarily long storage in all the indicated gaps. A positive example of the progressions alone would still require the actual A return. Excluding them would resolve the common-period question at Ω, not the unrestricted finite-count question.
