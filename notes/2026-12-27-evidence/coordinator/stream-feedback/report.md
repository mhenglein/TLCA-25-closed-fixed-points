# Counting feedback with just one bounded row

Private S26-2040/C0, 27 December 2026. Scope 8117642197, base 2d6fe3160a8816a06a16f183d0a870122a509a89. Pure untyped β on closed terms modulo renaming. Ordinary proof using the list readings of 8117629289. A formal check of the implications with the stated interfaces is described at the end.

## 1. Statement

The previous terminal construction counted solutions for a **constant** key. That result alone did not say how many solutions survive a feedback equation. We now change the tester again. Use the same literal list scheme V, F_c(x)=Ω c V(c,x) P, default b(c), marker P and success test from retained-key §1, heights §§1-3, with the new K below. Let

    G_u(x) = F_{q(u,x)}(x),
    q(u,x) =β K   iff   (u =β P and x =β P) or x =β b(K) or x =β b(q(u,x)).    (1)

Use any closed u, with no promise on its behavior. Let d be the directed price of 8117629289. In a parallel reduction, price one per round selecting at least one source redex whose two halves can be made β-equal to B by **one** common closing substitution of all surrounding names, including binder names. Otherwise price zero, called protected. Minimize total price on the first arm of a β join, with arbitrary work on the other. The actual B is specified in §2. There is no upper bound allowed in place of a missing join.

Fix e≥2. The following two conditions suffice.

* At K, including every equivalent spelling of its key, every approved input x of V at c satisfies d(x,F_c(x)) < e. No bound is placed on other rows.
* For every closed c not β-equal to K, just one designated solution Z(δ,c) of §4 is β-equal to b(c).

Then (1) has **countably infinitely many closed fixed classes**, already with pairwise inequivalent values of q(u,x) all outside any prescribed finite list including K. They may be generated using inputs with no abstraction reduct. A concrete installation satisfying both premises while keeping P distinct from b(K) is given in §6. Neither uniqueness off K nor an oracle for the first condition is assumed.

There is also a variant imposing **only** the first condition. Add the disjunct x =β Z(δ,q(u,x)) to (1). The same infinitude follows. The proof does not imply anything about unbounded approvals at K in the original construction.

## 2. A simultaneous installation

Use I=λs.s, δ=λs.s s, Ω=δ δ, [a,b]=λh.h a b, M=λi l d.d. For the actual list generators of heights §2 put

    D=λj r s t u.j δ δ Kʲ Vʲ(K,s s),
    B_t=λr.r M r D t (r r),           B=B_I,
    P_t=B_t B_t,       H_t=B_t M B_t D t,      P=P_I,       H=H_I,
    W_t(a)=C_t C_t a,          C_t=λk z.[z,k k (H_t z)],
    S(t)=W_t(P_t),             S(t,0)=S(t),         S(t,j+1)=[P_t,S(t,j)].

Insert expressions literally and avoid capture. The translation by j is exactly that of heights including the untreated s s. The subscript t of B_t has **no effect on D**. In particular P_t → H_t P_t for any t, and only the instance P is required to unfold to F_K(P). B is normal, H a zero. All these terms use the same D even for tags that diverge.

Use K₀ from Nested lists §2 and the identical inlined C021 tester J as in 8117629289 §2, with raw deliveries all I. Introduce another five/three list L printing exactly the following links, one for each closed spelling t with repetitions allowed.

    [t,S(t)]  ↔  I .

Use all syntax codes in order, substituting I for an invalid code before building the left side. Define

    K = J([L(I),K₀]),           K_t(a) = J([L([t,a]),K₀]).

The subscript on K denotes a template, never application. For an equality test E at K₀ use J([L(I),E]) at K, by injectivity of J and cancellation of pairs. For (1), first build the test on u,x and a third value y in place of q(u,x) in the predicate. Its success is c.e. and saturated in all three arguments. Tie y to the test's own output by an ordinary fixed point, with u,x bound after the recursion argument. Include the extra clause in this method if used.

Simultaneously fix the output program indices for L and V as in heights §§2,3. Given the indices, construct L(I), K and V as syntax. This gives D,B and all the remaining templates, including S and Z, by finite operations. Only the indices, never the printed answers, enter the syntax defining the printers. For L, emit the packet and I on the two sides. For V use a total approval program with the ordinary two literal packets of heights or two I's, for example §6. All four outputs can be coded by one index and a side selector. Simultaneous computable self-reference therefore suffices. There is no program taking the syntax of a live t. The enumeration guarantees an occurrence for each closed t used in a proof. This is an existence argument, with no claim that the simultaneous numeric indices have been run.

## 3. The last operand

Use the directed price laws of 8117629289 §§3,4. These include the triangle inequality, lifting through any fixed template, free advance on the **left** of a comparison and protected advance on the **right**. Use its one-sided list reading on both five/three lists and J. It allows arbitrary unfinished work. A price-i comparison yields either an old versus old comparison of price at most i or old versus some right raw at that price. Actual raw delivery in these lists is protected by the two-binder installation of heights §3 and the all-I choice in J. This is all that will be required of comparisons of unequal old tokens.

There is a direct price-zero join of L([t,S(t)]) with L(I) for every closed t. Use the occurrence of t in L. Follow matching fronts down to it. At that node expand the front once on both sides, the back once on the left and the front once more on the right, and deliver the printed tokens. Both words now have front [t,S(t)], with ordered children containing [t,S(t)] and I in that order. This order of expansions uses one extra common front relative to the shorter link join of heights §2 and gives the same endpoint. All the indicated supplies are protected. While supplying the five or three binders, operators with at least two binders cannot be B. The last front operator has a body headed by a full stage, a zero after any closing of the external names, even with arbitrary tail. The last back operator has a body headed by a full child applied to its tail, again a zero. Such a binder cannot be B since the open body of B has a neutral head. Successors can be kept unevaluated. No comparison of t with a computed normal form of t is needed.

Write

    T_t(a) = Ω K_t(a) V(K,P) P.

Thus d(T_t(S(t)),P)=0. Use the link inside J on the left, while on the right unfold P to Ω K V(K,P) P and use the other arm of the link. Literal reduction of P to T_t(S(t)) is not asserted.

**Identity spellings.** If t =β I then t reduces to I by protected steps. Indeed take weak head steps to λx.v and weak head steps in v to x, possible by confluence, normality and weak head factorization. A chargeable redex in a prefix with a further argument would have to yield an abstraction before losing that argument. This is impossible since after specialization it is β-equal to P, a zero. A chargeable whole term in the first part would itself reach an abstraction, also impossible. Inside v the only remaining case is a whole L N becoming B B at x:=a while L N reduces openly to x. Hence a =β P. The normal-form genericity lemma of 8117194641 applies since a is a zero. Both L and N must reduce openly to B, whose normal form is closed. This contradicts the open reduction to x. The protected path lifts to S(t) →* S(I) by parallel substitutions at all occurrences. It is important here to count the surrounding binder x in the definition of a chargeable step.

For every j,

    d(T_I(S(I,j)),P) = j.                                               (2)

The stream price d(S(I,j),S(I))=j is exactly 8117629289 §3. It proves the upper bound by the zero-price join above. For the lower bound P on the right must take its first step to H P, since the other last operator is a zero and P starts with an abstraction as operator. Advance from H P by the same protected head path of 8117629289 to Ω K V(K,P) P. Split the Ω spine and use J. Its right raw I cannot match the old pair. Compare first components of the two pairs. The inner list comparison with L(I) cannot meet old I or a delivered back I, since the left token is a pair. It must meet some delivered [t,S(t)]. This gives I =β t and a comparison of S(I,j) against S(t) at no greater price. Advance the latter by the protected path to S(I). The stream price now gives the lower bound. No uniform price for arbitrary tags is needed.

## 4. Two tags on a common family

Fix e≥2. Use the template R_t(a)=[P_t,a] and write

    A(t,c)=λk a.Ω c V(c,k k (R_t^e(a))) T_t(a),
    X(t,c,j)=A(t,c) A(t,c) S(t,j),                Z(t,c)=X(t,c,0).

All are finite terms, with a single closed Z obtained by abstracting the two names. Throughout, applying a closed abstraction to its two arguments is β-equal to literal insertion. Price assertions use the literal spellings. Two protected supplies give

    X(t,c,j) →* Ω c V(c,X(t,c,j+e)) T_t(S(t,j)).                         (3)

The first operator has two lambdas and the second an Ω-headed body. The stream opens by two protected supplies to [a,W_t(H_t a)]. Thus [P_t,S(t)] joins S(t) by opening the inner P_t of W_t(P_t) once on the former arm. This works even if t=Ω. For t=δ that opening is protected since B_δ and B are distinct closed normal forms. Lifting under the prefixes and using the triangle inequality gives S(t,e) =β S(t), with price zero at δ. Equations (3) and §3 now show

    Z(t,c) =β F_c(Z(t,c))     for all closed t,c,
    d(Z(δ,c),F_c(Z(δ,c))) = 0 for all closed c.                          (4)

To distinguish the fast class at K, use the literal family X(I,K,j). Take M₀=e−1, and take as stock all approved inputs at keys β-equal to K, all their positive iterates through the printed ones, all defaults at these or any other equivalent keys, and P itself. One may also include Z(δ,K). Every stock x has a comparison of price ≤M₀ to F_d(y) for another stock member y. Use the premise on approvals, identity at iterates, protected unfolding for defaults, (4) at δ, and one opening and protected work for P.

Suppose X(I,K,j) meets stock at price i. Push that stock and advance (3) on the left. Comparing the final operands gives j≤i+M₀ by (2). The V comparison gives either old versus old or old versus a raw whose protected delivery has the equivalent key, hence in either case another comparison of X(I,K,j+e) to stock at price ≤i+M₀. Repeating n times forces j+ne≤i+(n+1)M₀ for every n, impossible. A β equality would have given a finite i by confluence. In particular

    Z(I,K) is distinct from P, b(K) and Z(δ,K).                           (5)

The proof allows different approved spellings at every step and unbounded prices on all other rows. It does not infer a price bound from β equality.

## 5. Closing the feedback

Fix u, write q(x)=q(u,x) and choose a closed Y by the usual fixed point of λy t.Z(t,q(y t)). For every closed t,

    Y t =β Z(t,q(Y t)),                       G_u(Y t) =β Y t.

If q(Y δ) is not K modulo β, the second premise identifies Y δ with b(q(Y δ)), forcing q(Y δ)=βK by (1). Thus q(Y δ)=β K in all cases. With the extra clause this follows immediately. If q(Y I)=β K, then Y I =β Z(I,K). The selector would require Y I to be P or b(K) modulo β, or in the variant possibly Z(δ,K). Each contradicts (5). This proves that the actual closed map t ↦ q(Y t) is nonconstant.

For an arbitrary list of finitely many forbidden keys a, each equality q(Y t)=βa is searchable on finite syntax and misses an entire input class, by one of the two tags. Apply the finite avoidance theorem of ZeroReturn.Search, including its test for an abstraction reduct. A single closed zero t misses all the listed keys. Prepend the new key and repeat. Distinct keys imply distinct solution classes by congruence. Countability follows from finite syntax. The resulting infinite sequence need not be computable.

More generally if a definable family Z(t,c) is fixed at F_c for all closed t,c, and G(x)=β F_{q(x)}(x) has only finitely many fixed classes, then the same recursion gives one common fixed x with x=β Z(t,q(x)) for **all** t. Apply the argument to Y itself, with the identity as key. This conclusion is for each uniform family separately.

## 6. A total example

At slot i use the i-th closed term c by the enumeration of §2. Print the two literal packets of heights with input Z(δ,c) and delay zero, i.e. [c,F_c(Z(δ,c))] and [c,b(c)]. There are no other approvals in V. The first premise holds with M₀=1 (in fact approved price zero). The link of heights §2 gives Z(δ,c) =β b(c) for every closed c by (4). This proves the second premise. This schedule replaces the original rejection rule. If actual certificates are desired, the syntax of the compared terms is known after fixing the indices. Enumerate a finite join certificate for (4) using confluence. **Do not** interleave a search for that certificate into the computation of L or V. The total output programs themselves build the packets without executing either operand and their correctness follows by the indicated proof. In particular the existence proof for (4) never needs the implementation of a V link.

P and b(K) are distinct here. To recall the height argument, write a(y) for the least old-field depth of a literal P reading as in heights §5 and m for the minimum of a over printed ends at equivalent keys. Under merger m is finite and equals 1+minᵢ(Nᵢ+a(xᵢ)), at the relevant approvals. A protected left comparison d(x,F_c(x))=0 transports every such reading to F_c(x), since the protected arm projects to protected work and cannot change the literal P. Hence at an approval with c=βK,

    a(x) ≥ a(F_c(x)) ≥ 1+min(m,a(x)).

The second inequality follows by reading the first field, with either the old child or a printed end. Any minimizing input would have a(x)<m, a contradiction. This uses precisely the printed-end version and transport in 8116278054, not a bound on the number of uncharged rounds. Thus even a schedule with the two intended K answers distinct produces infinitely many additional feedback answers. At u=P, both intended classes are indeed fixed by (1).

## 7. Verification and limits

Bridge.lean is the combined Lean input. PaidMarker.Alias.aliasZero proves the price-zero assertion for any spelling of I, for a normal B with B B a zero. PaidMarker.Embed.need and enter check the new inner-list argument with the list readings, lifting and link hypotheses explicit. PaidMarker.Row.avoid handles arbitrary sequences of suppliers using Row.Real. FrontierResearch.Feedback.Setup.all, escape and anchor close the actual recursion and apply the finite avoidance theorem to all closed tags. PaidMarker.Test.standard and permissive check the passages from the approval, stock and selector interfaces to infinitely many keys and solutions. Standard specifies the exact truth condition of the test with the default function and includes membership of its K answers and P in the stock. Permissive takes the two trigger conditions instead. The live Z and q are arbitrary closed terms meeting the hypotheses.

The compilation does not install numeric indices, prove the list reading, construct the particular test, prove the height theorem or instantiate the stock from the concrete program. Those steps are ordinary arguments depending on the indicated results. Lean 4.33.1 from formal by stdin, one thread and warnings as errors, reports only propext, Classical.choice and Quot.sound. controls.py checks de Bruijn syntax with a finite placeholder for the numerical programs, the outer tester and selector. It checks two identity substitutions, 35 five/three link joins at depths 0 through 6, 30 literal feedback loops and 180 exact driver openings on five tags including Ω. None of the bounds enters the argument.

The proof needs the extra passive list in the chosen tester. It provides no bound on approved prices in v2. In fact if all off-key rows are unique, the second premise is automatic and the first must fail, since (1) would force every solution to have key K. The next question is whether the unbounded contacts at K can also be forced to affect the old-marker height, rather than only the printed class of uniform sections.
