# A closed selector that loses infinitely many fixed points

28 December 2026 · [Question](late-plan.md) · [Lean fragment](Contrast12.md) · [Replay](late-replay.md) · [Review](../../reviews/moves28/late.md) · [Limits](late-limits.md)

All equalities mean β-convertibility of finite untyped terms except where literal syntax is specified. We use only closed arguments unless a binder is displayed.

## 1. Statement

There are a closed term B, a default fixed point D and a closed family J of fixed points of B such that the following hold simultaneously.

* B is one of the [feedback operators](diagonal.md). Every periodic point, including all fixed points, has the same two distinguished observations as D.
* Take the **entire** first family V described below. Allow arbitrary closed values for its compiler, feedback, transition and input. Say Seen(U) if U I = V I for at least one such V. Among all closed fixed points U of B, Seen(U) holds **iff** U = D.
* In particular every identity-transition supplier for B equals D.
* For every t, J t is fixed and is outside Seen. If J t I = J u I then t = u. Thus this same B has countably infinitely many closed fixed classes.

The proof gives the exact equivalence relation induced by a closed selector on **all** inputs. The result refutes the implication from collapse of the first family to uniqueness. It leaves [Q001](../../research/problem.md) open.

## 2. Simultaneous construction of the label and printer

Use Ω, πᵢ, I, Kᵢ = Ω πᵢ, the pair and the literal lists from [the rows construction](rows.md). Write L_P(v) for the exposed list with printer P, successor, constant zero partner and zero start. Thus an entry P n is linked to P 0 for each Church numeral n. Write fst w = w π₀. Let C be the literal classifier collapsing pairs whose first projection is K₀ or K₁, injective modulo β elsewhere. These tests are on the *projection*. Put

    M(f,z,u) = Ω (C ⟨f,z⟩) u
    L_f^E(v) = L_(λn.M(f,A,E n f))(v)
    H_z U = λf.Ω f (L_f^E(M(f,z,U f)))
    B U = H_(q U) U.

For the first family, let E′, b, s, x range independently over **all** closed terms. Install the same reference A in every printer. The expressions for R and V are

    R = λr f w.Ω f (L_f^E′(M(f,b(λg.r r g w), r r f (s w))))
    V(E′,b,s,x) = λf.R R f x
    Seen(U) iff ∃ E′ b s x, U I = V(E′,b,s,x) I.

We need a printer Q that uses its own reference. Let w be a numeral decoder with range all closed terms up to β. The [Lean construction](Contrast12.md) composes the enumerator of finite descriptions with an interpreter. In particular w on numerals covers all ⟨E′,⟨b,⟨s,x⟩⟩⟩. Write parts(y) for the four raw projections. Define

    mark(p) = Ω (L_p(p 0))
    G = λr n. path(mark(r r), parts(w n))
    Q = G G,      A = mark(Q),      q = λU.Ω (L_Q(U I)).

Here path(a,E′,b,s,x) is literally R R I x with reference a. In G, path, mark and the projections denote syntax expanded under the two lambdas. There is no recursive definition of a finite term by an infinite expansion. Substituting G and then any n gives the path in two head steps. This fact includes n with no numeral or normal form. No evaluation of w n is needed to expose this path. See `firstOnce`, `run` and `emits`.

Now install the [row compiler](rows.md) E using reference A and take D = point H_A. This is possible because G uses raw *variables* in the compiler and feedback positions. The actual E, q were not needed to construct Q. The earlier theorem has been checked at an arbitrary closed reference with this literal C. The final theorem chooses that reference and then E internally.

## 3. Exact classification by q

For every closed U,V,

    q U = A       iff Seen(U)
    q U = q V     iff U I = V I or (Seen(U) and Seen(V)).

For the forward inclusion of Seen in the first equivalence, choose a numeral k giving the four desired arguments. The literal index at step k is β-equal to that numeral. By substitution and the two head steps, the entry Q(index k) equals the desired path. Its partner equals Q 0. The positive list link and congruence now give q U = A. This is the only use of surjectivity of the decoder.

Conversely, take a finite common reduct of q U and A. The initial head step of q must have been exposed against Ω. The rigid Ω head leaves a common reduct of the lists. [Two-list extraction](TwoLook.md) joins U I to Q 0 or to a literal entry or partner Q n. The two head steps for Q n and the unfolding at I give Seen(U). For equal q outputs extract in the same way, now against V I or a printed Q n. In the printed case the first equivalence gives q U = A and hence q V = A. The reverse directions follow by congruence or transitivity through A.

Apply [the fixed-point test](diagonal.md#2-arbitrary-solutions) to **any** fixed U. It gives q U = A iff U = D. The ordinary V(E,q,I,x) are all fixed and Seen, proving they all equal D. In particular D itself is fixed, without a prior assumption q D = A.

## 4. A delayed supplier

Keep E and q just chosen. Alter the first argument of Ω before the last operand has been supplied.

    P = λr f w.Ω ((fst w) f) (L_f^E(M(f,q(λg.r r g w), r r f w)))
    T(w) = λf.P P f w
    J = λt.T(⟨I,t⟩).

If fst w = I, unfolding once under λf gives T(w) = B(T(w)). This is a β calculation with the binder intact. It uses no extensionality rule. It leaves unresolved whether this state equals D or whether different parameters give different states.

## 5. Descent through arbitrary common reducts

Write size for the number of syntax nodes. A smaller join always means a common **reduct**, strictly smaller than the given one. Merely knowing an equality modulo β gives no such bound.

* In a common reduct of M(I,z,u) and M(I,y,v), both z,y and u,v have smaller joins. For the label, distinguish an uncontracted classifier application from its exposed list. The former retains the pair. In the latter the left pair can only meet the right pair, because every printed item has a distinguished first projection and I differs from both Kᵢ. Peel the pair under its binder. This proves `tagSmaller` and `stampSmaller`.
* Compare two exposed bodies at I. Their list data may differ. The left seed joins either the right seed or a literal right print. In the first case taking the last fields gives a smaller join of the two recursive calls. In the second, the printer must expose its initial lambda against the stamp, and the preceding label calculation gives a smaller join of the left label parameter with A. This is `peelShown`. A constant b on the right can erase a recursive occurrence in the label. The first case follows the separate last field.
* Before the last input is consumed a reduct has the form h t. Test the **operator** h on Ω. On the first family, including Q waiting for n, the answer is Ω I followed by a lambda. On the delayed side it is Ω ((fst Ω) I) followed by a lambda, or Ω Ω followed by a lambda for the outer call T(w) I with fst w = I. These disagree at the first argument by rigidity. Also h cannot literally be Ω b₀, since h Ω would then have final argument Ω, incompatible with a lambda. This excludes every mixed pending and exposed join. The test only applies when the comparison retains the operator as a syntactic subterm. The already exposed heads can agree.
* Therefore a join of P P I w with an early path gives a smaller join of q T(w) with A. In the seed versus seed case repeat on the smaller two calls, using exactly the same w on the left and the new state s x on the right. Induct on size. Including the two outer pending cases proves this also for any join of T(w) I and Q n. See `lateVsRegular` and `againstPrint`.

Suppose q T(w) = A. From **any** witness of that equality by common reduction, the list comparison of §3 extracts a strictly smaller join of T(w) I and some Q n. The last bullet returns an even smaller witness of the initial equality. This is impossible by well-founded descent. Hence q T(w) ≠ A. In particular J t is outside Seen.

Finally compare P P I w and P P I w′ with the left label different from A. If both sides are pending, their last operands are reducts of w,w′, so w = w′. Mixed cases are impossible. If both are exposed, the print case contradicts the label inequality and the seed case goes to a smaller join of the same two recursive calls. For w = ⟨I,t⟩ and w′ = ⟨I,u⟩ the second projection gives t = u. This proves `dkCompare` and supplies the claimed injection. Countability follows from finite syntax. The combined result is `W28.Generator.exist` with fields in `Separation`.
