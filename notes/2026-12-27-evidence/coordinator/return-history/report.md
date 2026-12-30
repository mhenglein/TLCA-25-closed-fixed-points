# Which positions can return?

C0. 27 December 2026 on 2d6fe3160a8816a06a16f183d0a870122a509a89, #150 comment 8119391582, after the two-key lemma 8119472859. Ordinary argument on pure β modulo renaming with the conditional Lean checks specified below. All the input words and all fixed points here are finite and closed.

## 1. Statement

Use the single list of heights §§2–4 as in 8119472859. Thus V(c,x)=List([c,x]), [c,x]=λh.h c x, F_c(x)=Ω c V(c,x) P with P=B B the literal terminal, Ω=δδ, δ=λx.x x, b(d)=R_d R_d and R_d=λz.F_d(z z). For ordinary trials i at key dᵢ with input xᵢ let Nᵢ be the number of extra copies before printing. The approvals prove xᵢ =β F_{dᵢ}(xᵢ) and expose the literal ends

    [dᵢ,F_{dᵢ}^(Nᵢ+1)(xᵢ)]              [dᵢ,b(dᵢ)].

Let M be a computable nondecreasing function such that every approval at i uses at most M(Nᵢ) parallel rounds on the input arm. This includes arbitrary unbounded finite proofs at Nᵢ=i, by taking the largest length for the first n+1 scripts as M(n). Also assume that the approved keys include an unbounded subsequence of the normal Dⱼ from 8119472859 up to β. The ordinary negative test supplies all but at most one by the literal defaults.

* At **any closed c** there is an effective sequence Z₀,Z₁,… with F_c(Zₙ₊₁) =β Zₙ. These terms are pairwise inequivalent, and none is periodic under F_c, even up to change of spelling. More strongly they avoid every family of closed names having incoming F_c comparisons of uniformly bounded left price inside the family.
* One may instead construct the list with **one extra link**, at c=K the special key. Put [K,Z₀] on the front and [K,Z₁] on the back of a reserved first address and start the ordinary trials one later. Now Z₀ is fixed. The terms Zₙ with n≥1 still avoid all the indicated families, are nonperiodic, and are distinct from each other and Z₀. This concerns the newly built terms, which use that new list throughout. The ordinary negative test at the other addresses is retained.

Without the link even a history extending indefinitely to the left of the action need not add a single fixed point. With it, this construction has not distinguished the forced fixed class from b(K) or from P. Compare history-link §5 for other operators already having arbitrary histories at a single fixed point. Here the assertion is about the specific list with the same unbounded ordinary approvals, and it includes an obstruction to reuse in bounded-price histories.

## 2. The price and its supply

Use d(X,Y) of 8117629289. Count rounds on the first path of a join which contract some redex whose two halves can be made B up to β by **one** common closing substitution including any outer bound names. Count work arbitrarily far under binders. Other steps are called protected. Use the rectangle rules including the triangle inequality, arbitrary advance on the left and protected advance on the right, and the 5/3 extraction of 8117629289 with the exact-endpoint factor of 8116790629. In particular with d(List(a),List(b))≤h, the input a compares at left price ≤h with b or with an original raw item on the right. Delivery in heights §3 is protected. All comparisons are of actual terms, not just of classes. Opening an ordinary default to F_d(b(d)) is protected.

Choose a computable strictly increasing f with

    f(n) ≥ (n+1)(M(n)+n+1)

and a witnessed approval at key convertible to D_{f(n)}. Search dovetailed among larger indices and finite reductions to those normal forms. For ordinary v2 the test on each script is finite on the literal proof, even for syntax containing the test. The negative threshold cannot reject the default at a key not equal to K. At each step of the search also save the actual accepted script and address.

Take the corresponding edited copy T_{f(n)} of P from 8119472859. To recall the operation, expose an ordinary packet [d,F_d(y)] in the list of F_K(P) from P. Replace only the outer key and the Ω key in that packet by the two normalizable spellings Aⱼ,Cⱼ with the same normal form Dⱼ. Define Sₙ to be that whole edited term T_{f(n)}. We have

    Sₙ =β P,     d(Sₙ,P) ≥ (n+1)(M(n)+n+1),
                 d(Sₙ,Sₗ) ≥ (n+1)(M(n)+n+1) if l<n.                  (1)

The only new partner to check in the proof of that result is a special end [K,Z₀] or [K,Z₁]. Each Zᵢ exposes Ω K as its first two pieces by two protected supplies below. Thus here too a comparison of the edited packet forces both of its key spellings against one literal right key K at the original left price. No computation of its terminal is needed for this fact.

## 3. Literal installation

Use t₀, S(t) of heights §3 as the index and its normal successor program. To avoid a name collision write s(t) for this successor, and uₙ=sⁿ(t₀) without intervening normalization. Use another copy of the protected syntax delivery Dec(t) at such indices to compute Sₙ. Write

    A = λk t.Ω c V(c,k k (s(t))) Dec(t),              Zₙ = A A uₙ.

The right side is a single literal term. Supplying A costs zero since A starts with two binders and B has normal body with neutral head. The next supply is also protected since its operator has body with Ω head, hence cannot convert to B. By protected delivery of the terminal, leaving the old input untouched,

    Zₙ →* Ω c V(c,Zₙ₊₁) Sₙ                                          (2)

at price zero. This proves the claimed predecessor relation by (1).

In the one-link version fix the code producers for Dec and the two list sides together by ordinary numerical self-reference exactly as in heights §§2–3. Given program numbers one has A, Z₀, Z₁, B, K, P, F, b and the checks as finite syntax. The special address prints literal syntax with no calls to Dec. The ordinary trials only check finite scripts, never executing terms inside them. The program for Dec can perform the search of §2 on these actual scripts, then construct the edited term as syntax by finite expansion of the indicated ordinary address and delivery. The template for K is closed and does not take this decoder as a parameter. Hence its availability and the choice of f do not depend on first showing the Z's distinct or periodic. In the ordinary version at any c there is no special address and one can install the sequence externally, without changing the existing list. The one-link version has V(K,Z₁)=βV(K,Z₀) by the single front/back calculation of heights §2. Together with (2) this fixes Z₀.

## 4. Counting the available work, even after a switch

A family has a constant C and for every literal member x some member y with d(x,F_c(y))≤C. For instance take the finite orbit x,F_c(x),…,F_c^(r−1)(x) whenever x =β F_c^r(x) for r positive. Use one finite price at x, then zero by literal identity for the other members. Empty families are also allowed.

Let a=0 with no special address and a=1 with the extra address. At n≥a allow as opponents

1. family members and all ordinary defaults at any key,
2. F_{dᵢ}^m(xᵢ) for any approval with m≥0 and Nᵢ≤n+m,
3. Zₗ for l<n.

For every such opponent x take one comparison to Ω d V(d,y) U, with y an allowed opponent at n+1. This costs at most M(n)+C. For a family member use its given step. For a default open it. For m positive take the literal outer field and decrement m. At m zero the delay condition now ensures the submitted proof has cost at most M(n), and one keeps the same input. In these cases U=P. For the last kind of opponent take (2), keeping l+1<n+1 and U=Sₗ.

Suppose d(Zₙ,x)≤h. By triangle on the right and advance (2) on the left, split at Ω. At the terminal (1) forces

    (n+1)(M(n)+n+1) ≤ h+M(n)+C.                                     (3)

At V use the one-sided extraction. Against the right old input, projection to the second component gives d(Zₙ₊₁,y)≤h+M(n)+C. Against a right raw, deliver for free and use the same projection. An inert I is impossible. A fresh ordinary print starts at m=Nᵢ+1 or is a default. In the special version either end starts at l≤1≤n. Every such switch lands at an allowed opponent at n+1. No independence of the switch choices, and no global bound on submitted costs, have been assumed.

If a comparison starts at n=s≥a at price h, after t such moves the price is at most h+t(M(s+t)+C). Apply (3) there. At t=h+C it is impossible, since

    h+(t+1)(M(s+t)+C) < (s+t+1)(M(s+t)+s+t+1).

By confluence every β equality would have supplied a finite h. This proves both exclusions, including all earlier terms in the sequence. In the special list at n=0 one may switch directly to Z₁ at step one, now the very same index as on the left. Inequality (1) with an earlier terminal then ceases to apply. This is a genuine missing case for the fixed class, not a way of separating it.

## 5. Checks and limits

Return.lean was checked in Lean 4.33.1 by stdin with warnings as errors. Stage.fails handles all the opponent families on the actual parallel cost, conditional on Stage.Real, including list extraction, delivery, the trial bounds, signal bounds and unfoldings. Stage.noCycle, distinct and resetPoint give the stated consequences, with an explicit link premise for the last. The axiom report lists at most propext and Quot.sound. It does not formalize the computation of codes or the ordinary proofs justifying the interface. Python 3.12.5 controls.py checked 481536 finite transitions with arbitrary switches and varying costs and two failed boundary conditions, dropping the initial guard and dropping the remaining-iterate requirement. No conclusion from the finite checks alone.

The proof needs the stated bound M for this particular calculation. With no delays, arbitrarily costly approvals could be invoked one step after a switch. A different approach would have to price the actual opportunities available in a bounded reduction of the right-hand syntax. No count for Q001 follows here.
