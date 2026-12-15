# Reading the input at a root contraction

15 December 2026 · [Scope](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7743802247) · [Orbits](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7743966708) · [Stages](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7744036247) · [Collision](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/149#issuecomment-7744143686) · [Checks](../reviews/return-phases.md)

Use finite untyped λ-terms, with equality by β alone. Say a term is a **zero** if it has no abstraction reduct. A **root-active** term has no reduct displaying a variable, an abstraction or an application with a zero operator. Both definitions apply with variables free. Let F be closed and F z root-active for fresh z.

Run deterministic weak-head reduction on F z. Record the two children of the application just before each contraction **at the root**. These pairs

    Cᵢ(z) = (Lᵢ(z), Rᵢ(z)),       i = 0,1,…

are open expressions. There are infinitely many such contractions. Between them the operator of the current application is on its way to a binder. We number only the root contractions, allowing any number of earlier steps to find each one. The path to every index persists under arbitrary substitution for z.

**Test at a fixed point V.** Choose a cutoff. Whenever i,j beyond the cutoff satisfy Cᵢ(V) = Cⱼ(V) componentwise, require a single closed term D with

    D Lᵢ(z) Rᵢ(z) = z = D Lⱼ(z) Rⱼ(z)                                  (1)

openly. Include i = j. D can depend on the pair. For example if each late pair can be read and no two late pairs coincide at V, the test holds. We need neither a common reader over all indices nor a bound on time, arity inside the fields or size. In contrast with the [long excursion test](extracted-fields.md#the-recovery-rule), even bounded time **between** consecutive root contractions is allowed.

**Result.** If the test holds at even one value of the bare family below, there are infinitely many closed fixed classes, with a pair inseparable by every partial computable β-invariant classifier total on fixed inputs. More precisely, at a V passing the test, only one choice of normal code and one β-class of label can give V. If every bare value for a given code passes, that family injects **all** closed β-classes by one closed term. This includes nonnormal labels, even ones containing recursive calls in their own reductions.

The periodic example in §4 has a reader at every late stage and is injective on all inputs, yet two prescribed bare calls give the same fixed class. We compute the **exact** exceptional pair and exhibit a further injection disjoint from the entire family for that code. Thus the example has countably infinitely many fixed classes. [TLCA 25](../research/problem.md) remains open. The proofs are ordinary proofs.

## 1. Matching two readings

By [weak-head factorization](../formal/FrontierResearch/WeakHead.lean#L284), every reduct of the application at stage n has children equal up to β to Cᵢ for some i ≥ n. Indeed take the head prefix and consider the next root contraction there. Until that contraction the two children only reduce separately. The suffix from factorization also reduces them separately. The same argument works with z replaced by any input, since the original run never stops at z. In particular F has root-active outputs on every filling. One may use any open presentation β-equal to F z to define the stages, starting comparisons at late stages in that presentation.

**Cancellation near V.** Under the test suppose F X(z) = F Y(z) openly, with X(V) = Y(V) = V. Join the expressions starting at late stages. Their common application gives i,j with Cᵢ(X(z)) = Cⱼ(Y(z)) componentwise. Set z = V and use (1) at this pair. Hence X(z) = Y(z) openly. In particular no Fᵖ z for p ≥ 0 can be fixed openly. Otherwise cancel from Fᵖ z = Fᵖ⁺¹ z until z = F z, impossible by root activity.

Suppose two lists of expressions a(z), b(z) of the same finite length satisfy these conditions.

* Every entry is root-active, even with z free.
* At V the lists agree componentwise.
* At each position one of the two entries is fixed by F openly.

There cannot be a template M in the list variables alone with

    M(a(z)) = Fᵖ z = M(b(z))                                             (2)

openly for any p ≥ 0. At p = 0, a reduction to z is impossible. Mark the inserted entries. They cannot supply a binder and cannot reduce to z. No unmarked z is available.

At p > 0, M has no reduct that is a variable. Such a projection would make Fᵖ z openly fixed on at least one of the two readings. It also has no abstraction reduct. On each side of (2) take a join with a late stage at X = Fᵖ⁻¹ z. Project each reduction from a filled M to a reduction of M with all its variables free. Skip steps inside marked entries. Every exterior step still works since the entries are zeros. Join the two resulting open reducts by confluence, reaching a common open application N₁ N₂.

On each side continue the reduction at the actual join along its path to this common template. Different copies of the same entry can now contain different reducts. Every step of the template still works, copying or erasing these reducts with their positions. Thus we have actual reducts of the two late stages. Their children respectively equal the N's evaluated at a(z) and at b(z), up to β. The use of confluence here avoids assuming that advancing one step at a root on one side advances exactly one step on the other.

By factorization those children also give Cᵢ(X) and Cⱼ(X) for late i,j. At V their equality follows from a(V) = b(V) and X(V) = V. Thus D N₁ N₂ for the reader in (1) has both readings at p−1. This proves the impossibility by descent.

## 2. Arbitrary labels and codes

Take I = λx.x and any closed **normal** Q with Q I = F. Such codes exist by guarding each application by the argument i of an outer λi, replacing M N by i M′ N′ recursively. Use

    L = λd q a v w b.q I,     Pₜ = λr.r L Q t (r r),     Uₜ = Pₜ Pₜ.

The code index is suppressed. Every mixed call Pₛ Pₜ contracts to Pₜ L Q s Uₜ, reducing to Q I Uₜ. Thus it equals Uₜ and is fixed, for any labels even with free variables. All these calls are root-active since they equal an output of F. The construction in a variable label is a closed map after abstraction.

Suppose two calls U with different normal codes or β-distinct labels agree at V. Use the [tracking argument](erasing-arguments.md#4-forcing-a-display) on two paths to a common reduct. On each path mark just the initial call at generation zero. When its root contracts, mark its single successor U at one higher generation. Exterior steps copy or erase marks, and steps inside a surviving half affect only its label. Because each code is normal, marked sites on opposite sides cannot coincide. A proper overlap has the inner marked application inside a label of the outer call. This holds also when the codes differ.

Choose p strictly above every generation on both finite paths. On either path cutting each surviving marked call of generation g to Fᵖ⁻ᵍ z reads the common endpoint as Fᵖ z up to β. At a marked step this follows by the calculation with Fᵖ⁻ᵍ⁻¹ z in place of the successor. Exterior steps respect the cuts. Now take just the maximal sites in the union of the two lists. Abstract these sites in the common endpoint to obtain M. For each site use the following two fillings.

* On its own side use the positive power just specified.
* On the other side use the original mixed call with the buried marks of that other side cut inside its labels, each at its own generation.

The modified call is still fixed openly. At z = V every cut restores the corresponding term up to β. All sites are closed before cutting, so moving to the top-level parameter z causes no capture. These two lists therefore satisfy §1 and give (2). This proves the asserted uniqueness under the test.

If one bare value passes, change its label to an inequivalent one. This gives two distinct fixed points. Composition of the bare family with any promised classifier gives a total computable invariant on closed terms, hence a constant by [precompleteness](marked-answers.md#2-what-a-classifier-can-see). If the fixed set were finite, search against an exhaustive list would separate all fixed classes. This proves the count assertion.

## 3. An orbit without a common reading cost

Let B,G be closed, take a closed normal c with c I = G, and put

    A = λq.q I,    D = λd g u.d d g (g c u),     P(s) = D D A s,
    F z = P(B z),                 Sᵢ(z) = Gⁱ(B z).

As in [Open invariants](open-invariants.md#1-two-exact-invariants), the three head steps advance from P(s) to P(A c s). Thus the entire late pair is, up to β, the same operator D D A and the state Sᵢ(z). In particular F X = F Y iff Sᵢ(X) = Sⱼ(Y) for some i,j. These computations are root-active. Every final argument is eventually consumed and every reduct factors through a head stop.

Assume each Sᵢ has a closed reader returning z openly. Having readers at arbitrarily late stages suffices, by advancing first. Then a collision of bare calls at V requires arbitrarily late **distinct** i,j with Sᵢ(V) = Sⱼ(V) but no common reader. In particular the state at V must eventually be periodic. This conclusion has no restriction to finite lists. For instance if G prepends I to a Church list and B z is the singleton list ending in a distinguished empty list, the growing lengths are distinct at every input and the designated position is readable by projections. One can use pair ⟨x,y⟩ = λk.k x y and a terminator K = λx y.x, distinct from every pair by head shape. Thus the full injection conclusion applies.

Even when states repeat, **every power Fᵏ z needs z**. Otherwise compare Fᵏ z and Fᵏ I. At k positive the meeting criterion and a reader on the z side make Fᵏ⁻¹ z equal to a closed expression. Repeat to reach a contradiction. Consequently every reduct of a bare call contains a marked call, by cutting off the finite reduction as in §2. This does not require a collision.

## 4. A periodic state with exactly one exceptional pair

Fix two distinct closed normal labels a,b. The following finite syntax implements the example without an interpreter or quotation at run time. First use a free parameter e and normal templates, with fresh binders throughout.

    Qₑ = λj.j e e j
    Pₜ = λr.r L Qₑ t (r r)
    c  = λi s k.k (i Pₐ Pₐ) s
    H  = λh i k.k (i P_b P_b) (h h i)
    D  = λd g u.d d g (g c u)
    E  = λe i x.i D D A (λk.k x (i H H I))

E closes e in its body and is normal. Now in the templates use e = E. In particular Q = Q_E is normal, and Q I reduces to F = E E I. Use Uₜ for this code. With T = H H I and P as in §3 we have the following **reductions**, without reducing the displayed inputs.

    T     →*  ⟨U_b,T⟩
    A c s →*  ⟨Uₐ,s⟩
    F x   →*  P(⟨x,T⟩).

Thus the state after i advances has i copies of Uₐ before x and then the tail T. The reader takes i tails and the head. Write B x = ⟨x,T⟩. Advancing once on the first side and unfolding T on the second gives

    U_b = F U_b = P(⟨Uₐ,⟨U_b,T⟩⟩) = F Uₐ = Uₐ.

No step assumes the resulting equality. At this common V the state is fixed after one advance, already from B V. The two-variable expression P(⟨x,⟨y,T⟩⟩) gives F z at both (z,V) and (V,z). There is no common reader for states zero and one. Such a reader would recover z on both readings of the underlying pair ⟨x,⟨y,T⟩⟩. A reduction to z at (z,V) projects to a reduction to x with both names free, since V is a closed zero and cannot supply a binder or contain the fresh z. This contradicts the second reading. The same argument after prepending i copies of V works at i,i+1 for every i.

**The operator is injective.** In a state meeting at equal indices use the corresponding reader. If i < j, reading position i gives X = V. The state of X then agrees with that of V at every index. Reading position j gives Y = V. Reverse the roles if j < i. In particular no state ever repeats at any input other than V.

**No further bare call gives V.** Use these finite presentations after the replacement e = E.

    R ::= Uₐ | U_b | P(S)
    S ::= T | ⟨R,S⟩

They are cofinal from Uₐ. More precisely, one complete parallel development of an R or S can always be continued to another expression of the same kind. At a bare call develop its unique redex and finish the calculation to P(⟨U,T⟩) with the successor U untouched. At T develop H H and finish the first reduction above. At P(S) develop D D and the state, finish the other two head steps, and decode A c to prepend Uₐ. At a pair continue separately on its two children. Iteration overtakes any finite reduction by the [parallel triangle argument](open-invariants.md#1-two-exact-invariants). In detail, from a path of r positive parallel steps its endpoint joins the first complete development in at most r−1 steps on the development side. Pushing past the extra steps by parallel diamond preserves that bound. Iterate until the bound is zero.

In these presentations the only literal redexes are D D, H H and the two bare calls. Both D and H begin with three binders whereas a bare half has one followed by an application. If any bare call for any normal code gave V, join it to Uₐ and continue to such a presentation. By §3 a marked call must survive. Its halves therefore use this Q, and their labels reduce from the original label to a or b. This proves the assertion including arbitrary nonnormal labels.

**Exact comparison.** Outside V all states are nonrepeating, so §2 excludes every further collision. Thus on all normal codes Q′ with Q′ I = F and all closed labels modulo β, the kernel is identity together with the single merger (Q,a) with (Q,b). In particular take

    Q′ = λj.j I E E j.

This normal code also has Q′ I →* F and differs from Q. Its bare calls inject the entire closed quotient into fixed classes disjoint from every bare value of Q. This is a strict failure of exhaustion by Q even though its range already witnesses the unrestricted infinite count.

## 5. A limit on prescribed identifications

For the general setting of §3 suppose three closed zeros u,v,w satisfy

    Sₚ(u) = S_q(v) = Sᵣ(w) = s,          p < q < r.

Assume that for each of v and w every reduct can be continued to one containing no reduct of u as a subterm. Then v = w. Indeed set N = q + r − p and let D_N be the reader from S_N. Advancing the state at p shows

    D_N(S_q(u)) = w,            D_N(Sᵣ(u)) = v.

Both expressions on the left are openly constant in u. Join to the indicated result and continue to a reduct avoiding all copies. Mark the u inputs and replay with the input free. Evaluating the first expression at v and the second at w gives the same D_N(s), as required. Thus independent placeholders such as Ω, Ω I and Ω K cannot be identified this way when the first placeholder is chosen to be one of the applications with a distinct final field and the other two avoid it. Here Ω = (λx.x x)(λx.x x). The argument deliberately assumes avoidance. It cannot forbid an actual equality proved with the aid of recursive calls, as in §4.

For unrestricted finite exhaustion the missing case is serious. A root-active operator need not present an input reader even at one stage. With individual readers, a repeating state can allow two different readings at every late match. Can the assumption of **one exhaustive finite list**, which forces constancy on labels for each normal code, be used to exclude this incompatibility for all those codes together? A single collision at a periodically repeating state cannot answer this.
