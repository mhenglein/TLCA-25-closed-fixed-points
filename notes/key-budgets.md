# Comparing both paths to a developed trial

16 December 2026 · [Claim](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7788159864) · [First estimate](https://github.com/mhenglein/TLCA-25-closed-fixed-points/issues/150#issuecomment-7788332391) · [Checks](../reviews/key-budgets.md)

We consider the [two-list proposal](key-feedback.md#1-the-two-lists-and-the-upper-bound) with **unrestricted negative trials**. Its upper bound of two allows the intended points P,S to agree. All terms are finite and all equations are pure β, including on divergent inputs.

**Result.** Under a collapse there must be a trial x for which a development of x can be reached from P, but only at a large extra cost. An arbitrary prescribed computable allowance on each trial can be ruled out by its placement in the list. One can also bound how long the two routes of a bad trial can agree using this cost. The proof compares the routes by **one** application of each path in a fixedness comparison, regardless of the depth of the first difference. It uses transport on a common reduct of the gate. A converse cost bound from the mere link and fixedness fails on a modified example.

These are ordinary results using [Key feedback §§1–6](key-feedback.md), [Stored keys §§2–3](stored-keys.md#2-the-same-child-at-each-comparison) for the finite instructions and their earlier gate dependencies. The cost here counts **all parallel rounds**, allowing idle steps. There is no general separation proof. [TLCA 25](../research/problem.md) remains open.

## 1. The comparison to be ruled out

Use the ordinary G,J of Key feedback. Put A = G P, B = G Ω, Ω = (λv.v v)(λv.v v), taking installed list spellings. Use F x = ⟨G x,J x⟩ with ⟨u,v⟩ = λs.s u v. Write Δ x for one complete development and d(x,y) for the minimum number of parallel rounds from x to a common reduct with y, infinity for inequivalence. The y path is unrestricted. By triangle,

    d(x,y) ≤ n   iff   y →* Δⁿ x.

The [price argument](key-feedback.md#3-what-a-collapse-would-cost) gives, if A = B and h = d(B,A), a trial of index k with approved output x and

    n = d(x,P) ≤ h−k−1.                                                   (1)

Use the special S spelling with visible key B and reserve k ≥ c₀ whenever it is printed. Here c₀ bounds the path to A in the first field of the gate's literal opening, as in §2 below. Equation (3) of Key feedback excludes that trial. Number the trials sufficiently sparsely as in that construction, putting Ω links at discarded addresses. For any other approval require the paths

    a : x →* T(U),                 b : x →* U.                            (2)

T is a pair with a finished J field, a chosen old wrapper and its payload U. Keep all auxiliary and parameter checks of [the route test](key-feedback.md#4-routes-under-a-directed-bound). Let C bound the cost from B to the key of every other payload after its certified exposure and to every threaded parameter, in the sense of that test. Use k ≥ C+c₀. Count the two paths in (2) in parallel rounds and put w = max(|a|,|b|).

Use [the finite negative instructions](stored-keys.md#3-the-negative-trials) with the original gate, lists and ordinary prices. Those instructions use finitely many explicit residual squares, following a designated route at U. Their coverage argument needs only the finite completions and that the default slots represent S. The serial test and the Scott index of Stored keys are unnecessary. In particular **no price restriction** is placed on b. We recall the property of those instructions that we need.

Start with the canonical infinite route of P transported to x along any conversion with specified paths. A route always selects one payload of the second field at each level, identifying choices by common additively labelled completion. Transport is bijective along a specified reduction. If the a path selects U, restrict to the route in U. Compare this with transporting the same original route along b. For an accepted trial these two routes at U **must differ**. Indeed agreement would repeat forever in the supplied squares by the transport argument of Stored keys §2. A display ending in P exists on the transported route by Key feedback §4. Take one of least depth with that continuation on U. The three supplied splits force two openings, giving the bounded repair to a literal closed box. On the two arms from x the intervals on the lexical path to this box occur shifted by one. Noncrossing bounds the depth by the allowance in the instruction. The early descent and root test of Stored keys §3 then contradict acceptance. In this use agreement itself replaces the argument there based on zero cost of b.

For (1) take **any** path P →* Δⁿ x of m rounds, and transport the route back to x by the canonical path x →* Δⁿ x. The [one-step estimate](key-feedback.md#4-routes-under-a-directed-bound) forces selection of U since C+n+c₀ < h. We will show that if the routes at U agree for j levels before differing, then

    h + j ≤ m + w + c₀.                                                   (3)

In particular m−n ≥ k+1+j−w−c₀. The argument needs the price m of reaching the specified developed spelling. Merely knowing a comparison realizing d(P,x) need not furnish that price.

## 2. Two readings of the same endpoint

For the exact gate use the notation of [Key feedback §2](key-feedback.md#2-making-the-keys-visible), in particular

    Q = λe.e I e,         P = Q E,         R = I (E U₀ I) Q E,
    D(p) = λx s.s (g(p) x) (p (λa.m(p) a (a x))),
    E = λp r.p D(p) (p (r U₀ I) Q r),       U₀ = λc.c I I I.

Here I = λv.v, Q,E are closed normal, and g,m in these templates are the guarded codes for G and the second field builder. The latter m is separate from the numerical price. The weak head path goes through

    R →* P → E I E →* (I D(I)) R →* λs.s (g(I) R) (I (λa.m(I) a (a R))).

There is an ordinary path from g(I) R to A within c₀. Every exposed first key is a reduct of g(I) R and so has distance at most c₀ **to** A. In a finished second field the canonical selection has content reduced from R, with the corresponding transported route. Before finishing, regard the whole a R in this display as marked.

**Lemma.** Give a single V two histories from P or R, allowing either start independently. Transport the canonical routes along those very histories. If they first differ at level j+1, and one history has t rounds, then

    h + j ≤ t + c₀.                                                        (4)

The other history has no price restriction. Start by considering a V that is an abstraction. On each path bring the weak head steps to the first binder forward. The endpoint and its labels persist. The remaining steps can be replayed from the displayed abstraction in at most the original number of rounds, by the [suffix bound](inner-delay.md#2-the-open-argument). In fact for the portion **inside the next marked R** we can allow one round less. For P the first nonidle round must be its root step. For R the first round leaves the last two operands Q,E untouched, with an operator convertible to I in front of them. That operator applied to a fresh variable reaches precisely the variable at weak head. Thus even from this first result the weak head path to a binder goes through literal P. Apply the suffix bound after the first round. These head exchanges use ordinary parallel substitution, also with the additive labels. In particular the assertion does not subtract a round for each individual head contraction.

If the two first choices differ, project the priced suffix over the canonical installation of the displayed second field. Complete on the installed side using t waves, extending full developments by finishing the old blocks and normalizing indices. As in [the wave estimate](key-feedback.md#4-routes-under-a-directed-bound), take a common continuation from V with the same additive weights. Every unselected payload in the resulting field is a pair with first key obtained from B within t rounds. The initial template has only the old wrapper and threads literal B. At each new print the parameter becomes the bare first key. The copies along any one ancestry have together received at most one round per wave. At the position selected in the other reading there is also a reduct of R. Its exposed key has distance at most c₀ to A. Hence h ≤ t+c₀.

If the first choices agree, descend **before** this completion. In V each history still has at least one whole a R′ under the field binder, with R′ reduced from R. To see which copy, fix one common continuation finishing the field and trace the selected wrapper back on both histories. As in Key feedback §4, on either side that exterior wrapper must come from a marked occurrence. The occurrence travels as a unit with rigid head, and copies inside other payloads cannot produce it. Under the very same continuation from V its free head has a unique ancestor. Thus the two copies picked in V coincide already there. Restrict the paths from the displayed abstraction to those copies. Copying may duplicate prior internal steps, but on the chosen occurrence there is still at most one parallel round per old round. Substitution from outside cannot change the closed interior R′. Any extra additive prefix at the wrapper stays outside. Transport through the common continuation on this interior is bijective. Hence the two readings of R′ differ first at level j, with price at most t−1 on the charged arm. This proves the induction step.

### Stops before the pair

For completeness take a nonabstraction V. Factor each path up to its last pending application. Its final operand is E or a reduct of R, by the displayed head computation. The cases are disjoint by the pair shape, since E is normal with two initial binders and the pair has one followed by a variable head.

* With last operand E the operator is convertible either to Q or to E I. They differ at a fresh argument v. The first gives v I v and the second exposes a pair. In the Q case reduce the common operator to its normal form Q. Both routes then continue canonically at P. Indeed the head calculation with Q as a parameter reaches that parameter before using the last E. All paths to the operator normal form agree in additive labels by labelled confluence. No work occurred inside E. In the second case keep the last operand fresh as v and expose the pair and finished second field. With v free the original wrapper contains I (v U₀ I) Q v. Its only possible internal change is the initial identity step. It is the unique exterior payload needing v, since all other payloads of the canonical installation are closed. The same holds in a common completion by persistence and the forest comparison with the literal installation. Thus both readings choose it. Reinstalling E gives R or the result of that identity step, with the same canonical continuation. No difference can arise in these cases.
* With last operand W reduced from R, both paths have reached a stop (I D(I)) R or D(I) R up to internal reductions. With a fresh v for W, complete the common operator applied to v. Both readings pick the unique exterior v, since the canonical pair has exactly that distinguished old input and only closed auxiliary prints. Restore W. The two routes descend to W with the histories induced from R. The first-round saving applies here too. The last operand cannot have changed from E to a reduct of R during the first round. Reorder to the indicated stop from the first result and restrict the remaining rounds to W. This is the previous induction step with no completion cost.

In each fresh-operand argument, the common completion may be made by joining to the literal installed pair on the variable, finishing both fields as needed. The old wrapper persists, and no new print can introduce the free variable. In the E I case the copies in the first field are irrelevant. Only second-field choices are being compared. Paths from R to itself with or without the leading identity used above have the same continuation because that step is on the prescribed head path. This completes the lemma.

## 3. One application of the comparison

Complete development preserves a parallel round, also with the additive weights used for [route transport](key-feedback.md#4-routes-under-a-directed-bound). In detail, put the sum of the application's and binder's weights plus one at the result root and add the substituted variable's weight at the substituted root. Triangle says X ⇒ Y implies Y ⇒ Δ X. Prove it by induction on the round. At an uncontracted old redex contract the developed children at the root by the parallel rule, and at a contracted old redex use parallel substitution. Root increments commute with both constructions. Applying triangle twice gives Δ X ⇒ Δ Y. Iteration gives paths

    Δⁿ x →* Δⁿ T(U),                Δⁿ x →* Δⁿ U

within |a| and |b| rounds respectively. They complete the corresponding squares with the labelled Δⁿ paths. After resetting weights, the transports still commute by Key feedback §4. One must use these paths or justify the same transport. Plain unlabelled confluence is insufficient.

Write V = Δⁿ x. The canonical reading on V came from P within m rounds. At Δⁿ T(U) it selects the retained old wrapper of U, by §1 and the first square. Its payload is literally Δⁿ U. The surrounding a is never supplied and the exterior list steps move the wrapper without changing its payload. A completed comparison verifies the selection, and the marked ancestor argument of §2 gives the restriction at this very wrapper before further work. Thus its route on Δⁿ U has a history from R of price at most m+|a|. The second square supplies the other route by a path from P of price at most m+|b|. The first difference at level j+1 is preserved by the common transport from U. Apply (4), even with the **minimum** of the two lengths in place of w in (3).

There is also a bound on the other side of j. Write r = |b|. Repeating the one-step estimate on the two routes pulled back to x gives

    h ≤ C + c₀ + n + (j+1) r.                                             (5)

Indeed one route at U comes from the old child and has price at most n there. The b transport of the original has price at most n by projection. Pull both back along b at cost at most n+r. While the comparison is strict in the opposite direction they select the same distinguished slot and restrict at no greater price. Pull back over b again, repeating j times. They would agree for j+1 levels. Combining (3) and (5) gives an interval necessary for the first difference. In particular r = 0 is excluded already by (5).

### Why a general join costs more

Replacing Δⁿ x by an arbitrary V reached from x in n rounds changes the argument. Project a,b over that path. On the two U branches one gets two reductions out of U, each within n rounds after restriction. For an unchanged endpoint on the U side the two residual paths need not agree. Completing the two paths by a labelled rectangle allows **another n** on each arm. Thus the analogous estimate is

    h + j ≤ m + w + n + c₀

when m pays for P to V and the initial selection and disagreement conditions hold. This is also the bound one expects by completing a general join to the canonical endpoint, when transports match. Taking a minimum of the maximum of two arm lengths and then using this sum need not decrease the minimum. A proof using a minimum over conversions must still respect its transport and cost after this completion.

### Consequence for numbering

Fix any total computable bound e on the finite trial data. In addition to the requirements above insist on k ≥ e+w+c₀, testing repeated copies of each candidate with its own data. A failed test at a small address does not exclude repetitions. Use e on the data independent of this padding address. For example it can depend on x, both comparisons, all supplied proofs and computation traces. The installed programs can still be obtained by the index recursion of Key feedback. This change leaves the upper bound at two. Under collapse (1) holds for some accepted trial, and **every** path from P to Δⁿ x has

    m ≥ n + 1 + e + j.

More explicitly j may depend on the witnessing history, and m ≥ n+1+e always. This is a statement about each freshly built printer and a witness that can change with that printer. It gives no single trial with larger delays than every computable bound.

## 4. A control and the remaining risk

The reverse allowance cannot follow just from the key link and fixedness. The following changes the gate. Take ordinary literal lists G,J. Put

    x = Y (λv.⟨⟨I,G v⟩,J v⟩),             u = ⟨⟨I,G x⟩,J x⟩

with Y a fixed-point combinator. In G print u against Ω. The same recursion on indices used in Key feedback supplies this request, with a fixed trivial J list if desired. Equivalently compute the syntax of x and u from the installed programs and interpret their codes at a designated address. Thus G Ω = G u and x = u. These choices are made once.

For n ≥ 1 let τₙ be (λb₁…bₙ.I) I … I with n arguments. Now take

    Gₙ v = ⟨τₙ,G v⟩,       Fₙ v = ⟨Gₙ v,J v⟩,       Pₙ = ⟨⟨τₙ,G x⟩,J x⟩.

Then Pₙ reduces to u, so both Pₙ and u are Fₙ-fixed. For the literal keys,

    d(Gₙ Ω,Gₙ Pₙ) ≤ d(G Ω,G u)

independently of n. Leave the common τₙ alone and advance Pₙ to u on the unrestricted side. But any path from Pₙ to Δⁱ u costs at least n rounds for every i. The corresponding field must reach I and has only one redex per remaining application, the next one created only after that contraction. In particular this holds when i = d(u,Pₙ) = 0. These two directed bounds alone do not supply the missing allowance, even with two real fixed spellings. In fact d(Pₙ,u) = n because that field of every reduct of u is I. The family does **not** have the particular gate, counting hypotheses or negative trials of §§1–3. It is a control on replacing the needed reverse estimate with a bare inference about a link. Delays unrelated to the route can also make a total path budget wasteful.

For the actual gate the next question is more local. At the least n of (1), can every way of obtaining Δⁿ x from P require more than n+e rounds **along the default key of the first differing slot**, even after ignoring reductions in disjoint fields? The estimate (4) needs only the cost that arrives at that key, including the steps that make it available. At present an arbitrarily advanced key could already be in Δⁿ x. The initial list comparison charges x, and supplies no such charge for P. A proof ruling out those advanced keys at a trial forced by (1), with sufficient margin for its comparison, would give separation. Neither that proof nor an example of collapse of the actual unrestricted printer is given here.
